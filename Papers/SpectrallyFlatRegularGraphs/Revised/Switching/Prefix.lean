import Papers.SpectrallyFlatRegularGraphs.Revised.Switching.Restriction

/-! ## The two full fibers suffice for a deterministic local replacement -/
noncomputable section
namespace FlatGraphs.Reflection
open Finset

/-- The snapshot contains the full permutation and the retained first-edge
bits for a single pair of fibers. It never depends on either prefix length. -/
structure Snapshot (D : ℕ) where
  linked : Bool
  perm : Vector (Fin D) D
  edge : Vector (Vector Bool D) D

variable {F : Type*} {D k : ℕ}

def capture (M : Layer F D) (H : First F D k) (a b : F) : Snapshot D :=
  ⟨M.onPair a b, Vector.ofFn (M.next a b),Vector.ofFn (fun i => Vector.ofFn (H.seen a b i))⟩

namespace Snapshot
variable (s : Snapshot D)

def orig (i : Fin D) := s.perm[i.val]
def first (i j : Fin D) := s.edge[i.val][j.val]

def fires : Bool :=
  (List.finRange D).any fun i => s.first i (s.orig i) && s.linked

def bad : Finset (Fin D) :=
  (univ.filter fun u : Fin D × Fin D => s.first u.1 u.2).image fun u => u.1+u.2

def inspectFn (linked : Bool) (π : Fin D → Fin D) (x y : ℕ) : ℕ :=
  if linked then ∑ i : Fin D, if i.val < x ∧ (π i).val < y then 1 else 0 else 0

def before (x y : ℕ) := inspectFn s.linked s.orig x y

variable [NeZero D]

def least : Fin D :=
  let candidates := univ \ s.bad
  if h : candidates.Nonempty then candidates.min' h else 0

def after (x y : ℕ) : ℕ :=
  let π : Fin D → Fin D := if s.fires then reflect s.least else s.orig
  inspectFn s.linked π x y

end Snapshot

variable (M : Layer F D) (H : First F D k) (a b : F)

@[simp] theorem capture_orig (i : Fin D) :
    (capture M H a b).orig i = M.next a b i := by
  simp [Snapshot.orig,capture]

@[simp] theorem capture_first (i j : Fin D) :
    (capture M H a b).first i j = H.seen a b i j := by
  simp [Snapshot.first,capture]

theorem fires_exact : (capture M H a b).fires = M.triggered H a b := by
  simp [Snapshot.fires,Layer.triggered,Layer.conflict,Layer.old,capture_orig,capture_first,
    show (capture M H a b).linked = M.onPair a b from rfl]

theorem bad_exact : (capture M H a b).bad = H.forbidden a b := by
  simp only [Snapshot.bad,First.forbidden,capture_first]

theorem before_exact (x y : ℕ) : (capture M H a b).before x y = M.localHead a b x y := by
  rw [M.inspect_eq]
  simp only [Snapshot.before,Snapshot.inspectFn,capture_orig,inspect]
  rfl

variable [NeZero D]

theorem least_exact : (capture M H a b).least = H.choice a b := by
  simp only [Snapshot.least,bad_exact]
  rfl

theorem after_exact (x y : ℕ) :
    (capture M H a b).after x y = (M.switched H).localHead a b x y := by
  have ho : (capture M H a b).orig = M.next a b := funext (capture_orig M H a b)
  rw [Layer.inspect_eq]
  simp only [Snapshot.after,fires_exact,least_exact,ho,Layer.switched]
  split <;> rfl

end FlatGraphs.Reflection
end

/-! ## Local correction of two prefix counts, including boundary endpoints -/
noncomputable section
namespace FlatGraphs.Reflection
open Rect Finset

variable {m D k : ℕ} [NeZero D]

/-- The input scalar is the unswitched head count with no identity.
At most one full snapshot is taken, independently of m. -/
def amend (M : Layer (Fin m) D) (H : First (Fin m) D k) (x y c : ℕ) : ℕ :=
  if hx : x/D < m then
    if hy : y/D < m then
      let a : Fin m := ⟨x/D,hx⟩
      let b : Fin m := ⟨y/D,hy⟩
      let r := x-D*a.val
      let t := y-D*b.val
      let s := capture M H a b
      c + s.after r t - s.before r t
    else c
  else c

lemma replace_one {I : Type*} [DecidableEq I] [Fintype I] (i : I) (f g : I → ℕ)
    (h : ∀ j, j ≠ i → f j = g j) :
    (∑ j, f j) + g i = (∑ j, g j) + f i := by
  have he : ∑ j ∈ univ.erase i, f j = ∑ j ∈ univ.erase i, g j :=
    sum_congr rfl fun j hj => h j (mem_erase.mp hj).1
  rw [← add_sum_erase _ f (mem_univ i),← add_sum_erase _ g (mem_univ i),he]
  omega

variable (M : Layer (Fin m) D) (H : First (Fin m) D k)

lemma corrected {x y : ℕ} {a b : Fin m} (ha : a.val = x/D) (hb : b.val = y/D) :
    headCount (tiled M.panel) x y + panelHead (M.switched H) x y a b =
      headCount (tiled (M.switched H).panel) x y + panelHead M x y a b := by
  rw [panels,panels]
  let f := panelHead M x y
  let g := panelHead (M.switched H) x y
  have h₁ := replace_one a (fun i => ∑ j, f i j) (fun i => ∑ j, g i j) (by
    intro i hi
    apply sum_congr rfl
    intro j _
    exact (unaffected M H (.inl (show i.val ≠ x/D from fun e =>
      hi (Fin.ext (e.trans ha.symm))))).symm)
  have h₂ := replace_one b (f a) (g a) (by
    intro j hj
    exact (unaffected M H (.inr (show j.val ≠ y/D from fun e =>
      hj (Fin.ext (e.trans hb.symm))))).symm)
  dsimp only at h₁
  change (∑ i, ∑ j, f i j) + g a b = (∑ i, ∑ j, g i j) + f a b
  omega

theorem amend_exact (x y : ℕ) :
    amend M H x y (headCount (tiled M.panel) x y) =
      headCount (tiled (M.switched H).panel) x y := by
  rw [amend]
  split
  · next hx =>
    split
    · next hy =>
      dsimp only
      rw [after_exact,before_exact]
      have he := corrected M H (a := ⟨x/D,hx⟩) (b := ⟨y/D,hy⟩)
        (x := x) (y := y) rfl rfl
      unfold panelHead at he
      rw [he,Nat.add_sub_cancel]
    · rw [panels,panels]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      exact (unaffected M H (.inr (by omega))).symm
  · rw [panels,panels]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    exact (unaffected M H (.inl (by omega))).symm

end FlatGraphs.Reflection
end

/-! ## Incorporating the identity matching in the initial prefix count -/
noncomputable section
namespace FlatGraphs.Reflection
open Rect Finset

variable {n m D k : ℕ}

lemma extend_sum {l : ℕ} (hn : n ≤ l) {x : ℕ} (hx : x ≤ n) (f : Fin l → ℕ) :
    ∑ i ∈ slice n 0 x, f (i.castLE hn) = ∑ i ∈ slice l 0 x, f i := by
  have hl : (slice n 0 x).image (Fin.castLE hn) = slice l 0 x := by
    ext i
    rw [mem_image,mem_slice]
    refine ⟨?_,fun h => ⟨⟨i.val,h.2.trans_le hx⟩,mem_slice.mpr h,rfl⟩⟩
    rintro ⟨j,hj,rfl⟩
    rw [mem_slice] at hj
    exact hj
  rw [← hl,sum_image]
  intro i _ j _ he
  exact Fin.ext (congrArg (fun z : Fin l => z.val) he)

variable (M : Layer (Fin m) D) (H : First (Fin m) D k)
  (hn : n ≤ m*D)

lemma head_clip {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) :
    headCount (clipped M hn) x y = headCount (tiled M.panel) x y := by
  simp only [headCount,edges,clipped,Matrix.submatrix_apply]
  rw [← extend_sum hn hx]
  exact sum_congr rfl fun i _ => extend_sum hn hy _

def identityPart (n : ℕ) (z : Bool) : Board n := if z then 1 else 0

lemma identity_head {x y : ℕ} (hx : x ≤ n) (z : Bool) :
    headCount (identityPart n z) x y = if z then min x y else 0 := by
  cases z
  · simp [identityPart,headCount,edges]
  · simp only [identityPart,if_true,headCount,edges,Matrix.one_apply,sum_ite_eq,mem_slice,
      Nat.zero_le,true_and,← sum_filter]
    have he : (slice n 0 x).filter (fun i => i.val < y) = slice n 0 (min x y) := by
      ext i
      simp only [mem_filter,mem_slice]
      omega
    rw [he,sum_const,smul_eq_mul,mul_one,slice_card ((min_le_left _ _).trans hx),Nat.sub_zero]

variable [NeZero D]

/-- Any diagonal contribution supplied by the original oracle bypasses the
matching correction and is debited once after the update. -/
theorem amend_extra (x y c e : ℕ) : amend M H x y (c+e) - e = amend M H x y c := by
  unfold amend
  split_ifs
  · dsimp only; omega
  · omega
  · omega

def revised (z : Bool) (raw : ℕ → ℕ → ℕ) (x y : ℕ) :=
  amend M H x y (raw x y) - (if z then min x y else 0)

theorem revised_exact (z : Bool) {raw : ℕ → ℕ → ℕ}
    (hu : ∀ x y, x ≤ n → y ≤ n →
      raw x y = headCount (clipped M hn + identityPart n z) x y)
    (x y : ℕ) (hx : x ≤ n) (hy : y ≤ n) :
    revised M H z raw x y = headCount (clipped (M.switched H) hn) x y := by
  have he : raw x y = headCount (clipped M hn) x y +
      headCount (identityPart n z) x y := by
    rw [hu x y hx hy,headCount,edges_add]; rfl
  rw [revised,he,identity_head hx,amend_extra,head_clip M hn hx hy,amend_exact,
    head_clip (M.switched H) hn hx hy]

def reader (n : ℕ) (z : Bool) (raw : ℕ → ℕ → ℕ) := corners n (revised M H z raw)

theorem reader_exact (z : Bool) {raw : ℕ → ℕ → ℕ}
    (hu : ∀ x y, x ≤ n → y ≤ n →
      raw x y = headCount (clipped M hn + identityPart n z) x y) (a b x y : ℕ) :
    reader M H n z raw a b x y = edges (clipped (M.switched H) hn) a b x y :=
  corners_eq (fun i j hi hj => (revised_exact M H hn z hu i j hi hj).symm) _ _ _ _

def together (n : ℕ) (z : Bool) (old : Counter) (raw : ℕ → ℕ → ℕ) : Counter :=
  fun a b x y => old a b x y + reader M H n z raw a b x y

theorem together_exact {old : Counter} (ho : ∀ a b x y, old a b x y = edges (front H hn) a b x y)
    (z : Bool) {raw : ℕ → ℕ → ℕ}
    (hu : ∀ x y, x ≤ n → y ≤ n →
      raw x y = headCount (clipped M hn + identityPart n z) x y)
    (a b x y : ℕ) :
    together M H n z old raw a b x y =
      edges (front H hn + clipped (M.switched H) hn) a b x y := by
  rw [together,ho,reader_exact M H hn z hu,edges_add]

end FlatGraphs.Reflection
end
