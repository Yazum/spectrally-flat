import Papers.SpectrallyFlatRegularGraphs.Revised.Repair.Boundary

/-! ## Counting complete cells and at most two fragments -/
namespace FlatGraphs.Rect
open Finset

variable {n Q : ℕ} {B : Board n} {H : ℕ → ℕ → ℕ}

def fromHeads (n : ℕ) (f : ℕ → ℕ → ℕ) : Counter := fun a b x y =>
  let p := fun s t => f (min n s) (min n t)
  if a ≤ b ∧ x ≤ y then p b y + p a x - (p a y + p b x) else 0

theorem fromHeads_eq {f : ℕ → ℕ → ℕ}
    (hf : ∀ x y, x ≤ n → y ≤ n → f x y = headCount B x y)
    (a b x y : ℕ) : fromHeads n f a b x y = edges B a b x y := by
  unfold fromHeads
  dsimp only
  split
  · next he =>
    rw [clipped B a b x y,four_corners B (min_le_min_left _ he.1) (min_le_min_left _ he.2)]
    simp only [hf _ _ (min_le_left _ _) (min_le_left _ _)]
  · by_cases ha : a ≤ b
    · have hy : y ≤ x := by omega
      simp [edges,empty hy]
    simp [edges,empty (le_of_not_ge ha)]

/-- A row of the last incomplete cell is allowed. The target cell must be complete. -/
structure CellRows (B : Board n) (Q : ℕ) (H : ℕ → ℕ → ℕ) : Prop where
  pos : 0 < Q
  symm : B.IsSymm
  count : ∀ (i : Fin n) (j : ℕ), (j+1)*Q ≤ n →
    edges B i (i.val+1) (j*Q) ((j+1)*Q) = H (i.val/Q) j

namespace CellRows
variable (h : CellRows B Q H)

include h in
theorem to_prefix (i : Fin n) {y : ℕ} (hy : y*Q ≤ n) :
    edges B i (i.val+1) 0 (y*Q) = ∑ j ∈ range y, H (i.val/Q) j := by
  induction y with
  | zero => simp [edges]
  | succ y ih =>
    have hv : y*Q ≤ (y+1)*Q := Nat.mul_le_mul_right _ (Nat.le_succ y)
    rw [right_split B (Nat.zero_le _) hv,ih (hv.trans hy),h.count i y hy,sum_range_succ]

lemma cell_index {x a : ℕ} (hq : 0 < Q) (hl : x*Q ≤ a) (hu : a < (x+1)*Q) :
    a/Q = x := by
  have := (Nat.le_div_iff_mul_le hq).mpr hl
  have := (Nat.div_lt_iff_lt_mul hq).mpr hu
  omega

include h in
theorem fragment {x a y : ℕ} (_ha : x*Q ≤ a) (hx : a ≤ (x+1)*Q) (hn : a ≤ n)
    (hy : y*Q ≤ n) :
    edges B (x*Q) a 0 (y*Q) = (a-x*Q) * ∑ j ∈ range y, H x j := by
  have he (i : Fin n) (hi : i ∈ slice n (x*Q) a) :
      ∑ j ∈ slice n 0 (y*Q), B i j = ∑ j ∈ range y, H x j := by
    obtain ⟨hl,hu⟩ := mem_slice.mp hi
    rw [← row_sum,h.to_prefix i hy,cell_index h.pos hl (hu.trans_le hx)]
  rw [edges,sum_congr rfl he,sum_const,smul_eq_mul,slice_card hn]

include h in
theorem full_cells {x y : ℕ} (hx : x*Q ≤ n) (hy : y*Q ≤ n) :
    headCount B (x*Q) (y*Q) = Q * ∑ i ∈ range x, ∑ j ∈ range y, H i j := by
  unfold headCount
  induction x with
  | zero => simp [edges]
  | succ x ih =>
    have hv : x*Q ≤ (x+1)*Q := Nat.mul_le_mul_right _ (Nat.le_succ x)
    rw [left_split B (Nat.zero_le _) hv,ih (hv.trans hx),h.fragment hv le_rfl hx hy,
      sum_range_succ,mul_add,show (x+1)*Q-x*Q = Q by rw [add_mul,one_mul,Nat.add_sub_cancel_left]]

end CellRows
end FlatGraphs.Rect

/-! ## Short intervals and total row bounds after truncation -/
namespace FlatGraphs.Rect
open Finset

variable {n Q W L d R : ℕ} {B : Board n} {H : ℕ → ℕ → ℕ}

def CellBound (B : Board n) (Q W : ℕ) : Prop :=
  ∀ (i : Fin n) (j : ℕ), edges B i (i.val+1) (j*Q) ((j+1)*Q) ≤ W

theorem row_mono (B : Board n) (i : Fin n) {a b x y : ℕ} (ha : x ≤ a) (hb : b ≤ y) :
    edges B i (i.val+1) a b ≤ edges B i (i.val+1) x y := by
  rw [row_sum,row_sum]
  refine sum_le_sum_of_subset ?_
  intro t ht
  obtain ⟨hl,hr⟩ := mem_slice.mp ht
  exact mem_slice.mpr ⟨ha.trans hl,hr.trans_le hb⟩

theorem CellBound.short (h : CellBound B Q W) (hL : L < Q) (i : Fin n)
    {a b : ℕ} (hba : b-a ≤ L) : edges B i (i.val+1) a b ≤ 2*W := by
  let j := a/Q
  have ha : j*Q ≤ a := Nat.div_mul_le_self _ _
  have hu : a < (j+1)*Q := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ (by omega)
  have hb : b ≤ (j+2)*Q := by
    rw [show (j+2)*Q = (j+1)*Q + Q by ring]
    omega
  apply (row_mono B i ha hb).trans
  have hi (t : ℕ) : t*Q ≤ (t+1)*Q := Nat.mul_le_mul_right _ (Nat.le_succ _)
  rw [right_split _ (hi j) (hi (j+1)),two_mul]
  exact Nat.add_le_add (h i j) (h i (j+1))

theorem CellBound.partial_cell (h : CellBound B Q W) (hq : 0 < Q) (i : Fin n) :
    edges B i (i.val+1) (n/Q*Q) n ≤ W := by
  have hu : n < (n/Q+1)*Q := by rw [mul_comm]; exact Nat.lt_mul_div_succ _ hq
  exact (row_mono B i le_rfl hu.le).trans (h i _)

theorem CellRows.total (h : CellRows B Q H) (i : Fin n) :
    ∑ j, B i j = (∑ t ∈ range (n/Q), H (i.val/Q) t) + edges B i (i.val+1) (n/Q*Q) n := by
  have hh := Nat.div_mul_le_self n Q
  rw [← h.to_prefix i hh,← right_split B (Nat.zero_le _) hh,row_sum,full]

end FlatGraphs.Rect

/-! ## Cell-pair counting via a table sum, two row sums and one fragment pair -/
namespace FlatGraphs.Rect
open Finset

variable {n Q : ℕ} {B : Board n} {H : ℕ → ℕ → ℕ}

structure Summaries (n Q : ℕ) (H : ℕ → ℕ → ℕ) (B : Board n)
    (tot row : ℕ → ℕ → ℕ) (pair : Counter) : Prop where
  volume : ∀ i j, i*Q ≤ n → j*Q ≤ n →
    tot i j = ∑ a ∈ range i, ∑ b ∈ range j, H a b
  degree : ∀ i j, i*Q < n → j*Q ≤ n → row i j = ∑ b ∈ range j, H i b
  localPair : ∀ i j a b, 0 < a → a < Q → 0 < b → b < Q →
    i*Q+a ≤ n → j*Q+b ≤ n → pair i j a b = edges B (i*Q) (i*Q+a) (j*Q) (j*Q+b)

def piece (row : ℕ → ℕ → ℕ) (i j a : ℕ) :=
  if a = 0 then 0 else a * row i j

def cellHead (Q : ℕ) (tot row : ℕ → ℕ → ℕ) (pair : Counter) (x y : ℕ) :=
  let i := x/Q
  let j := y/Q
  let a := x%Q
  let b := y%Q
  Q * tot i j + piece row j i b +
    (piece row i j a + if a = 0 ∨ b = 0 then 0 else pair i j a b)

namespace Summaries
variable {tot row : ℕ → ℕ → ℕ} {pair : Counter}
    (s : Summaries n Q H B tot row pair) (h : CellRows B Q H)

lemma chop (x Q : ℕ) : x/Q*Q + x%Q = x := by
  rw [mul_comm, Nat.div_add_mod]

include s h in
theorem piece_eq {x j : ℕ} (hx : x ≤ n) (hj : j*Q ≤ n) :
    piece row (x/Q) j (x%Q) = edges B (x/Q*Q) x 0 (j*Q) := by
  have hm := Nat.mod_lt x h.pos
  have hd := chop x Q
  rw [h.fragment (Nat.div_mul_le_self _ _) (by rw [add_mul,one_mul]; omega) hx hj]
  unfold piece
  split
  · next ha => rw [show x-x/Q*Q = 0 by omega,zero_mul]
  · next ha => rw [s.degree _ _ (by omega) hj,show x-x/Q*Q = x%Q by omega]

include s h in
theorem cellHead_eq {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) :
    cellHead Q tot row pair x y = headCount B x y := by
  have ux := Nat.div_mul_le_self x Q
  have uy := Nat.div_mul_le_self y Q
  have ex := chop x Q
  have ey := chop y Q
  dsimp only [cellHead,headCount]
  rw [left_split B (Nat.zero_le _) ux,right_split B (Nat.zero_le _) uy 0 (x/Q*Q),
    right_split B (Nat.zero_le _) uy (x/Q*Q) x,s.volume _ _ (ux.trans hx) (uy.trans hy),
    ← h.full_cells (ux.trans hx) (uy.trans hy),s.piece_eq h hy (ux.trans hx),
    s.piece_eq h hx (uy.trans hy),symmetric h.symm (y/Q*Q) y 0 (x/Q*Q)]
  congr 1
  congr 1
  split
  · next hz =>
    rcases hz with hz | hz
    · simp [edges,empty (show x ≤ x/Q*Q by omega)]
    · simp [edges,empty (show y ≤ y/Q*Q by omega)]
  · next hz =>
    rw [s.localPair _ _ _ _ (by omega) (Nat.mod_lt _ h.pos) (by omega)
      (Nat.mod_lt _ h.pos) (by omega) (by omega),ex,ey]

end Summaries
end FlatGraphs.Rect

/-! ## Cropping a grid of regular tiles without padding the returned graph -/
namespace FlatGraphs.Rect
open Finset

variable {Q n : ℕ}

def within (hq : 0 < Q) (x : ℕ) : Fin Q := ⟨x%Q,Nat.mod_lt _ hq⟩

lemma sum_local (hq : 0 < Q) (j : ℕ) {t : ℕ} (ht : t ≤ Q) (hn : j*Q+t ≤ n)
    (f : Fin n → ℕ) (g : Fin Q → ℕ)
    (he : ∀ v : Fin n, v.val/Q = j → f v = g (within hq v)) :
    ∑ v ∈ slice n (j*Q) (j*Q+t), f v = ∑ y ∈ slice Q 0 t, g y := by
  have spec (v : Fin n) (hv : v ∈ slice n (j*Q) (j*Q+t)) :
      v.val/Q = j ∧ v.val = j*Q + (within hq v).val := by
    obtain ⟨hl,hu⟩ := mem_slice.mp hv
    have hi := CellRows.cell_index hq hl (show v.val < (j+1)*Q by rw [add_mul,one_mul]; omega)
    refine ⟨hi,?_⟩
    rw [← hi]
    exact (Summaries.chop v Q).symm
  apply sum_bij (fun (v : Fin n) _ => within hq v)
  · intro v hv
    have := (spec v hv).2
    rw [mem_slice] at hv ⊢
    omega
  · intro v hv w hw heq
    apply Fin.ext
    exact (spec v hv).2.trans ((congrArg (fun z : Fin Q => j*Q + z.val) heq).trans
      (spec w hw).2.symm)
  · intro y hy
    rw [mem_slice] at hy
    let v : Fin n := ⟨j*Q+y.val,by omega⟩
    have hv : v ∈ slice n (j*Q) (j*Q+t) := mem_slice.mpr (by simp only [v]; omega)
    refine ⟨v,hv,Fin.ext ?_⟩
    have := (spec v hv).2
    change j*Q+y.val = _ at this
    omega
  · intro v hv
    exact he _ (spec v hv).1

def grid (n : ℕ) (hq : 0 < Q) (A : ℕ → ℕ → Board Q) : Board n :=
  fun u v => A (u.val/Q) (v.val/Q) (within hq u) (within hq v)

namespace Grid
variable {A : ℕ → ℕ → Board Q} (hq : 0 < Q)

theorem row (v : Fin n) (j : ℕ) {t : ℕ} (ht : t ≤ Q) (hn : j*Q+t ≤ n) :
    edges (grid n hq A) v (v.val+1) (j*Q) (j*Q+t) =
      ∑ y ∈ slice Q 0 t, A (v.val/Q) j (within hq v) y := by
  rw [row_sum]
  exact sum_local hq _ ht hn _ _ (by intro u hu; simp only [grid,hu])

theorem pair (i j : ℕ) {a b : ℕ} (ha : a ≤ Q) (hb : b ≤ Q)
    (hn : i*Q+a ≤ n) (hm : j*Q+b ≤ n) :
    edges (grid n hq A) (i*Q) (i*Q+a) (j*Q) (j*Q+b) = headCount (A i j) a b := by
  rw [edges,headCount,edges]
  refine sum_local hq _ ha hn _ _ ?_
  intro v hv
  rw [← row_sum,row hq v j hb hm,hv]

theorem binary
    (hs : ∀ i j, i*Q < n → j*Q < n → (A i j).transpose = A j i)
    (hb : ∀ i j, i*Q < n → j*Q < n → ∀ x y, A i j x y ≤ 1) : Binary (grid n hq A) := by
  have lt (v : Fin n) := (Nat.div_mul_le_self v.val Q).trans_lt v.isLt
  constructor
  · ext u v
    exact congrFun (congrFun (hs _ _ (lt v) (lt u)) (within hq u)) (within hq v)
  · intro u v
    exact hb _ _ (lt u) (lt v) _ _

end Grid
end FlatGraphs.Rect

/-! ## Whole-cell row and short-window bounds survive arbitrary last-cell truncation -/
namespace FlatGraphs.Rect.Grid
open Finset

variable {Q n W : ℕ} {A : ℕ → ℕ → Board Q} {H : ℕ → ℕ → ℕ} (hq : 0 < Q)

def RegularTiles (n : ℕ) (A : ℕ → ℕ → Board Q) (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ i j, i*Q < n → j*Q < n → ∀ x, ∑ y, A i j x y = H i j

theorem rows (hs : (grid n hq A).IsSymm) (h : RegularTiles n A H) :
    CellRows (grid n hq A) Q H := by
  refine ⟨hq,hs,?_⟩
  intro v j hn
  rw [add_mul,one_mul] at hn ⊢
  rw [row hq v j le_rfl hn,full]
  exact h _ _ ((Nat.div_mul_le_self _ _).trans_lt v.isLt) (by omega) _

theorem bound (h : RegularTiles n A H)
    (hw : ∀ i j, i*Q < n → j*Q < n → H i j ≤ W) : CellBound (grid n hq A) Q W := by
  intro v j
  by_cases hn : j*Q < n
  · let t := min Q (n-j*Q)
    have ht : t ≤ Q := min_le_left _ _
    have hj : j*Q+t ≤ n := by unfold t; omega
    have he : slice n (j*Q) ((j+1)*Q) = slice n (j*Q) (j*Q+t) := by
      ext x
      rw [mem_slice,mem_slice,add_mul,one_mul]
      unfold t
      omega
    have hi := (Nat.div_mul_le_self v.val Q).trans_lt v.isLt
    rw [row_sum,he,← row_sum,row hq v j ht hj]
    apply (sum_le_sum_of_subset (subset_univ _)).trans
    rw [h _ _ hi hn]
    exact hw _ _ hi hn
  · have he : slice n (j*Q) ((j+1)*Q) = ∅ := by
      ext x
      simp only [mem_slice,notMem_empty,iff_false]
      omega
    simp [edges,he]

theorem summaries {tot row : ℕ → ℕ → ℕ} {pairFn : Counter}
    (ht : ∀ i j, i*Q ≤ n → j*Q ≤ n →
      tot i j = ∑ a ∈ range i, ∑ b ∈ range j, H a b)
    (hr : ∀ i j, i*Q < n → j*Q ≤ n → row i j = ∑ b ∈ range j, H i b)
    (hp : ∀ i j a b, 0 < a → a < Q → 0 < b → b < Q →
      i*Q+a ≤ n → j*Q+b ≤ n → pairFn i j a b = headCount (A i j) a b) :
    Summaries n Q H (grid n hq A) tot row pairFn := by
  refine ⟨ht,hr,?_⟩
  intro i j a b ha hu hb hv hn hm
  exact (hp _ _ _ _ ha hu hb hv hn hm).trans (pair hq _ _ hu.le hv.le hn hm).symm

end FlatGraphs.Rect.Grid
