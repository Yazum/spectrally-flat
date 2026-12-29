import Papers.SpectrallyFlatRegularGraphs.Revised.Arithmetic.Width
import Papers.SpectrallyFlatRegularGraphs.Revised.Switching.Prefix
import Papers.SpectrallyFlatRegularGraphs.Revised.Repair.Calls
import Mathlib.Tactic.NormNum.Prime

/-! ## The primitive reads in the reflection correction -/
noncomputable section
namespace FlatGraphs.Reflection
open Finset

variable {m D k : ℕ}

/-- All inputs to one correction. This includes the two retention masks
and all multiplier tests, even unused tests at dummy positions. -/
structure Tape (D k : ℕ) where
  linked : Bool
  perm : Vector (Fin D) D
  left : Vector Bool D
  right : Vector Bool D
  tests : Vector (Vector (Vector Bool k) D) D

def readPair {F : Type*} (M : Layer F D) (H : First F D k) (a b : F) : Tape D k :=
  ⟨M.onPair a b,Vector.ofFn (M.next a b),Vector.ofFn (H.live a),Vector.ofFn (H.live b),
    Vector.ofFn fun i => Vector.ofFn fun j => Vector.ofFn (H.test a b i j)⟩

def Tape.snapshot (u : Tape D k) : Snapshot D where
  linked := u.linked
  perm := u.perm
  edge := Vector.ofFn fun i => Vector.ofFn fun j =>
    u.left[i.val] && u.right[j.val] &&
      (List.finRange k).any fun t => u.tests[i.val][j.val][t.val]

theorem readPair_exact {F : Type*} (M : Layer F D) (H : First F D k) (a b : F) :
    (readPair M H a b).snapshot = capture M H a b := by
  simp [Tape.snapshot,readPair,capture]
  rfl

/-- There is one pair flag, D old partners, two D-bit retention masks
and exactly D²k slots for the original local tests. -/
abbrev Addresses (D k : ℕ) :=
  Unit ⊕ Fin D ⊕ (Fin 2 × Fin D) ⊕ (Fin D × Fin D × Fin k)

theorem read_count (D k : ℕ) :
    Fintype.card (Addresses D k) = 1 + 3*D + D^2*k := by
  simp only [Addresses,Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,Fintype.card_fin]
  ring

variable (M : Layer (Fin m) D) (H : First (Fin m) D k) [NeZero D]

def localUpdate (x y c : ℕ) : ℕ :=
  if hx : x/D < m then
    if hy : y/D < m then
      let u := readPair M H ⟨x/D,hx⟩ ⟨y/D,hy⟩
      let s := u.snapshot
      c + s.after (x%D) (y%D) - s.before (x%D) (y%D)
    else c
  else c

theorem localUpdate_exact (x y c : ℕ) :
    localUpdate M H x y c = amend M H x y c := by
  have he (z : ℕ) : z-D*(z/D) = z%D := by
    have h := Nat.mod_add_div z D
    omega
  simp only [localUpdate,amend,readPair_exact,he]

omit [NeZero D] in
lemma inspected_le (π : Fin D → Fin D) (e : Bool) (x y : ℕ) :
    Snapshot.inspectFn e π x y ≤ D := by
  unfold Snapshot.inspectFn
  split
  · apply (sum_le_card_nsmul _ _ 1 (fun i _ => ?_)).trans
    · simp
    · split <;> decide
  · exact Nat.zero_le _

theorem update_words (s : Snapshot D) {n c : ℕ} (hc : c ≤ n*n) (x y : ℕ) :
    Uniform.bits (c + s.after x y) ≤ max (2*Uniform.bits n) (Uniform.bits D) + 1 := by
  have h₁ : Trial.fits (2*Uniform.bits n) c := by
    rw [two_mul]
    exact ((Trial.fit_input n).product (Trial.fit_input n)).le hc
  have h₂ : Trial.fits (Uniform.bits D) (s.after x y) :=
    (Trial.fit_input D).le (inspected_le _ _ _ _)
  exact ((h₁.inc (le_max_left _ (Uniform.bits D))).max
    (h₂.inc (le_max_right _ _))).bits_le

end FlatGraphs.Reflection
end

/-! ## Replacing a complete matching preserves every prefix ending at a fiber boundary -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Rect Reflection Finset

variable {m n k D : ℕ} [NeZero D] (M : Layer (Fin m) D)
  (H : First (Fin m) D k) (hn : n ≤ m*D)

lemma aligned (x p : ℕ) :
    headCount (tiled (M.switched H).panel) x (p*D) = headCount (tiled M.panel) x (p*D) := by
  rw [panels,panels]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  apply M.fixed H
  right;right
  by_cases hb : p ≤ b.val
  · left
    rw [mul_comm D]
    exact Nat.sub_eq_zero_of_le (Nat.mul_le_mul_right D hb)
  · right
    have he := Nat.mul_le_mul_right D (show b.val+1 ≤ p by omega)
    rw [add_mul,one_mul,mul_comm b.val] at he
    omega

lemma clipped_aligned (x p : ℕ) (hx : x ≤ n) (hy : p*D ≤ n) (flag : Bool) :
    headCount (clipped (M.switched H) hn + identityPart n flag) x (p*D) =
      headCount (clipped M hn + identityPart n flag) x (p*D) := by
  have h := aligned M H x p
  rw [← head_clip _ hn hx hy,← head_clip M hn hx hy] at h
  simp only [headCount,edges,Matrix.add_apply,sum_add_distrib] at h ⊢
  rw [h]

lemma row_aligned (i : Fin n) (p : ℕ) (hy : p*D ≤ n) (flag : Bool) :
    edges (clipped (M.switched H) hn + identityPart n flag) i (i.val+1) 0 (p*D) =
      edges (clipped M hn + identityPart n flag) i (i.val+1) 0 (p*D) := by
  have hi := clipped_aligned M H hn _ _ i.isLt.le hy flag
  have hj := clipped_aligned M H hn _ _ (Nat.succ_le_of_lt i.isLt) hy flag
  unfold headCount at hi hj
  rw [left_split _ (Nat.zero_le i.val) (Nat.le_succ _),
    left_split (clipped M hn + identityPart n flag) (Nat.zero_le i.val) (Nat.le_succ _),hi] at hj
  exact Nat.add_left_cancel hj

end FlatGraphs.OrbitPlane
end

/-! ## A four-corner transcript for the switched board -/
noncomputable section
namespace FlatGraphs.Reflection
open Rect

variable {m n D k : ℕ}

/-- One original head value and the local data of the two cut fibers, if present. -/
structure HeadData (D k : ℕ) where
  value : ℕ
  pair : Option (Tape D k)

def HeadData.cost (h : HeadData D k) :=
  1 + if h.pair.isSome then Fintype.card (Addresses D k) else 0

theorem HeadData.cost_le (h : HeadData D k) :
    h.cost ≤ 1 + (1 + 3*D + D^2*k) := by
  rw [cost,read_count]
  split <;> omega

/-- The four head values and one first-layer count, with no graph argument
left for the decoder. We allow repeated calls at coincident corners. -/
structure Packet (D k : ℕ) where
  initial : ℕ
  byHead : HeadData D k
  axHead : HeadData D k
  ayHead : HeadData D k
  bxHead : HeadData D k

def Packet.cost (t : Packet D k) :=
  1 + t.byHead.cost + t.axHead.cost + t.ayHead.cost + t.bxHead.cost

theorem Packet.cost_le (t : Packet D k) :
    t.cost ≤ 5 + 4*(1 + 3*D + D^2*k) := by
  have h₁ := t.byHead.cost_le
  have h₂ := t.axHead.cost_le
  have h₃ := t.ayHead.cost_le
  have h₄ := t.bxHead.cost_le
  unfold cost
  omega

variable (M : Layer (Fin m) D) (H : First (Fin m) D k)

def obtainHead (raw : ℕ → ℕ → ℕ) (x y : ℕ) : HeadData D k :=
  ⟨raw x y, if hx : x/D < m then
    if hy : y/D < m then some (readPair M H ⟨_,hx⟩ ⟨_,hy⟩) else none
    else none⟩

def packet (n : ℕ) (old : Counter) (raw : ℕ → ℕ → ℕ) (a b x y : ℕ) : Packet D k :=
  let h := fun i j => obtainHead M H raw (min n i) (min n j)
  ⟨old a b x y,h b y,h a x,h a y,h b x⟩

variable [NeZero D]

def HeadData.decode (h : HeadData D k) (z : Bool) (x y : ℕ) :=
  let t := match h.pair with
    | none => h.value
    | some u =>
      let s := u.snapshot
      h.value + s.after (x%D) (y%D) - s.before (x%D) (y%D)
  t - (if z then min x y else 0)

theorem obtainHead_exact (z : Bool) (raw : ℕ → ℕ → ℕ) (x y : ℕ) :
    (obtainHead M H raw x y).decode z x y = revised M H z raw x y := by
  rw [revised,← localUpdate_exact]
  unfold obtainHead HeadData.decode localUpdate
  split_ifs <;> rfl

def Packet.decode (p : Packet D k) (n : ℕ) (z : Bool) (a b x y : ℕ) :=
  let f := fun (h : HeadData D k) i j => h.decode z (min n i) (min n j)
  p.initial + if a ≤ b ∧ x ≤ y then
    f p.byHead b y + f p.axHead a x - (f p.ayHead a y + f p.bxHead b x) else 0

theorem packet_eq (n : ℕ) (z : Bool) (old : Counter) (raw : ℕ → ℕ → ℕ)
    (a b x y : ℕ) :
    (packet M H n old raw a b x y).decode n z a b x y =
      together M H n z old raw a b x y := by
  simp only [Packet.decode,packet,obtainHead_exact,together,reader,corners]

theorem local_rectangle (hn : n ≤ m*D) {old : Counter}
    (ho : ∀ a b x y, old a b x y = edges (front H hn) a b x y)
    (z : Bool) {raw : ℕ → ℕ → ℕ}
    (hu : ∀ x y, x ≤ n → y ≤ n →
      raw x y = headCount (clipped M hn + identityPart n z) x y)
    (a b x y : ℕ) :
    let t := packet M H n old raw a b x y
    t.cost ≤ 5 + 4*(1 + 3*D + D^2*k) ∧
      t.decode n z a b x y =
        edges (front H hn + clipped (M.switched H) hn) a b x y := by
  exact ⟨Packet.cost_le _,(packet_eq M H _ _ _ _ _ _ _ _).trans
    (together_exact M H hn ho z hu a b x y)⟩

omit [NeZero D] in
theorem initial_binary (hn : n ≤ m*D) (hl : Retains H n) (z : Bool) :
    Binary (clipped M hn + identityPart n z) := by
  constructor
  · rw [Matrix.IsSymm,Matrix.transpose_add,(clipped_symm M H hn hl).eq]
    cases z <;> simp [identityPart]
  · intro i j
    rw [Matrix.add_apply,clipped_entry M H hn hl]
    by_cases he : i = j
    · subst j
      cases z <;> simp [identityPart]
    · have hz : identityPart n z i j = 0 := by
        cases z <;> simp [identityPart,he]
      rw [hz,add_zero]
      split <;> decide

/-- The initial prefix may include the identity. It still fits the same
budget, including at a partial last fiber. The addition precedes subtraction. -/
theorem head_budget (hn : n ≤ m*D) (hl : Retains H n) (z : Bool)
    {raw : ℕ → ℕ → ℕ}
    (hu : ∀ x y, x ≤ n → y ≤ n →
      raw x y = headCount (clipped M hn + identityPart n z) x y)
    (x y : ℕ) (hx : x ≤ n) (hy : y ≤ n) :
    let h := obtainHead M H raw x y
    Uniform.bits h.value ≤ 2*Uniform.bits n ∧
    (∀ u, h.pair = some u →
      Uniform.bits (h.value + u.snapshot.after (x%D) (y%D)) ≤
        max (2*Uniform.bits n) (Uniform.bits D) + 1) ∧
    Uniform.bits (h.decode z x y) ≤ 2*Uniform.bits n := by
  have ht : raw x y ≤ n*n := by
    rw [hu x y hx hy]
    exact raw_le (initial_binary M H hn hl z) _ _ _ _
  have hf : Trial.fits (2*Uniform.bits n) (n*n) := by
    rw [two_mul]
    exact (Trial.fit_input n).product (Trial.fit_input n)
  refine ⟨(hf.le ht).bits_le,fun u _ => update_words _ ht _ _,?_⟩
  rw [obtainHead_exact,revised_exact M H hn z hu x y hx hy]
  have hB : Binary (clipped (M.switched H) hn) := by
    simpa [identityPart] using initial_binary (M.switched H) H hn hl false
  exact (hf.le (raw_le hB _ _ _ _)).bits_le

end FlatGraphs.Reflection
end
