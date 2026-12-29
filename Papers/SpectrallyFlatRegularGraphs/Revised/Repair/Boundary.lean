import Papers.SpectrallyFlatRegularGraphs.Revised.Repair.Spans
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Simple

/-! ## The unique possible modification of a pair of distinct groups at a cut -/
namespace FlatGraphs.Rect.Partition
open Finset
variable {n g : ℕ} (P : Partition n g)

def link (i j : Fin n) : Prop :=
  i.val = P.left (P.locate i) ∧ j.val = P.left (P.locate j) ∧
    (P.locate j).val = (P.locate i).val+1

instance (i j : Fin n) : Decidable (P.link i j) := by unfold link; infer_instance

lemma link_ne {i j : Fin n} (h : P.link i j) : P.locate i ≠ P.locate j := by
  have := h.2.2
  omega

lemma link_lt {i j : Fin n} (h : P.link i j) : i.val < j.val := by
  have he := P.next h.2.2
  exact h.1.trans_lt ((P.part _).trans_eq (he.trans h.2.1.symm))

lemma crossing_link {x y : ℕ} {k : Fin g} (hl : P.left k < x) (hr : x ≤ P.right k)
    (hxy : x ≤ y) {i j : Fin n} (hi : i.val < x) (hj : y ≤ j.val) :
    P.link i j ↔ i.val = P.left k ∧ j.val = P.right k := by
  obtain ⟨h₁,h₂⟩ := P.crossing hl hr hxy hi hj
  constructor
  · intro h
    have he : P.locate i = k := by
      by_contra he
      have hm := P.order (lt_of_le_of_ne h₁ he)
      have hx : P.right (P.locate i) = j.val := (P.next h.2.2).trans h.2.1.symm
      omega
    exact ⟨h.1.trans (congrArg P.left he),h.2.1.trans
      ((P.next h.2.2).symm.trans (congrArg P.right he))⟩
  · rintro ⟨hi',hj'⟩
    have hli := P.locate_eq (i := i) ⟨hi'.ge,hi.trans_le hr⟩
    have hk : k.val+1 < g := by
      by_contra! ht
      have he : k.val+1 = g := by omega
      have : P.right k = n := by rw [right,he,P.finish]
      omega
    let l : Fin g := ⟨k.val+1,hk⟩
    have hjl : j.val = P.left l := hj'
    have hlj := P.locate_eq (i := j) ⟨hjl.ge,hjl.trans_lt (P.part l)⟩
    rw [link,hli,hlj]
    exact ⟨hi',hjl,rfl⟩

def inside (B : Board n) : Board n := fun i j =>
  if P.locate i = P.locate j then B i j else 0

def bridges (B : Board n) : Board n := fun i j => if P.link i j then B i j else 0

lemma separated_inside (B : Board n) {x y : ℕ} {k : Fin g}
    (hl : P.left k < x) (hr : x ≤ P.right k) (hxy : x ≤ y) :
    edges (P.inside B) 0 x y n = edges B (P.left k) x y (P.right k) := by
  have he₁ : (slice n 0 x).filter (fun i => P.left k ≤ i.val) = slice n (P.left k) x := by
    ext i
    simp only [mem_filter,mem_slice]
    omega
  have he₂ : (slice n y n).filter (fun j => j.val < P.right k) = slice n y (P.right k) := by
    ext j
    simp only [mem_filter,mem_slice]
    omega
  rw [edges,edges,← he₁,← he₂]
  simp only [sum_filter]
  apply sum_congr rfl
  intro i hi
  rw [ite_sum_zero]
  apply sum_congr rfl
  intro j hj
  simp only [inside,P.crossing_same hl hr hxy (mem_slice.mp hi).2 (mem_slice.mp hj).1]
  by_cases he : P.left k ≤ i.val <;> simp [he]

lemma separated_bridge (B : Board n) {x y : ℕ} {k : Fin g}
    (hl : P.left k < x) (hr : x ≤ P.right k) (hxy : x ≤ y) :
    edges (P.bridges B) 0 x y n =
      if y ≤ P.right k then edges B (P.left k) (P.left k+1) (P.right k) (P.right k+1)
      else 0 := by
  have he₁ : (slice n 0 x).filter (fun i => i.val = P.left k) =
      slice n (P.left k) (P.left k+1) := by
    ext i
    simp only [mem_filter,mem_slice]
    omega
  by_cases hy : y ≤ P.right k
  · have he₂ : (slice n y n).filter (fun j => j.val = P.right k) =
        slice n (P.right k) (P.right k+1) := by
      ext j
      simp only [mem_filter,mem_slice]
      omega
    rw [if_pos hy,edges,edges,← he₁,← he₂]
    simp only [sum_filter]
    apply sum_congr rfl
    intro i hi
    rw [ite_sum_zero]
    apply sum_congr rfl
    intro j hj
    simp only [bridges,P.crossing_link hl hr hxy (mem_slice.mp hi).2 (mem_slice.mp hj).1]
    by_cases he : i.val = P.left k <;> simp [he]
  · rw [if_neg hy]
    apply sum_eq_zero
    intro i hi
    apply sum_eq_zero
    intro j hj
    simp only [bridges,P.crossing_link hl hr hxy (mem_slice.mp hi).2 (mem_slice.mp hj).1]
    exact if_neg (fun h => hy ((mem_slice.mp hj).1.trans_eq h.2))

end FlatGraphs.Rect.Partition

/-! ## One group and one possible changed bit suffice for a separated query -/
namespace FlatGraphs.Rect.Partition
open Finset
variable {n g : ℕ} (P : Partition n g)

def LocalEdit (A B : Board n) : Prop :=
  ∀ i j : Fin n, i < j → P.locate i ≠ P.locate j → ¬ P.link i j → A i j = B i j

variable {A B : Board n}

lemma patch_sum (h : P.LocalEdit A B) {x y : ℕ} (hxy : x ≤ y) :
    edges A 0 x y n + edges (P.inside B) 0 x y n + edges (P.bridges B) 0 x y n =
    edges B 0 x y n + edges (P.inside A) 0 x y n + edges (P.bridges A) 0 x y n := by
  simp only [edges,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have hij : i < j := (mem_slice.mp hi).2.trans_le (hxy.trans (mem_slice.mp hj).1)
  by_cases hl : P.link i j
  · simp only [bridges,inside,if_pos hl,if_neg (P.link_ne hl)]
    omega
  by_cases he : P.locate i = P.locate j
  · simp [bridges,inside,hl,he,add_comm]
  · simp [bridges,inside,hl,he,h i j hij he hl]

def updated (old : Counter) (boxes : Fin g → Counter) (newBit : ℕ → ℕ → ℕ)
    (x y : ℕ) : ℕ :=
  if h : 0 < x ∧ x ≤ n then
    let k := P.locate ⟨x-1,by omega⟩
    let l := P.left k
    let u := P.right k
    let oldEdge := if y ≤ u then old l (l+1) u (u+1) else 0
    let newEdge := if y ≤ u then newBit l u else 0
    old 0 x y n + boxes k 0 (x-l) (y-l) (u-l) + newEdge -
      (old l x y u + oldEdge)
  else 0

theorem updated_eq (h : P.LocalEdit A B) (old : Counter) (boxes : Fin g → Counter)
    (newBit : ℕ → ℕ → ℕ)
    (ho : ∀ a b s t, old a b s t = edges B a b s t)
    (hb : ∀ k a b s t, boxes k a b s t = edges (P.block A k) a b s t)
    (hn : ∀ k, newBit (P.left k) (P.right k) =
      edges A (P.left k) (P.left k+1) (P.right k) (P.right k+1))
    (x y : ℕ) (hxy : x ≤ y) (hy : y ≤ n) :
    P.updated old boxes newBit x y = edges A 0 x y n := by
  by_cases hx : 0 < x
  · have hxn := hxy.trans hy
    let i : Fin n := ⟨x-1,by omega⟩
    let k := P.locate i
    have hl : P.left k < x := by
      have he : P.left k ≤ x-1 := (P.location i).1
      omega
    have hr : x ≤ P.right k := by
      have he : x-1 < P.right k := (P.location i).2
      omega
    have he := P.patch_sum h hxy
    rw [P.separated_inside B hl hr hxy,P.separated_inside A hl hr hxy,
      P.separated_bridge B hl hr hxy,P.separated_bridge A hl hr hxy] at he
    have hc := P.local_edges A k le_rfl hr (hl.le.trans hxy) le_rfl
    rw [Nat.sub_self] at hc
    rw [updated,dif_pos ⟨hx,hxn⟩]
    dsimp only
    simp only [ho,hb,hn]
    change edges B 0 x y n + edges (P.block A k) 0 (x-P.left k) (y-P.left k)
      (P.right k - P.left k) + _ - _ = _
    rw [← hc,← he,Nat.add_assoc]
    exact Nat.add_sub_cancel _ _
  · have he : x = 0 := by omega
    subst x
    simp [updated,edges]

end FlatGraphs.Rect.Partition

/-! ## Symmetric matrices with entries zero or one -/
namespace FlatGraphs.Rect
open Finset
variable {n g : ℕ}

structure Binary (B : Board n) : Prop where
  symm : B.IsSymm
  bit : ∀ i j, B i j ≤ 1

lemma Binary.eq {B : Board n} (h : Binary B) (i j : Fin n) : B j i = B i j :=
  congrFun (congrFun h.symm.eq i) j

/-- Plus and minus give identical parities. Addition keeps the modulo test
valid without a preliminary inequality between the two natural numbers. -/
def active (n d : ℕ) (c : Counter) (m : ℕ) : Bool :=
  decide ((m*d+c 0 m m n)%2 = 1)

def switched (n d : ℕ) (c : Counter) (a b : ℕ) : ℕ :=
  if b < n then
    let x := c a (a+1) b (b+1)
    if active n d c b then 1-x else x
  else 0

namespace Partition
variable (P : Partition n g) (B : Board n) (d : ℕ)

def external : Board n := fun i j =>
  if P.locate i = P.locate j then 0
  else if (P.link i j ∧ active n d (edges B) j) ∨ (P.link j i ∧ active n d (edges B) i)
    then 1-B i j else B i j

lemma erase (i j : Fin n) (h : P.locate i = P.locate j) : P.external B d i j = 0 :=
  if_pos h

lemma external_local : P.LocalEdit (P.external B d) B := by
  intro i j hij he hl
  have h' : ¬ P.link j i := fun h => hij.not_ge (P.link_lt h).le
  simp [external,he,hl,h']

lemma external_binary (h : Binary B) : Binary (P.external B d) := by
  constructor
  · ext i j
    simp only [Matrix.transpose_apply,external,eq_comm (a := P.locate j) (b := P.locate i),
      h.eq i j,or_comm (a := P.link j i ∧ _)]
  · intro i j
    have hi := h.bit i j
    unfold external
    split_ifs <;> omega

lemma external_link {i j : Fin n} (h : P.link i j) :
    P.external B d i j =
      if active n d (edges B) j then 1-B i j else B i j := by
  have hn : ¬ P.link j i := fun h' => (P.link_lt h).not_ge (P.link_lt h').le
  simp [external,P.link_ne h,h,hn]

lemma link_location (k : Fin g) (hu : P.right k < n) :
    P.link (P.base k) ⟨P.right k,hu⟩ :=
  (P.crossing_link (P.part k) le_rfl le_rfl
    (show (P.base k).val < P.right k from P.part k)
    (show P.right k ≤ (⟨P.right k,hu⟩ : Fin n).val from le_rfl)).mpr ⟨rfl,rfl⟩

lemma external_switched (k : Fin g) :
    switched n d (edges B) (P.left k) (P.right k) =
      edges (P.external B d) (P.left k) (P.left k+1) (P.right k) (P.right k+1) := by
  by_cases hu : P.right k < n
  · let j : Fin n := ⟨P.right k,hu⟩
    have he (M : Board n) : edges M (P.left k) (P.left k+1) (P.right k) (P.right k+1) =
        M (P.base k) j := offset M (P.base k) j
    simp only [switched,if_pos hu,he]
    exact (P.external_link B d (P.link_location k hu)).symm
  · have hem : slice n (P.right k) (P.right k+1) = ∅ := by
      ext i
      simp only [mem_slice,notMem_empty,iff_false]
      omega
    simp [switched,hu,edges,hem]

end Partition
end FlatGraphs.Rect

/-! ## Every group has even residual demand -/
namespace FlatGraphs.Rect
open Finset
variable {n g : ℕ} {B : Board n}

lemma even_diagonal (h : Binary B) (hz : ∀ i, B i i = 0) (s : Finset (Fin n)) :
    Even (∑ i ∈ s, ∑ j ∈ s, B i j) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp only [sum_insert ha,hz,zero_add,sum_add_distrib]
    have he : ∑ i ∈ s, B i a = ∑ i ∈ s, B a i := sum_congr rfl fun i _ => h.eq a i
    rw [he,← add_assoc]
    exact (Even.add_self _).add ih

namespace Partition
variable (P : Partition n g) {d : ℕ}

lemma external_parity (hB : Binary B) (hp : Even (n*d)) (k : Fin g) :
    Even (P.right k*d + edges (P.external B d) 0 (P.right k) (P.right k) n) := by
  let x := P.right k
  rcases (P.upper k).eq_or_lt with he|hn
  · rw [he]
    simpa [edges] using hp
  have h := P.patch_sum (P.external_local B d) (le_refl x)
  rw [P.separated_inside _ (P.part k) le_rfl le_rfl,
    P.separated_inside _ (P.part k) le_rfl le_rfl,
    P.separated_bridge _ (P.part k) le_rfl le_rfl,
    P.separated_bridge _ (P.part k) le_rfl le_rfl,if_pos le_rfl,if_pos le_rfl,
    ← P.external_switched] at h
  have hz (M : Board n) : edges M (P.left k) x x x = 0 := by simp [edges]
  rw [hz,hz,switched,if_pos hn] at h
  simp only [active,decide_eq_true_eq] at h
  rw [Nat.even_iff]
  have hbit : edges B (P.left k) (P.left k+1) (P.right k) (P.right k+1) ≤ 1 :=
    (offset B (P.base k) ⟨P.right k,hn⟩).le.trans (hB.bit _ _)
  dsimp only [x] at h
  split at h <;> omega

lemma prefix_even (h : Binary B) (hp : Even (n*d)) {m : ℕ} (hm : m ≤ n)
    (hb : m = 0 ∨ ∃ k, m = P.right k) :
    Even (m*d + edges (P.external B d) 0 m 0 n) := by
  rcases hb with rfl|⟨k,rfl⟩
  · simp [edges]
  rw [right_split _ (Nat.zero_le _) hm,add_left_comm]
  have hh := even_diagonal (P.external_binary B d h) (fun i => P.erase B d i i rfl)
    (slice n 0 (P.right k))
  exact hh.add (P.external_parity h hp k)

def need (P : Partition n g) (B : Board n) (d : ℕ) (i : Fin n) :=
  d - ∑ j, P.external B d i j

theorem even_need (h : Binary B) (hp : Even (n*d))
    (hd : ∀ i, ∑ j, P.external B d i j ≤ d) (k : Fin g) :
    Even (∑ t, P.need B d (P.place k t)) := by
  have hb : P.left k = 0 ∨ ∃ l, P.left k = P.right l := by
    by_cases hk : k.val = 0
    · left; rw [left,hk,P.start]
    exact Or.inr ⟨⟨k.val-1,by omega⟩,congrArg P.p (by dsimp; omega)⟩
  have hl := P.prefix_even h hp ((P.part k).le.trans (P.upper k)) hb
  have hr := P.prefix_even h hp (P.upper k) (Or.inr ⟨k,rfl⟩)
  rw [left_split _ (Nat.zero_le _) (P.part k).le] at hr
  have he : (∑ i ∈ slice n (P.left k) (P.right k), P.need B d i) +
      edges (P.external B d) (P.left k) (P.right k) 0 n = (P.right k-P.left k)*d := by
    rw [edges,full,← sum_add_distrib]
    simp only [need,Nat.sub_add_cancel (hd _),sum_const,smul_eq_mul,slice_card (P.upper k)]
  rw [P.sum_part,Nat.sub_mul] at he
  have hw := Nat.mul_le_mul_right d (P.part k).le
  rw [Nat.even_iff] at hl hr ⊢
  omega

end Partition
end FlatGraphs.Rect
