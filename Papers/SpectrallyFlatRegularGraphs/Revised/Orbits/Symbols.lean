import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! ## Ranking nonzero words by the leading digit -/
namespace FlatGraphs.Layer
open Finset

/-- The leader list contains one nonzero code per scalar orbit in the small alphabet. -/
structure Leaders where
  B : ℕ
  h : ℕ
  code : ℕ → ℕ
  grow : 1 < B
  width : h < B
  nz : ∀ j, j < h → 0 < code j
  small : ∀ j, j < h → code j < B
  inj : ∀ i j, i < h → j < h → code i = code j → i = j

namespace Leaders
variable (l : Leaders) {a i j x y : ℕ}

def count (a : ℕ) := ∑ i ∈ range a, l.h*l.B^i
lemma zero : l.count 0 = 0 := by simp [count]
lemma step (a : ℕ) : l.count (a+1) = l.count a + l.h*l.B^a := sum_range_succ _ _
lemma mono : Monotone l.count := monotone_nat_of_le_succ fun i => by rw [step];omega

lemma room (a : ℕ) : l.count a < l.B^a := by
  induction a with
  | zero => simp [zero]
  | succ a ih =>
    have := Nat.mul_le_mul_right (l.B^a) l.width
    rw [Nat.succ_mul] at this
    rw [step,pow_succ,mul_comm _ l.B]
    omega

lemma count_eq {k : ℕ} (hk : l.h*k+1 = l.B) (a : ℕ) : l.count a*k+1 = l.B^a := by
  induction a with
  | zero => simp [zero]
  | succ a ih =>
    rw [step,pow_succ]
    calc
      _ = (l.count a*k+1) + l.B^a*(l.h*k) := by ring
      _ = l.B^a*(l.h*k+1) := by rw [ih];ring
      _ = _ := by rw [hk]

def place (l : Leaders) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | a+1, x => if x < l.count a then l.place a x else a

lemma position (hx : x < l.count a) :
    l.place a x < a ∧ l.count (l.place a x) ≤ x ∧ x < l.count (l.place a x + 1) := by
  induction a with
  | zero => simp [zero] at hx
  | succ a ih =>
    rw [place]
    split
    · rename_i he
      exact ⟨Nat.lt_succ_of_lt (ih he).1,(ih he).2⟩
    · exact ⟨Nat.lt_succ_self _,by omega,hx⟩

lemma index (hi : i < a) (hl : l.count i ≤ x) (hu : x < l.count (i+1)) :
    l.place a x = i := by
  obtain ⟨_,h₁,h₂⟩ := l.position (hu.trans_le (l.mono hi))
  rcases lt_trichotomy (l.place a x) i with h|h|h
  · exact False.elim ((h₂.trans_le (l.mono h)).not_ge hl)
  · exact h
  · exact False.elim ((hu.trans_le (l.mono h)).not_ge h₁)

def pick (a x : ℕ) := (x-l.count (l.place a x))/l.B^(l.place a x)
def number (a x : ℕ) :=
  let i := l.place a x
  l.code (l.pick a x)*l.B^i + (x-l.count i)%l.B^i

lemma power (i : ℕ) : 0 < l.B^i := pow_pos (Nat.zero_lt_of_lt l.grow) _

lemma valid (hx : x < l.count a) : l.pick a x < l.h := by
  obtain ⟨_,_,he⟩ := l.position hx
  rw [step] at he
  unfold pick
  apply (Nat.div_lt_iff_lt_mul (l.power _)).mpr
  omega

lemma interval (hx : x < l.count a) :
    l.B^(l.place a x) ≤ l.number a x ∧ l.number a x < l.B^(l.place a x+1) := by
  let i := l.place a x
  have hl := Nat.mul_le_mul_right (l.B^i) (l.nz _ (l.valid hx))
  have hu := Nat.mul_le_mul_right (l.B^i) (l.small _ (l.valid hx))
  change 1*l.B^i ≤ _ at hl
  rw [one_mul] at hl
  rw [Nat.succ_mul] at hu
  have hm := Nat.mod_lt (x-l.count i) (l.power i)
  unfold number
  rw [pow_succ,mul_comm _ l.B]
  dsimp only [i] at hl hu hm ⊢
  exact ⟨hl.trans (Nat.le_add_right _ _),(Nat.add_lt_add_left hm _).trans_le hu⟩

end Leaders
end FlatGraphs.Layer

/-! ## Least nonzero alphabet symbol in each small scalar orbit -/
noncomputable section
namespace FlatGraphs.Layer
open Finset

structure Alphabet (F C : Type*) [Field F] [Group C] where
  B : ℕ
  pos : 1 < B
  word : Fin B ≃ F
  zero : ∀ i, word i = 0 ↔ i.val = 0
  c : C →* F
  faithful : Function.Injective c

namespace Alphabet
variable {F C : Type*} [Field F] [Group C] (u : Alphabet F C)

lemma unit (c : C) : u.c c ≠ 0 := by
  intro h
  have ht := map_mul u.c c c⁻¹
  simp [h] at ht

variable [Fintype C]

def good : Finset (Fin u.B) :=
  univ.filter fun i => 0 < i.val ∧ ∀ c, i.val ≤ (u.word.symm (u.c c * u.word i)).val

lemma nz (i : u.good) : u.word i.val ≠ 0 := by
  rw [Ne, u.zero]
  exact (mem_filter.mp i.property).2.1.ne'

lemma least (i : u.good) (c : C) : i.val.val ≤ (u.word.symm (u.c c * u.word i.val)).val :=
  (mem_filter.mp i.property).2.2 c

def symbol (z : u.good × C) := u.c z.2 * u.word z.1.val

lemma down {i j : u.good} {c d : C}
    (h : u.c c * u.word i.val = u.c d * u.word j.val) : i.val.val ≤ j.val.val := by
  have he : u.c (d⁻¹*c) * u.word i.val = u.word j.val := by
    rw [map_mul,mul_assoc,h,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  simpa only [he,Equiv.symm_apply_apply] using u.least i (d⁻¹*c)

lemma symbol_injective : Function.Injective u.symbol := by
  rintro ⟨i,c⟩ ⟨j,d⟩ h
  change u.c c * u.word i.val = u.c d * u.word j.val at h
  have he : i = j := Subtype.ext (Fin.ext (le_antisymm (u.down h) (u.down h.symm)))
  subst j
  exact Prod.ext rfl (u.faithful (mul_right_cancel₀ (u.nz _) h))

lemma symbol_surjective {x : F} (hx : x ≠ 0) : ∃ z, u.symbol z = x := by
  obtain ⟨c,_,h⟩ := exists_min_image (univ : Finset C)
    (fun c => (u.word.symm (u.c c * x)).val) univ_nonempty
  let i := u.word.symm (u.c c*x)
  have hi : u.word i = u.c c*x := u.word.apply_symm_apply _
  have hg : i ∈ u.good := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,Nat.pos_of_ne_zero ?_,fun d => ?_⟩
    · rw [Ne,← u.zero,hi]
      exact mul_ne_zero (u.unit c) hx
    · rw [hi,← mul_assoc,← map_mul]
      exact h (d*c) (mem_univ _)
  exact ⟨(⟨i,hg⟩,c⁻¹),by
    change u.c c⁻¹ * u.word i = x
    rw [hi,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]⟩

theorem count [Fintype F] : u.good.card*Fintype.card C+1 = u.B := by
  let f : Option (u.good × C) → F := fun z => z.elim 0 u.symbol
  have he : Function.Bijective f := by
    constructor
    · intro a b
      cases a <;> cases b
      · simp
      · exact fun h => False.elim (mul_ne_zero (u.unit _) (u.nz _) h.symm)
      · exact fun h => False.elim (mul_ne_zero (u.unit _) (u.nz _) h)
      · exact fun h => congrArg some (u.symbol_injective h)
    · intro x
      by_cases h : x = 0
      · exact ⟨none,h.symm⟩
      · obtain ⟨z,hz⟩ := u.symbol_surjective h
        exact ⟨some z,hz⟩
  have ht := (Fintype.card_congr (Equiv.ofBijective f he)).trans (Fintype.card_congr u.word.symm)
  simpa using ht

end Alphabet
end FlatGraphs.Layer
end

/-! ## Alphabet orbit representatives for an arbitrary divisor of the group order -/
noncomputable section
namespace FlatGraphs.Layer.Alphabet
open Finset
variable {F C : Type*} [Field F] [Fintype F] [Group C] [Fintype C]
    (u : Alphabet F C)

def roster : Fin u.good.card ≃ ↥u.good := (u.good.orderIsoOfFin rfl).toEquiv

def leaders : Leaders where
  B := u.B
  h := u.good.card
  code j := if h : j < u.good.card then (u.roster ⟨j,h⟩).val.val else 0
  grow := u.pos
  width := by
    have he := u.count
    have hi := Nat.mul_le_mul_left u.good.card (Fintype.card_pos (α := C))
    rw [Nat.mul_one] at hi
    omega
  nz j hj := by
    simp only [dif_pos hj]
    exact (mem_filter.mp (u.roster ⟨j,hj⟩).property).2.1
  small j hj := by
    simp only [dif_pos hj]
    exact (u.roster ⟨j,hj⟩).val.isLt
  inj i j hi hj he := by
    simp only [dif_pos hi,dif_pos hj] at he
    exact congrArg Fin.val (u.roster.injective (Subtype.ext (Fin.ext he)))

theorem full_size (a : ℕ) : u.leaders.count a * Fintype.card C + 1 = u.B^a :=
  u.leaders.count_eq u.count a

variable (F) (k : ℕ) [NeZero k]

theorem order (hk : k ∣ Fintype.card F - 1) : Fintype.card (rootsOfUnity k F) = k := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  have hd : k ∣ orderOf x := by rwa [hx,Nat.card_units,Nat.card_eq_fintype_card]
  exact (IsPrimitiveRoot.iff_orderOf.mpr
    (orderOf_pow_orderOf_div (orderOf_pos x).ne' hd)).card_rootsOfUnity'

def fromUnits {B : ℕ} (h : 1 < B) (e : Fin B ≃ F) (he : ∀ i, e i = 0 ↔ i.val = 0) :
    Alphabet F (rootsOfUnity k F) where
  B := B
  pos := h
  word := e
  zero := he
  c := (Units.coeHom F).comp (rootsOfUnity k F).subtype
  faithful := fun _ _ he => Subtype.ext (Units.val_injective he)

end FlatGraphs.Layer.Alphabet
end

/-! ## Enumerating leaders in the prime alphabet -/
noncomputable section
namespace FlatGraphs.Layer.Alphabet
open Finset
variable {F : Type*} [Field F] {k B : ℕ} [NeZero k] (e : Fin B ≃ F)

def marks (e : Fin B ≃ F) (k : ℕ) [DecidableEq F] :=
  univ.filter fun j => (e j)^k = 1

variable [Fintype F] [DecidableEq F]
    (h : 1 < B) (z : ∀ i, e i = 0 ↔ i.val = 0)

omit [Fintype F] in
theorem marks_eq :
    marks e k = univ.image (fun c : rootsOfUnity k F => e.symm (c.val : F)) := by
  ext i
  rw [marks,mem_filter,and_iff_right (mem_univ _),mem_image]
  constructor
  · intro hi
    exact ⟨rootsOfUnity.mkOfPowEq _ hi,mem_univ _,e.symm_apply_apply i⟩
  · rintro ⟨c,_,rfl⟩
    rw [e.apply_symm_apply]
    exact (mem_rootsOfUnity' _ _).mp c.property

def retained (e : Fin B ≃ F) (k : ℕ) :=
  univ.filter fun i : Fin B =>
    0 < i.val ∧ ∀ j ∈ marks e k, i.val ≤ (e.symm (e j * e i)).val

omit [Fintype F] in
theorem retained_eq : retained e k = (fromUnits F k h e z).good := by
  ext i
  simp only [retained,good,fromUnits,mem_filter,marks_eq,forall_mem_image,Equiv.apply_symm_apply,
    mem_univ,true_and,forall_true_left]
  rfl

def passes (e : Fin B ≃ F) (k : ℕ) :=
  B + ∑ _i : Fin B, #(marks e k)

omit [NeZero k] [Fintype F] in
theorem passes_le : passes e k ≤ B+B*B := by
  simp only [passes,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((card_le_univ _).trans_eq
    (Fintype.card_fin B))) _

omit [DecidableEq F] [NeZero k] in
theorem code_order {C : Type*} [Group C] [Fintype C] (u : Alphabet F C) :
    StrictMono (fun i : Fin u.good.card => u.leaders.code i) := by
  intro i j hij
  simp only [leaders,dif_pos i.isLt,dif_pos j.isLt]
  exact (u.good.orderIsoOfFin rfl).strictMono hij

end FlatGraphs.Layer.Alphabet
end
