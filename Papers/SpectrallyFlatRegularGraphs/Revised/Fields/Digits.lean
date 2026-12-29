import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Cells
import Mathlib.Algebra.Field.ZMod

/-! ## Highest distinguishing digit in a prime-field word

In the integer encoding, digit zero is least significant. Prefix tests in
lexicographic order therefore start at the largest digit index.
-/
namespace FlatGraphs.Digit
open Finset

abbrev Word (p a : ℕ) := Fin a → ZMod p

variable {p a : ℕ} [NeZero p]

def decode (p a : ℕ) [NeZero p] : Fin (p^a) ≃ Word p a :=
  finFunctionFinEquiv.symm.trans (Equiv.piCongrRight (fun _ => (ZMod.finEquiv p).toEquiv))

def encode (v : Word p a) := (decode p a).symm v

theorem digit (x : Fin (p^a)) (i : Fin a) :
    (decode p a x i).val = x.val / p^i.val % p := by
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p => rfl

theorem read (v : Word p a) (i : Fin a) :
    v i = (((encode v).val / p^i.val % p : ℕ) : ZMod p) := by
  rw [← digit (encode v),encode,Equiv.apply_symm_apply,ZMod.natCast_zmod_val]

theorem sameHigh {x y : Fin (p^a)} {k : ℕ} (hk : k ≤ a)
    (h : ∀ i : Fin a, k ≤ i.val → decode p a x i = decode p a y i) :
    x.val/p^k = y.val/p^k := by
  induction hk using Nat.decreasingInduction with
  | self => rw [Nat.div_eq_of_lt x.isLt,Nat.div_eq_of_lt y.isLt]
  | of_succ k hk ih =>
    have hs := ih (fun i hi => h i (Nat.le_of_succ_le hi))
    have hm := congrArg ZMod.val (h ⟨k,hk⟩ le_rfl)
    rw [digit,digit] at hm
    rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at hs
    exact (Nat.mod_add_div _ p).symm.trans (by rw [hm,hs,Nat.mod_add_div])

def First (x y : Word p a) (i : Fin a) : Prop :=
  (x i).val < (y i).val ∧ ∀ j, i < j → x j = y j

theorem First.lt {x y : Fin (p^a)} {i : Fin a}
    (h : First (decode p a x) (decode p a y) i) : x < y := by
  have he := sameHigh (k := i.val+1) (x := x) (y := y) i.isLt h.2
  rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at he
  have hm := h.1
  rw [digit,digit] at hm
  have hl := Nat.add_lt_add_right hm (p*(x.val/p^i.val/p))
  rw [Nat.mod_add_div,he,Nat.mod_add_div] at hl
  exact Nat.lt_of_div_lt_div hl

omit [NeZero p] in
theorem First.unique {x y : Word p a} {i j : Fin a} (hi : First x y i) (hj : First x y j) :
    i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hj.1.ne (congrArg ZMod.val (hi.2 _ h))).elim
  · exact h
  · exact (hi.1.ne (congrArg ZMod.val (hj.2 _ h))).elim

theorem first_iff (x y : Fin (p^a)) :
    x < y ↔ ∃! i, First (decode p a x) (decode p a y) i := by
  refine ⟨fun h => ?_,fun ⟨_,hi,_⟩ => hi.lt⟩
  let s := univ.filter fun i : Fin a => decode p a x i ≠ decode p a y i
  have hs : s.Nonempty := by
    by_contra he
    exact h.ne ((decode p a).injective (funext fun i =>
      Classical.byContradiction fun hn => he ⟨i,mem_filter.mpr ⟨mem_univ _,hn⟩⟩))
  let i := s.max' hs
  have hi := (mem_filter.mp (s.max'_mem hs)).2
  have hu (j) (hj : i < j) : decode p a x j = decode p a y j := by
    by_contra hn
    exact hj.not_ge (s.le_max' j (mem_filter.mpr ⟨mem_univ _,hn⟩))
  have hv : First (decode p a x) (decode p a y) i := by
    refine ⟨?_,hu⟩
    rcases lt_trichotomy (decode p a x i).val (decode p a y i).val with h'|h'|h'
    · exact h'
    · exact (hi (ZMod.val_injective _ h')).elim
    · exact (h.not_ge (First.lt (i := i) ⟨h',fun j hj => (hu j hj).symm⟩).le).elim
  exact ⟨i,hv,fun _ hj => hj.unique hv⟩

end FlatGraphs.Digit

/-! ## A disjoint, linearly sized cover by digit cylinders -/
namespace FlatGraphs.Digit
open Finset

abbrev Index (p a : ℕ) := Option (Fin a × ZMod p)
abbrev Cylinder (p a : ℕ) := Fin a → Option (ZMod p)

variable {p a : ℕ} [NeZero p]

def parts (p a : ℕ) [NeZero p] (b : ℕ) : Finset (Index p a) :=
  if hb : b < p^a then
    univ.filter fun z => (match z with
      | none => false
      | some (i,t) => decide (t.val < (decode p a ⟨b,hb⟩ i).val)) = true
  else {none}

def cyl (b : ℕ) (z : Index p a) : Cylinder p a :=
  match z with
  | none => fun _ => none
  | some (i,t) => fun j =>
    if i < j then some ((b/p^j.val % p:ℕ) : ZMod p)
    else if j = i then some t else none

def Accept (c : Cylinder p a) (v : Word p a) : Prop :=
  ∀ j, c j = none ∨ c j = some (v j)

instance (c : Cylinder p a) (v : Word p a) : Decidable (Accept c v) := by
  unfold Accept
  infer_instance

theorem size (p a b : ℕ) [NeZero p] : (parts p a b).card ≤ a*p + 1 := by
  apply (card_le_univ _).trans
  simp [Index,ZMod.card]

lemma accept_iff {b : ℕ} (hb : b < p^a) (v : Word p a) (i : Fin a) (t : ZMod p) :
    some (i,t) ∈ parts p a b ∧ Accept (cyl b (some (i,t))) v ↔
      First v (decode p a ⟨b,hb⟩) i ∧ t = v i := by
  have hf (j : Fin a) : (((b / p^j.val % p:ℕ) : ZMod p)) = decode p a ⟨b,hb⟩ j := by
    simpa only [encode,Equiv.symm_apply_apply] using
      (read (decode p a ⟨b,hb⟩) j).symm
  simp only [parts,dif_pos hb,mem_filter,mem_univ,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨ht,h⟩
    have hi : t = v i := by simpa [cyl] using h i
    refine ⟨⟨hi ▸ ht,?_⟩,hi⟩
    intro j hj
    have hu : decode p a ⟨b,hb⟩ j = v j := by simpa [cyl,hj,hf] using h j
    exact hu.symm
  · rintro ⟨⟨ht,h⟩,rfl⟩
    refine ⟨ht,fun j => ?_⟩
    by_cases hj : i < j
    · simp [cyl,hj,hf,h j hj]
    by_cases hi : j = i <;> simp [cyl,hj,hi]

theorem cover (b : ℕ) (v : Word p a) :
    (∑ z ∈ parts p a b, if Accept (cyl b z) v then (1:ℕ) else 0) =
      if (encode v).val < b then 1 else 0 := by
  by_cases hb : b < p^a
  · have hn : none ∉ parts p a b := by simp [parts,hb]
    have hv : decode p a (encode v) = v := Equiv.apply_symm_apply _ _
    split
    · next he =>
      obtain ⟨i,hi,hu⟩ := (first_iff (encode v) ⟨b,hb⟩).mp he
      rw [hv] at hi hu
      obtain ⟨ht,hs⟩ := (accept_iff hb v i (v i)).mpr ⟨hi,rfl⟩
      rw [sum_eq_single_of_mem _ ht,if_pos hs]
      intro z hz hne
      rw [if_neg]
      intro hc
      rcases z with _ | ⟨j,t⟩
      · exact hn hz
      obtain ⟨hj,rfl⟩ := (accept_iff hb v j t).mp ⟨hz,hc⟩
      exact hne (by rw [hu _ hj])
    · next he =>
      refine sum_eq_zero ?_
      intro z hz
      rw [if_neg]
      intro hc
      rcases z with _ | ⟨j,t⟩
      · exact hn hz
      have hf := ((accept_iff hb v j t).mp ⟨hz,hc⟩).1
      rw [← hv] at hf
      exact he hf.lt
  · have he := (encode v).isLt.trans_le (not_lt.mp hb)
    rw [parts,dif_neg hb,sum_singleton,if_pos he,if_pos (show Accept (cyl b none) v from fun _ => Or.inl rfl)]

end FlatGraphs.Digit

/-! ## Recovering digits from integer positions -/
namespace FlatGraphs.Digit
open Rect
variable {p a b : ℕ} [NeZero p]

def digits (p a : ℕ) (x : ℕ) : Word p a := fun i => ((x / p^i.val : ℕ) : ZMod p)

omit [NeZero p] in
lemma val_digits (x : ℕ) (i : Fin a) :
    (digits p a x i).val = x / p^i.val % p := ZMod.val_natCast _ _

theorem digits_eq (x : ℕ) (h : 0 < p^a) : digits p a x = decode p a (within h x) := by
  funext i
  apply ZMod.val_injective
  rw [val_digits,digit]
  change x / p^i.val % p = x % p^a / p^i.val % p
  have hd := pow_dvd_pow p (show i.val+1 ≤ a from i.isLt)
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,← pow_succ,
    Nat.mod_mod_of_dvd _ hd]

theorem digits_fin (x : Fin (p^a)) : digits p a x.val = decode p a x := by
  funext i
  apply ZMod.val_injective
  rw [val_digits,digit]

theorem digits_injective {x y : ℕ} (hx : x < p^a) (hy : y < p^a)
    (he : digits p a x = digits p a y) : x = y := by
  rw [digits_fin (p := p) (a := a) ⟨x,hx⟩,digits_fin (p := p) (a := a) ⟨y,hy⟩] at he
  exact congrArg Fin.val ((decode p a).injective he)

variable [Fact p.Prime]

def window (j : ℕ) (hj : j + b ≤ a) : Word p a →ₗ[ZMod p] Word p b where
  toFun v i := v ⟨j + i.val,by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NeZero p] in
theorem window_eq (j : ℕ) (hj : j + b ≤ a) (x : ℕ) :
    window (p := p) j hj (digits p a x) = digits p b (x/p^j) := by
  funext i
  change ((x / p^(j + i.val) : ℕ) : ZMod p) = _
  rw [pow_add,← Nat.div_div_eq_div_mul]
  rfl

end FlatGraphs.Digit
