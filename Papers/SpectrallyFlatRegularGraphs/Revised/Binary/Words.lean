import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Digits
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Trace.Basic

/-! ## The bit field and its two elements -/
noncomputable section
namespace FlatGraphs.Fourier
open Finset
abbrev Bit := ZMod 2
abbrev Labels (E : Type*) [AddCommGroup E] [Module Bit E] := Module.Dual Bit E

def sign (b : Bit) : ℝ := if b = 0 then 1 else -1

@[simp] theorem sign_zero : sign 0 = 1 := if_pos rfl
@[simp] theorem sign_one : sign 1 = -1 := if_neg one_ne_zero
@[simp] theorem abs_sign (b : Bit) : |sign b| = 1 := by unfold sign; split <;> simp
@[simp] theorem sq_sign (b : Bit) : sign b * sign b = 1 := by unfold sign; split <;> simp

lemma binary : ∀ a : Bit, a = 0 ∨ a = 1 := by decide

theorem sign_add (a b : Bit) : sign (a+b) = sign a * sign b := by
  have e : (1 : Bit) + 1 = 0 := by decide
  rcases binary a with rfl|rfl <;> rcases binary b with rfl|rfl <;> simp [e]

theorem sign_sub (a b : Bit) : sign (a-b) = sign a * sign b := by
  have e : -b = b := (show ∀ x : Bit, -x = x by decide) b
  rw [sub_eq_add_neg,e,sign_add]

lemma cancel {G : Type*} [AddCommGroup G] [Fintype G] (f : G → Bit)
    (hf : ∀ a b, f (a+b) = f a + f b) {b : G} (h : f b ≠ 0) :
    ∑ a, sign (f a) = 0 := by
  have e := Equiv.sum_comp (Equiv.addRight b) (fun a => sign (f a))
  have hb : sign (f b) = -1 := if_neg h
  simp only [Equiv.coe_addRight, hf, sign_add, hb, mul_neg_one, sum_neg_distrib] at e
  linarith

variable {E : Type*} [AddCommGroup E] [Module Bit E]

theorem sum_space [Fintype E] (l : Labels E) [Decidable (l = 0)] :
    ∑ c, sign (l c) = if l = 0 then (Fintype.card E : ℝ) else 0 := by
  split
  · next h => simp [h]
  · next h =>
    obtain ⟨c,hc⟩ := Function.ne_iff.mp (show (⇑l) ≠ fun _ => 0 from
      fun e => h (LinearMap.ext (congrFun e)))
    exact cancel l (map_add l) hc

theorem sum_dual [Fintype (Labels E)] (c : E) [Decidable (c = 0)] :
    ∑ l : Labels E, sign (l c) = if c = 0 then (Fintype.card (Labels E) : ℝ) else 0 := by
  split
  · next h => simp [h]
  · next h =>
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one Bit h
    exact cancel (fun f : Labels E => f c) (fun _ _ => rfl) (b := l) (by change l c ≠ 0; rw [hl]; exact one_ne_zero)

theorem orth_dual [Fintype (Labels E)] (c d : E) [Decidable (c = d)] :
    ∑ l : Labels E, sign (l c) * sign (l d) =
      if c = d then (Fintype.card (Labels E) : ℝ) else 0 := by
  classical
  simpa only [map_sub, sign_sub, sub_eq_zero] using sum_dual (c-d)

theorem card_labels (E : Type*) [AddCommGroup E] [Module Bit E] [Fintype E]
    [Fintype (Labels E)] : Fintype.card (Labels E) = Fintype.card E := by
  classical
  have e := sum_comm (s := (univ : Finset (Labels E))) (t := (univ : Finset E))
    (f := fun l c => sign (l c))
  simp_rw [sum_space, sum_dual] at e
  simpa using e.symm

end FlatGraphs.Fourier
end

/-! ## Integer digits in base two -/
namespace FlatGraphs.Coarse
open Fourier Finset

def digit (x i : ℕ) := x / 2^i % 2

lemma digit_lt (x i : ℕ) : digit x i < 2 := Nat.mod_lt _ (by decide)

lemma digit_succ (x i : ℕ) : digit x (i+1) = digit (x/2) i := by
  rw [digit,digit,Nat.div_div_eq_div_mul,pow_succ']

theorem digit_sum {k x : ℕ} (hx : x < 2^k) :
    ∑ i : Fin k, digit x i * 2^i.val = x := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this]
  | succ k ih =>
    have hl : x/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rwa [← pow_succ])
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_succ,Fin.val_zero,pow_zero,mul_one,digit_succ,pow_succ,
      ← mul_assoc,← Finset.sum_mul,ih hl]
    simpa [digit,mul_comm] using Nat.mod_add_div x 2

end FlatGraphs.Coarse

/-! ## Binary words -/
namespace FlatGraphs.Coarse
open Fourier Finset

abbrev Word (k : ℕ) := Fin k → Bit

variable {k : ℕ} {c : Word k} {i j : Fin k}

theorem word_count (k : ℕ) : Fintype.card (Word k) = 2^k := by
  simp [Word,Bit,ZMod.card]
end FlatGraphs.Coarse

/-! ## Linearity in binary coordinates -/
namespace FlatGraphs.Coarse
open Fourier

def linBinary {X Y : Type*} [AddCommGroup X] [Module Bit X] [AddCommGroup Y] [Module Bit Y]
    (f : X → Y) (h : ∀ x y, f (x+y) = f x + f y) : X →ₗ[Bit] Y where
  toFun := f
  map_add' := h
  map_smul' b x := by
    have hz : f 0 = 0 := by simpa using (h 0 0).symm
    rcases binary b with rfl|rfl <;> simp [hz]

end FlatGraphs.Coarse

/-! ## Binary trace is invariant under squaring -/
noncomputable section
namespace FlatGraphs.Overlap
open Fourier Polynomial Finset

variable {K : Type*} [Field K]

variable [Algebra Bit K] [Fintype K]

theorem trace_sq (x : K) : Algebra.trace Bit K (x^2) = Algebra.trace Bit K x := by
  have he := Algebra.trace_eq_of_algEquiv (FiniteField.frobeniusAlgEquivOfAlgebraic Bit K) x
  rw [FiniteField.frobeniusAlgEquivOfAlgebraic_apply] at he
  simpa only [Bit,ZMod.card] using he

end FlatGraphs.Overlap
end

/-! ## Numbering words, and splitting a number into a high and a low part -/
namespace FlatGraphs.Coarse
open Fourier Finset
variable {k m x y i : ℕ}

def bitsOf (k x : ℕ) : Word k := fun i => (digit x i : Bit)

def index (c : Word k) : ℕ := ∑ i : Fin k, (c i).val * 2^i.val

theorem index_bits (h : x < 2^k) : index (bitsOf k x) = x := by
  refine Eq.trans (sum_congr rfl (fun i _ => ?_)) (digit_sum h)
  rw [bitsOf,ZMod.val_natCast,Nat.mod_eq_of_lt (digit_lt _ _)]

theorem bits_bijective (k : ℕ) :
    Function.Bijective (fun x : Fin (2^k) => bitsOf k x.val) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y h
      exact Fin.ext ((index_bits x.isLt).symm.trans
        ((congrArg index h).trans (index_bits y.isLt))),by rw [word_count,Fintype.card_fin]⟩

theorem bits_index (c : Word k) : bitsOf k (index c) = c ∧ index c < 2^k := by
  obtain ⟨x,rfl⟩ := (bits_bijective k).surjective c
  change bitsOf k (index (bitsOf k x.val)) = bitsOf k x.val ∧ index (bitsOf k x.val) < 2^k
  rw [index_bits x.isLt]
  exact ⟨rfl,x.isLt⟩

def codes (k : ℕ) : Fin (2^k) ≃ Word k where
  toFun x := bitsOf k x.val
  invFun c := ⟨index c,(bits_index c).2⟩
  left_inv x := Fin.ext (index_bits x.isLt)
  right_inv c := (bits_index c).1

lemma digit_low (hi : i < k) (x y : ℕ) :
    digit (x*2^k+y) i = digit y i := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hi
  rw [ht,pow_add,pow_succ,show x*(2^i*2*2^t)+y = y+2^i*(2*(x*2^t)) by ring,
    digit,digit,Nat.add_mul_div_left _ _ (by positivity),Nat.add_mul_mod_self_left]

lemma digit_high (hy : y < 2^k) (hi : k ≤ i) (x : ℕ) :
    digit (x*2^k+y) i = digit x (i-k) := by
  have he : (x*2^k+y)/2^k = x := by
    rw [add_comm,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt hy,zero_add]
  rw [digit,digit,show 2^i = 2^k*2^(i-k) by rw [← pow_add,Nat.add_sub_of_le hi],
    ← Nat.div_div_eq_div_mul,he]

end FlatGraphs.Coarse

/-! ## Reading a binary threshold as an index -/
noncomputable section
namespace FlatGraphs.Threshold
open Coarse
open scoped Matrix.Norms.L2Operator
variable {k : ℕ}

theorem as_index (x : Word k) : (Digit.encode x).val = index x := by
  have he : bitsOf k (Digit.encode x).val = x := by
    funext i
    exact (Digit.read x i).symm
  rw [← index_bits (Digit.encode x).isLt,he]

end FlatGraphs.Threshold
end
