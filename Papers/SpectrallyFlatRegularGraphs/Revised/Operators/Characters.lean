import Papers.SpectrallyFlatRegularGraphs.Revised.Operators.Energy
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! ## Complex finite Fourier transform with the counting normalization -/
noncomputable section
namespace FlatGraphs.Character
open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {G : Type*} [AddCommGroup G] [Fintype G]

def transform (v : G → ℂ) (χ : AddChar G ℂ) := ∑ g, χ g * v g

theorem orth [DecidableEq G] (x y : G) :
    ∑ χ : AddChar G ℂ, χ x * conj (χ y) =
      if x = y then (Fintype.card G:ℂ) else 0 := by
  have he (χ : AddChar G ℂ) : χ x * conj (χ y) = χ (x-y) := by
    rw [← AddChar.inv_apply_eq_conj,← AddChar.map_neg_eq_inv,← AddChar.map_add_eq_mul,sub_eq_add_neg]
  simp_rw [he]
  simp only [AddChar.sum_apply_eq_ite,sub_eq_zero]

theorem pairing (v w : G → ℂ) :
    ∑ χ : AddChar G ℂ, transform v χ * conj (transform w χ) =
      (Fintype.card G:ℂ) * ∑ x, v x * conj (w x) := by
  classical
  have he (χ : AddChar G ℂ) (x y : G) :
      χ x * v x * (conj (χ y) * conj (w y)) =
      χ x * conj (χ y) * (v x * conj (w y)) := by ring
  simp only [transform,map_sum,map_mul,sum_mul,mul_sum,he]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  simp_rw [← sum_mul,orth]
  simp [ite_mul]

theorem parseval (v : G → ℂ) :
    ∑ χ : AddChar G ℂ, ‖transform v χ‖^2 = (Fintype.card G:ℝ) * ∑ x, ‖v x‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
  exact pairing v v

end FlatGraphs.Character
end

/-! ## Orthogonality of the high character matrices -/
noncomputable section
namespace FlatGraphs.Character
open Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {R : Type*} [AddCommGroup R] [Fintype R] [DecidableEq R]
def wave (B : R → R → R) (χ : AddChar R ℂ) := Matrix.of fun X Y => χ (B X Y)

theorem wave_gram {B : R → R → R}
    (hs : ∀ x y u, B (x-y) u = B x u - B y u)
    (hb : ∀ x, x ≠ 0 → Function.Bijective (B x))
    {χ : AddChar R ℂ} (hχ : χ ≠ 0) :
    wave B χ * (wave B χ)ᴴ = (Fintype.card R:ℂ) • (1 : Matrix R R ℂ) := by
  ext x y : 1
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  have hv (u : R) : χ (B x u) * conj (χ (B y u)) = χ (B (x-y) u) := by
    rw [← AddChar.inv_apply_eq_conj,← AddChar.map_neg_eq_inv,← AddChar.map_add_eq_mul,
      hs,sub_eq_add_neg]
  simp only [wave,Matrix.of_apply,conjTranspose_apply,Complex.star_def,hv]
  by_cases h : x = y
  · simp_rw [hs]
    simp [h]
  · rw [if_neg h,mul_zero]
    exact (Equiv.sum_comp (Equiv.ofBijective _ (hb _ (sub_ne_zero.mpr h))) χ).trans
      (AddChar.sum_eq_zero_iff_ne_zero.mpr hχ)

theorem wave_norm {B : R → R → R}
    (hs : ∀ x y u, B (x-y) u = B x u - B y u)
    (hb : ∀ x, x ≠ 0 → Function.Bijective (B x))
    {χ : AddChar R ℂ} (hχ : χ ≠ 0) :
    ‖wave B χ‖ = Real.sqrt (Fintype.card R) := by
  have he := Matrix.l2_opNorm_conjTranspose_mul_self (wave B χ)ᴴ
  rw [conjTranspose_conjTranspose,wave_gram hs hb hχ,l2_opNorm_conjTranspose,
    norm_smul,norm_one,mul_one,Complex.norm_natCast,← sq] at he
  rw [he,Real.sqrt_sq (norm_nonneg _)]

end FlatGraphs.Character
end

/-! ## Norm of a full degree layer with an arbitrary shift set -/
noncomputable section
namespace FlatGraphs.Layer
open Finset Character Real
open scoped Matrix.Norms.L2Operator
variable {K G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G)

def centered (v y : G) : ℂ :=
  (if y-v ∈ S then 1 else 0) - S.card / (Fintype.card G : ℂ)

lemma frequency (v : G) (χ : AddChar G ℂ) :
    transform (centered S v) χ = χ v * (∑ x ∈ S, χ x) -
      (∑ x, χ x) * (S.card / (Fintype.card G : ℂ)) := by
  unfold transform centered
  simp only [mul_sub,sum_sub_distrib,← sum_mul]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addLeft v)]
  simp only [Equiv.coe_addLeft,add_sub_cancel_left,AddChar.map_add_eq_mul,mul_ite,
    mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,mul_sum]

lemma no_dc (v : G) : transform (centered S v) 0 = 0 := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [frequency]
  simp [mul_div_cancel₀ _ hc]

end FlatGraphs.Layer
end

/-! ## Reflection and finite abelian convolution -/
noncomputable section
namespace FlatGraphs.Character
open Finset Matrix
open scoped Matrix.Norms.L2Operator
variable {A : Type*} [AddCommGroup A] [Fintype A] (s : A → ℂ)

def reflected := Matrix.of fun i j => s (i+j)

theorem reflected_value (x : A → ℂ) (χ : AddChar A ℂ) :
    transform (reflected s *ᵥ x) χ = transform s χ * transform (fun y => x (-y)) χ := by
  have hh : transform (fun y => x (-y)) χ = ∑ y, χ (-y)*x y := by
    rw [transform,← Equiv.sum_comp (Equiv.neg A)]
    simp
  rw [hh]
  simp only [transform,mulVec,dotProduct,reflected,of_apply,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight y) (fun z => χ z * s z),sum_mul]
  apply sum_congr rfl
  intro z _
  simp only [Equiv.coe_addRight]
  rw [show χ (z+y)*s (z+y)*(χ (-y)*x y) = χ (z+y)*χ (-y)*(s (z+y)*x y) by ring,
    ← AddChar.map_add_eq_mul,add_neg_cancel_right]

variable [DecidableEq A]
theorem reflected_bound {c : ℝ} (hc : 0 ≤ c) (h : ∀ χ, ‖transform s χ‖ ≤ c) :
    ‖reflected s‖ ≤ c := by
  apply norm_of_energy hc
  intro x
  have he : ∑ y, ‖x (-y)‖^2 = ∑ y, ‖x y‖^2 :=
    Equiv.sum_comp (Equiv.neg A) (fun y => ‖x y‖^2)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card A by positivity)
  rw [energy,← parseval,mul_left_comm _ (c^2),energy,← he,
    ← parseval (fun y => x (-y)),mul_sum]
  apply sum_le_sum
  intro χ _
  rw [reflected_value,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (h χ) _) (by positivity)

end FlatGraphs.Character
end

/-! ## Reflected shifts with a coefficient matrix for each sum of labels -/
noncomputable section
namespace FlatGraphs.Character
open Finset Matrix
open scoped Matrix.Norms.L2Operator
variable {G I : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [Fintype I] [DecidableEq I] (f : I → I → G → ℂ)

def stacked : Matrix (I × G) (I × G) ℂ := Matrix.of fun x y => f x.1 y.1 (x.2+y.2)

def block (χ : AddChar G ℂ) : Matrix I I ℂ := Matrix.of fun i j => transform (f i j) χ

omit [DecidableEq G] [DecidableEq I] in
lemma action (v : I × G → ℂ) (χ : AddChar G ℂ) (i : I) :
    transform (fun g => (stacked f *ᵥ v) (i,g)) χ =
      (block f χ *ᵥ fun j => transform (fun g => v (j,-g)) χ) i := by
  have hh (g : G) : (stacked f *ᵥ v) (i,g) =
      ∑ j, (reflected (f i j) *ᵥ fun t => v (j,t)) g := by
    simp only [mulVec,dotProduct,Fintype.sum_prod_type,stacked,reflected,of_apply]
  conv_lhs =>
    simp only [hh,transform,mul_sum]
    rw [sum_comm]
  rw [mulVec,dotProduct]
  exact sum_congr rfl fun j _ => reflected_value (f i j) (fun t => v (j,t)) χ

omit [DecidableEq G] [DecidableEq I] in
lemma decompose (v : I × G → ℂ) :
    ∑ χ : AddChar G ℂ, energy (fun i => transform (fun g => v (i,g)) χ) =
      Fintype.card G * energy v := by
  simp only [energy]
  rw [sum_comm,Fintype.sum_prod_type,mul_sum]
  exact sum_congr rfl fun i _ => parseval (fun g => v (i,g))

theorem stacked_bound {r : ℝ} (hr : 0 ≤ r) (h : ∀ χ, ‖block f χ‖ ≤ r) :
    ‖stacked f‖ ≤ r := by
  apply norm_of_energy hr
  intro v
  let w := fun x : I × G => v (x.1,-x.2)
  have hv : energy w = energy v :=
    energy_reindex (Equiv.prodCongr (Equiv.refl I) (Equiv.neg G)) _
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card G by positivity)
  rw [← decompose,mul_left_comm _ (r^2),← hv,← decompose w,mul_sum]
  apply sum_le_sum
  intro χ _
  simp_rw [action]
  exact (matrix_energy _ _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (h χ) _) (positive _))

end FlatGraphs.Character
end
