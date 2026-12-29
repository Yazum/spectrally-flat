import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Codegrees
import Mathlib.Probability.Moments.Variance

/-! # The exact variance minimum over integer-valued random variables -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Four
open MeasureTheory ProbabilityTheory

lemma chord (z : ℤ) (u : ℝ) :
    psi u + (2*(⌊u⌋:ℝ)+1-2*u)*((z:ℝ)-u) ≤ ((z:ℝ)-u)^2 := by
  have he : 0 ≤ ((z:ℝ)-⌊u⌋)*(z-(⌊u⌋:ℝ)-1) := by
    rcases le_or_gt z ⌊u⌋ with h|h
    · have h' : (z:ℝ) ≤ ⌊u⌋ := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have h' : (⌊u⌋:ℝ)+1 ≤ z := by exact_mod_cast (Int.add_one_le_iff.mpr h)
    exact mul_nonneg (by linarith) (by linarith)
  unfold psi Int.fract
  linarith

/-- Integer values are only required almost surely. The second moment is finite. -/
theorem variance_min {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hm : MemLp X 2 P) (hz : ∀ᵐ x ∂P, ∃ z : ℤ, X x = z) :
    psi (∫ x, X x ∂P) ≤ variance X P := by
  let u := ∫ x, X x ∂P
  let a := 2*(⌊u⌋:ℝ)+1-2*u
  have hX : Integrable X P := hm.integrable (by norm_num)
  have hs : Integrable (fun x => (X x-u)^2) P := (hm.sub (memLp_const u)).integrable_sq
  have hf : Integrable (fun x => a*(X x-u)) P := (hX.sub (integrable_const u)).const_mul a
  have he : (fun x => psi u + a*(X x-u)) ≤ᵐ[P] (fun x => (X x-u)^2) := by
    filter_upwards [hz] with x hx
    obtain ⟨z,he⟩ := hx
    rw [he]
    exact chord z u
  have ht := integral_mono_ae ((integrable_const _).add hf) hs he
  rw [variance_eq_integral hm.aestronglyMeasurable.aemeasurable]
  change psi u ≤ ∫ x, (X x-u)^2 ∂P
  convert ht using 1
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hf,integral_const_mul,
    integral_sub hX (integrable_const _)]
  simp [u]

def coin (u : ℝ) : Measure Bool :=
  ENNReal.ofReal (1-Int.fract u) • Measure.dirac false +
  ENNReal.ofReal (Int.fract u) • Measure.dirac true

instance prob_coin (u : ℝ) : IsProbabilityMeasure (coin u) where
  measure_univ := by
    simp only [coin,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply_of_mem
      (Set.mem_univ _),smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr (Int.fract_lt_one _).le) (Int.fract_nonneg _),
      sub_add_cancel,ENNReal.ofReal_one]

def round (u : ℝ) (b : Bool) : ℤ := if b then ⌈u⌉ else ⌊u⌋

lemma evaluate (u : ℝ) (f : Bool → ℝ) :
    (∫ x, f x ∂coin u) = (1-Int.fract u)*f false + Int.fract u*f true := by
  have hi (b : Bool) (v : ℝ) : Integrable f (ENNReal.ofReal v • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [coin,integral_add_measure (hi _ _) (hi _ _)]
  simp only [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal
    (sub_nonneg.mpr (Int.fract_lt_one _).le),ENNReal.toReal_ofReal (Int.fract_nonneg _),smul_eq_mul]

theorem attainable (u : ℝ) :
    (∀ b, round u b = ⌊u⌋ ∨ round u b = ⌈u⌉) ∧
    (∫ b, (round u b:ℝ) ∂coin u) = u ∧
    variance (fun b => (round u b:ℝ)) (coin u) = psi u := by
  have h : AEMeasurable (fun b => (round u b:ℝ)) (coin u) :=
    (measurable_of_finite _).aemeasurable
  have sum (f : ℝ → ℝ) :
      (∫ b, f (round u b:ℝ) ∂coin u) = (1-Int.fract u)*f ⌊u⌋ + Int.fract u*f ((⌊u⌋:ℝ)+1) := by
    rw [evaluate]
    by_cases he : Int.fract u=0
    · simp [round,he]
    have hc : ⌈u⌉ = ⌊u⌋+1 := Int.ceil_eq_iff.mpr (by
      have hf := (Int.fract_nonneg u).lt_of_ne (Ne.symm he)
      unfold Int.fract at hf
      push_cast
      constructor <;> linarith [Int.lt_floor_add_one u])
    simp [round,hc]
  have hm : (∫ b, (round u b:ℝ) ∂coin u) = u := by
    rw [sum (fun x => x)]; unfold Int.fract; ring
  refine ⟨fun b => by cases b <;> simp [round],hm,?_⟩
  rw [variance_eq_integral h,hm,sum (fun x => (x-u)^2)]
  unfold psi Int.fract
  ring

end Four

end FlatGraphs.Appendix
