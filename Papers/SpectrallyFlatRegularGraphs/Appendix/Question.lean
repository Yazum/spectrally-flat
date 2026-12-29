import Papers.SpectrallyFlatRegularGraphs.Appendix.BudgetLimit
import Papers.SpectrallyFlatRegularGraphs.Revised.EnergyBudget

/-! # One-sixth density and the energy coefficient in Question 14 -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

open Filter Topology Budget

lemma sixth_curve : curve (1/6) = Real.sqrt 5 / 6 := by
  rw [curve,show (1:ℝ)/6*(1-1/6)=5/6^2 by norm_num,Real.sqrt_div (by norm_num),
    Real.sqrt_sq (by norm_num)]

lemma sixth_density {n d : ℕ} {ε : ℝ} (hn : 1 < n) (he : 2 < ε*((n:ℝ)-1))
    (hb : (d:ℝ) ≤ (1/6)*n) (hl : 1/6*(n:ℝ) < (d:ℝ)+2) :
    |(d:ℝ)/(n-1:ℝ) - 1/6| < ε := by
  have hp : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith

lemma sixth_energy {n : ℕ} (G : AnyGraph n) {ε : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (ht : 1/Real.sqrt n < ε) (hw : Within (1/6) G)
    (he : (1-ε)*(n:ℝ)^((3:ℝ)/2)*Real.sqrt (1/6*(1-1/6)) ≤ graphEnergy G.graph) :
    |graphEnergy G.graph / (n:ℝ)^((3:ℝ)/2) - Real.sqrt 5 / 6| < ε := by
  have hg := (energy_residual G hn).2.trans
    (add_le_add le_rfl (gaps G hn hw (by norm_num)).2)
  have hb : (1-ε)*curve (1/6) ≤ yieldEnergy G := by
    apply (le_div_iff₀ (size_pos hn)).mpr
    rwa [size_eq,mul_right_comm]
  have hl : curve (1/6)<1 := by
    rw [curve, Real.sqrt_lt (by norm_num) zero_le_one]; norm_num
  rw [← size_eq,← sixth_curve]
  change |yieldEnergy G - curve (1/6)| < ε
  rw [abs_lt]
  constructor
  · nlinarith only [hb,mul_lt_mul_of_pos_left hl hε]
  linarith

/-- The actual regular graphs of Theorem 1, at the largest admissible d ≤ n/6.
The density uses n−1 in the denominator. Both estimates hold simultaneously
for every qualifying routine, at every sufficiently large order. -/
theorem question14 {ε : ℝ} (heps : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (d : ℕ) (hd : d < n) (he : Even (n*d)),
      (d:ℝ) ≤ (1/6)*n ∧ (∀ j : ℕ, j < n → Even (n*j) → (j:ℝ) ≤ (1/6)*n → j ≤ d) ∧
      |(d:ℝ)/(n-1:ℝ) - 1/6| < ε ∧
      ∀ f, |graphEnergy (Revised.regular f hd he).graph / (n:ℝ)^((3:ℝ)/2) -
        Real.sqrt 5 / 6| < ε := by
  have hc : (0:ℝ)<1/6 := by norm_num
  have hu : (1:ℝ)/6 ≤ 1/2 := by norm_num
  filter_upwards [Revised.energy_under_budget hc hu heps,eventually_gt_atTop 1,
    inv_sqrt.eventually_lt_const heps,tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (2/ε+1))] with n hw hn ht hh
  obtain ⟨d,hd,he,hb,hm,hf⟩ := hw
  have hp : 0<n := by omega
  have hh' : 2 < ε*((n:ℝ)-1) := (div_lt_iff₀' heps).mp (lt_sub_iff_add_lt.mpr hh)
  obtain ⟨j,hj,he',hb',hl,_⟩ := Revised.largest_under hc hu hp
  have hj' : (j:ℝ) ≤ d := by exact_mod_cast hm j hj he' hb'
  refine ⟨d,hd,he,hb,hm,sixth_density hn hh' hb (by linarith),fun f => ?_⟩
  exact sixth_energy ⟨(Revised.regular f hd he).graph⟩ hp heps ht (hf f).1 (hf f).2

end FlatGraphs.Appendix
