import Papers.SpectrallyFlatRegularGraphs.Appendix.Maximum
import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Modes

/-! # The exact root mean square and the equality case in the regular energy bound -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

open scoped Matrix.Norms.L2Operator
namespace RMS
variable {n d : ℕ}

def value (n d : ℕ) := Real.sqrt ((d:ℝ)*(n-d)/(n-1:ℝ))
def ratio (G : Regular n d) := radius G.graph d / value n d

lemma nn (n d : ℕ) : 0 ≤ value n d := Real.sqrt_nonneg _

lemma pos (h : d<n) (hd : 0 < d) : 0 < value n d := by
  have hn : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hv : (d:ℝ)<n := by exact_mod_cast h
  exact Real.sqrt_pos.mpr (div_pos (mul_pos (by positivity) (sub_pos.mpr hv)) (sub_pos.mpr hn))

lemma squares (hn : 1 < n) (hd : d < n) :
    ((n:ℝ)-1)*value n d^2 = (n:ℝ)*d-(d:ℝ)^2 := by
  have hv : (1:ℝ)<n := by exact_mod_cast hn
  have hx : (d:ℝ)<n := by exact_mod_cast hd
  have hu := sub_pos.mpr hv
  rw [value,Real.sq_sqrt (div_nonneg (mul_nonneg (by positivity)
    (sub_nonneg.mpr hx.le)) hu.le),mul_div_cancel₀ _ hu.ne']
  ring

theorem lower (G : Regular n d) (hn : 1<n) : value n d ≤ radius G.graph d := by
  letI : NeZero n := ⟨by omega⟩
  have hr := radius_bound G.regular
  rw [Fintype.card_fin] at hr
  have hv : (1:ℝ)<n := by exact_mod_cast hn
  rw [value,Real.sqrt_le_iff,div_le_iff₀ (sub_pos.mpr hv)]
  exact ⟨norm_nonneg _,by linarith⟩

lemma mass (hn : 1<n) :
    ((n:ℝ)-1)*value n d = Real.sqrt (((n:ℝ)-1)*d*(n-d)) := by
  have hv : (1:ℝ)<n := by exact_mod_cast hn
  have hp := sub_pos.mpr hv
  rw [value,← Real.sqrt_sq hp.le,← Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]
  congr 1
  field_simp

/-- Zero replaces precisely one copy of the constant eigenvalue. -/
def uniform (G : Regular n d) :=
  ∃ i, eig G.graph d i = 0 ∧ ∀ j, j ≠ i → |eig G.graph d j| = value n d

lemma sums (G : Regular n d) (hn : 1<n) {i : Fin n} (hi : eig G.graph d i = 0) :
    ∑ j ∈ univ.erase i, |eig G.graph d j| ^ 2 = ((n:ℝ)-1)*value n d ^ 2 ∧
    ∑ j ∈ univ.erase i, |eig G.graph d j| = graphEnergy G.graph-d := by
  letI : NeZero n := ⟨by omega⟩
  rw [squares hn (regular_lt G (by omega))]
  simp only [sq_abs]
  rw [sum_erase_eq_sub (mem_univ i),square_sum G.regular,Fintype.card_fin,
    sum_erase_eq_sub (mem_univ i),Revised.Modes.energy_eq,Regular.moment,hi]
  simp

lemma uniform_of_exact (G : Regular n d) (hn : 1<n) (he : radius G.graph d = value n d) :
    uniform G := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨i,hi⟩ := eig_zero G.regular
  refine ⟨i,hi,fun j hj => ?_⟩
  have hl (k : Fin n) : 0 ≤ value n d ^2 - |eig G.graph d k|^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) ((eig_bound _ _ _).trans_eq he) 2)
  have hh := single_le_sum (f:=fun k => value n d ^ 2 - |eig G.graph d k|^2)
    (fun k _ => hl k) (mem_erase.mpr ⟨hj,mem_univ j⟩)
  rw [sum_sub_distrib,(sums G hn hi).1,sum_const,card_erase_of_mem (mem_univ i),
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub hn.le,Nat.cast_one,sub_self] at hh
  exact (sq_eq_sq₀ (abs_nonneg _) (nn n d)).mp (by linarith only [hh,hl j])

lemma exact_of_uniform (G : Regular n d) (hn : 1<n) (hu : uniform G) :
    radius G.graph d = value n d := by
  obtain ⟨i,hi,h⟩ := hu
  apply le_antisymm _ (lower G hn)
  rw [radius,norm_spectral (centered_hermitian _ _),pi_norm_le_iff_of_nonneg (nn n d)]
  intro j
  rw [Real.norm_eq_abs]
  change |eig G.graph d j| ≤ _
  by_cases hj : j=i
  · rw [hj,hi,abs_zero]; exact nn n d
  exact (h j hj).le

/-- Equality in the regular Koolen–Moulton bound is equivalent to flatness
at the finite RMS bound, with no connectivity requirement. -/
theorem energy_iff (G : Regular n d) (hn : 1<n) :
    graphEnergy G.graph = d+Real.sqrt (((n:ℝ)-1)*d*(n-d)) ↔
    radius G.graph d = value n d := by
  letI : NeZero n := ⟨by omega⟩
  rw [← mass hn]
  constructor
  · intro he
    obtain ⟨i,hi⟩ := eig_zero G.regular
    apply exact_of_uniform G hn
    refine ⟨i,hi,fun j hj => ?_⟩
    have hz := single_le_sum (f:=fun k => (|eig G.graph d k|-value n d)^2)
      (fun k _ => sq_nonneg _) (mem_erase.mpr ⟨hj,mem_univ j⟩)
    have heq (x a : ℝ) : (x-a)^2 = x^2-2*a*x+a^2 := by ring
    conv_rhs at hz => arg 2; ext; dsimp only; rw [heq]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,(sums G hn hi).1,(sums G hn hi).2,
        he,sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_sub hn.le,Nat.cast_one] at hz
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith only [hz]) (sq_nonneg _)))
  intro he
  obtain ⟨i,hi,hh⟩ := uniform_of_exact G hn he
  have ht := (sums G hn hi).2
  rw [sum_congr rfl (fun j hj => hh j (mem_erase.mp hj).1),sum_const,
    card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub hn.le,Nat.cast_one] at ht
  linarith

end RMS

end FlatGraphs.Appendix
