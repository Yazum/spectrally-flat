import Papers.SpectrallyFlatRegularGraphs.Appendix.SharpFour

/-! # An ordered pair of distinct vertices, with the exact denominator -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Four
open Filter Topology
variable {n d : ℕ} (G : Regular n d)

def pairAverage (f : ℕ → ℝ) :=
  (∑ i, ∑ j ∈ univ.erase i, f (codeg G.graph i j)) / ((n:ℝ)*(n-1:ℝ))

lemma count (hn : 1<n) :
    (∑ i : Fin n, ∑ _j ∈ univ.erase i, (1:ℝ)) = (n:ℝ)*(n-1:ℝ) := by
  simp only [sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Nat.cast_sub hn.le,Nat.cast_one]

theorem ordered (hn : 1<n) :
    pairAverage G (fun z => z) = offMean n d ∧
    psi (offMean n d) ≤ pairAverage G (fun z => ((z:ℝ)-offMean n d)^2) := by
  have hx : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have hm (i : Fin n) : ∑ j ∈ univ.erase i, (codeg G.graph i j:ℝ) =
      ((univ.erase i).card:ℝ)*offMean n d := by
    simpa only [Fintype.card_fin] using codeg_mean G.regular (by simpa using hn) i
  unfold pairAverage
  constructor
  · rw [div_eq_iff (by positivity)]
    simp only [hm,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      Nat.cast_sub hn.le,Nat.cast_one,sum_const,nsmul_eq_mul]
    ring
  rw [le_div_iff₀ (by positivity),← count hn,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have ht := lattice_variance (univ.erase i) (codeg G.graph i)
    (offMean n d) (offMean n d) (hm i)
  rw [sub_self,zero_pow (by decide : 2≠0),add_zero,mul_comm] at ht
  simpa only [sum_const,nsmul_eq_mul,mul_one] using ht

theorem relative_gap (hd : 0<d) (h : d<n) :
    |offMean n d-beta n d|/beta n d = ((n:ℝ)-d)/(d*((n:ℝ)-1)) := by
  have hn : 1<n := by omega
  have hv : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have he := mean_shift hn h.le
  have ht := (eq_div_iff hp.ne').mpr ((mul_comm _ _).trans he)
  rw [abs_sub_comm,ht,beta]
  field_simp

theorem mean_asymptotic {N D : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (hd : Tendsto D atTop atTop) :
    Tendsto (fun i => offMean (N i) (D i)/beta (N i) (D i)) atTop (𝓝 1) := by
  have hh {f : ℕ → ℕ} (hf : Tendsto f atTop atTop) :
      Tendsto (fun i => 1-1/(f i:ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hf))
  have he := (hh hd).div (hh hn) one_ne_zero
  rw [div_one] at he
  apply he.congr'
  filter_upwards [hn.eventually (eventually_gt_atTop 1),hd.eventually (eventually_gt_atTop 0)]
    with i hi hj
  have hx : 0<(N i:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hi)
  rw [Pi.div_apply,offMean,beta,show (1:ℝ)-1/N i = ((N i:ℝ)-1)/N i by rw [sub_div,div_self (by positivity)]]
  field_simp

end Four

end FlatGraphs.Appendix
