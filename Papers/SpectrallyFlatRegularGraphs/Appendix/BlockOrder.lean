import Papers.SpectrallyFlatRegularGraphs.Appendix.Normalization
import Papers.SpectrallyFlatRegularGraphs.Revised.Arithmetic.Primes
import Mathlib.Algebra.IsPrimePow

/-! # The order in the van Dam–Haemers–Koolen example -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Blocks
open Filter Topology
open scoped Classical
variable {d : ℕ}

lemma hasPower (d : ℕ) : ∃ q, IsPrimePow q ∧ d ≤ q := by
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes d
  exact ⟨p,h.isPrimePow,hp⟩

def q (d : ℕ) := Nat.find (hasPower d)
def v (d : ℕ) := 2*(q d - 1)*(d+1)

theorem least (d : ℕ) : IsPrimePow (q d) ∧ d ≤ q d ∧
    ∀ a : ℕ, IsPrimePow a → d ≤ a → q d ≤ a := by
  obtain ⟨ha,hb⟩ := Nat.find_spec (hasPower d)
  exact ⟨ha,hb,fun a hx hy => Nat.find_min' (hasPower d) ⟨hx,hy⟩⟩

lemma valid (d : ℕ) : Valid (v d) d := by
  have h : 1 < q d := (least d).1.one_lt
  have hv : d+1 ≤ v d := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨hv,((even_two.mul_right _).mul_right _).mul_right _⟩

lemma short (hd : 1 < d) : q d ≤ 2*d := by
  have hp := Nat.clog_pos (by decide : 1 < 2) hd
  have hq := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hd
  refine ((least d).2.2 _ (Nat.prime_two.isPrimePow.pow hp.ne')
    (Nat.le_pow_clog (by decide) d)).trans ?_
  exact le_trans (le_of_eq (show 2^Nat.clog 2 d = 2*2^(Nat.clog 2 d).pred by
    rw [← pow_succ',show (Nat.clog 2 d).pred + 1 = Nat.clog 2 d from Nat.succ_pred_eq_of_pos hp])) (Nat.mul_le_mul_left _ hq.le)

theorem square_order (hd : 1<d) : d^2 ≤ v d ∧ v d ≤ 8*d^2 := by
  have h₁ := (least d).2.1
  have h₂ := short hd
  have ha : d ≤ 2*(q d-1) := by omega
  have hb : 2*(q d-1) ≤ 4*d := by omega
  rw [v]
  constructor
  · exact (sq d).le.trans (Nat.mul_le_mul ha (Nat.le_succ _))
  exact (Nat.mul_le_mul hb (show d+1 ≤ 2*d by omega)).trans_eq (by ring)

/-- An optional way to obtain the sharper asymptotic for q in the text.
The copy-and-tail estimate below needs only the elementary square bounds. -/
theorem least_ratio (tz : OrbitPlane.ThornerZaman) :
    Tendsto (fun d : ℕ => (q d:ℝ) / d) atTop (𝓝 1) := by
  obtain ⟨δ,hδ,h⟩ := tz.supply
  have hc := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hu := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/10)).comp hc).const_add 1
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop 0] with d hd
    exact (one_le_div (by positivity : (0:ℝ)<d)).mpr (by exact_mod_cast (least d).2.1)
  filter_upwards [eventually_gt_atTop 0,hc.eventually h,
    ((tendsto_rpow_atTop hδ).comp hc).eventually (eventually_ge_atTop 1)] with d hd hh hp
  obtain ⟨p,hp',_,hl,hr⟩ := hh 1 le_rfl (by simpa using hp)
  have hj : (q d:ℝ) ≤ p := by
    exact_mod_cast (least d).2.2 _ hp'.isPrimePow (by exact_mod_cast hl.le)
  change (q d:ℝ)/d ≤ 1 + (d:ℝ)^(-((1:ℝ)/10))
  rw [show -((1:ℝ)/10) = 9/10 - 1 by norm_num,Real.rpow_sub (by positivity),Real.rpow_one]
  field_simp
  linarith

theorem precise_order (tz : OrbitPlane.ThornerZaman) :
    Tendsto (fun d : ℕ => (v d:ℝ)/(2*(d:ℝ)^2)) atTop (𝓝 1) := by
  have hh : Tendsto (fun d : ℕ => 1/(d:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := ((least_ratio tz).sub hh).mul (hh.const_add 1)
  rw [sub_zero,add_zero,one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with d hd
  have hq := (least d).1.one_lt
  simp only [v,Nat.cast_mul,Nat.cast_sub hq.le,Nat.cast_one,
    Nat.cast_add,Nat.cast_ofNat]
  field_simp
end Blocks

end FlatGraphs.Appendix
