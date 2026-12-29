import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity

/-! ## Subpower factors in the two digit orders -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Filter Topology

variable {I : Type*} {l : Filter I} {r a b : I → ℕ}

/-- Every fixed power is eventually bounded by the reference scale. -/
def Slow (l : Filter I) (r a : I → ℕ) : Prop :=
  ∀ e : ℕ, ∀ᶠ i in l, a i ^ e ≤ r i

namespace Slow

theorem const (h : Tendsto r l atTop) (c : ℕ) : Slow l r (fun _ => c) :=
  fun e => h.eventually (eventually_ge_atTop (c^e))

theorem mono (h : Slow l r b) (h' : ∀ᶠ i in l, a i ≤ b i) : Slow l r a := by
  intro e
  filter_upwards [h e,h'] with i hi he
  exact (Nat.pow_le_pow_left he e).trans hi

theorem mul (h : Slow l r a) (h' : Slow l r b) : Slow l r (fun i => a i*b i) := by
  intro e
  filter_upwards [h (e*2),h' (e*2)] with i ha hb
  rw [mul_pow]
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  rw [mul_pow,← pow_mul,← pow_mul,sq (r i)]
  exact Nat.mul_le_mul ha hb

theorem sup (h : Slow l r a) (h' : Slow l r b) : Slow l r (fun i => max (a i) (b i)) := by
  intro e
  filter_upwards [h e,h' e] with i ha hb
  rcases le_total (a i) (b i) with ht|ht
  · rwa [max_eq_right ht]
  · rwa [max_eq_left ht]

theorem plus (h : Slow l r a) (h' : Slow l r b) (hr : Tendsto r l atTop) :
    Slow l r (fun i => a i+b i) := by
  apply ((const hr 2).mul (h.sup h')).mono
  filter_upwards with i
  omega

theorem pow (h : Slow l r a) (k : ℕ) : Slow l r (fun i => a i^k) := by
  intro e
  filter_upwards [h (k*e)] with i hi
  rwa [← pow_mul]

theorem small (h : Slow l r a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in l, (a i:ℝ) ≤ (r i:ℝ)^ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have hp : 0 < k := by exact_mod_cast (lt_trans (by positivity) hk : (0:ℝ) < k)
  filter_upwards [h 0,h k] with i hi hu
  rw [pow_zero] at hi
  have hr : (1:ℝ) ≤ r i := by exact_mod_cast hi
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) hp.ne').mp
  calc
    _ ≤ (r i:ℝ) := by exact_mod_cast hu
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      simpa using Real.rpow_le_rpow_of_exponent_le hr ((div_lt_iff₀' he).mp hk).le

theorem eliminate (h : Slow l r a) (hr : Tendsto r l atTop) (k : ℕ) :
    ∀ᶠ i in l, a i^k < r i := by
  filter_upwards [h (k*2),hr.eventually (eventually_gt_atTop 1)] with i hi hu
  rw [pow_mul] at hi
  exact (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    (hi.trans_lt (by rw [sq];exact lt_mul_of_one_lt_right (by omega) hu))

end Slow

end FlatGraphs.OrbitPlane
end
