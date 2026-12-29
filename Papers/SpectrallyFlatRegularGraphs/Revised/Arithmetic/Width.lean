import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Scale

/-! ## Measuring integer widths -/
namespace FlatGraphs.Uniform
open Filter Topology

def bits (n : ℕ) := Nat.clog 2 n

end FlatGraphs.Uniform

/-! ## Growth of the input length -/
namespace FlatGraphs.Uniform
open Filter Topology

def width (n : ℕ) := bits (bits n)

lemma bits_grow : Tendsto bits atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_gt_atTop (2^k : ℕ)] with n hn
  exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hn).le

lemma width_grow : Tendsto width atTop atTop := bits_grow.comp bits_grow

end FlatGraphs.Uniform

/-! ## Uniform integer margins for the two logarithmic length scales -/
namespace FlatGraphs.Uniform
open Filter

theorem polynomial_room (C a : ℕ) :
    ∀ᶠ m : ℕ in atTop, C*m^a ≤ 2^m := by
  have h := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) a (by norm_num : (1:ℝ) < 2)
  filter_upwards [h.bound (show (0:ℝ) < 1/(C+1) by positivity)] with m hm
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)^a),
    abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^m)] at hm
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at hm
  have ht : (C:ℝ)*(m:ℝ)^a ≤ 2^m := by nlinarith [show (0:ℝ) ≤ (m:ℝ)^a by positivity]
  exact_mod_cast ht

theorem fraction_room (C a b : ℕ) (hb : 0 < b) :
    ∀ᶠ m : ℕ in atTop, C*m^a ≤ 2^(m/b) := by
  obtain ⟨l,hl⟩ := eventually_atTop.1 (polynomial_room (C*(2*b)^a) a)
  filter_upwards [eventually_ge_atTop ((l+1)*b)] with m hm
  have ht := (Nat.le_div_iff_mul_le hb).mpr hm
  have h₁ : m ≤ 2*b*(m/b) := by
    have h₂ := Nat.lt_mul_div_succ m hb
    have h₃ : b ≤ b*(m/b) := Nat.le_mul_of_pos_right b (by omega)
    nlinarith
  calc
    _ ≤ C*(2*b*(m/b))^a := by gcongr
    _ = C*(2*b)^a*(m/b)^a := by rw [mul_pow,mul_assoc]
    _ ≤ _ := hl _ (by omega)

theorem bits_power (n : ℕ) : n ≤ 2^bits n := Nat.le_pow_clog (by decide) _

theorem below_bits {n a : ℕ} (h : a < bits n) : 2^a < n :=
  (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp h

theorem sublog_room (C a : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * width n^a * (2^(width n/1000))^2 < bits n := by
  filter_upwards [width_grow.eventually (fraction_room C a 2 (by decide)),
    width_grow.eventually (eventually_ge_atTop 10)] with n h hw
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ h)
  rw [← pow_mul,← pow_add]
  apply below_bits
  change _ < width n
  omega

end FlatGraphs.Uniform

/-! ## Bit margins for a power search without assuming success of a candidate -/
namespace FlatGraphs.Trial
open Uniform
variable {n N x y A E : ℕ}

def fits (N x : ℕ) := x ≤ 2^N

theorem fits.bits_le (h : fits N x) : bits x ≤ N := Nat.clog_le_of_le_pow h

theorem fits.power (h : fits N x) (he : y ≤ E) : fits (N*E) (x^y) := by
  unfold fits
  rw [pow_mul]
  exact (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by positivity) he)

theorem fits.product (h : fits N x) (g : fits A y) : fits (N+A) (x*y) := by
  unfold fits
  rw [pow_add]
  exact Nat.mul_le_mul h g

theorem fits.max (h : fits N x) (g : fits N y) : fits (N+1) (x+y) := by
  unfold fits
  rw [pow_succ,mul_two]
  exact Nat.add_le_add h g

theorem fits.le (h : fits N x) (he : y ≤ x) : fits N y := he.trans h

theorem fits.inc (h : fits N x) (he : N ≤ A) : fits A x :=
  le_trans h (Nat.pow_le_pow_right (by decide) he)

theorem fit_input (n : ℕ) : fits (bits n) n := bits_power n

theorem fit_polynomial (h : x ≤ N^A) : fits (N*A) x :=
  ((show fits N N from Nat.lt_two_pow_self.le).power (le_refl A)).le h

end FlatGraphs.Trial
