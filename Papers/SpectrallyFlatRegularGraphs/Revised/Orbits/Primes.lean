import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Rounding
import Papers.SpectrallyFlatRegularGraphs.Revised.Arithmetic.Primes
import Mathlib.Data.Real.StarOrdered

/-! ## Finding a short prime interval before the polynomial bound -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology

/-- Squaring avoids a logarithmic expansion of the rounding error.
The exponent is exactly the logarithm rounded down in the prime search of §3.2. -/
lemma root_cap {x N : ℝ} {B a : ℕ} (hn : 9 ≤ N) (ha : 2*B+1 ≤ a)
    (hx : 0 ≤ x) (hu : x^a ≤ 3*(N^B)^(a+1)) :
    x + x^((9:ℝ)/10) < N^(B+1) := by
  have hp : 1 ≤ N := by linarith
  have hn' : 0 < N := by linarith
  have he : 9*(N^B)^2 ≤ N^a := by
    calc
      _ ≤ N*(N^B)^2 := by gcongr
      _ = N^(2*B+1) := by rw [pow_succ' N (2*B),mul_comm 2 B,pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hp ha
  have ht : x^2 ≤ N*(N^B)^2 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (show a ≠ 0 by omega)).mp
    calc (x^2)^a
      _ = (x^a)^2 := by rw [←pow_mul,←pow_mul,mul_comm]
      _ ≤ (3*(N^B)^(a+1))^2 := pow_le_pow_left₀ (by positivity) hu _
      _ = 9*(N^B)^2 * ((N^B)^2)^a := by
        rw [pow_succ (N^B) a,←pow_mul (N^B) 2 a,mul_comm 2 a,pow_mul (N^B) a 2];ring
      _ ≤ _ := by rw [mul_pow N]; exact mul_le_mul_of_nonneg_right he (by positivity)
  have hpow : 1 ≤ N^B := one_le_pow₀ hp
  have ht' : (2*x)^2 < (N^(B+1))^2 := by
    rw [pow_succ N B,mul_pow,mul_pow]
    have hk := mul_lt_mul_of_pos_left (by nlinarith : 4*N < N^2) (by positivity : 0 < (N^B)^2)
    linarith
  rcases le_total 1 x with h|h
  · have h₁ : x^((9:ℝ)/10) ≤ x := by
      simpa using Real.rpow_le_rpow_of_exponent_le h (show (9:ℝ)/10 ≤ 1 by norm_num)
    linarith [(sq_lt_sq₀ (by positivity) (by positivity)).mp ht']
  · have h₂ := Real.rpow_le_rpow hx h (show 0 ≤ (9:ℝ)/10 by norm_num)
    rw [Real.one_rpow] at h₂
    rw [pow_succ N B]
    nlinarith

namespace Input

variable (B : ℕ) (i : Input)

def exponent : ℕ := Nat.log (i.N^B) i.d
def root : ℝ := i.bottom ^ ((exponent B i:ℝ)⁻¹)

lemma exponent_large (hB : 1 ≤ B) (c : ℕ) :
    ∀ᶠ j in large, c ≤ exponent B j := by
  filter_upwards [roomy (B*c)] with j hj
  apply Nat.le_log_of_pow_le (one_lt_pow₀ (by exact j.Nlarge) (by omega))
  rw [← pow_mul]; exact hj.le

lemma exponent_le (hB : 1 ≤ B) : exponent B i ≤ i.N := by
  have hn : 1 < i.N^B := one_lt_pow₀ i.Nlarge (show B ≠ 0 by omega)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.pow_le_pow_left hn (exponent B i)).trans
    ((Nat.pow_log_le_self _ i.dPos.ne').trans (i.valid.lt.le.trans (bits_power i.n)))

lemma root_window (hB : 1 ≤ B) :
    ∀ᶠ j in large, 1 ≤ exponent B j ∧ exponent B j ≤ j.N ∧
      (j.N:ℝ)^B ≤ root B j ∧ root B j ^ exponent B j = j.bottom ∧
      root B j + root B j^((9:ℝ)/10) < (j.N:ℝ)^(B+1) := by
  filter_upwards [exponent_large B hB (2*B+1),
    large_N.eventually (eventually_ge_atTop 9)] with j ha hn
  have hne : exponent B j ≠ 0 := by omega
  have hp : 0 < j.bottom := lt_of_lt_of_le (by exact_mod_cast j.dPos) j.valid.band.1
  have he := Real.rpow_inv_natCast_pow hp.le hne
  have hx : 0 < root B j := Real.rpow_pos_of_pos hp _
  have hb : 1 < j.N^B := one_lt_pow₀ j.Nlarge (by omega)
  refine ⟨by omega,exponent_le B j hB,?_,he,?_⟩
  · apply (pow_le_pow_iff_left₀ (by positivity) hx.le hne).mp
    rw [root,he]
    apply le_trans _ j.valid.band.1
    exact_mod_cast Nat.pow_log_le_self (j.N^B) j.dPos.ne'
  · apply root_cap (by exact_mod_cast hn) ha hx.le
    rw [root,he]
    refine (j.valid.band.2.1.trans j.valid.band.2.2).trans ?_
    gcongr
    exact_mod_cast (Nat.lt_pow_succ_log_self hb j.d).le

end Input

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## The prime interval lifts to the prescribed power window -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology

lemma growth (a : ℕ) {e z : ℝ} (he : 0 < e) (he' : e ≤ 1/4)
    (hz : 0 ≤ z) (ha : a*z ≤ e/4) :
    (1+e)*(1+z)^a ≤ 1+2*e := by
  have h₁ : (1+z)^a ≤ Real.exp (a*z) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity)
      (by simpa [add_comm] using Real.add_one_le_exp z) _
  have h₂ := h₁.trans ((Real.exp_le_exp.mpr ha).trans
    (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)))
  apply le_trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  rw [← mul_div_assoc,div_le_iff₀ (by linarith : 0 < 1-e/4)]
  nlinarith

variable {n d a B : ℕ} {x : ℝ}

theorem power_interval (s : Range n d) (ha : a ≤ bits n+2) (hb : 200 ≤ B)
    (hx : (bits n:ℝ)^B ≤ x) (he : x^a = lower n d) {p : ℝ}
    (hp : x < p) (hp' : p ≤ x + x^((9:ℝ)/10)) :
    lower n d ≤ p^a ∧ p^a ≤ upper n d := by
  let N := (bits n:ℝ)
  have hn : (2:ℝ) ≤ N := by unfold N; exact_mod_cast s.large
  have hN : 1 ≤ N := by linarith
  have hN' : 0 < N := by linarith
  have hxx : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hz : N^20 ≤ x^((1:ℝ)/10) := by
    apply le_trans _ (Real.rpow_le_rpow (pow_nonneg hN'.le B) hx (by norm_num))
    rw [← Real.rpow_natCast_mul hN'.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN
      (by push_cast; linarith [show (200:ℝ) ≤ B by exact_mod_cast hb])
  have hu : (a:ℝ)*(x^((1:ℝ)/10))⁻¹ ≤ eta n/4 := by
    have h₁ : (a:ℝ) ≤ 2*N := by
      have : (a:ℝ) ≤ N+2 := by unfold N; exact_mod_cast ha
      linarith
    have h₂ : (8:ℝ) ≤ N^17 :=
      (by norm_num : (8:ℝ) ≤ 2^17).trans (pow_le_pow_left₀ (by norm_num) hn _)
    change _ ≤ (N^2)⁻¹/4
    apply le_trans (mul_le_mul h₁ (inv_anti₀ (by positivity) hz) (by positivity) (by positivity))
    field_simp
    linarith [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ N^3)]
  have h₄ : x + x^((9:ℝ)/10) = x*(1+(x^((1:ℝ)/10))⁻¹) := by
    rw [mul_add,mul_one,← Real.rpow_neg hxx.le]
    have hh := Real.rpow_add hxx 1 (-(1:ℝ)/10)
    norm_num at hh
    exact congrArg (x+·) hh
  constructor
  · rw [← he]
    exact pow_le_pow_left₀ hxx.le hp.le a
  apply le_trans (pow_le_pow_left₀ (hxx.trans hp).le hp' a)
  rw [h₄,mul_pow,he,lower,upper,mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (growth a s.eta_pos s.eta_bound (by positivity) hu) s.target_pos.le

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Polynomial reach of the first successful prime and exponent -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology
set_option exponentiation.threshold 1024

namespace Input

theorem root_large (B : ℕ) (hB : 1 ≤ B) : Tendsto (root B) large atTop := by
  apply tendsto_atTop_mono' _ _ large_real
  filter_upwards [root_window B hB] with j hj
  have hm : (1:ℝ) ≤ j.N := by exact_mod_cast j.Npos
  simpa only [pow_one] using (pow_le_pow_right₀ hm hB).trans hj.2.2.1

theorem first_found (H : ThornerZaman) :
    ∃ B : ℕ, ∀ᶠ i in large,
      ∃ p a, firstPair i.n i.d = some (p,a) ∧ p < i.N^(B+1) := by
  obtain ⟨δ,hd,hq⟩ := H.supply
  obtain ⟨b,hb⟩ := exists_nat_gt (65/δ)
  let B := max 201 b
  have hl : 65 ≤ B := le_trans (by decide : 65 ≤ 201) (le_max_left _ _)
  have hb₂ : 201 ≤ B := le_max_left _ _
  have hp : 1 ≤ B := by omega
  have he : (64:ℝ) ≤ B * δ := by
    have ht : (b:ℝ) ≤ B := by exact_mod_cast (le_max_right 201 b)
    linarith [(div_lt_iff₀ hd).mp hb,mul_le_mul_of_nonneg_right ht hd.le]
  refine ⟨B,?_⟩
  filter_upwards [root_window B hp, (root_large B hp).eventually hq, start_le hl,
    large_N.eventually (bits_grow.eventually (eventually_ge_atTop (B+1))),
    roomy (B+1)] with i h h' h₀ hw hc
  obtain ⟨ha,hb',hx,ht,hp'⟩ := h
  have hn : (1:ℝ) ≤ i.N := by exact_mod_cast i.Npos
  have hm : (i.k:ℝ) ≤ root B i^δ := by
    calc
      _ ≤ (i.N:ℝ)^64 := by exact_mod_cast i.kBound
      _ ≤ ((i.N:ℝ)^B)^δ := by
        rw [←Real.rpow_natCast_mul (by positivity : 0 ≤ (i.N:ℝ)),←Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hn (by simpa using he)
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hx hd.le
  obtain ⟨p,hpr,hdv,hx',hr⟩ := h' i.k i.kPos hm
  have hl' : start i.n i.d < p := by
    apply h₀.trans
    exact_mod_cast hx.trans_lt hx'
  have hu : p < i.N^(B+1) := by exact_mod_cast hr.trans_lt hp'
  have hs : 2 < p := by
    have hf := (fiber_bounds i.k).1
    unfold start at hl'
    change 16*(count i.n i.d+1) ≤ fiber (count i.n i.d) at hf
    omega
  have hw' : p ≤ ceiling i.n i.d := le_min
    (by omega) (hu.le.trans (Nat.pow_le_pow_right i.Npos (hw.trans (Nat.le_add_right _ 20))))
  have hg : Hit i.n i.d p (exponent B i) := by
    refine ⟨hl'.le,hw',hs,hpr,hdv,ha,hb'.trans (Nat.le_add_right _ 2),(real_test i.valid).mpr ?_⟩
    rw [Nat.cast_pow]
    exact power_interval i.valid (hb'.trans (Nat.le_add_right _ 2)) (by omega : 200 ≤ B) hx ht hx' hr
  obtain ⟨u,v,hf,hv⟩ := hg.provides
  exact ⟨u,v,hf,hv.trans_lt hu⟩

end Input

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## The logarithmic degree scale and the cost of rounding the exponent -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley.Input
open Real Uniform Filter Topology
set_option exponentiation.threshold 1024

variable (i : Input) (B : ℕ)

theorem log_degree :
    i.N*log 2/2-log 2 ≤ log i.d ∧ log i.d ≤ i.N*log 2/2+32*log i.N := by
  have hd : (0:ℝ) < i.d := by exact_mod_cast i.dPos
  have hn : (0:ℝ) < i.N := by exact_mod_cast i.Npos
  have hl : 2^i.N ≤ 2^2*i.d^2 := by
    have ha := (below_bits (n := i.n)
      (show i.N-1 < i.N from Nat.sub_lt i.Npos (by decide))).le.trans i.valid.bot
    have he : i.N-1+1 = i.N := Nat.sub_add_cancel i.Npos
    calc 2^i.N = 2*2^(i.N-1) := by rw [←pow_succ',he]
         _ ≤ 2*(2*i.d^2) := Nat.mul_le_mul_left _ ha
         _ = _ := by ring
  have hu := i.valid.top.trans (Nat.mul_le_mul_right _ (bits_power i.n))
  have ha := log_le_log (by positivity)
    (show (2:ℝ)^i.N ≤ 2^2*(i.d:ℝ)^2 by exact_mod_cast hl)
  have hb := log_le_log (by positivity)
    (show (i.d:ℝ)^2 ≤ 2^i.N*(i.N:ℝ)^64 by exact_mod_cast hu)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow] at ha hb
  push_cast at ha hb
  constructor <;> linarith

theorem exponent_log (hB : 1 ≤ B) :
    log i.d ≤ ((exponent B i:ℝ)+1)*(B*log i.N) := by
  have h : 1 < i.N^B := one_lt_pow₀ i.Nlarge (by omega)
  have hd : (0:ℝ) < i.d := by exact_mod_cast i.dPos
  have he := log_le_log hd
    (show (i.d:ℝ) ≤ ((i.N:ℝ)^B)^(exponent B i+1) by
      exact_mod_cast (Nat.lt_pow_succ_log_self h i.d).le)
  rw [log_pow,log_pow] at he
  push_cast at he
  exact he

theorem scale_log (hB : 1 ≤ B) (ha : 1 ≤ exponent B i) (hn : 4 ≤ i.N) :
    i.N*log 2 ≤ 8*(exponent B i:ℝ)*(B*log i.N) := by
  have ht : 0 ≤ (B:ℝ)*log i.N := mul_nonneg (Nat.cast_nonneg _)
    (log_nonneg (by exact_mod_cast i.Npos))
  have h₁ := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ exponent B i by exact_mod_cast ha) ht
  have h₂ := mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ i.N by exact_mod_cast hn)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith only [h₁,h₂,i.log_degree.1,i.exponent_log B hB]

end FlatGraphs.OrbitPlane.Cayley.Input
end

/-! ## The original asymptotic prime target, uniformly over the allowed inputs -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley.Input
open Real Uniform Filter Topology

variable (B : ℕ) (hB : 1 ≤ B)
include hB

theorem log_window :
    ∀ᶠ i in large, 0 ≤ log (root B i / (i.N:ℝ)^B) ∧
      log (root B i / (i.N:ℝ)^B) ≤
        (8*(B:ℝ)*(B+1) / log 2) * ((log i.N)^2/i.N) := by
  filter_upwards [root_window B hB,large_N.eventually (eventually_ge_atTop 4)] with i hi hn
  obtain ⟨ha,_,hl,he,_⟩ := hi
  have hx : 0 < root B i := lt_of_lt_of_le
    (pow_pos (show (0:ℝ) < i.N by exact_mod_cast i.Npos) _) hl
  have hp : (0:ℝ) < exponent B i := by exact_mod_cast ha
  have hd : (0:ℝ) < i.d := by exact_mod_cast i.dPos
  have hN : (0:ℝ) < i.N := by exact_mod_cast i.Npos
  have h₁ := log_le_log (pow_pos hx (exponent B i))
    (he.le.trans (i.valid.band.2.1.trans i.valid.band.2.2))
  rw [log_pow,log_mul (by norm_num) hd.ne'] at h₁
  have h₂ := log_le_log (by norm_num : (0:ℝ)<3)
    (show (3:ℝ) ≤ i.N by exact_mod_cast (show 3 ≤ i.N by omega))
  have hw : (exponent B i:ℝ)*log (root B i / (i.N:ℝ)^B) ≤ (B+1)*log i.N := by
    rw [log_div hx.ne' (by positivity),log_pow]
    linarith only [h₁,h₂,i.exponent_log B hB]
  have hy := log_nonneg ((one_le_div (by positivity)).mpr hl)
  refine ⟨hy,?_⟩
  have hr := log_pos (by norm_num : (1:ℝ)<2)
  have hpos := log_nonneg (show (1:ℝ) ≤ i.N by exact_mod_cast i.Npos)
  rw [div_mul_div_comm,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = (i.N*log 2)*((exponent B i:ℝ)*log (root B i/(i.N:ℝ)^B)) := by ring
    _ ≤ 8*(exponent B i:ℝ)*(B*log i.N)*((B+1)*log i.N) :=
      mul_le_mul (i.scale_log B hB ha hn) hw (by positivity) (by positivity)
    _ = _ := by ring

theorem root_ratio :
    Tendsto (fun i : Input => root B i / (i.N:ℝ)^B) large (𝓝 1) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (show (0:ℝ) < 1 by norm_num)
    ).tendsto_div_nhds_zero.comp large_real
  have hh : Tendsto (fun i : Input => (log i.N)^2 / i.N) large (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_one,Real.rpow_two] using h
  have hu := hh.const_mul (8*(B:ℝ)*(B+1) / log 2)
  rw [mul_zero] at hu
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    ((log_window B hB).mono fun _ h' => h'.1) ((log_window B hB).mono fun _ h' => h'.2)
  have hg := ht.rexp
  rw [Real.exp_zero] at hg
  apply hg.congr'
  filter_upwards [root_window B hB] with i hi
  exact exp_log (lt_of_lt_of_le zero_lt_one
    ((one_le_div (pow_pos (by exact_mod_cast i.Npos : (0:ℝ) < i.N) B)).mpr hi.2.2.1))

end FlatGraphs.OrbitPlane.Cayley.Input
end
