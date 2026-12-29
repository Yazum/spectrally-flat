import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Sparse
import Papers.SpectrallyFlatRegularGraphs.Revised.QueryCharges

/-! ## A common rate for passage across the closed low endpoint -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform OrbitPlane Filter Topology

set_option exponentiation.threshold 9000

def κ : ℝ := (8192:ℝ)⁻¹
def decay (x : ℝ) := x ^ (-κ)

lemma κ_pos : 0 < κ := by unfold κ;norm_num
lemma κ_small : κ ≤ 1/2 := by unfold κ;norm_num

variable {x y : ℝ}

theorem inverse (hx : 0 ≤ x) : decay x = (x^κ)⁻¹ := Real.rpow_neg hx _
lemma speed_pos (hx : 0 < x) : 0 < decay x := Real.rpow_pos_of_pos hx _
lemma speed_nonneg (hx : 0 ≤ x) : 0 ≤ decay x := Real.rpow_nonneg hx _
lemma speed_one : decay 1 = 1 := Real.one_rpow _
lemma monotone (hx : 0 < x) (h : x ≤ y) : decay y ≤ decay x := by
  rw [inverse hx.le,inverse (hx.le.trans h)]
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos (hx.trans_le h) _) (Real.rpow_pos_of_pos hx _)).mpr
    (Real.rpow_le_rpow hx.le h κ_pos.le)
lemma at_most (hx : 1 ≤ x) : decay x ≤ 1 :=
  (monotone zero_lt_one hx).trans_eq speed_one

theorem goes : Tendsto decay atTop (𝓝 0) :=
  tendsto_rpow_neg_atTop κ_pos

lemma powered (hx : 0 ≤ x) : (x^κ)^8192 = x := by
  simpa only [κ,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow hx (by decide : (8192:ℕ) ≠ 0)

lemma inverse_le (hx : 1 ≤ x) : x⁻¹ ≤ decay x := by
  have hp := zero_lt_one.trans_le hx
  rw [inverse hp.le]
  exact (inv_le_inv₀ hp (Real.rpow_pos_of_pos hp _)).mpr
    ((Real.rpow_le_rpow_of_exponent_le hx (κ_small.trans (by norm_num : (1:ℝ)/2 ≤ 1))).trans_eq
      (Real.rpow_one x))

lemma sixty_four (hx : 1 ≤ x) : x⁻¹ ≤ decay (x^64) := by
  have hp := zero_lt_one.trans_le hx
  rw [inverse (by positivity),← Real.rpow_natCast_mul hp.le]
  apply (inv_le_inv₀ hp (Real.rpow_pos_of_pos hp _)).mpr
  exact (Real.rpow_le_rpow_of_exponent_le hx (by norm_num [κ] : (↑(64:ℕ):ℝ)*κ ≤ 1)).trans_eq
    (Real.rpow_one x)

end FlatGraphs.Revised
end

/-! ## The high output with the exact exponent from the common integer scale -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Strips Rect Filter Topology

open OrbitPlane (ThornerZaman)
set_option exponentiation.threshold 9000

lemma price (i : Input) : 5100/(i.U:ℝ) ≤ 10200*decay (beta i.n i.d) := by
  have hn : (0:ℝ) < i.n := by exact_mod_cast i.npos
  have hd : (0:ℝ) < i.d := by exact_mod_cast i.dpos
  have hu : (0:ℝ) < i.U := by exact_mod_cast i.Upos
  have hb : 0 < beta i.n i.d := div_pos (sq_pos_of_pos hd) hn
  have hq : (beta i.n i.d)^κ ≤ 2*i.U := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hb.le _) (by positivity)
      (by decide : (8192:ℕ) ≠ 0)).mp
    rw [powered hb.le,beta,div_le_iff₀ hn]
    exact_mod_cast i.scale_hi.le
  rw [inverse hb.le, ← div_eq_mul_inv,div_le_div_iff₀ hu (Real.rpow_pos_of_pos hb _)]
  linarith

theorem uniform_binary :
    ∀ᶠ n : ℕ in atTop, ∀ d, high n d → ∀ (hd : d < n) (he : Even (n*d)) (f : Engine),
      radius (source f hd he).oracle.graph d + 1 ≤
        (1+10200*decay (beta n d))*scale n d := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_comap.mp Input.eventually_long)
  filter_upwards [eventually_ge_atTop T] with n hn
  intro d h hd he f
  let i := params n d h
  have hg : i.Long := hT n hn i rfl
  rw [source,dif_pos h]
  exact (f.guaranteed hg hd he).trans (mul_le_mul_of_nonneg_right
    (add_le_add_right (price i) _) (Real.sqrt_nonneg _))

theorem uniform_low (tz : ThornerZaman) :
    ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ) (hd : d < n) (he : Even (n*d)),
      1/2 ≤ beta n d → beta n d ≤ (bits n:ℝ)^64 → ∀ f,
      radius (source f hd he).oracle.graph d + 1 ≤
        (1+OrbitPlane.Cayley.coefficient*((bits n:ℝ)⁻¹ + OrbitPlane.penalty (beta n d))) *
          scale n d := by
  filter_upwards [OrbitPlane.Cayley.uniform_small tz] with n hn
  intro d hd he lo hi f
  have zm := ((OrbitPlane.between hd 64).mp ⟨lo,hi⟩).2
  have hh : ¬high n d := fun e =>
    (of_decide_eq_true (show decide (2*d < n ∧ 2 ≤ bits n ∧ n*(bits n)^64 < d^2) = true
      from e)).2.2.not_ge zm
  rw [source,dif_neg hh]
  exact hn d hd he lo hi _

end FlatGraphs.Revised
end

/-! ## Closed low interval and the all-ratio estimate for the requested degree -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Strips Rect Filter Topology

open OrbitPlane (ThornerZaman)
set_option exponentiation.threshold 9000

variable {n d : ℕ}

theorem switch_high (hd : 2*d < n) (hn : 2 ≤ bits n)
    (hb : (bits n:ℝ)^64 < beta n d) : high n d := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [beta,lt_div_iff₀ hp,mul_comm] at hb
  exact decide_eq_true ⟨hd,hn,by exact_mod_cast hb⟩

lemma smaller {n d : ℕ} (h : 2*d < n) : small n d = d := min_eq_left (by omega)

lemma no_flip (f : Engine) (hd : d < n) (he : Even (n*d)) (h : 2*d < n) :
    radius (regular f hd he).graph d ≤ radius (source f hd he).oracle.graph d + 1 := by
  have h₁ := restore_bound f hd he
  have aux (k : ℕ) (hk : k = d) (h₀ : k < n) (ha : Even (n*k)) :
      radius (source f h₀ ha).oracle.graph k = radius (source f hd he).oracle.graph d := by
    subst k; rfl
  rw [aux _ (smaller h) _ _] at h₁
  exact h₁

lemma integer_penalty {x : ℝ} (hx : 1 ≤ x) : OrbitPlane.penalty x ≤ decay x := by
  have hp := zero_lt_one.trans_le hx
  apply (OrbitPlane.penalty_le_above x).trans
  rw [OrbitPlane.above]
  refine le_trans ?_ (inverse_le hx)
  rw [← one_div]
  exact div_le_div_of_nonneg_right (by linarith [Nat.ceil_lt_add_one hp.le]) hp.le

def C : ℝ := max (2*OrbitPlane.Cayley.coefficient) 10200
lemma C_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_right _ _)

theorem low_range (tz : ThornerZaman) :
    ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ) (hd : d < n) (he : Even (n*d)),
      2*d < n → 1/2 ≤ beta n d → beta n d ≤ (bits n:ℝ)^64 → ∀ f,
      radius (regular f hd he).graph d ≤
        (1+OrbitPlane.Cayley.coefficient*((bits n:ℝ)⁻¹ + OrbitPlane.penalty (beta n d))) *
          scale n d := by
  filter_upwards [uniform_low tz] with n hn
  intro d hd he h lo hi f
  exact (no_flip f hd he h).trans (hn _ hd he lo hi f)

theorem global_range (tz : ThornerZaman) :
    ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ) (hd : d < n) (he : Even (n*d)),
      2*d < n → 1 ≤ beta n d → ∀ f,
      radius (regular f hd he).graph d ≤ (1+C*decay (beta n d))*scale n d := by
  filter_upwards [low_range tz,uniform_binary,bits_grow.eventually (eventually_ge_atTop 2)]
    with n lo hi hn
  intro d hd he h hb f
  have hv := speed_nonneg (le_trans zero_le_one hb)
  rcases le_or_gt (beta n d) ((bits n:ℝ)^64) with hq|hq
  · refine (lo d hd he h (by linarith) hq f).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) (Real.sqrt_nonneg _))
    have ht : (1:ℝ) ≤ bits n := by exact_mod_cast (show 1 ≤ bits n by omega)
    have hl := (sixty_four ht).trans (monotone (zero_lt_one.trans_le hb) hq)
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hl (integer_penalty hb))
        OrbitPlane.Cayley.coefficient_pos.le
      _ = (2*OrbitPlane.Cayley.coefficient)*decay (beta n d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hv
  exact (no_flip f hd he h).trans ((hi d (switch_high h hn hq) hd he f).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hv) _) (Real.sqrt_nonneg _)))

end FlatGraphs.Revised
end

/-! ## A compact requested density forces the binary branch, independently of the prime input -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Strips Rect Filter Topology

open OrbitPlane (ThornerZaman)
set_option exponentiation.threshold 9000

variable {n d : ℕ} {δ : ℝ}

def bulk (δ : ℝ) := (δ/2)^2
def D (δ : ℝ) := 10200*decay (bulk δ)

theorem bulk_pos (ha : 0 < δ) : 0 < bulk δ := by unfold bulk; positivity
theorem D_pos (ha : 0 < δ) : 0 < D δ := mul_pos (by norm_num) (speed_pos (bulk_pos ha))

theorem dominates {a : ℝ} (ha : 0 < a) (e : ℕ) :
    ∀ᶠ n : ℕ in atTop, (bits n:ℝ)^e < a*n := by
  obtain ⟨b,hb⟩ := exists_nat_gt a⁻¹
  filter_upwards [bits_grow.eventually (fraction_room b e 2 (by decide)),
    bits_grow.eventually (eventually_gt_atTop 0)] with n hv hn
  have hq := hv.trans_lt (below_bits (Nat.div_lt_self hn (by decide : 1 < 2)))
  rw [← div_lt_iff₀' ha,div_eq_inv_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hb.le (by positivity)) (by exact_mod_cast hq)

theorem bulk_lower (hd : d < n) (ha : 0 < δ) (hz : 2 ≤ δ*n)
    (lo : δ ≤ density n d) (hi : density n d ≤ 1-δ) :
    bulk δ*n ≤ beta n (small n d) := by
  have hn := Nat.zero_lt_of_lt hd
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [density,le_div_iff₀ hp] at lo
  rw [density,div_le_iff₀ hp] at hi
  have hk : δ/2*n ≤ small n d := by
    rw [small,Nat.cast_min,le_min_iff]
    constructor
    · linarith
    rw [Nat.cast_sub (show d ≤ n-1 by omega),Nat.cast_sub (show 1 ≤ n by omega),Nat.cast_one]
    linarith
  rw [beta,le_div_iff₀ hp,bulk,mul_assoc,← sq,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hk 2

theorem compact_zone (ha : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ), d < n → δ ≤ density n d → density n d ≤ 1-δ →
      high n (small n d) ∧ bulk δ*n ≤ beta n (small n d) := by
  filter_upwards [dominates (bulk_pos ha) 64, bits_grow.eventually (eventually_ge_atTop 2),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/δ))]
    with n hN hn hb
  intro d hd lo hi
  have hk := bulk_lower hd ha ((div_le_iff₀' ha).mp hb) lo hi
  exact ⟨switch_high (by unfold small;omega) hn (hN.trans_le hk),hk⟩

theorem dense_range (ha : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ) (hd : d < n) (he : Even (n*d)),
      δ ≤ density n d → density n d ≤ 1-δ → ∀ f,
      radius (regular f hd he).graph d ≤ (1+D δ*decay n)*scale n d := by
  filter_upwards [uniform_binary,compact_zone ha] with n hn hb
  intro d hd he lo hi f
  obtain ⟨hz,hm⟩ := hb d hd lo hi
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hd
  have hq : decay (beta n (small n d)) ≤ decay (bulk δ)*decay n := by
    rw [show decay (bulk δ)*decay n = decay (bulk δ*n) from
      (Real.mul_rpow (bulk_pos ha).le hp.le).symm]
    exact monotone (mul_pos (bulk_pos ha) hp) hm
  refine (restore_bound f hd he).trans
    ((hn _ hz (small_lt hd) (small_even hd he) f).trans ?_)
  rw [D,mul_assoc]
  exact mul_le_mul (add_le_add_right (mul_le_mul_of_nonneg_left hq (by norm_num)) _)
    (small_scale hd) (Real.sqrt_nonneg _)
    (by have := speed_pos (bulk_pos ha); have := speed_pos hp; positivity)

end FlatGraphs.Revised
end

/-! ## Absorption of all exceptional orders and parameter-free bounds on the centered spectrum -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Strips Rect Filter Topology

open OrbitPlane (ThornerZaman)
set_option exponentiation.threshold 9000

open Finset
open scoped Matrix.Norms.L2Operator

variable {n d : ℕ}

lemma crude (hd : d < n) (G : Regular n d) :
    radius G.graph d ≤ n*scale n d := by
  have hn := Nat.zero_lt_of_lt hd
  letI : NeZero n := ⟨hn.ne'⟩
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 ≤ scale n d := Real.sqrt_nonneg _
  have he := square_sum G.regular
  rw [Fintype.card_fin,← scale_sq hd] at he
  rw [radius,norm_spectral (centered_hermitian G.graph d),
    pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow]
  have hu := single_le_sum (s:=univ) (f:=fun i => eig G.graph d i ^ 2)
    (fun i _ => sq_nonneg _) (mem_univ i)
  exact hu.trans (he.trans_le (mul_le_mul_of_nonneg_right
    (by nlinarith : (n:ℝ) ≤ (n:ℝ)^2) (sq_nonneg _)))

theorem singleton (f : Engine) (hd : 0 < 1) (he : Even (1*0)) :
    radius (regular f hd he).graph 0 = 0 := by
  refine le_antisymm ?_ (show 0 ≤ radius (regular f hd he).graph 0 from norm_nonneg _)
  simpa [scale,density] using crude hd (regular f hd he)

def Bounds (condition : ℕ → ℕ → Prop) (rate : ℕ → ℕ → ℝ) :=
  ∃ K : ℝ, 0 < K ∧ ∀ (n d : ℕ) (hd : d < n) (he : Even (n*d)), condition n d →
    ∀ f, radius (regular f hd he).graph d ≤ (1+K*rate n d)*scale n d

theorem absorb {condition : ℕ → ℕ → Prop} {rate : ℕ → ℕ → ℝ} {K : ℝ}
    (hk : 0 < K)
    (hr : ∀ (n d : ℕ), d < n → condition n d → (n:ℝ)⁻¹ ≤ rate n d)
    (h : ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ) (hd : d < n) (he : Even (n*d)), condition n d →
      ∀ f, radius (regular f hd he).graph d ≤ (1+K*rate n d)*scale n d) :
    Bounds condition rate := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine ⟨K+M^2,by positivity,fun n d hd he hc f => ?_⟩
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hd
  have ht := hr n d hd hc
  have hp : 0 ≤ rate n d := le_trans (by positivity) ht
  have hs : 0 ≤ scale n d := Real.sqrt_nonneg _
  rcases le_total M n with ha|ha
  · exact (hM n ha _ hd he hc f).trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (sq_nonneg _)) hp) _) hs)
  refine (crude hd _).trans (mul_le_mul_of_nonneg_right ?_ hs)
  have hh : (n:ℝ)^2 ≤ K+M^2 := le_trans
    (pow_le_pow_left₀ hn.le (by exact_mod_cast ha) 2) (le_add_of_nonneg_left hk.le)
  have hw := mul_le_mul hh ht (by positivity) (by positivity)
  rw [sq,mul_assoc,mul_inv_cancel₀ hn.ne',mul_one] at hw
  linarith

end FlatGraphs.Revised
end

/-! ## Theorem 1. Exact output and rates at every admissible order -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Strips Rect Filter Topology

open OrbitPlane (ThornerZaman)
set_option exponentiation.threshold 9000

def compact (δ : ℝ) (n d : ℕ) := δ ≤ density n d ∧ density n d ≤ 1-δ
def globalBand (n d : ℕ) := 2*d < n ∧ 1 ≤ beta n d
def lowBand (n d : ℕ) := 2*d < n ∧ 1/2 ≤ beta n d ∧ beta n d ≤ (bits n:ℝ)^64
def lowRate (n d : ℕ) := (bits n:ℝ)⁻¹ + OrbitPlane.penalty (beta n d)

theorem theorem1_dense {δ : ℝ} (ha : 0 < δ) :
    Bounds (compact δ) (fun n _ => decay n) := by
  apply absorb (D_pos ha)
  · exact fun n d hd _ => inverse_le (by exact_mod_cast Nat.zero_lt_of_lt hd)
  filter_upwards [dense_range ha] with n hn
  exact fun d hd he hc => hn d hd he hc.1 hc.2

theorem theorem1_global (tz : ThornerZaman) :
    Bounds globalBand (fun n d => decay (beta n d)) := by
  apply absorb C_pos
  · intro n d hd hc
    have hn := Nat.zero_lt_of_lt hd
    have hp : (0:ℝ) < n := by positivity
    have hu : beta n d ≤ n := by
      rw [beta,div_le_iff₀ hp,← sq]
      exact_mod_cast Nat.pow_le_pow_left hd.le 2
    exact (inv_le_inv₀ hp (zero_lt_one.trans_le hc.2)).mpr hu |>.trans (inverse_le hc.2)
  filter_upwards [global_range tz] with n hn
  exact fun d hd he hc => hn d hd he hc.1 hc.2

theorem theorem1_low (tz : ThornerZaman) : Bounds lowBand lowRate := by
  apply absorb OrbitPlane.Cayley.coefficient_pos
  · intro n d hd hc
    have hn := Nat.zero_lt_of_lt hd
    have hb := ((OrbitPlane.between hd 64).mp hc.2).1
    have hu : bits n ≤ n := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have hp : 0 < bits n := Nat.clog_pos (by decide) (by
      by_contra! h
      have : d = 0 := by omega
      simp [this] at hb
      omega)
    have ht : 0 < beta n d := lt_of_lt_of_le (by norm_num) hc.2.1
    exact le_add_of_le_of_nonneg
      ((inv_le_inv₀ (by positivity) (by positivity)).mpr (by exact_mod_cast hu))
      (OrbitPlane.nonnegative ht)
  filter_upwards [low_range tz] with n hn
  exact fun d hd he hc => hn d hd he hc.1 hc.2.1 hc.2.2

/-- The charge counts the specific expensive loops. The remaining standard
arithmetic costs are discussed separately in the accompanying documentation. -/
theorem theorem1 (tz : ThornerZaman) :
    Nonempty Engine ∧
    (∀ δ : ℝ, 0 < δ → Bounds (compact δ) (fun n _ => decay n)) ∧
    Bounds globalBand (fun n d => decay (beta n d)) ∧ Bounds lowBand lowRate ∧
    ∃ k : ℕ, ∀ (f : Engine) {n d} (hd : d < n) (he : Even (n*d)),
      let r := reader f hd he
      Local f hd he ∧ r.Paths n ∧
      (∀ q, r.cold [q] ≤ (bits n+2)^k) ∧
      (∀ (v : Fin n) (i : Fin d), r.cold (lookups r.ask v i) ≤ (bits n+2)^k) ∧
      r.allRows n d ≤ n*(1+d)*(bits n+2)^k :=
  ⟨engine_exists,fun _ => theorem1_dense,theorem1_global tz,theorem1_low tz,cold_queries tz⟩

end FlatGraphs.Revised
end

/-! ## The high and compact query charges do not use the prime input -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Strips Rect Filter Topology

open OrbitPlane (ThornerZaman)
set_option exponentiation.threshold 9000

/-- Charges include the fallback after a failed high test. -/
theorem high_queries :
    ∃ k : ℕ, ∀ (f : Engine) {n d : ℕ} (hd : d < n) (he : Even (n*d)),
      high n (small n d) →
      let r := reader f hd he
      (∀ q, r.cold [q] ≤ (bits n+2)^k) ∧
      (∀ (v : Fin n) (i : Fin d), r.cold (lookups r.ask v i) ≤ (bits n+2)^k) ∧
      r.allRows n d ≤ n*(1+d)*(bits n+2)^k := by
  obtain ⟨k,hk⟩ := PowerBound.strips
  refine ⟨k+1,?_⟩
  intro f n d hd he hh r
  have hp : r.Bound n ((bits n+2)^k) := by
    unfold r reader route
    rw [dif_pos hh]
    exact (large_direct (i:=params n (small n d) hh) (small_even hd he)
      d f (small_lt hd)).2.2.extend (hk _)
  exact ⟨fun _ => r.cold_le hp (by simp),fun v i => r.cold_le hp (lookups_le _ v i),
    r.rows_le hp _⟩

theorem dense_queries :
    ∃ k : ℕ, ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      ∀ (d : ℕ) (hd : d < n) (he : Even (n*d)), compact δ n d → ∀ f,
      let r := reader f hd he
      Local f hd he ∧
      (∀ q, r.cold [q] ≤ (bits n+2)^k) ∧
      (∀ (v : Fin n) (i : Fin d), r.cold (lookups r.ask v i) ≤ (bits n+2)^k) ∧
      r.allRows n d ≤ n*(1+d)*(bits n+2)^k ∧
      radius (regular f hd he).graph d ≤ (1+D δ*decay n)*scale n d := by
  obtain ⟨k,hk⟩ := high_queries
  refine ⟨k,fun δ ha => ?_⟩
  filter_upwards [compact_zone ha,dense_range ha] with n hn hm
  intro d hd he h f
  obtain ⟨ha,hb,hc⟩ := hk f hd he (hn d hd h.1 h.2).1
  exact ⟨local_graph f hd he,ha,hb,hc,hm d hd he h.1 h.2 f⟩

end FlatGraphs.Revised
end
