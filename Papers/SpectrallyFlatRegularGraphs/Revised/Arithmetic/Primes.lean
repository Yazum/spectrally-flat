import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! ## Explicit short-interval input for the residue one -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Real Filter Topology

/-- The non-modulus part of the denominator in Thorner–Zaman v2,
Theorem 1.1. Both logarithms of logarithms are real logarithms. -/
def remainder (X h : ℝ) :=
  (log (X/h))^((2:ℝ)/3) * (max 0 (log (log (X/h))))^((1:ℝ)/3) +
  (log X)^((2:ℝ)/5) * (log (log X))^((1:ℝ)/5)

def progression (q : ℕ) (X h : ℝ) :=
  (Finset.range (⌊X⌋₊ + 1)).filter fun (p : ℕ) =>
    p.Prime ∧ X-h < (p:ℝ) ∧ p % q = 1

def weight (q : ℕ) (X h : ℝ) :=
  ∑ p ∈ progression q X h, log p

/-- A restricted consequence of Theorem 1.1 with (1.7)–(1.8),
arXiv:2108.10878v2, pp. 1–2. We fix ε = 1/100 and residue 1.
The existential main term is λh/φ(q) there. We use the larger possible
θ for the domain and the smaller one for the lower bound. -/
def ThornerZaman : Prop :=
  ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (X h : ℝ) (q : ℕ) (u v : ℝ),
      X₀ ≤ X → 2 ≤ q → 4 ≤ h → h ≤ X →
      0 < u → 0 < v → u + 3/2 * v ≤ 1 - 32/37 - 1/100 →
      X^(1-u) ≤ h → (q:ℝ) ≤ X^v →
      ∃ main : ℝ, X^((7:ℝ)/12 + 1/100) ≤ main ∧
        |weight q X h - main| ≤
          main * (C * exp (-(c * log X) / (log q + remainder X h)))

/-- The short-interval consequence derived from the prime estimate. -/
def Supply : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x : ℝ in atTop,
    ∀ k : ℕ, 1 ≤ k → (k:ℝ) ≤ x^δ →
      ∃ p : ℕ, p.Prime ∧ k ∣ p - 1 ∧ x < p ∧ (p:ℝ) ≤ x + x^((9:ℝ)/10)

theorem prime_of_weight {q k : ℕ} {X h : ℝ} (hk : k ∣ q)
    (hw : 0 < weight q X h) :
    ∃ p : ℕ, p.Prime ∧ k ∣ p - 1 ∧ X-h < p ∧ (p:ℝ) ≤ X := by
  have ht : (progression q X h).Nonempty := by
    by_contra he
    rw [weight,Finset.not_nonempty_iff_eq_empty.mp he,Finset.sum_empty] at hw
    exact lt_irrefl _ hw
  obtain ⟨p,hp⟩ := ht
  rw [progression,Finset.mem_filter,Finset.mem_range] at hp
  obtain ⟨ht,ha,hb,hc⟩ := hp
  have he := Nat.mod_add_div p q
  rw [hc] at he
  refine ⟨p,ha,hk.trans ⟨p/q,by omega⟩,hb,?_⟩
  have : 0 < ⌊X⌋₊ := by have := ha.pos;omega
  exact (Nat.cast_le.mpr (Nat.le_of_lt_succ ht)).trans (Nat.floor_le
    (Nat.floor_pos.mp this |>.trans' (by norm_num : (0:ℝ) ≤ 1)))

end FlatGraphs.OrbitPlane
end

/-! ## Uniform control of both logarithmic terms in Thorner–Zaman (1.4) -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Real Filter Topology

lemma control_logs {X h : ℝ} (hx : 1 ≤ log X) (hh : 4 ≤ h) (hl : h ≤ X)
    (hs : log (log X) ≤ (log X)^((1:ℝ)/2)) :
    0 ≤ remainder X h ∧ remainder X h ≤ 2 * (log X)^((5:ℝ)/6) := by
  have hp : 0 < h := by linarith
  have hX : 0 < X := hp.trans_le hl
  have ha : 1 ≤ X/h := (one_le_div hp).mpr hl
  have hb : X/h ≤ X := div_le_self hX.le (by linarith)
  have hc : 0 ≤ log (X/h) := log_nonneg ha
  have he : log (X/h) ≤ log X := log_le_log (by linarith) hb
  have hx' : 0 < log X := by linarith
  have hu : 0 ≤ log (log X) := log_nonneg hx
  have ht : max 0 (log (log (X/h))) ≤ log (log X) := by
    rcases hc.eq_or_lt with hz|hz
    · rw [← hz,log_zero,max_self]; exact hu
    exact max_le hu (log_le_log hz he)
  constructor
  · unfold remainder; positivity
  rw [remainder,two_mul]
  apply add_le_add
  · calc
      _ ≤ (log X)^((2:ℝ)/3) * ((log X)^((1:ℝ)/2))^((1:ℝ)/3) :=
        mul_le_mul (rpow_le_rpow hc he (by norm_num))
          (rpow_le_rpow (le_max_left _ _) (ht.trans hs) (by norm_num))
          (by positivity) (by positivity)
      _ = _ := by
        rw [← rpow_mul hx'.le,← rpow_add hx']
        norm_num
  · calc
      _ ≤ (log X)^((2:ℝ)/5) * ((log X)^((1:ℝ)/2))^((1:ℝ)/5) :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow hu hs (by norm_num)) (by positivity)
      _ ≤ _ := by
        rw [← rpow_mul hx'.le,← rpow_add hx']
        exact rpow_le_rpow_of_exponent_le hx (by norm_num)

lemma remainder_small {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ h : ℝ, 4 ≤ h → h ≤ X →
      0 ≤ remainder X h ∧ remainder X h ≤ δ * log X := by
  have hs := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound one_pos
  have ht := tendsto_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually hs,tendsto_log_atTop.eventually
      (ht.eventually (eventually_ge_atTop (2/δ)))] with X hx hs' ht' h hh hl
  have hx' : 0 < log X := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,abs_of_nonneg (log_nonneg hx),
    abs_of_nonneg (by positivity : 0 ≤ (log X)^((1:ℝ)/2))] at hs'
  obtain ⟨hp,hb⟩ := control_logs hx hh hl hs'
  refine ⟨hp,hb.trans ?_⟩
  have hg : (2:ℝ) ≤ δ * (log X)^((1:ℝ)/6) := (div_le_iff₀' hd).mp ht'
  calc
    _ ≤ δ * (log X)^((1:ℝ)/6) * (log X)^((5:ℝ)/6) :=
      mul_le_mul_of_nonneg_right hg (by positivity)
    _ = _ := by
      rw [mul_assoc,← rpow_add hx']; norm_num

/-- A fixed small exponent suffices. No decay in X at a fixed power
of X for the modulus is asserted here. -/
lemma pick_delta {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/200 ∧ C * exp (-(c/(2*δ))) < 1/2 := by
  let y := max 1 (log (2*C)+1)
  have hy : 0 < y := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hz : log (2*C) < y := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  let δ := min (1/200) (c/(2*y))
  have hd : 0 < δ := by unfold δ; positivity
  have hg := (le_div_iff₀ (by positivity : 0 < 2*y)).mp (show δ ≤ c/(2*y) from min_le_right _ _)
  have hu : y ≤ c/(2*δ) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have he := (log_lt_iff_lt_exp (by positivity : 0 < 2*C)).mp (hz.trans_le hu)
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  rw [exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  linarith

end FlatGraphs.OrbitPlane
end

/-! ## The x to x + x^(9/10) prime interval. The search never uses δ -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Real Filter Topology

lemma interval_power {x : ℝ} (hx : 1 ≤ x) (h : 2 ≤ x^((1:ℝ)/1000)) :
    (x + x^((9:ℝ)/10))^(1-(101:ℝ)/1000) ≤ x^((9:ℝ)/10) := by
  have hp : 0 < x := by linarith
  have ht : x^((9:ℝ)/10) ≤ x := by
    simpa using rpow_le_rpow_of_exponent_le hx (show (9:ℝ)/10 ≤ 1 by norm_num)
  calc
    _ ≤ (2*x)^(1-(101:ℝ)/1000) :=
      rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    _ ≤ x^((1:ℝ)/1000) * x^(1-(101:ℝ)/1000) := by
      rw [mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ h) (by positivity)
      simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (show (1:ℝ)-101/1000 ≤ 1 by norm_num)
    _ = _ := by rw [← rpow_add hp]; norm_num

lemma relative_small {X h δ c C : ℝ} {q : ℕ} (hd : 0 < δ)
    (hc : 0 < c) (hC : 0 < C) (hδ : C * exp (-(c/(2*δ))) < 1/2)
    (hX : 1 < X) (hq : 2 ≤ q) (hv : (q:ℝ) ≤ X^δ)
    (hr : 0 ≤ remainder X h ∧ remainder X h ≤ δ * log X) :
    C * exp (-(c * log X) / (log q + remainder X h)) < 1/2 := by
  have h₁ : (1:ℝ) < q := by exact_mod_cast hq
  have h₂ : 0 < log q + remainder X h := add_pos_of_pos_of_nonneg (log_pos h₁) hr.1
  have h₃ := log_le_log (by linarith : (0:ℝ) < q) hv
  rw [log_rpow (by linarith)] at h₃
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hC.le) hδ
  rw [neg_div,neg_le_neg_iff,div_le_div_iff₀ (by positivity) h₂]
  apply le_trans (mul_le_mul_of_nonneg_left (show log (q:ℝ) + remainder X h ≤
    2*δ*log X by linarith [hr.2]) hc.le)
  exact le_of_eq (by ring)

theorem ThornerZaman.supply (H : ThornerZaman) : Supply := by
  obtain ⟨c,C,X₀,hc,hC,H⟩ := H
  obtain ⟨δ,hd,hδ,he⟩ := pick_delta hc hC
  refine ⟨δ,hd,?_⟩
  have hg : Tendsto (fun x : ℝ => x+x^((9:ℝ)/10)) atTop atTop :=
    tendsto_atTop_mono' _ (by filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; exact le_add_of_nonneg_right (by positivity)) tendsto_id
  filter_upwards [eventually_gt_atTop (1:ℝ),hg.eventually (eventually_ge_atTop X₀),
    hg.eventually (remainder_small hd),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).eventually (eventually_ge_atTop 4),
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/1000)).eventually (eventually_ge_atTop 2)]
    with x hx h₀ hr hh ht hi k hk hv
  let h := x^((9:ℝ)/10)
  let X := x + h
  let q := max 2 k
  have hp : 0 < x := by linarith
  have hq : 2 ≤ q := le_max_left _ _
  have hq' : k ∣ q := by
    rcases le_total 2 k with h'|h'
    · rw [show q = k from max_eq_right h']
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl <;> decide
  have hl : h ≤ X := le_add_of_nonneg_left hp.le
  have ha : x ≤ X := le_add_of_nonneg_right (by unfold h; positivity)
  have hb : (q:ℝ) ≤ X^δ := by
    rw [show q = max 2 k from rfl,Nat.cast_max,Nat.cast_ofNat]
    exact (max_le ht hv).trans (rpow_le_rpow hp.le ha hd.le)
  obtain ⟨m,hm,hw⟩ := H X h q (101/1000) δ h₀ hq hh hl (by norm_num) hd
    (by linarith) (interval_power hx.le hi) hb
  have hX := hx.trans_le ha
  have hm' : 0 < m := lt_of_lt_of_le (Real.rpow_pos_of_pos (one_pos.trans hX) _) hm
  have he' := relative_small hd hc hC he hX hq hb (hr h hh hl)
  have hw' : 0 < weight q X h := by
    have h₁ := (abs_le.mp hw).1
    nlinarith [mul_lt_mul_of_pos_left he' hm']
  obtain ⟨p,hp',hk',hy,hu⟩ := prime_of_weight hq' hw'
  exact ⟨p,hp',hk',by simpa [X] using hy,hu⟩

end FlatGraphs.OrbitPlane
end
