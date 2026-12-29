import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Modes
import Papers.SpectrallyFlatRegularGraphs.Revised.Construction
import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Windows

/-! ## The precise two-sided inequalities for every real moment, in both directions -/
noncomputable section
namespace FlatGraphs.Revised
open Finset Filter Topology

namespace Normalized
variable {n d : ℕ} (G : Regular n d) {u ε : ℝ}

def a (n : ℕ) : ℝ := n/((n:ℝ)-1)

lemma one_a (hn : 1 < n) : 1 ≤ a n := by
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  rw [a,le_div_iff₀ (by linarith)]
  linarith

private lemma square_power (i : Fin n) :
    (x G i ^ 2) ^ (u/2) = x G i ^ u := by
  rw [← Real.rpow_natCast_mul (nonneg G i),show (↑(2:ℕ):ℝ)*(u/2) = u by push_cast;ring]

theorem jensen (hn : 1 < n) (hd : d < n) (hs : 0 < scale n d) (hu : 0 < u) :
    (2 ≤ u → (a n)^(u/2-1) ≤ G.momentRatio u) ∧
    (u ≤ 2 → G.momentRatio u ≤ (a n)^(u/2-1)) := by
  letI : NeZero n := ⟨by omega⟩
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  have hm : 0 < (n:ℝ)-1 := by linarith
  have ha := zero_lt_one.trans_le (one_a hn)
  obtain ⟨j,hj⟩ := eig_zero G.regular
  have hz : x G j = 0 := by rw [x,hj,abs_zero,zero_div]
  let s := univ.erase j
  let w := fun _ : Fin n => ((n:ℝ)-1)⁻¹
  let y := fun i => x G i ^ 2
  have h0 (i) (_ : i ∈ s) : 0 ≤ w i := inv_nonneg.mpr hm.le
  have h1 : ∑ i ∈ s, w i = 1 := by
    simp only [w,s,sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_sub hn.le,Nat.cast_one,mul_inv_cancel₀ hm.ne']
  have h2 (i) (_ : i ∈ s) : y i ∈ Set.Ici 0 := Set.mem_Ici.mpr (sq_nonneg (x G i))
  have h3 : ∑ i ∈ s, w i • y i = a n := by
    simp only [s,w,y,smul_eq_mul,← mul_sum,sum_erase_eq_sub (mem_univ _),
      total G hd hs,hz,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,a,div_eq_inv_mul]
  have h4 : ∑ i ∈ s, w i • ((y i)^(u/2)) = G.momentRatio u * a n := by
    simp only [s,w,y,square_power,smul_eq_mul,← mul_sum,sum_erase_eq_sub (mem_univ _),
      hz,Real.zero_rpow hu.ne',mul_zero,sub_zero,sum G hs,a]
    field_simp
  rw [Real.rpow_sub_one ha.ne']
  constructor
  · intro h
    have hf := (convexOn_rpow (show 1 ≤ u/2 by linarith)).map_sum_le h0 h1 h2
    rw [h3,h4] at hf
    exact (div_le_iff₀ ha).mpr hf
  intro h
  have hf := (Real.concaveOn_rpow (by positivity : 0 ≤ u/2) (by linarith)).le_map_sum h0 h1 h2
  rw [h3,h4] at hf
  exact (le_div_iff₀ ha).mpr hf

theorem bounds (hn : 1 < n) (hd : d < n) (hs : 0 < scale n d)
    (hg : radius G.graph d ≤ (1+ε)*scale n d) (hu : 0 < u) :
    (2 ≤ u → (a n)^(u/2-1) ≤ G.momentRatio u ∧ G.momentRatio u ≤ (1+ε)^(u-2)) ∧
    (u ≤ 2 → (1+ε)^(u-2) ≤ G.momentRatio u ∧ G.momentRatio u ≤ (a n)^(u/2-1)) :=
  ⟨fun h => ⟨(jensen G hn hd hs hu).1 h,(cap G hd hs hg hu).1 h⟩,
    fun h => ⟨(cap G hd hs hg hu).2 h,(jensen G hn hd hs hu).2 h⟩⟩
end Normalized

end FlatGraphs.Revised
end

/-! ## Linear error control for fixed positive or negative exponents -/
noncomputable section
namespace FlatGraphs.Revised
open Finset Filter Topology

open Real
lemma exp_shift {x y : ℝ} (hh : |x| ≤ y) : |exp x-1| ≤ exp y * y := by
  have hy := (abs_nonneg x).trans hh
  have he : 1 ≤ exp y := one_le_exp_iff.mpr hy
  rw [abs_le] at hh ⊢
  constructor
  · have := le_mul_of_one_le_left hy he
    linarith [add_one_le_exp x]
  have h : (-y + 1) * exp y ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right (add_one_le_exp (-y)) (exp_pos y).le
    rw [← exp_add,neg_add_cancel,exp_zero] at hm
    exact hm
  linarith [exp_le_exp.mpr hh.2]

def slope (K r : ℝ) := exp (K*|r|) * (K*|r|)

lemma slope_nonneg {K : ℝ} (hK : 0 ≤ K) (r : ℝ) : 0 ≤ slope K r := by
  unfold slope; positivity

theorem power_loss {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) (hx' : x ≤ 1) (r : ℝ) :
    |(1+K*x)^r - 1| ≤ slope K r * x := by
  have hp : 0 < 1+K*x := by positivity
  have hn : 0 ≤ log (1+K*x) := log_nonneg (le_add_of_nonneg_right (by positivity))
  have he : |log (1+K*x)*r| ≤ K * |r| * x := by
    rw [abs_mul,abs_of_nonneg hn,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos hp]) (abs_nonneg _)
  rw [Real.rpow_def_of_pos hp]
  apply (exp_shift he).trans
  rw [slope,mul_assoc (exp _) (K * |r|) x]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_of_le_one_right (by positivity : 0 ≤ K * |r|) hx')) (by positivity)

end FlatGraphs.Revised
end

/-! ## Fixed real orders with the paper's power error, and the two labelled cycle ratios -/
noncomputable section
namespace FlatGraphs.Revised
open Finset Filter Topology

variable {n d : ℕ} {δ : ℝ}

lemma compact_pos (ha : 0 < δ) (hc : compact δ n d) : 0 < d :=
  Nat.pos_of_ne_zero (fun e => by
    have ht := ha.trans_le hc.1
    simp [density,e] at ht)

lemma moment_error (G : Regular n d) (hd : d < n) (hp : 0 < d)
    {u K : ℝ} (hu : 0 < u) (hK : 0 ≤ K)
    (hg : radius G.graph d ≤ (1+K*decay n)*scale n d) :
    |G.momentRatio u-1| ≤ slope K (u-2)*decay n := by
  have hn : 1 < n := by omega
  have ht := Normalized.bounds G hn hd (Window.positive hd hp) hg hu
  have hv := power_loss hK (speed_nonneg (Nat.cast_nonneg n))
    (at_most (by exact_mod_cast Nat.zero_lt_of_lt hd)) (u-2)
  have hs := Normalized.one_a hn
  rcases le_total 2 u with h|h
  · obtain ⟨hl,hr⟩ := ht.1 h
    have h₁ := (Real.one_le_rpow hs (by linarith : 0 ≤ u/2-1)).trans hl
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact (sub_le_sub hr (le_refl 1)).trans ((le_abs_self _).trans hv)
  obtain ⟨hl,hr⟩ := ht.2 h
  have h₁ := hr.trans (Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith))
  rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
  exact (neg_le_neg (sub_le_sub hl (le_refl 1))).trans ((neg_le_abs _).trans hv)

theorem moment_rate (ha : 0 < δ) {u : ℝ} (hu : 0 < u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n d : ℕ) (hd : d < n) (he : Even (n*d)), compact δ n d →
      ∀ f, |(regular f hd he).momentRatio u-1| ≤ B*decay n := by
  obtain ⟨K,hK,h⟩ := theorem1_dense ha
  exact ⟨_,slope_nonneg hK.le (u-2),fun n d hd he hc f =>
    moment_error _ hd (compact_pos ha hc) hu hK.le (h n d hd he hc f)⟩

theorem cycle_rate (ha : 0 < δ) {k : ℕ} (hk : 2 ≤ k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n d : ℕ) (hd : d < n) (he : Even (n*d)), compact δ n d →
      ∀ f, |Window.minRatio n d k-1| ≤ B*decay n ∧
        |(regular f hd he).excessRatio k-1| ≤ B*decay n := by
  obtain ⟨B,hB,ht⟩ := moment_rate ha (by positivity : (0:ℝ) < ((2*k:ℕ):ℝ))
  refine ⟨B,hB,fun n d hd he hc f => ?_⟩
  letI : NeZero n := ⟨by omega⟩
  have hm := ht n d hd he hc f
  have hp := Window.positive hd (compact_pos ha hc)
  have hz : 0 < k := by omega
  rw [← (regular f hd he).excessRatio_eq hz] at hm
  obtain ⟨hl,hr⟩ := Window.lower (regular f hd he) hd hp hz
  refine ⟨?_,hm⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  exact (sub_le_sub hr (le_refl 1)).trans ((le_abs_self _).trans hm)

end FlatGraphs.Revised
end

/-! ## Cost of a single constant mode and of a linear number of edge edits -/
noncomputable section
namespace FlatGraphs.Revised
open Finset Filter Topology

variable {n d m : ℕ} {δ : ℝ}

lemma scale_room {p : ℝ} (ha : 0 < δ) (lo : δ ≤ p) (hi : p ≤ 1-δ) :
    δ * Real.sqrt n ≤ Real.sqrt ((n:ℝ)*p*(1-p)) := by
  rw [mul_assoc,Real.sqrt_mul (Nat.cast_nonneg _),mul_comm δ]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul lo (by linarith) ha.le (ha.le.trans lo)

theorem linear_error {s : ℝ} (hn : 0 < n) (ha : 0 < δ)
    (hs : δ*Real.sqrt n ≤ s) :
    (n:ℝ) ≤ δ⁻¹ * decay n * (n*s) := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx := speed_nonneg (Nat.cast_nonneg n)
  have hy : (n:ℝ)^κ ≤ Real.sqrt n := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hp κ_small
  have hh := (mul_le_mul_of_nonneg_left hy ha.le).trans hs
  have ht : δ⁻¹ * decay n * (n*(δ*(n:ℝ)^κ)) = n := by
    rw [inverse (Nat.cast_nonneg n)]
    field_simp
  exact le_trans (le_of_eq ht.symm)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (by positivity)) (by positivity))

lemma regular_majorant (ha : 0 < δ) (hd : d < n) (hc : compact δ n d) (G : Regular n d) :
    G.energyRatio ≤ 1+δ⁻¹*decay n := by
  have hn := Nat.zero_lt_of_lt hd
  have hs := Window.positive hd (compact_pos ha hc)
  have hu : δ*Real.sqrt n ≤ scale n d := scale_room ha hc.1 hc.2
  rw [Regular.energyRatio,div_le_iff₀ (by positivity)]
  linarith only [G.energy_le hd,linear_error hn ha hu]

lemma energy_above (G : Regular n d) (hd : d < n) : G.momentRatio 1 ≤ G.energyRatio := by
  letI : NeZero n := ⟨by omega⟩
  rw [Regular.momentRatio,Real.rpow_one,Regular.energyRatio,Modes.energy_eq G]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))

def Maximizes (G : Regular n d) := ∀ F : Regular n d, graphEnergy F.graph ≤ graphEnergy G.graph

theorem maximum_regular (G : Regular n d) : ∃ H : Regular n d, Maximizes H := by
  letI := Fintype.ofFinite (Regular n d)
  obtain ⟨H,_,h⟩ := exists_max_image univ (fun F : Regular n d => graphEnergy F.graph)
    ⟨G,mem_univ _⟩
  exact ⟨H,fun F => h F (mem_univ _)⟩

theorem regular_energy (ha : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n d : ℕ) (hd : d < n) (he : Even (n*d)), compact δ n d →
      (∀ f, |(regular f hd he).energyRatio - 1| ≤ B*decay n) ∧
      ∃ H : Regular n d, Maximizes H ∧ |H.energyRatio - 1| ≤ B*decay n := by
  obtain ⟨B,hB,hm⟩ := moment_rate ha zero_lt_one
  refine ⟨B+δ⁻¹,by positivity,fun n d hd he hc => ?_⟩
  have hv := speed_nonneg (Nat.cast_nonneg n)
  have h₀ := mul_nonneg (inv_nonneg.mpr ha.le) hv
  have h₁ := mul_nonneg hB hv
  have fit (G F : Regular n d) (hl : |G.momentRatio 1-1| ≤ B*decay n)
      (hu : graphEnergy G.graph ≤ graphEnergy F.graph) :
      |F.energyRatio-1| ≤ (B+δ⁻¹)*decay n := by
    have hq : G.energyRatio ≤ F.energyRatio :=
      div_le_div_of_nonneg_right hu (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    rw [abs_le] at hl ⊢
    constructor <;> linarith only [hl.1,energy_above G hd,hq,regular_majorant ha hd hc F,h₀,h₁]
  refine ⟨fun f => fit _ _ (hm n d hd he hc f) le_rfl,?_⟩
  obtain ⟨f⟩ := Strips.engine_exists
  obtain ⟨G,hg⟩ := maximum_regular (regular f hd he)
  exact ⟨G,hg,fit _ G (hm n d hd he hc f) (hg _)⟩

end FlatGraphs.Revised
end
