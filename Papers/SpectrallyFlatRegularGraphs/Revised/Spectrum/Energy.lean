import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Extrema
import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Moments

/-! ## The edge-density regime, its rounding and the two square root scales -/
noncomputable section
namespace FlatGraphs.Revised
open Finset Filter Topology

variable {δ : ℝ} {n d m : ℕ}
def edgeBand (δ : ℝ) (n m : ℕ) := δ ≤ edgeDensity n m ∧ edgeDensity n m ≤ 1-δ

theorem attainable (hn : 0 < n) (ha : 2 ≤ δ*n) (hm : edgeBand δ n m) :
    n ≤ 2*m ∧ m ≤ n.choose 2 := by
  have hp : (0:ℝ) < n := by positivity
  have hlo := (le_div_iff₀ (sq_pos_of_pos hp)).mp hm.1
  have hhi := (div_le_iff₀ (sq_pos_of_pos hp)).mp hm.2
  have hv := mul_le_mul_of_nonneg_right ha hp.le
  have hu : (2:ℝ)*m ≤ n*((n:ℝ)-1) := by linarith
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub hn] at hu
  have he : 2*m ≤ n*(n-1) := by exact_mod_cast hu
  constructor
  · exact_mod_cast (show (n:ℝ) ≤ 2*m by linarith)
  rw [Nat.choose_two_right];omega

theorem Nearest.inside (h : Nearest n m d) (ha : 2 ≤ δ*n) (hm : edgeBand δ n m) :
    compact (δ/2) n d := by
  have hn := Nat.zero_lt_of_lt h.1
  have ht : 1/(n:ℝ) ≤ δ/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he := abs_le.mp h.close
  constructor <;> linarith [hm.1,hm.2]

theorem Nearest.scale_closeness (h : Nearest n m d) (hδ : 0 < δ) (ha : 2 ≤ δ*n)
    (hm : edgeBand δ n m) : |scale n d-edgeScale n m| ≤ 2 := by
  have hn := Nat.zero_lt_of_lt h.1
  obtain ⟨hp,hp'⟩ := h.inside ha hm
  have hq := abs_le.mp h.close
  have hw : 1/(n:ℝ) ≤ 2/n := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  rcases le_total (density n d) (edgeDensity n m) with hl|hl
  · exact scale_distance hn (by linarith) (by linarith [hm.2]) hl (by linarith)
  rw [abs_sub_comm]
  exact scale_distance hn (by linarith [hm.1]) (by linarith) hl (by linarith)

lemma exact_normalization (n m : ℕ) :
    n * edgeScale n m = (n:ℝ)^((3:ℝ)/2) * Real.sqrt (edgeDensity n m*(1-edgeDensity n m)) := by
  rw [edgeScale,mul_assoc (n:ℝ) (edgeDensity _ _),Real.sqrt_mul (Nat.cast_nonneg _),
    ← mul_assoc,show (3:ℝ)/2 = 1+1/2 by norm_num,Real.sqrt_eq_rpow]
  rcases n.eq_zero_or_pos with rfl|hn
  · norm_num
  rw [Real.rpow_add (by positivity),Real.rpow_one]

theorem size_upper (hn : 0 < n) (hnm : n ≤ 2*m) (hm : m ≤ n.choose 2) (G : Sized n m) :
    graphEnergy G.graph ≤ n + n * edgeScale n m := by
  letI : NeZero n := ⟨hn.ne'⟩
  have hc := KM G.graph G.count hnm
  rw [← edgeScale_sq hn hm] at hc
  have hi : 2*(m:ℝ)/n ≤ n := by
    rw [div_le_iff₀ (by positivity)]
    have ht : n*(n-1) ≤ n*n := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.choose_two_right] at hm
    exact_mod_cast (show 2*m ≤ n*n by omega)
  have hs : 0 ≤ edgeScale n m := Real.sqrt_nonneg _
  apply hc.trans
  apply add_le_add hi
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by linarith [show 0 ≤ n * edgeScale n m ^ 2 by positivity]⟩

end FlatGraphs.Revised
end

/-! ## The maximum at each exact edge count has the same relative power error -/
noncomputable section
namespace FlatGraphs.Revised
open Finset Filter Topology

variable {n m d : ℕ} {δ K : ℝ}
def Optimal (F : Sized n m) := ∀ G : Sized n m, graphEnergy G.graph ≤ graphEnergy F.graph

lemma transfer_lower {x y N s t c a : ℝ}
    (hn : 0 ≤ N) (hc : 0 ≤ c) (hc' : c ≤ 1) (ha : N ≤ a*(N*t))
    (hi : |s-t| ≤ 2) (he : x-y ≤ N) (hx : (1-c)*(N*s) ≤ x) :
    (1-(c+3*a))*(N*t) ≤ y := by
  have hv : (N*t)-(N*s) ≤ 2*N := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hi).1 hn
    linarith
  have hp : (1-c)*(N*t-N*s) ≤ 2*N :=
    (mul_le_mul_of_nonneg_left hv (by linarith)).trans
      (mul_le_of_le_one_left (by positivity) (by linarith))
  linarith only [ha,hp,he,hx]

theorem optimum_bound (hn : 0 < n) (hδ : 0 < δ) (ha : 2 ≤ δ*n)
    (h : edgeBand δ n m) (hk : 0 ≤ K) (hk' : K*decay n ≤ 1)
    (hnear : Nearest n m d) (G : Regular n d)
    (hg : |G.energyRatio-1| ≤ K*decay n) (F : Sized n m) (hf : Optimal F) :
    |F.energyRatio-1| ≤ (K+3*δ⁻¹)*decay n := by
  obtain ⟨hl,hm⟩ := attainable hn ha h
  have hs := Window.positive hnear.1 (compact_pos (half_pos hδ) (hnear.inside ha h))
  have hu : δ*Real.sqrt n ≤ edgeScale n m := scale_room hδ h.1 h.2
  have ht : 0 < edgeScale n m := lt_of_lt_of_le (by positivity) hu
  have hx := linear_error hn hδ hu
  have hq := abs_le.mp hg
  have hg' : (1-K*decay n)*(n*scale n d) ≤ graphEnergy G.graph :=
    (le_div_iff₀ (by positivity)).mp (show 1-K*decay n ≤ G.energyRatio by linarith)
  have hb := speed_nonneg (Nat.cast_nonneg n)
  obtain ⟨J,_,_,hj⟩ := hnear.edited hm G
  have hz := transfer_lower (Nat.cast_nonneg n) (mul_nonneg hk hb) hk' hx
    (hnear.scale_closeness hδ ha h) (abs_le.mp hj).2 hg'
  rw [Sized.energyRatio,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) (hz.trans (hf J))
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  have hv : 0 ≤ δ⁻¹ * decay n * (n*edgeScale n m) := by positivity
  have hw : 0 ≤ K * decay n * (n*edgeScale n m) := by positivity
  linarith only [size_upper hn hl hm F,hx,hv,hw]

theorem edge_energy (ha : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ m, edgeBand δ n m →
      ∃ F : Sized n m, Optimal F ∧ |F.energyRatio-1| ≤ B*decay n := by
  obtain ⟨K,hk,h⟩ := regular_energy (half_pos ha)
  have hl := (goes.comp tendsto_natCast_atTop_atTop).const_mul K
  rw [mul_zero] at hl
  refine ⟨K+3*δ⁻¹,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,hl.eventually (gt_mem_nhds zero_lt_one),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/δ))] with n hn hc hu
  intro m hm
  have ha' := (div_le_iff₀' ha).mp hu
  obtain ⟨_,ht⟩ := attainable hn ha' hm
  obtain ⟨d,hd⟩ := nearest_exists hn ht
  obtain ⟨f⟩ := Strips.engine_exists
  have hg := (h n d hd.1 hd.2.1 (hd.inside ha' hm)).1 f
  obtain ⟨F,hf⟩ := Sized.maximum hn ht
  exact ⟨F,hf,optimum_bound hn ha ha' hm hk hc.le hd _ hg F hf⟩

end FlatGraphs.Revised
end
