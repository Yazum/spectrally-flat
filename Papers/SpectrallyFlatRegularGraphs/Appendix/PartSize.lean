import Papers.SpectrallyFlatRegularGraphs.Appendix.Parts
import Papers.SpectrallyFlatRegularGraphs.Appendix.Normalization

/-! # Block counts and uniform control of the densities in the sparse partition -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Parts
open Filter Topology
variable {N D X : ℕ → ℕ} {c : ℝ}

/-- Pairing when d is odd is part of the sizes, not a change to this count. -/
def blocks (c : ℝ) (n d : ℕ) := ⌊c*n/d⌋₊

def B (c : ℝ) (N D : ℕ → ℕ) (i : ℕ) := blocks c (N i) (D i)

lemma floor_bounds (hc : 0 < c) {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    c - density n d ≤ (blocks c n d : ℝ) * density n d ∧
    (blocks c n d : ℝ) * density n d ≤ c := by
  have hp := Nat.floor_le (by positivity : (0:ℝ) ≤ c*n/d)
  have hl := Nat.lt_floor_add_one (c*n/d)
  have hd' : (0:ℝ) < d := by positivity
  rw [le_div_iff₀ hd'] at hp
  rw [div_lt_iff₀ hd'] at hl
  unfold density blocks
  constructor <;> field_simp <;> linarith

lemma block_share (hc : 0 < c) (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hd : Tendsto D atTop atTop) (hp : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 0)) :
    Tendsto (fun i => (B c N D i:ℝ)*density (N i) (D i)) atTop (𝓝 c) := by
  have ht := tendsto_const_nhds (x:=c) |>.sub hp
  rw [sub_zero] at ht
  have he := h.and (hd.eventually (eventually_gt_atTop 0))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    (he.mono fun _ hi => (floor_bounds hc (Nat.zero_lt_of_lt hi.1.1) hi.2).1)
    (he.mono fun _ hi => (floor_bounds hc (Nat.zero_lt_of_lt hi.1.1) hi.2).2)

theorem many (hc : 0 < c) (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hd : Tendsto D atTop atTop) (hp : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 0)) :
    Tendsto (B c N D) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  have ha := hp.const_mul (k:ℝ)
  rw [mul_zero] at ha
  filter_upwards [h,ha.eventually_lt_const (show 0 < c/2 by linarith),
    (block_share hc h hd hp).eventually_const_lt (show c/2<c by linarith)] with i hi h₁ h₂
  by_contra! hh
  have hl := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh.le) hi.band.1
  exact h₁.not_ge (h₂.le.trans hl)

lemma few (hc : 0 < c) (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hd : Tendsto D atTop atTop) (hp : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 0)) :
    Tendsto (fun i => (B c N D i:ℝ)/(N i:ℝ)) atTop (𝓝 0) := by
  have ht := (block_share hc h hd hp).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp hd)
  apply ht.congr'
  filter_upwards [hd.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply]
  unfold density
  field_simp

theorem packed (hc : 0 < c) (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hd : Tendsto D atTop atTop) (hp : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 0))
    (hx : ∀ i, X i = small (N i) (D i) (B c N D i) ∨ X i = large (N i) (D i) (B c N D i)) :
    Tendsto (fun i => (B c N D i:ℝ)*X i/N i) atTop (𝓝 1) := by
  have he := (few hc h hd hp).const_mul 2
  rw [mul_zero] at he
  have hl := tendsto_const_nhds (x:=(1:ℝ)) |>.sub he
  have hu := tendsto_const_nhds (x:=(1:ℝ)) |>.add he
  rw [sub_zero] at hl
  rw [add_zero] at hu
  have hs : ∀ᶠ i in atTop, 1 - 2*((B c N D i:ℝ)/N i) ≤ (B c N D i:ℝ)*X i/N i ∧
      (B c N D i:ℝ)*X i/N i ≤ 1 + 2*((B c N D i:ℝ)/N i) := by
    filter_upwards [h,(many hc h hd hp).eventually (eventually_gt_atTop 0)] with i hi hb
    obtain ⟨h₁,h₂⟩ := close hi.2 hb (hx i)
    have hn := Nat.zero_lt_of_lt hi.1
    have h₁' : (B c N D i:ℝ)*X i ≤ N i + 2*(B c N D i:ℝ) := by exact_mod_cast h₁
    have h₂' : (N i:ℝ) ≤ (B c N D i:ℝ)*X i + 2*(B c N D i:ℝ) := by exact_mod_cast h₂
    constructor <;> field_simp <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hs.mono fun _ hi => hi.1) (hs.mono fun _ hi => hi.2)

theorem density_limit (hc : 0 < c) (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hd : Tendsto D atTop atTop) (hp : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 0))
    (hx : ∀ i, X i = small (N i) (D i) (B c N D i) ∨ X i = large (N i) (D i) (B c N D i)) :
    Tendsto (fun i => density (X i) (D i)) atTop (𝓝 c) := by
  have ht := (block_share hc h hd hp).div (packed hc h hd hp hx) one_ne_zero
  rw [div_one] at ht
  apply ht.congr'
  filter_upwards [h,(many hc h hd hp).eventually (eventually_gt_atTop 0)] with i hi hb
  have hn := Nat.zero_lt_of_lt hi.1
  simp only [Pi.div_apply]
  unfold density
  field_simp

lemma dense_parts (hc : 0 < c) (hu : c ≤ 1/2) (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hd : Tendsto D atTop atTop) (hp : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 0))
    (hx : ∀ i, X i = small (N i) (D i) (B c N D i) ∨ X i = large (N i) (D i) (B c N D i)) :
    ∀ᶠ i in atTop, Valid (X i) (D i) ∧ density (X i) (D i) ∈ Set.Icc (c/2) (1-c/2) := by
  have ht := density_limit hc h hd hp hx
  filter_upwards [ht.eventually_const_lt (show c/2 < c by linarith),
    ht.eventually_lt_const (show c < 1-c/2 by linarith)] with i hi hj
  refine ⟨⟨?_,?_⟩,hi.le,hj.le⟩
  · have hpos : 0 < X i := by
      by_contra! h₀
      simp [density,Nat.eq_zero_of_le_zero h₀] at hi
      linarith
    have hlt : density (X i) (D i) < 1 := by linarith
    rw [density,div_lt_one (by positivity : (0:ℝ)<X i)] at hlt
    exact_mod_cast hlt
  rcases hx i with hh|hh <;> rw [hh]
  · exact (parity _ _ _).1
  exact (parity _ _ _).2

end Parts

end FlatGraphs.Appendix
