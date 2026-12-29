import Papers.SpectrallyFlatRegularGraphs.Appendix.BudgetLimit
import Papers.SpectrallyFlatRegularGraphs.Appendix.Normalization

/-! # Deriving the interior energy theorem from the unrestricted budget alone -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

open Filter Topology Budget Edit

variable {n d : ℕ} {N D : ℕ → ℕ} {c : ℝ}

lemma edit_yield (G : AnyGraph n) (h : Valid n d) :
    yieldEnergy G - Real.sqrt (5*(dev G.graph d / (n:ℝ)^2)) ≤ normalized n d := by
  obtain ⟨F,_,he⟩ := regularize G.graph h.1 h.2
  have hn := Nat.zero_lt_of_lt h.1
  have hd := dev_nonneg G.graph d
  have hs : Real.sqrt (5*(dev G.graph d / (n:ℝ)^2)) * size n =
      Real.sqrt (5*n*dev G.graph d) := by
    have hp := size_pos hn
    rw [← Real.sqrt_sq hp.le,← Real.sqrt_mul (by positivity),size,mul_pow,
      Real.sq_sqrt (by positivity)]
    congr 1
    field_simp
  rw [yieldEnergy,normalized,sub_le_iff_le_add,div_le_iff₀ (size_pos hn),add_mul,hs,
    div_mul_cancel₀ _ (size_pos hn).ne']
  linarith only [he,le_max F]

theorem fixed_small (h5 : AtBudget c) (hc : 0 < c) (hu : c ≤ 1/2)
    (hn : Tendsto N atTop atTop) (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hd : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 c)) :
    Tendsto (fun i => normalized (N i) (D i)) atTop (𝓝 (curve c)) := by
  have he := ((deviation h5 hc hu hn hd).const_mul 5).sqrt
  have hl := ((yield_limit h5 hc hu).comp hn).sub he
  have hh := (curve_limit hd).add (inv_sqrt.comp hn)
  rw [mul_zero,Real.sqrt_zero,sub_zero] at hl
  rw [add_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh
    (h.mono fun i hi => edit_yield (best hc.le (N i)) hi)
    (h.mono fun _ hi => normalized_le hi)

theorem fixed (h5 : Conjecture5) (hc : 0 < c) (hu : c < 1)
    (hn : Tendsto N atTop atTop) (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hd : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 c)) :
    Tendsto (fun i => normalized (N i) (D i)) atTop (𝓝 (curve c)) := by
  rcases le_total c (1/2) with hl|hl
  · exact fixed_small (h5 c hc hl) hc hl hn h hd
  have ha : 0 < 1-c := by linarith
  have hb : 1-c ≤ 1/2 := by linarith
  have ht := fixed_small (h5 _ ha hb) ha hb hn (h.mono fun _ hi => hi.comp) (comp_density hn h hd)
  have hw := ht.sub ((inv_sqrt.comp hn).const_mul 2)
  have hh := (curve_limit hd).add (inv_sqrt.comp hn)
  rw [mul_zero,sub_zero,show curve (1-c)=curve c by unfold curve; congr 1; ring] at hw
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hw hh ?_ (h.mono fun _ hi => normalized_le hi)
  filter_upwards [h] with i hi
  convert normalized_compl hi using 1
  simp only [Function.comp_apply,mul_one_div]

theorem fixed_relative (h5 : Conjecture5) (hc : 0 < c) (hu : c < 1)
    (hn : Tendsto N atTop atTop) (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hd : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 c)) :
    Tendsto (fun i => relative (N i) (D i)) atTop (𝓝 1) := by
  have h0 := (curve_pos hc hu).ne'
  have ht := (fixed h5 hc hu hn h hd).div (curve_limit hd) h0
  rw [div_self h0] at ht
  exact ht.congr' (h.mono fun _ hi => (relative_dense hi).symm)

theorem fixed_root (h5 : Conjecture5) (hc : 0 < c) (hu : c < 1)
    (hn : Tendsto N atTop atTop) (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hd : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 c)) :
    Tendsto (fun i => perRoot (N i) (D i)) atTop (𝓝 (Real.sqrt (1-c))) := by
  have hp := Real.sqrt_pos.mpr hc
  have ht := (fixed h5 hc hu hn h hd).div hd.sqrt hp.ne'
  rw [curve,Real.sqrt_mul hc.le,mul_div_cancel_left₀ _ hp.ne'] at ht
  apply ht.congr'
  filter_upwards [h,hd.eventually (lt_mem_nhds hc)] with i hi hh
  have hpos : 0 < D i := by
    by_contra! h0
    simp [density, Nat.eq_zero_of_le_zero h0] at hh
  exact (perRoot_sparse hi hpos).symm

end FlatGraphs.Appendix
