import Papers.SpectrallyFlatRegularGraphs.Appendix.NearTop
import Papers.SpectrallyFlatRegularGraphs.Appendix.ShiftedGraph

/-! # Both degree scales and the five-to-four implication -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

open Filter Topology Budget
variable {N D : ℕ → ℕ}

lemma separating_subsequence (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (s : ℕ → ℕ) (hs : Tendsto s atTop atTop) :
    ∃ c ∈ Set.Icc (0:ℝ) 1, ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
      Tendsto (fun i => density (N (s (u i))) (D (s (u i)))) atTop (𝓝 c) := by
  have hb : ∀ᶠ i in atTop, density (N (s i)) (D (s i)) ∈ Set.Icc (0:ℝ) 1 :=
    (hs.eventually h).mono fun _ hi => ⟨hi.band.1,hi.band.2.le⟩
  obtain ⟨c,hc,u,hu,hl⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  exact ⟨c,hc,u,hu.tendsto_atTop,hl⟩

/-- (A.1), before discharging the only budget hypothesis. No density limit
is imposed on the input. -/
theorem both_degrees (h5 : Conjecture5) (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hm : Tendsto (fun i => min (D i) (N i-D i)) atTop atTop) :
    Tendsto (fun i => relative (N i) (D i)) atTop (𝓝 1) := by
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨c,⟨h₀,h₁⟩,u,hu,hc⟩ := separating_subsequence h s hs
  have hw := hs.comp hu
  have hv := hw.eventually h
  have hd : Tendsto (D ∘ (s ∘ u)) atTop atTop :=
    (tendsto_atTop_mono (fun i => min_le_left (D i) (N i-D i)) hm).comp hw
  have ht : Tendsto (fun i => N (s (u i))-D (s (u i))) atTop atTop :=
    (tendsto_atTop_mono (fun i => min_le_right (D i) (N i-D i)) hm).comp hw
  refine ⟨u,?_⟩
  rcases h₀.eq_or_lt with h₀|h₀
  · subst c
    exact sparse_relative (N:=N ∘ (s ∘ u)) h5 hv hd hc
  rcases h₁.eq_or_lt with h₁|h₁
  · subst c
    exact near_top (N:=N ∘ (s ∘ u)) h5 hv hd ht hc
  exact fixed_relative (N:=N ∘ (s ∘ u)) (D:=D ∘ (s ∘ u)) h5 h₀ h₁
    (tendsto_atTop_mono' _ (hv.mono fun _ hi => hi.1.le) hd) hv hc

def Conjecture4 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ,
    Real.sqrt n < d → d < n → Even (n*d) → (1-ε)*benchmark n d ≤ M n d

lemma no_fixed_defect {ε : ℝ} (he : 0 < ε) (hn : Tendsto N atTop atTop)
    (h : ∀ i, Valid (N i) (D i))
    (bad : ∀ i, M (N i) (D i) < (1-ε)*benchmark (N i) (D i)) :
    Tendsto (fun i => N i - D i) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  have hl : ∀ᶠ i in atTop, ∀ r ∈ Set.Iic k, N i - 1 - D i = r →
      (1-ε)*benchmark (N i) (D i) ≤ M (N i) (D i) := by
    apply (eventually_all_finite (Set.finite_Iic k)).mpr
    intro r _
    obtain ⟨L,hL⟩ := (shifted_graph r).fixed_bound he
    filter_upwards [hn.eventually (eventually_ge_atTop L)] with i hi
    exact hL _ _ hi (h i).1 (h i).2
  filter_upwards [hl] with i hi
  by_contra! hh
  exact (bad i).not_ge (hi (N i-1-D i) (show N i-1-D i ≤ k by omega) rfl)

/-- Conjecture 5 for arbitrary graphs implies all of Conjecture 4,
including pairs whose complementary degree stays bounded. -/
theorem five_implies_four (h5 : Conjecture5) : Conjecture4 := by
  intro ε he
  by_contra! hw
  choose N hN D hlo hhi heven hf using hw
  have h : ∀ i, Valid (N i) (D i) := fun i => ⟨hhi i,heven i⟩
  have hn : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  have hd : Tendsto D atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [hn.eventually (eventually_ge_atTop (k^2))] with i hi
    have hl : (k:ℝ) ≤ Real.sqrt (N i) := Real.le_sqrt_of_sq_le (by exact_mod_cast hi)
    exact_mod_cast hl.trans (hlo i).le
  have ht := no_fixed_defect he hn h hf
  have hm : Tendsto (fun i => min (D i) (N i - D i)) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [hd.eventually (eventually_ge_atTop k),
      ht.eventually (eventually_ge_atTop k)] with i hi hj
    exact le_min hi hj
  have hu := both_degrees h5 (Eventually.of_forall h) hm
  obtain ⟨i,hi,hi'⟩ := ((hu.eventually_const_lt (show 1-ε < 1 by linarith)).and
    (hd.eventually (eventually_gt_atTop 0))).exists
  exact (hf i).not_ge ((lt_div_iff₀ (bench_pos (hhi i) hi')).mp hi).le

end FlatGraphs.Appendix
