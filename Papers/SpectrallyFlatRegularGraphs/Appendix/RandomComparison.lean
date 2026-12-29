import Papers.SpectrallyFlatRegularGraphs.Appendix.SpectralEdges
import Papers.SpectrallyFlatRegularGraphs.Appendix.RandomRanges

/-! # The comparison with random regular graphs in the introduction -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace RandomReg
open Filter Topology RMS
variable {N D : ℕ → ℕ} {η c δ : ℝ}

def admissible (N D : ℕ → ℕ) :=
  ∀ᶠ i in atTop, D i < N i ∧ Even (N i*D i)

/-- Only the cited high probability estimate of Sarid is used. -/
def Sarid (c : ℝ) : Prop :=
  ∀ (N D : ℕ → ℕ), Tendsto N atTop atTop → admissible N D →
  Tendsto D atTop atTop →
  Tendsto (fun i => Real.log (N i)^10/(D i:ℝ)) atTop (𝓝 0) →
  (∀ᶠ i in atTop, (D i:ℝ) ≤ c*N i) →
  ∀ δ : ℝ, 0<δ → Tendsto (fun i => probability
    (fun G : Regular (N i) (D i) => ¬ concentrated δ G)) atTop (𝓝 0)

/-- Only the cited two-edge consequence of He at τ = 1/12 is used. -/
def He : Prop :=
  ∀ (N D : ℕ → ℕ), Tendsto N atTop atTop → admissible N D →
  (∀ᶠ i in atTop, (N i:ℝ)^(2/3+1/12:ℝ) ≤ D i ∧ 2*D i ≤ N i) →
  ∀ δ : ℝ, 0<δ → Tendsto (fun i => probability
    (fun G : Regular (N i) (D i) => ¬ edges δ G)) atTop (𝓝 0)

lemma smaller_limit (hc : 0<c) (hs : Sarid c) (he : He)
    (hn : Tendsto N atTop atTop) (ha : admissible N D) (hd : grows N D)
    (hb : ∀ᶠ i in atTop, 2*D i ≤ N i) (hδ : 0<δ) :
    Tendsto (fun i => fail (N i) (D i) δ) atTop (𝓝 0) := by
  have hl := logarithm hn hd
  have ht := overlap hn hc
  apply tendsto_of_subseq_tendsto
  intro s h
  by_cases hh : ∃ᶠ i in atTop, (D (s i):ℝ) ≤ c*N (s i)
  · choose u hu h₁ using frequently_atTop.mp hh
    have hw := h.comp (tendsto_atTop_mono hu tendsto_id)
    have hx := hs (N ∘ s ∘ u) (D ∘ s ∘ u) (hn.comp hw) (hw.eventually ha)
      ((degree_grows hn hd).comp hw) (hl.comp hw)
      (Eventually.of_forall h₁) δ hδ
    refine ⟨u,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
      (Eventually.of_forall fun _ => probability_nn _) ?_⟩
    filter_upwards with i
    apply preserve (Equiv.refl _)
    intro G hG h'
    exact hG (le_trans h' (le_add_of_nonneg_right zero_le_one))
  have hw : ∀ᶠ i in atTop, (N (s i):ℝ)^(2/3+1/12:ℝ) ≤ D (s i) ∧ 2*D (s i) ≤ N (s i) := by
    filter_upwards [not_frequently.mp hh,h.eventually ht,h.eventually hb] with i hi hj hk
    exact ⟨hj.trans (not_le.mp hi).le,hk⟩
  have hx := he (N ∘ s) (D ∘ s) (hn.comp h) (h.eventually ha) hw δ hδ
  refine ⟨id,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
    (Eventually.of_forall fun _ => probability_nn _) ?_⟩
  filter_upwards [h.eventually ha] with i hi
  exact preserve (Equiv.refl _) fun G hG h' => hG (edge_bound hi.1 hδ G h')

/-- Convergence in probability for labelled graphs, even if the smaller side
and the applicable citation alternate arbitrarily often. -/
theorem factor_two (hc : 0<c) (hs : Sarid c) (he : He)
    (hn : Tendsto N atTop atTop) (ha : admissible N D) (hd : grows N D)
    (hp : 0<η) (hu : ∀ᶠ i in atTop, density (N i) (D i) ≤ 1-η)
    {ε : ℝ} (hε : 0<ε) :
    Tendsto (fun i => deviation (N i) (D i) ε) atTop (𝓝 0) := by
  let K := fun i => small (N i) (D i)
  have hk : grows N K := both hn hd hp hu
  have hv : admissible N K :=
    ha.mono fun _ h => ⟨Uniform.small_lt h.1,Uniform.small_even h.1 h.2⟩
  let a := min 1 (ε/2)
  have h₀ : 0<a := by unfold a; positivity
  have h₁ := smaller_limit hc hs he hn hv hk (ha.mono fun _ h => (under_half h.1).le) h₀
  have h₂ := (root_grows hn hk (ha.mono fun _ h => h.1)).const_mul_atTop hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
    (Eventually.of_forall fun _ => probability_nn _)
  filter_upwards [ha,h₂.eventually (eventually_ge_atTop 16),
    hn.eventually (eventually_gt_atTop 1)] with i hi hj hq
  exact reduce hi.1 hq h₀ (min_le_left _ _) (by linarith [show a ≤ ε/2 from min_le_right _ _]) hj

end RandomReg

end FlatGraphs.Appendix
