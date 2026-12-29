import Papers.SpectrallyFlatRegularGraphs.Appendix.PartEnergy

/-! # Energy in the sparse regime and Nikiforov’s Conjecture 3 -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

open Filter Topology Budget
variable {N D : ℕ → ℕ}

lemma close_to_one {x : ℝ} (hx : x < 1) :
    ∃ c : ℝ, 0 < c ∧ c < 1/2 ∧ x < Real.sqrt (1-c) := by
  have hp : 0 ≤ max x 0 := le_max_right _ _
  have hu : max x 0 < 1 := max_lt hx (by norm_num)
  have ht : 0 < 1-(max x 0)^2 := by nlinarith
  obtain ⟨c, hc, hv⟩ := exists_between (lt_min ht (by norm_num : (0:ℝ)<1/2))
  refine ⟨c,hc,(lt_min_iff.mp hv).2,lt_of_le_of_lt (le_max_left x 0) ?_⟩
  exact (Real.lt_sqrt hp).mpr (by linarith [(lt_min_iff.mp hv).1])

theorem sparse_root (h5 : Conjecture5)
    (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hd : Tendsto D atTop atTop) (hp : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 0)) :
    Tendsto (fun i => perRoot (N i) (D i)) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨c,hc,hu,hx'⟩ := close_to_one hx
    filter_upwards [(Parts.union_limit h5 hc hu.le h hd hp).eventually_const_lt hx',
      Parts.witness hc hu.le h hd hp] with i ha hb
    obtain ⟨H,he,-⟩ := hb
    exact ha.trans_le (div_le_div_of_nonneg_right (he ▸ le_max H) (by positivity))
  intro x hx
  have hu := (tendsto_const_nhds (x:=(1:ℝ)) |>.sub hp).sqrt.add (inv_sqrt.comp hd)
  rw [sub_zero,Real.sqrt_one,add_zero] at hu
  filter_upwards [h,hd.eventually (eventually_gt_atTop 0),hu.eventually_lt_const hx] with i hi hi' ht
  exact (perRoot_le hi hi').trans_lt ht

theorem sparse_relative (h5 : Conjecture5)
    (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hd : Tendsto D atTop atTop) (hp : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 0)) :
    Tendsto (fun i => relative (N i) (D i)) atTop (𝓝 1) := by
  have he := (tendsto_const_nhds (x:=(1:ℝ)) |>.sub hp).sqrt
  rw [sub_zero,Real.sqrt_one] at he
  have hu := (sparse_root h5 h hd hp).div he one_ne_zero
  rw [div_one] at hu
  exact hu.congr' (h.mono fun _ hi => (relative_sparse hi).symm)

def Conjecture3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ k₀ : ℕ,
    ∀ n d : ℕ, 0 < n → 0 < d → Even (n*d) → k₀ < d → (d:ℝ) < δ*n →
      (1-ε)*n*Real.sqrt d ≤ M n d

theorem five_implies_three (h5 : Conjecture5) : Conjecture3 := by
  intro ε he
  by_contra! hw
  have bad (j : ℕ) := hw (1/((j:ℝ)+2)) (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) j]) (j+2)
  choose N D hN hD heven hlow hhigh hf using bad
  have hd : Tendsto D atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ D i; have := hlow i; omega) tendsto_id
  have ht : Tendsto (fun i : ℕ => 1/((i:ℝ)+2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun i => show (i:ℝ) ≤ i+2 by linarith) tendsto_natCast_atTop_atTop)
  have hu : ∀ i, density (N i) (D i) < 1/((i:ℝ)+2) :=
    fun i => (div_lt_iff₀ (Nat.cast_pos.mpr (hN i))).mpr (hhigh i)
  have hp : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun i => by unfold density; positivity) (fun i => (hu i).le)
  have hv : ∀ᶠ i in atTop, Valid (N i) (D i) := by
    filter_upwards [hp.eventually_lt_const zero_lt_one] with i hi
    rw [density,div_lt_one (Nat.cast_pos.mpr (hN i))] at hi
    exact ⟨by exact_mod_cast hi,heven i⟩
  obtain ⟨i,hi⟩ := ((sparse_root h5 hv hd hp).eventually_const_lt
    (show 1-ε<1 by linarith)).exists
  have hi' := (lt_div_iff₀ (mul_pos (Nat.cast_pos.mpr (hN i))
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hD i))))).mp hi
  rw [← mul_assoc] at hi'
  exact hi'.not_ge (hf i).le

end FlatGraphs.Appendix
