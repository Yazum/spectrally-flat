import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Energy

/-! ## A single graph for all orders up to any little-oh window -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Strips Rect Filter Topology

open OrbitPlane (ThornerZaman)
set_option exponentiation.threshold 9000

open Asymptotics
variable {n d H : ℕ → ℕ}

lemma window_loss {B : ℝ} (h : (fun i => (H i:ℝ)) =o[atTop] (fun i => (n i:ℝ)^κ)) :
    Tendsto (fun i => (H i:ℝ)*(B*decay (n i))) atTop (𝓝 0) := by
  have ht := h.tendsto_div_nhds_zero.const_mul B
  rw [mul_zero] at ht
  refine ht.congr fun i => ?_
  rw [inverse (Nat.cast_nonneg _),div_eq_mul_inv]
  ring

theorem window (r : DenseRegime n d)
    (h : (fun i => (H i:ℝ)) =o[atTop] (fun i => (n i:ℝ)^κ)) (f : Engine) :
    Window.Uniform (fun i => regular f (r.valid i).1 (r.valid i).2) H := by
  obtain ⟨δ,hδ,hc⟩ := r.interval
  apply Window.uniform (ε:=fun i => D δ*decay (n i))
  · filter_upwards [hc] with i hi
    refine ⟨(r.valid i).1,Nat.pos_of_ne_zero ?_⟩
    intro hd
    have ht := hδ.trans_le hi.1
    simp [density,hd] at ht
  · exact Eventually.of_forall (fun _ =>
      mul_nonneg (D_pos hδ).le (speed_nonneg (Nat.cast_nonneg _)))
  · filter_upwards [hc,r.order.eventually (dense_range hδ)] with i hm hn
    exact hn _ (r.valid i).1 (r.valid i).2 hm.1 hm.2 f
  exact window_loss h

/-- Uniform also in the degree as it varies in a compact interval. -/
theorem all_degrees {δ : ℝ} (ha : 0 < δ)
    (h : (fun i => (H i:ℝ)) =o[atTop] (fun i : ℕ => (i:ℝ)^κ)) :
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i : ℕ in atTop,
      ∀ (j : ℕ) (hd : j < i) (he : Even (i*j)), δ ≤ density i j → density i j ≤ 1-δ →
      ∀ f k, 2 ≤ k → k ≤ H i → |Window.minRatio i j k - 1| < ρ ∧
        |(regular f hd he).excessRatio k - 1| < ρ := by
  have hl : Tendsto (fun i => Real.exp (2*(H i:ℝ)*(D δ*decay i))) atTop (𝓝 1) := by
    simpa only [mul_zero,Real.exp_zero,← mul_assoc] using
      ((window_loss (n:=id) (B:=D δ) h).const_mul 2).rexp
  intro ρ hr
  filter_upwards [dense_range ha,hl.eventually (gt_mem_nhds
    (show (1:ℝ) < 1+ρ by linarith))] with i hi hm
  intro j hd he lo hu f k hk ht
  have hj : 0 < j := Nat.pos_of_ne_zero (fun e => by
    have hw := ha.trans_le lo
    simp [density,e] at hw)
  have hx := mul_nonneg (D_pos ha).le (speed_nonneg (Nat.cast_nonneg i))
  obtain ⟨a,b,c,e⟩ := Window.simultaneous _ hd hj hx (hi j hd he lo hu f) _ k hk ht
  rw [abs_of_nonneg (sub_nonneg.mpr a),abs_of_nonneg (sub_nonneg.mpr (a.trans b))]
  have hz : Real.exp (2*(H i:ℝ)*(D δ*decay i)) < 1+ρ := hm
  constructor <;> linarith

end FlatGraphs.Revised
end

/-! ## Corollary 3. Quantitative power savings, including both maxima, and the growing window -/
noncomputable section
namespace FlatGraphs.Revised
open Finset Filter Topology

open Asymptotics

structure Quantitative (δ : ℝ) : Prop where
  moments : ∀ u : ℝ, 0 < u → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (n d : ℕ) (hd : d < n) (he : Even (n*d)), compact δ n d →
    ∀ f, |(regular f hd he).momentRatio u-1| ≤ B*decay n
  fixed : ∀ k : ℕ, 2 ≤ k → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (n d : ℕ) (hd : d < n) (he : Even (n*d)), compact δ n d →
    ∀ f, |Window.minRatio n d k-1| ≤ B*decay n ∧
         |(regular f hd he).excessRatio k-1| ≤ B*decay n
  simultaneous : ∀ H : ℕ → ℕ, (fun n => (H n:ℝ)) =o[atTop] (fun n : ℕ => (n:ℝ)^κ) →
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n : ℕ in atTop,
      ∀ (d : ℕ) (hd : d < n) (he : Even (n*d)), compact δ n d →
      ∀ f k, 2 ≤ k → k ≤ H n → |Window.minRatio n d k - 1| < ρ ∧
          |(regular f hd he).excessRatio k - 1| < ρ
  regularEnergy : ∃ B : ℝ, 0 ≤ B ∧
    ∀ (n d : ℕ) (hd : d < n) (he : Even (n*d)), compact δ n d →
    (∀ f, |(regular f hd he).energyRatio - 1| ≤ B*decay n) ∧
    ∃ H : Regular n d, Maximizes H ∧ |H.energyRatio - 1| ≤ B*decay n
  sizeEnergy : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ m, edgeBand δ n m →
    ∃ F : Sized n m, Optimal F ∧ |F.energyRatio-1| ≤ B*decay n

theorem corollary3 {δ : ℝ} (ha : 0 < δ) : Quantitative δ := by
  refine ⟨fun _ => moment_rate ha,fun _ => cycle_rate ha,?_,regular_energy ha,edge_energy ha⟩
  intro H h ρ hr
  filter_upwards [all_degrees ha h ρ hr] with n hn
  exact fun d hd he hc => hn d hd he hc.1 hc.2

end FlatGraphs.Revised
end
