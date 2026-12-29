import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Ratios
import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Cycles
import Mathlib.Data.Real.StarOrdered

/-! ## Simultaneous excess bounds for the entire window on one graph -/
noncomputable section
namespace FlatGraphs.Window
open Finset Filter Topology

variable {n d : ℕ}

def minimum (n d h : ℕ) : ℝ :=
  sInf (Set.range fun G : Regular n d => G.excess h)

def minRatio (n d h : ℕ) : ℝ := minimum n d h / (n * scale n d ^ (2*h))

theorem attained (G : Regular n d) (h : ℕ) :
    ∃ F : Regular n d, minimum n d h = F.excess h ∧
      ∀ J : Regular n d, F.excess h ≤ J.excess h := by
  letI := Fintype.ofFinite (Regular n d)
  obtain ⟨F,_,hf⟩ := exists_min_image univ (fun J : Regular n d => J.excess h)
    ⟨G,mem_univ _⟩
  have H (J : Regular n d) := hf J (mem_univ _)
  have hl : IsLeast (Set.range fun J : Regular n d => J.excess h) (F.excess h) :=
    ⟨⟨F,rfl⟩,by rintro _ ⟨J,rfl⟩; exact H J⟩
  exact ⟨F,hl.csInf_eq,H⟩

theorem positive (hn : d < n) (hd : 0 < d) : 0 < scale n d := by
  have h : 0 < n := by omega
  have hp : 0 < density n d := by unfold density; positivity
  have hq : 0 < 1-density n d := sub_pos.mpr
    ((div_lt_one (by positivity : (0:ℝ) < n)).mpr (by exact_mod_cast hn))
  unfold scale
  positivity

theorem lower (G : Regular n d) (hn : d < n) (hs : 0 < scale n d)
    {h : ℕ} (hh : 0 < h) :
    1 ≤ minRatio n d h ∧ minRatio n d h ≤ G.excessRatio h := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨F,hF,hmin⟩ := attained G h
  have hr : minRatio n d h = F.excessRatio h := by rw [minRatio,hF,Regular.excessRatio]
  rw [hr]
  refine ⟨?_,div_le_div_of_nonneg_right (hmin G) (by positivity)⟩
  rw [F.excessRatio_eq hh]
  exact F.even_lower hn hs h

theorem upper (G : Regular n d) (hn : d < n) (hs : 0 < scale n d)
    {ε : ℝ} (hg : radius G.graph d ≤ (1+ε)*scale n d)
    {h : ℕ} (hh : 0 < h) :
    G.excessRatio h ≤ (1+ε)^(2*h-2) := by
  have hn' : 0 < n := by omega
  letI : NeZero n := ⟨hn'.ne'⟩
  have heig (i : Fin n) : |eig G.graph d i| ^ (2*h) ≤
      (eig G.graph d i)^2 * ((1+ε)*scale n d)^(2*h-2) := by
    calc
      _ = |eig G.graph d i|^2 * |eig G.graph d i|^(2*h-2) := by
        rw [← pow_add,show 2+(2*h-2) = 2*h by omega]
      _ ≤ _ := by
        rw [sq_abs]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) ((eig_bound _ _ i).trans hg) _) (sq_nonneg _)
  rw [Regular.excessRatio, G.excess_eq hh, Regular.moment, div_le_iff₀ (by positivity)]
  simp only [Real.rpow_natCast]
  apply (sum_le_sum (s := univ) fun i _ => heig i).trans_eq
  rw [← sum_mul, square_sum G.regular, Fintype.card_fin, ← scale_sq hn, mul_pow]
  conv_rhs => rw [show scale n d ^ (2*h) = scale n d ^ 2 * scale n d ^ (2*h-2) by
    rw [← pow_add,show 2+(2*h-2) = 2*h by omega]]
  ring

theorem envelope {h H : ℕ} (hH : h ≤ H) {ε : ℝ} (he : 0 ≤ ε) :
    (1+ε)^(2*h-2) ≤ Real.exp (2*(H:ℝ)*ε) := by
  have b : 1 + ε ≤ Real.exp ε := by simpa only [add_comm] using Real.add_one_le_exp ε
  refine (pow_le_pow_left₀ (by positivity) b _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_right _ he
  exact_mod_cast (show 2*h-2 ≤ 2*H by omega)

theorem simultaneous (G : Regular n d) (hn : d < n) (hd : 0 < d)
    {ε : ℝ} (he : 0 ≤ ε) (hg : radius G.graph d ≤ (1+ε)*scale n d)
    (H : ℕ) : ∀ h : ℕ, 2 ≤ h → h ≤ H →
      1 ≤ minRatio n d h ∧ minRatio n d h ≤ G.excessRatio h ∧
      G.excessRatio h ≤ (1+ε)^(2*h-2) ∧
      (1+ε)^(2*h-2) ≤ Real.exp (2*(H:ℝ)*ε) := by
  intro h hh ht
  have hs := positive hn hd
  obtain ⟨h₁,h₂⟩ := lower G hn hs (h := h) (by omega)
  exact ⟨h₁,h₂,upper G hn hs hg (by omega),envelope ht he⟩

end FlatGraphs.Window
end

/-! ## Growing orders. The minimizer may vary with h, the comparison graph cannot -/
noncomputable section
namespace FlatGraphs.Window
open Filter Topology Asymptotics SimpleGraph

theorem labelled {n d : ℕ} (G : Regular n d) {h : ℕ} (hh : 2 ≤ h) :
    G.excess h = (Nat.card (SimpleGraph.cycleGraph (2*h) →g G.graph):ℝ) -
      (d:ℝ)^(2*h) := by
  rw [Regular.excess,cycleHom_eq_card (by omega : 2 ≤ 2*h)]

variable {n d H : ℕ → ℕ} {ε : ℕ → ℝ}

/-- This also permits empty windows and sequences that visit them infinitely often. -/
def Uniform (G : ∀ i, Regular (n i) (d i)) (H : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, ∀ h : ℕ, 2 ≤ h → h ≤ H i →
    |minRatio (n i) (d i) h - 1| < δ ∧ |(G i).excessRatio h - 1| < δ

theorem uniform (G : ∀ i, Regular (n i) (d i))
    (valid : ∀ᶠ i in atTop, d i < n i ∧ 0 < d i)
    (he : ∀ᶠ i in atTop, 0 ≤ ε i)
    (bound : ∀ᶠ i in atTop,
      radius (G i).graph (d i) ≤ (1+ε i)*scale (n i) (d i))
    (limit : Tendsto (fun i => (H i:ℝ)*ε i) atTop (𝓝 0)) :
    Uniform G H := by
  have ht : Tendsto (fun i => Real.exp (2*(H i:ℝ)*ε i)) atTop (𝓝 1) := by
    simpa only [mul_zero,Real.exp_zero,← mul_assoc] using (limit.const_mul 2).rexp
  intro δ hδ
  filter_upwards [valid,he,bound,ht.eventually (gt_mem_nhds (show (1:ℝ) < 1+δ by linarith))]
    with i hv hx hy hz
  intro h hh hH
  obtain ⟨a,b,c,e⟩ := simultaneous (G i) hv.1 hv.2 hx hy _ h hh hH
  have hu := c.trans e
  have hf : Real.exp (2*(H i:ℝ)*ε i) < 1+δ := hz
  rw [abs_of_nonneg (sub_nonneg.mpr a),abs_of_nonneg (sub_nonneg.mpr (a.trans b))]
  constructor <;> linarith

end FlatGraphs.Window
end
