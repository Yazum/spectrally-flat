import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Scale

/-! ## Recovering a regular graph from its underlying simple graph -/
noncomputable section
namespace FlatGraphs.Regular
open Finset
variable {n d : ℕ}

lemma graph_injective : Function.Injective (graph (n := n) (d := d)) := by
  intro a b eq
  obtain @⟨G,hg,hd⟩ := a
  obtain @⟨H,hh,he⟩ := b
  change G = H at eq
  subst H
  cases Subsingleton.elim hg hh
  rfl

instance : Finite (Regular n d) := Finite.of_injective graph graph_injective

end FlatGraphs.Regular
end

/-! ## Density bands and the flatness ratio -/
noncomputable section
namespace FlatGraphs
open Filter Topology

structure DenseRegime (n d : ℕ → ℕ) : Prop where
  valid : ∀ i, d i < n i ∧ Even (n i*d i)
  order : Tendsto n atTop atTop
  interval : ∃ η : ℝ, 0 < η ∧ ∀ᶠ i in atTop, η ≤ density (n i) (d i) ∧ density (n i) (d i) ≤ 1-η

def Regular.flatRatio {n d : ℕ} (G : Regular n d) := radius G.graph d / scale n d

end FlatGraphs
end

/-! ## Absolute moments of a centered spectrum -/
noncomputable section
namespace FlatGraphs.Regular
open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator

variable {n d : ℕ} (G : Regular n d)

def moment (r : ℝ) := ∑ i, |eig G.graph d i| ^ r

def momentRatio (r : ℝ) := G.moment r / (n * scale n d ^ r)

end FlatGraphs.Regular
end

/-! ## The minimum contribution of all nontrivial modes to an even walk count -/
noncomputable section
namespace FlatGraphs.Regular
open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator

variable {n d : ℕ} (G : Regular n d)

def excess (k : ℕ) := (cycleHom G.graph (2*k):ℝ) - (d:ℝ)^(2*k)

lemma excess_eq [NeZero n] {k : ℕ} (hk : 0 < k) :
    G.excess k = G.moment (↑(2*k) : ℝ) := by
  rw [excess,cycleHom_spectral G.regular (by omega : 0 < 2*k),add_sub_cancel_left,moment]
  simp only [Real.rpow_natCast,pow_mul,sq_abs]

lemma even_lower (hd : d < n) (hs : 0 < scale n d) (k : ℕ) :
    1 ≤ G.momentRatio (↑(2*k) : ℝ) := by
  have hn : 0 < n := by omega
  have : NeZero n := ⟨hn.ne'⟩
  let x := fun i => (eig G.graph d i)^2 / scale n d ^ 2
  have he : ∑ i, x i = (n:ℝ) := by
    unfold x
    rw [← sum_div,square_sum G.regular,Fintype.card_fin,← scale_sq hd]
    field_simp
  have hf (i : Fin n) : 1 + k*(x i-1) ≤ (x i)^k := by
    have hx : 0 ≤ x i := by unfold x; positivity
    simpa using one_add_mul_le_pow (show -2 ≤ x i-1 by linarith) k
  have hg := sum_le_sum (s := univ) (fun i _ => hf i)
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,he,sub_self,mul_zero,add_zero] at hg
  simp only [x,div_pow,← sum_div] at hg
  simp only [momentRatio,moment,Real.rpow_natCast,pow_mul,sq_abs]
  exact (one_le_div (by positivity)).mpr ((le_div_iff₀ (by positivity)).mp hg)

end FlatGraphs.Regular
end

/-! ## Normalizing the excess at an even order -/
noncomputable section
namespace FlatGraphs
open Filter Topology
variable {n d : ℕ → ℕ}

def Regular.excessRatio {n d : ℕ} (G : Regular n d) (k : ℕ) :=
  G.excess k / ((n:ℝ) * scale n d ^ (2*k))

theorem Regular.excessRatio_eq {n d : ℕ} [NeZero n] (G : Regular n d) {k : ℕ} (hk : 0 < k) :
    G.excessRatio k = G.momentRatio (↑(2*k) : ℝ) := by
  rw [excessRatio,excess_eq G hk,momentRatio,Real.rpow_natCast]

end FlatGraphs
end
