import Papers.SpectrallyFlatRegularGraphs.Appendix.Energy
import Papers.SpectrallyFlatRegularGraphs.Appendix.Question

/-! # Graph witnesses in the original quantifiers of Nikiforov's questions -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Witnesses
open Filter Topology

theorem three {ε : ℝ} (he : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ δ<1 ∧ ∃ k₀ : ℕ, ∀ n d : ℕ, 0<n → 0<d → Even (n*d) →
      k₀<d → (d:ℝ)<δ*n → ∃ G : Regular n d,
        (1-ε)*n*Real.sqrt d ≤ graphEnergy G.graph := by
  obtain ⟨δ,hp,hu,k₀,hw⟩ := conjecture3 ε he
  refine ⟨δ,hp,hu,k₀,?_⟩
  intro n d hn hd ha hk hh
  have h : d<n := by
    exact_mod_cast hh.trans (mul_lt_of_lt_one_left (by positivity) hu)
  obtain ⟨G,hG⟩ := attained h ha
  exact ⟨G,(hw n d hn hd ha hk hh).trans_eq hG⟩

theorem four_of_five (h5 : Budget.Conjecture5) {ε : ℝ} (he : 0<ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ, Real.sqrt n < d → d<n → Even (n*d) →
      ∃ G : Regular n d, (1-ε)*Real.sqrt ((n:ℝ)*d*(n-d)) ≤ graphEnergy G.graph := by
  obtain ⟨n₀,h₀⟩ := five_implies_four h5 ε he
  refine ⟨n₀,?_⟩
  intro n hn d hd ht ha
  obtain ⟨G,hG⟩ := attained ht ha
  exact ⟨G,(h₀ n hn d hd ht ha).trans_eq hG⟩

theorem four {ε : ℝ} (he : 0<ε) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : ℕ, Real.sqrt n < d → d<n → Even (n*d) →
      ∃ G : Regular n d, (1-ε)*Real.sqrt ((n:ℝ)*d*(n-d)) ≤ graphEnergy G.graph :=
  four_of_five conjecture5 he

lemma edge_fraction {n d : ℕ} (G : Regular n d) (hn : 1<n) :
    (G.graph.edgeFinset.card:ℝ)/(n.choose 2:ℝ) = (d:ℝ)/(n-1:ℝ) := by
  have hsum := G.graph.sum_degrees_eq_twice_card_edges
  simp only [G.regular _,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hsum
  have hs : (n:ℝ)*d = 2*G.graph.edgeFinset.card := by exact_mod_cast hsum
  have he : n*(n-1) = 2*n.choose 2 := by
    rw [Nat.choose_two_right]
    have ha := Nat.even_mul_pred_self n
    rw [Nat.even_iff] at ha
    omega
  have ht : (n:ℝ)*(n-1:ℝ) = 2*n.choose 2 := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub hn.le]; exact_mod_cast he
  have hm : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn)
  have hp : 0<(n.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (show 2≤n by omega)
  rw [div_eq_div_iff hp.ne' hm.ne']
  linarith only [congrArg (fun x : ℝ => x*(n-1:ℝ)) hs,congrArg (fun x : ℝ => x*d) ht]

/-- Strict inequalities for the actual number of edges, for arbitrarily large n. -/
theorem fourteen {ε : ℝ} (he : 0<ε) (n₀ : ℕ) :
    ∃ n : ℕ, n₀<n ∧ ∃ d : ℕ, ∃ G : Regular n d,
      (1/6-ε)*n.choose 2 < (G.graph.edgeFinset.card:ℝ) ∧
      (G.graph.edgeFinset.card:ℝ) < (1/6+ε)*n.choose 2 ∧
      (Real.sqrt 5/6-ε)*(n:ℝ)^((3:ℝ)/2) < graphEnergy G.graph := by
  obtain ⟨f⟩ := Strips.engine_exists
  obtain ⟨n,⟨hn,h₀⟩,d,hd,ha,_,_,hx,hg⟩ :=
    (((eventually_gt_atTop 1).and (eventually_gt_atTop n₀)).and (question14 he)).exists
  let G := Revised.regular f hd ha
  have hp : 0<(n.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (show 2≤n by omega)
  rw [← edge_fraction G hn,abs_lt] at hx
  have ht := (abs_lt.mp (hg f)).1
  refine ⟨n,h₀,d,G,(lt_div_iff₀ hp).mp ?_,(div_lt_iff₀ hp).mp ?_,
    (lt_div_iff₀ (by positivity : 0<(n:ℝ)^((3:ℝ)/2))).mp ?_⟩
  · linarith
  · linarith
  change -(ε) < graphEnergy G.graph / (n:ℝ)^((3:ℝ)/2) - Real.sqrt 5/6 at ht
  linarith

end Witnesses

end FlatGraphs.Appendix
