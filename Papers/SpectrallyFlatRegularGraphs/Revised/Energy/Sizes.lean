import Papers.SpectrallyFlatRegularGraphs.Revised.Energy.Graphs
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Oracle

/-! ## Comparing the two energy normalizations -/
noncomputable section
namespace FlatGraphs
open Filter Topology
variable {n m : ℕ}

lemma scale_distance {p q : ℝ} (hn : 0 < n)
    (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q) (he : q-p ≤ 2/(n:ℝ)) :
    |Real.sqrt (n*p*(1-p)) - Real.sqrt (n*q*(1-q))| ≤ 2 := by
  have hb : |(n:ℝ)*p*(1-p)-n*q*(1-q)| ≤ 2 := by
    rw [show (n:ℝ)*p*(1-p)-n*q*(1-q) = ((q-p)*n)*(p+q-1) by ring,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)).trans
      (by rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hpq) (by positivity))]
          exact (le_div_iff₀ (by positivity)).mp he)
  have hx : 0 ≤ n*p*(1-p) := by
    have : 0 ≤ 1-p := by linarith
    positivity
  have hy : 0 ≤ n*q*(1-q) := by
    have : 0 ≤ 1-q := by linarith
    have := hp.trans hpq
    positivity
  rw [abs_le] at hb ⊢
  constructor
  · rw [neg_le_sub_iff_le_add]
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hx,Real.sqrt_nonneg (n*p*(1-p))]⟩
  · apply sub_le_iff_le_add.mpr
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt hy,Real.sqrt_nonneg (n*q*(1-q))]⟩

end FlatGraphs
end

/-! ## Interpolating the edge count by fewer than n insertions -/
noncomputable section
namespace FlatGraphs
open SimpleGraph Finset
variable {n d m : ℕ}

theorem extend_edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.edgeFinset.card ≤ m) (hm : m ≤ n.choose 2) :
    ∃ (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj), G ≤ H ∧ H.edgeFinset.card = m := by
  classical
  have ht : m ≤ (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
    rwa [card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
  obtain ⟨S,hS,hS',he⟩ := exists_subsuperset_card_eq (edgeFinset_mono le_top) hG ht
  let H := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))
  refine ⟨H,inferInstance,?_,?_⟩
  · intro i j hij
    have h : s(i,j) ∈ G.edgeFinset := by simpa using hij
    exact ⟨hS h,hij.ne⟩
  · rw [← he]
    apply congrArg Finset.card
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      simp [H]
      exact fun h => by simpa using hS' h

def evenFloor (n m : ℕ) := 2*(m/n)

lemma floor_valid (hn : 0 < n) (hm : m ≤ n.choose 2) :
    evenFloor n m < n ∧ Even (n*evenFloor n m) := by
  have he : 2*m ≤ n*(n-1) := by rw [Nat.choose_two_right] at hm; omega
  have hl : (m/n)*n ≤ m := Nat.div_mul_le_self _ _
  constructor
  · suffices evenFloor n m * n < n * n from Nat.lt_of_mul_lt_mul_right this
    calc
      evenFloor n m * n = 2*((m/n)*n) := by rw [evenFloor,mul_assoc]
      _ ≤ 2*m := by omega
      _ ≤ n*(n-1) := he
      _ < n*n := Nat.mul_lt_mul_of_pos_left (by omega) hn
  · unfold evenFloor
    exact Even.mul_left (even_two.mul_right _) _

lemma floor_edges (G : Regular n (evenFloor n m)) :
    G.graph.edgeFinset.card = m/n*n := by
  have he := G.graph.sum_degrees_eq_twice_card_edges
  simp only [G.regular _,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,evenFloor] at he
  rw [mul_left_comm,mul_comm n] at he
  omega

end FlatGraphs
end

/-! ## A maximum over all graphs of a fixed order and size -/
noncomputable section
namespace FlatGraphs
open Finset

structure Sized (n m : ℕ) where
  graph : SimpleGraph (Fin n)
  [decAdj : DecidableRel graph.Adj]
  count : graph.edgeFinset.card = m

attribute [instance] Sized.decAdj

namespace Sized
variable {n m : ℕ}

lemma graph_injective : Function.Injective (graph (n := n) (m := m)) := by
  intro a b eq
  obtain @⟨G,hg,hd⟩ := a
  obtain @⟨H,hh,he⟩ := b
  change G = H at eq
  subst H
  cases Subsingleton.elim hg hh
  rfl

instance : Finite (Sized n m) := Finite.of_injective graph graph_injective

theorem extend (G : Regular n (evenFloor n m)) (hn : 0 < n) (hm : m ≤ n.choose 2) :
    ∃ H : Sized n m, G.graph ≤ H.graph ∧ graphEnergy G.graph ≤ graphEnergy H.graph + 2*n := by
  obtain ⟨H,hH,hle,hcard⟩ := extend_edges G.graph (by rw [floor_edges]; exact Nat.div_mul_le_self _ _) hm
  refine ⟨{graph := H, count := hcard},hle,(edit_energy _ H hle).trans ?_⟩
  apply add_le_add le_rfl
  rw [floor_edges,hcard]
  have hb : (m:ℝ) ≤ ((m/n*n:ℕ):ℝ) + n := by
    exact_mod_cast (show m ≤ m/n*n+n by
      have he := Nat.mod_add_div m n
      rw [mul_comm n] at he
      have := Nat.mod_lt m hn
      omega)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg n),sq_nonneg (n:ℝ)]

theorem maximum (hn : 0 < n) (hm : m ≤ n.choose 2) :
    ∃ G : Sized n m, ∀ H : Sized n m, graphEnergy H.graph ≤ graphEnergy G.graph := by
  letI := Fintype.ofFinite (Sized n m)
  obtain ⟨hd,hp⟩ := floor_valid hn hm
  obtain ⟨H,_⟩ := extend (Oracle.fallback hd hp).asRegular hn hm
  obtain ⟨G,_,hg⟩ := exists_max_image univ (fun G : Sized n m => graphEnergy G.graph)
    (univ_nonempty_iff.mpr ⟨H⟩)
  exact ⟨G,fun K => hg K (mem_univ _)⟩

end Sized
end FlatGraphs
end

/-! ## Energy ratios for a prescribed number of edges -/
noncomputable section
namespace FlatGraphs
open Filter Topology

def Sized.energyRatio {n m : ℕ} (H : Sized n m) :=
  graphEnergy H.graph / (n*edgeScale n m)

end FlatGraphs
end
