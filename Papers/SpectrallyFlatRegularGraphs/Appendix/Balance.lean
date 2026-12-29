import Papers.SpectrallyFlatRegularGraphs.Appendix.Move

/-! # Exact decrease of the degree deviation and the full edit budget -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Edit
variable {n d m : ℕ}

lemma improve (F : Sized n m) {x y : Fin n}
    (hx : d < F.graph.degree x) (hy : F.graph.degree y < d) :
    ∃ H : Sized n m, dev H.graph d = dev F.graph d-2 ∧ cost F.graph H.graph ≤ 4 := by
  let G := F.graph
  obtain ⟨z,hz,h₁,h₂⟩ := surplus G hx hy
  obtain ⟨H,hdec,ha⟩ := move_matrix G hz h₁ h₂
  have hxy : x ≠ y := by rintro rfl; omega
  have hd (i) : deg H i = deg G i - atVertex x i + atVertex y i := by
    rw [← sum_row,← sum_row]
    simp only [ha,sum_add_distrib,sum_sub_distrib,edge_sum]
    ring
  have hc : H.edgeFinset.card = m := by
    have he : ∑ i, deg H i = ∑ i, deg G i := by
      simp only [hd,sum_add_distrib,sum_sub_distrib,at_sum]; ring
    rw [sum_deg,sum_deg] at he
    exact (show H.edgeFinset.card = G.edgeFinset.card by exact_mod_cast
      (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he)).trans F.count
  have hu : ∀ i, |deg H i-d| = |deg G i-d| - atVertex x i - atVertex y i := by
    intro i
    rw [hd]
    by_cases h : i=x
    · subst i
      have hh : (d:ℝ)+1 ≤ deg G x := by unfold deg; exact_mod_cast hx
      simp only [atVertex,ite_true,if_neg hxy,add_zero,sub_zero]
      rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)]
      ring
    by_cases g : i=y
    · subst i
      have hh : deg G y + 1 ≤ (d:ℝ) := by unfold deg; exact_mod_cast hy
      simp only [atVertex,ite_true,if_neg h,sub_zero]
      rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)]
      ring
    simp [atVertex,h,g]
  refine ⟨{graph:=H,count:=hc},?_,?_⟩
  · change dev H d = dev G d - 2
    simp only [dev,hu,sum_sub_distrib,at_sum]
    ring
  change cost G H ≤ 4
  have hh (i j) : |G.adjMatrix ℝ i j - H.adjMatrix ℝ i j| ≤ edge x z i j + edge y z i j := by
    rw [ha,abs_le]
    constructor <;> linarith [edge_nonneg x z i j,edge_nonneg y z i j]
  apply (sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => hh i j).trans
  simp only [sum_add_distrib,edge_sum,at_sum]
  norm_num

lemma imbalance (F : Sized n m) (he : n*d = 2*m) (h : ¬F.graph.IsRegularOfDegree d) :
    ∃ x y, d < F.graph.degree x ∧ F.graph.degree y < d := by
  have hh : ∑ i, F.graph.degree i = ∑ _ : Fin n, d := by
    rw [F.graph.sum_degrees_eq_twice_card_edges,F.count,← he]
    simp
  have hx : ∃ x, d < F.graph.degree x := by
    by_contra! hc
    apply h
    intro i
    by_contra hi
    exact (sum_lt_sum (fun j _ => hc j) ⟨i,mem_univ i,lt_of_le_of_ne (hc i) hi⟩).ne hh
  obtain ⟨x,hx⟩ := hx
  by_contra! hc
  exact (sum_lt_sum (fun j _ => hc x j hx) ⟨x,mem_univ x,hx⟩).ne hh.symm

theorem move_all (F : Sized n m) (he : n*d = 2*m) :
    ∃ G : Regular n d, cost F.graph G.graph ≤ 2*dev F.graph d := by
  classical
  letI := Fintype.ofFinite (Sized n m)
  let s := univ.filter (fun H : Sized n m =>
    cost F.graph H.graph + 2*dev H.graph d ≤ 2*dev F.graph d)
  have hs : s.Nonempty := ⟨F,mem_filter.mpr ⟨mem_univ _,by rw [refl,zero_add]⟩⟩
  obtain ⟨H,hH,hmin⟩ := exists_min_image s (fun J => dev J.graph d) hs
  have hh := (mem_filter.mp hH).2
  by_cases h : H.graph.IsRegularOfDegree d
  · exact ⟨⟨H.graph,h⟩,le_trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (dev_nonneg H.graph d))) hh⟩
  obtain ⟨x,y,hx,hy⟩ := imbalance H he h
  obtain ⟨K,hk,hc⟩ := improve H hx hy
  have ht : K ∈ s := mem_filter.mpr ⟨mem_univ _,by
    linarith [triangle F.graph H.graph K.graph]⟩
  have hl : dev H.graph d ≤ dev K.graph d := hmin K ht
  linarith

/-- The graph with the correct number of edges need not be close in maximum degree. -/
theorem regularize (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : d < n) (he : Even (n*d)) :
    ∃ F : Regular n d, cost G F.graph ≤ 5*dev G d ∧
      graphEnergy G ≤ graphEnergy F.graph + Real.sqrt (5*n*dev G d) := by
  obtain ⟨m,hm⟩ := even_iff_two_dvd.mp he
  obtain ⟨J,hj⟩ := exact_size G hd hm
  obtain ⟨F,hf⟩ := move_all J hm
  have hh : cost G F.graph ≤ 5*dev G d := by
    linarith [triangle G J.graph F.graph,compare_dev G J.graph d]
  refine ⟨F,hh,(energy G F.graph).trans (add_le_add le_rfl (Real.sqrt_le_sqrt ?_))⟩
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) n)]

end Edit

end FlatGraphs.Appendix
