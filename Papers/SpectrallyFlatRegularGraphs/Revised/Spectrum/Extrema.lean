import Papers.SpectrallyFlatRegularGraphs.Revised.Energy.Sizes

/-! ## Koolen–Moulton estimate at the exact average degree -/
noncomputable section
namespace FlatGraphs.Revised
open Finset Filter Topology

theorem decreasing_tail {a x y v : ℝ} (hv : 1 ≤ v) (ha : 1 ≤ a) (hx : a ≤ x)
    (hy : y^2 ≤ v * ((v+1)*a - x^2)) :
    x+y ≤ a + Real.sqrt (v*((v+1)*a-a^2)) := by
  let u := Real.sqrt (v*((v+1)*a-a^2))
  have hv0 := zero_le_one.trans hv
  have ha0 := zero_le_one.trans ha
  have hd : 0 ≤ x-a := sub_nonneg.mpr hx
  have hx0 := ha0.trans hx
  have ht : v*((v+1)*a-x^2) ≤ v*((v+1)*a-a^2) :=
    mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (pow_le_pow_left₀ ha0 hx 2)) hv0
  have hu : u^2 = v*((v+1)*a-a^2) := Real.sq_sqrt ((sq_nonneg _).trans (hy.trans ht))
  have hup : 0 ≤ u := Real.sqrt_nonneg _
  have h₁ : u ≤ v*a := by
    apply (sq_le_sq₀ hup (by positivity)).mp
    rw [hu]
    have hh := mul_nonneg (by positivity : 0 ≤ v*(v+1)*a) (sub_nonneg.mpr ha)
    linarith only [hh]
  have h₂ : x-a ≤ u := by
    apply (sq_le_sq₀ hd hup).mp
    rw [hu]
    have h := le_mul_of_one_le_left (sq_nonneg (x-a)) hv
    have hi : v*(x-a)^2 ≤ v*(x^2-a^2) :=
      mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hd ha0]) hv0
    linarith only [h,hi,hy,sq_nonneg y]
  have hz : y ≤ u-(x-a) := by
    apply (le_abs_self _).trans
    apply (sq_le_sq₀ (abs_nonneg _) (sub_nonneg.mpr h₂)).mp
    rw [sq_abs]
    have h₃ : 2*u ≤ v*(x+a) := by linarith [mul_le_mul_of_nonneg_left hx hv0]
    nlinarith only [hy,hu,mul_le_mul_of_nonneg_right h₃ hd,sq_nonneg (x-a)]
  change x+y ≤ a+u
  linarith

open Matrix
variable {n m : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem KM (hm : G.edgeFinset.card = m) (h : n ≤ 2*m) :
    graphEnergy G ≤ 2*(m:ℝ)/n + Real.sqrt (((n:ℝ)-1)*(2*m-(2*(m:ℝ)/n)^2)) := by
  have hn := NeZero.pos n
  have ht : 2 ≤ n := by
    by_contra! e
    have hc : m ≤ n.choose 2 := hm ▸ (by simpa using G.card_edgeFinset_le_card_choose_two)
    rw [Nat.choose_eq_zero_of_lt e] at hc
    omega
  have hp : (0:ℝ) < n := by positivity
  have hh : (2:ℝ) ≤ n := by exact_mod_cast ht
  have ha : 1 ≤ 2*(m:ℝ)/n := (one_le_div hp).mpr (by exact_mod_cast h)
  let l := (adjHermitian G).eigenvalues
  obtain ⟨i,_,hi,_⟩ := top_mode G
  rw [hm] at hi
  have hx : 2*(m:ℝ)/n ≤ l i :=
    (div_le_iff₀ hp).mpr (by rw [mul_comm (l i)]; exact hi)
  have he : ∑ j, l j ^ 2 = 2*(m:ℝ) := by
    rw [← hm,← trace_graph G,trace_pow_spectral (adjHermitian G)]
  change (∑ j, |l j|) ≤ _
  rw [← add_sum_erase _ _ (mem_univ i),abs_of_nonneg (zero_le_one.trans (ha.trans hx))]
  have hk : ((n:ℝ)-1+1)*(2*(m:ℝ)/n) = 2*m := by rw [sub_add_cancel,mul_div_cancel₀ _ hp.ne']
  have hs := sum_mul_sq_le_sq_mul_sq (univ.erase i) (fun _ => (1:ℝ)) (fun j => |l j|)
  simp only [one_mul,one_pow,sum_const,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,sq_abs,Nat.cast_sub hn,Nat.cast_one] at hs
  rw [sum_erase_eq_sub (f:=fun j => l j ^ 2) (mem_univ _),he] at hs
  simpa only [hk] using decreasing_tail (v:=(n:ℝ)-1) (by linarith) ha hx
    (y:=∑ j ∈ univ.erase i, |l j|) (by rw [hk]; exact hs)

end FlatGraphs.Revised
end

/-! ## Rounding the average degree to a nearest admissible integer, with either parity -/
noncomputable section
namespace FlatGraphs.Revised
open Finset Filter Topology

variable {n m d : ℕ}

theorem degree_within (hn : 0 < n) (hm : m ≤ n.choose 2) :
    ∃ d : ℕ, d < n ∧ Even (n*d) ∧ |(d:ℝ)-2*m/n| ≤ 1 := by
  have hp : (0:ℝ) < n := by positivity
  have hi : 2*m ≤ n*(n-1) := by rw [Nat.choose_two_right] at hm;omega
  have hlo : evenFloor n m*n ≤ 2*m := by
    rw [evenFloor,mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
  have hhi : 2*m < (evenFloor n m + 2)*n := by
    have h : m < (m/n+1)*n := by rw [mul_comm];exact Nat.lt_mul_div_succ _ hn
    rw [evenFloor,← show 2*(m/n+1) = 2*(m/n)+2 by ring,mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left h (by decide)
  have h₁ : (evenFloor n m:ℝ)*n ≤ 2*m := by exact_mod_cast hlo
  have h₂ : 2*(m:ℝ) < ((evenFloor n m:ℝ)+2)*n := by exact_mod_cast hhi
  obtain ⟨hd,he⟩ := floor_valid hn hm
  by_cases h : 2*m ≤ (evenFloor n m+1)*n
  · have h₃ : 2*(m:ℝ) ≤ ((evenFloor n m:ℝ)+1)*n := by exact_mod_cast h
    refine ⟨_,hd,he,?_⟩
    rw [abs_le]
    constructor <;> linarith [(le_div_iff₀ hp).mpr h₁,(div_le_iff₀ hp).mpr h₃]
  have h₃ : ((evenFloor n m:ℝ)+1)*n < 2*m := by exact_mod_cast lt_of_not_ge h
  have h₄ : evenFloor n m+1 < n-1 := Nat.lt_of_mul_lt_mul_right
    ((lt_of_not_ge h).trans_le (hi.trans_eq (Nat.mul_comm n _)))
  refine ⟨evenFloor n m+2,by omega,?_,?_⟩
  · rw [mul_add]
    exact he.add (even_two.mul_left _)
  rw [abs_le,Nat.cast_add,Nat.cast_ofNat]
  constructor <;> linarith [(lt_div_iff₀ hp).mpr h₃,(div_lt_iff₀ hp).mpr h₂]

def Nearest (n m d : ℕ) : Prop :=
  d < n ∧ Even (n*d) ∧ |(d:ℝ)-2*m/n| ≤ 1 ∧
  ∀ j : ℕ, j < n → Even (n*j) → |(d:ℝ)-2*m/n| ≤ |(j:ℝ)-2*m/n|

theorem nearest_exists (hn : 0 < n) (hm : m ≤ n.choose 2) : ∃ d, Nearest n m d := by
  obtain ⟨r,hr,he,hc⟩ := degree_within hn hm
  let t := (range n).filter (fun j => Even (n*j))
  have hh : r ∈ t := mem_filter.mpr ⟨mem_range.mpr hr,he⟩
  obtain ⟨s,hs,hi⟩ := exists_min_image t (fun j => |(j:ℝ)-2*m/n|) ⟨r,hh⟩
  obtain ⟨hs₁,hs₂⟩ := mem_filter.mp hs
  exact ⟨s,mem_range.mp hs₁,hs₂,(hi r hh).trans hc,fun j hj hk =>
    hi j (mem_filter.mpr ⟨mem_range.mpr hj,hk⟩)⟩

theorem Nearest.close (h : Nearest n m d) :
    |density n d - edgeDensity n m| ≤ 1/(n:ℝ) := by
  have he : density n d - edgeDensity n m = ((d:ℝ)-2*m/n)/n := by
    rw [density,edgeDensity,sub_div,div_div,sq]
  rw [he,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  exact div_le_div_of_nonneg_right h.2.2.1 (by positivity)

end FlatGraphs.Revised
end

/-! ## Exact deletions and the Frobenius bound in either direction -/
noncomputable section
namespace FlatGraphs.Revised
open Finset Filter Topology

open Matrix
variable {n m : ℕ} (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]

theorem erase_edges (h : m ≤ G.edgeFinset.card) :
    ∃ F : Sized n m, F.graph ≤ G := by
  classical
  obtain ⟨S,hS,he⟩ := exists_subset_card_eq h
  let J := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))
  letI : Fintype J.edgeSet := J.fintypeEdgeSet
  have hc : J.edgeFinset = S := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      change s(i,j) ∈ J.edgeFinset ↔ _
      rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet]
      constructor
      · exact fun hh => hh.1
      intro hi
      have hj : G.Adj i j := by simpa using hS hi
      exact ⟨hi,hj.ne⟩
  exact ⟨{graph:=J,count:=(congrArg Finset.card hc).trans he},
    SimpleGraph.edgeFinset_subset_edgeFinset.mp (by rw [hc]; exact hS)⟩

theorem square_difference (h : G ≤ H) :
    ((G.adjMatrix ℝ - H.adjMatrix ℝ)^2).trace =
      2*((H.edgeFinset.card:ℝ)-G.edgeFinset.card) := by
  rw [mul_sub,← trace_graph,← trace_graph]
  simp only [sq,Matrix.trace,diag_apply,Matrix.mul_apply,← sum_sub_distrib,Matrix.sub_apply]
  refine sum_congr rfl (fun i _ => sum_congr rfl fun j _ => ?_)
  rw [SimpleGraph.adjMatrix_apply,SimpleGraph.adjMatrix_apply,SimpleGraph.adjMatrix_apply,
    SimpleGraph.adjMatrix_apply]
  by_cases hG : G.Adj i j
  · simp [hG,hG.symm,h hG,(h hG).symm]
  have hG' : ¬ G.Adj j i := fun hh => hG hh.symm
  have hh : H.Adj j i ↔ H.Adj i j := H.adj_comm j i
  by_cases hH : H.Adj i j <;> simp [hG,hG',hh,hH]

theorem edit_either (h : G ≤ H ∨ H ≤ G) :
    |graphEnergy G-graphEnergy H| ≤
      Real.sqrt (n*(2 * |(H.edgeFinset.card:ℝ)-G.edgeFinset.card|)) := by
  have hh : ((G.adjMatrix ℝ - H.adjMatrix ℝ)^2).trace =
      2 * |(H.edgeFinset.card:ℝ)-G.edgeFinset.card| := by
    rcases h with h|h
    · rw [square_difference G H h,abs_of_nonneg (sub_nonneg.mpr
        (Nat.cast_le.mpr (card_le_card (SimpleGraph.edgeFinset_mono h))))]
    rw [← neg_sub (H.adjMatrix ℝ),neg_sq,square_difference H G h,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr
        (card_le_card (SimpleGraph.edgeFinset_mono h))))]
  have h₁ := energy_compare (adjHermitian G) (adjHermitian H)
  have h₂ := energy_compare (adjHermitian H) (adjHermitian G)
  rw [hh,Fintype.card_fin] at h₁
  rw [← neg_sub (G.adjMatrix ℝ),neg_sq,hh,Fintype.card_fin] at h₂
  rw [abs_le,graphEnergy,graphEnergy]
  constructor <;> linarith

end FlatGraphs.Revised
end

/-! ## Editing the nearest valid regular graph to the prescribed number of edges -/
noncomputable section
namespace FlatGraphs.Revised
open Finset Filter Topology

variable {n m d : ℕ}

theorem Nearest.edges (h : Nearest n m d) (G : Regular n d) :
    2 * |(m:ℝ)-G.graph.edgeFinset.card| ≤ n := by
  have hi := G.graph.sum_degrees_eq_twice_card_edges
  simp only [G.regular _,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hi
  have hr : (n:ℝ)*d = 2*G.graph.edgeFinset.card := by exact_mod_cast hi
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt h.1
  have hu := mul_le_mul_of_nonneg_left h.2.2.1 hn.le
  have hh : |(n:ℝ)*((d:ℝ)-2*m/n)| ≤ n := by
    rw [abs_mul,abs_of_pos hn];simpa using hu
  rw [mul_sub,mul_div_cancel₀ _ hn.ne',hr,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_sub_comm] at hh
  exact hh

theorem Nearest.edited (h : Nearest n m d) (hm : m ≤ n.choose 2) (G : Regular n d) :
    ∃ F : Sized n m, (G.graph ≤ F.graph ∨ F.graph ≤ G.graph) ∧
      2 * |(F.graph.edgeFinset.card:ℝ)-G.graph.edgeFinset.card| ≤ n ∧
      |graphEnergy G.graph-graphEnergy F.graph| ≤ n := by
  have aux : ∃ F : Sized n m, G.graph ≤ F.graph ∨ F.graph ≤ G.graph := by
    rcases le_total G.graph.edgeFinset.card m with hg|hg
    · obtain ⟨F,hdec,hf,hc⟩ := extend_edges G.graph hg hm
      exact ⟨{graph:=F,count:=hc},Or.inl hf⟩
    obtain ⟨F,hf⟩ := erase_edges G.graph hg
    exact ⟨F,Or.inr hf⟩
  obtain ⟨F,hf⟩ := aux
  have ht := h.edges G
  have hc : 2 * |(F.graph.edgeFinset.card:ℝ)-G.graph.edgeFinset.card| ≤ n := by
    rw [F.count]; exact ht
  refine ⟨F,hf,hc,(edit_either G.graph F.graph hf).trans ?_⟩
  rw [Real.sqrt_le_iff,sq]
  exact ⟨by positivity,mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)⟩

end FlatGraphs.Revised
end
