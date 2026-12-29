import Papers.SpectrallyFlatRegularGraphs.Appendix.NetGraph
import Papers.SpectrallyFlatRegularGraphs.Appendix.CoverRadius

/-! # Both nonconstant eigenvalues of the net graph -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Net
open scoped Matrix.Norms.L2Operator
open Mathon
variable {F : Type} [Field F] [DecidableEq F]

variable [Fintype F] (s : Finset (Option F))

theorem eigenline (i : Option F) :
    ∃ x : F × F → ℝ, x ≠ 0 ∧ ∑ z, x z = 0 ∧
      net s *ᵥ x = ((if i∈s then (Fintype.card F:ℝ) else 0)-s.card) • x := by
  let f : F → ℝ := fun a => (if a=0 then 1 else 0) - (if a=1 then 1 else 0)
  let x : F × F → ℝ := fun y => f (form i y)
  have hf : ∑ a, f a = 0 := by simp [f,sum_sub_distrib]
  have h0 (j : Option F) (h : j ≠ i) : parallel j *ᵥ x = 0 := by
    ext y
    exact (cross_action j i h y f).trans hf
  have hi : parallel i *ᵥ x = (Fintype.card F:ℝ) • x := by
    ext y; exact single_action i y f
  refine ⟨x,?_,?_,?_⟩
  · intro h
    have := congrFun h 0
    simp [x,f,form,alt] at this
  · exact (lines i f).trans (by rw [hf,mul_zero])
  rw [act,pencil_action,sub_smul]
  by_cases h : i ∈ s
  · rw [if_pos h,sum_eq_single_of_mem i h (fun j _ hn => h0 j hn),hi]
  rw [if_neg h,zero_smul,sum_eq_zero (fun j hj => h0 j (ne_of_mem_of_not_mem hj h))]

theorem net_radius (ht : 0 < s.card) (hu : s.card < Fintype.card F) :
    ∃ G : Regular (Fintype.card F ^ 2) (s.card*(Fintype.card F-1)),
      (∃ e : Fin (Fintype.card F ^ 2) ≃ F × F, ∀ i j,
        G.graph.adjMatrix ℝ i j = net s (e i) (e j)) ∧
      radius G.graph (s.card*(Fintype.card F-1)) =
        max (Fintype.card F - (s.card:ℝ)) s.card := by
  let q := Fintype.card F
  let d := s.card*(q-1)
  have hn : 0<q^2 := by have : 0<q := Fintype.card_pos; positivity
  have hex : Fintype.card (F × F) = q^2 := by rw [Fintype.card_prod,sq]
  obtain ⟨G,e,he⟩ := (regular s).graph hex
  refine ⟨G,⟨e,he⟩,?_⟩
  haveI : NeZero (q^2) := ⟨hn.ne'⟩
  have hk : 0 ≤ (q:ℝ) - s.card := sub_nonneg.mpr (by exact_mod_cast hu.le)
  have ha (i : Option F) : |(if i ∈ s then (q:ℝ) else 0)-s.card| ≤ radius G.graph d := by
    obtain ⟨x,hx,hz,h⟩ := eigenline s i
    apply (radius_le_iff G.regular (show 0 ≤ radius G.graph d from norm_nonneg _)).mp
      le_rfl _ (x ∘ e)
    · intro h'
      apply hx
      ext y
      simpa using congrFun h' (e.symm y)
    · exact (e.sum_comp x).trans hz
    · rw [transport_vector e he,h]; rfl
  apply le_antisymm
  · refine (radius_le_iff G.regular (le_max_of_le_right (by positivity))).mpr ?_
    intro a v hv hz h
    have he' (i j) : net s i j = G.graph.adjMatrix ℝ (e.symm i) (e.symm j) := by
      rw [he,e.apply_symm_apply,e.apply_symm_apply]
    have hv' : v ∘ e.symm ≠ 0 := by
      intro h'
      apply hv
      ext y
      simpa using congrFun h' (e y)
    have hh : net s *ᵥ (v ∘ e.symm) = a • (v ∘ e.symm) := by
      rw [transport_vector e.symm he',h]; rfl
    rcases eigen s hv' ((e.symm.sum_comp v).trans hz) hh with rfl|rfl
    · rw [abs_of_nonneg hk]; exact le_max_left _ _
    rw [abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]; exact le_max_right _ _
  obtain ⟨i,hi⟩ := card_pos.mp ht
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show s.card < (univ : Finset (Option F)).card by rw [card_univ,Fintype.card_option]; omega)
  have h₁ := ha i
  have h₂ := ha j
  rw [if_pos hi,abs_of_nonneg hk] at h₁
  rw [if_neg hj,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)] at h₂
  exact max_le h₁ h₂

end Net

end FlatGraphs.Appendix
