import Mathlib.Algebra.Field.ZMod
import Papers.SpectrallyFlatRegularGraphs.Appendix.CosetMatrix

/-! # The dot product on scalar orbits and the loss of one diagonal entry -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Cosets
open Mathon
open scoped Classical Matrix.Norms.L2Operator
variable {F : Type} [Field F] {K : Subgroup Fˣ}

def dot (x y : F × F) : F := x.1*y.1+x.2*y.2

theorem dot_orbits (x y : Vertex K) (a b : K) :
    inside K (dot (item (x,a)) (item (y,b))) ↔ inside K (dot (point x) (point y)) := by
  have h : dot (item (x,a)) (item (y,b)) = ((a:Fˣ):F)*(((b:Fˣ):F)*dot (point x) (point y)) := by
    simp only [item_eq,dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  rw [h,mul_inside,mul_inside]

def furedi (K : Subgroup Fˣ) : SimpleGraph (Vertex K) where
  Adj x y := x ≠ y ∧ inside K (dot (point x) (point y))
  symm := by
    intro x y h
    have he : dot (point y) (point x) = dot (point x) (point y) := by unfold dot; ring
    exact ⟨h.1.symm, he.symm ▸ h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma rotated (x : Vertex K) : ∃ u : Vertex K, ∀ y,
    inside K (dot (point x) (point y)) ↔ Adjacent u y := by
  let v := ((point x).2,-(point x).1)
  have hp : point x ≠ 0 := by
    exact smul_ne_zero (Units.ne_zero _) (base_neq x.1)
  have h : v ≠ 0 := by
    intro hv
    have he := congrArg Prod.fst hv
    have ha := congrArg Prod.snd hv
    exact hp (Prod.ext (neg_eq_zero.mp ha) he)
  obtain ⟨⟨u,a⟩,hu⟩ := item_surj K h
  refine ⟨u,fun y => ?_⟩
  have hh : dot (point x) (point y) = alt (item (u,a)) (point y) := by
    rw [hu]; unfold alt v dot; ring
  have he : alt (item (u,a)) (point y) = ((a:Fˣ):F)*alt (point u) (point y) := by
    simpa only [one_smul,mul_one,item_eq] using
      (alt_scale (point u) (point y) ((a:Fˣ):F) 1)
  rw [hh,he,mul_inside]
  rfl

variable [Fintype F] [Fintype (Fˣ ⧸ K)]

theorem degree (x : Vertex K) : (furedi K).degree x +
    (if inside K (dot (point x) (point x)) then 1 else 0) = Fintype.card F := by
  obtain ⟨u,hu⟩ := rotated x
  have he : ∑ y, cover K u y = (Fintype.card F:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp only [fiber_sum]
    rw [← add_sum_erase _ _ (mem_univ u.1),if_pos rfl,zero_add,
      sum_ite_of_false (fun _ hx => (mem_erase.mp hx).1),sum_const,
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_option,Nat.add_sub_cancel,
      nsmul_eq_mul,mul_one]
  have h (y) : cover K u y = (furedi K).adjMatrix ℝ x y +
      (if x=y then cover K u x else 0) := by
    rw [SimpleGraph.adjMatrix_apply]
    by_cases e : x=y
    · subst y; simp
    simp only [cover,of_apply,if_neg e,add_zero]
    exact if_congr ((hu y).symm.trans (and_iff_right e).symm) rfl rfl
  have hx := (furedi K).adjMatrix_mulVec_apply x (fun _ => (1:ℝ))
  simp only [mulVec,dotProduct,mul_one,sum_const,nsmul_eq_mul,
    SimpleGraph.card_neighborFinset_eq_degree] at hx
  rw [sum_congr rfl (fun y _ => h y),sum_add_distrib,hx,Fintype.sum_ite_eq] at he
  simp only [cover,of_apply,← hu] at he
  exact_mod_cast he

/-- Deleting the diagonal can actually give both degrees, even in the same
graph. The two directions have dot squares 1 and 0. -/
theorem two_degrees (K : Subgroup Fˣ) [Fintype (Fˣ ⧸ K)] (a : F) (ha : a*a+1=0) :
    ∃ x y : Vertex K, x ≠ y ∧ (furedi K).degree x + 1 = Fintype.card F ∧
      (furedi K).degree y = Fintype.card F := by
  obtain ⟨⟨x,u⟩,hx⟩ := item_surj K (by simp : ((1:F),0) ≠ (0:F × F))
  obtain ⟨⟨y,v⟩,hy⟩ := item_surj K (by simp : (a,(1:F)) ≠ (0:F × F))
  have h₁ : inside K (dot (point x) (point x)) := by
    rw [← dot_orbits x x u u,hx]
    exact ⟨1,by simp [dot]⟩
  have h₂ : ¬inside K (dot (point y) (point y)) := by
    rw [← dot_orbits y y v v,hy]
    simp only [dot,one_mul,ha]
    rintro ⟨w,hw⟩
    exact (w:Fˣ).ne_zero hw
  have h := degree x
  have g := degree y
  rw [if_pos h₁] at h
  rw [if_neg h₂,add_zero] at g
  exact ⟨x,y,by intro he; subst y; contradiction,h,g⟩

def bothSizes (K : Subgroup Fˣ) [Fintype (Fˣ ⧸ K)] (d : ℕ) :=
  ∃ x y : Vertex K, x ≠ y ∧ (furedi K).degree x + 1 = d ∧ (furedi K).degree y = d

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The two degrees already occur over the field of five elements. -/
theorem example_five (S : Subgroup (ZMod 5)ˣ) [Fintype ((ZMod 5)ˣ ⧸ S)] :
    bothSizes (F:=ZMod 5) S 5 := by
  have aux {E : Type} [Field E] [Fintype E] (K : Subgroup Eˣ) [Fintype (Eˣ ⧸ K)]
      (a : E) (ha : a*a+1=0) : bothSizes K (Fintype.card E) :=
    two_degrees K a ha
  simpa only [ZMod.card] using aux (E:=ZMod 5) S 2 (by decide)

theorem canonical [Fintype K] [DecidableEq F] [DecidableEq (Fˣ ⧸ K)] :
    ‖matrix (K:=K) (fun i => i.out) - flat (((Fintype.card F:ℝ)-1)/Fintype.card (Site K))‖ ≤
      Real.sqrt (Fintype.card F) :=
  (full (K:=K) (fun i => i.out) out).2.2.2

end Cosets

end FlatGraphs.Appendix
