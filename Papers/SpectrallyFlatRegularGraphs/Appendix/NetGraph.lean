import Papers.SpectrallyFlatRegularGraphs.Appendix.AffineNet

/-! # Selected direction classes give a simple regular graph -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Net
open Mathon
variable {F : Type} [Field F] [DecidableEq F]

variable [Fintype F] (s : Finset (Option F))

def pencil := ∑ i ∈ s, parallel i

def net : Matrix (F × F) (F × F) ℝ := pencil s - (s.card:ℝ) • (1 : Matrix (F × F) (F × F) ℝ)

omit [Fintype F] in
theorem no_loop (x : F × F) : net s x x = 0 := by
  simp [net,pencil,Matrix.sum_apply,parallel]

omit [Fintype F] in
theorem unique_line {x y : F × F} (h : x ≠ y) :
    net s x y = if ∃ i ∈ s, form i x = form i y then 1 else 0 := by
  obtain ⟨i,hi⟩ := direction h
  simp only [net,Matrix.sub_apply,Matrix.smul_apply,one_apply_ne h,smul_zero,sub_zero,pencil,
    Matrix.sum_apply,parallel,of_apply,hi]
  simp

theorem regular : Adjacency (net s) (s.card*(Fintype.card F-1)) where
  herm := by
    ext x y
    simp only [conjTranspose_apply,star_trivial]
    by_cases h : x=y
    · subst y; rfl
    rw [unique_line s h,unique_line s (Ne.symm h)]
    simp only [eq_comm]
  bit i j := by
    by_cases h : i=j
    · subst j; exact .inl (no_loop s i)
    rw [unique_line s h]; split <;> simp
  loop := no_loop s
  rows x := by
    have hp : 0 < Fintype.card F := Fintype.card_pos
    simp only [net,pencil,Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,sum_sub_distrib,
      smul_eq_mul,← mul_sum,Matrix.one_apply,Fintype.sum_ite_eq,sum_comm (s:=univ) (t:=s),rows,sum_const,nsmul_eq_mul,
      Nat.cast_mul,Nat.cast_sub hp,Nat.cast_one]
    ring

lemma pencil_action (x : F × F → ℝ) :
    pencil s *ᵥ x = ∑ i ∈ s, parallel i *ᵥ x := by
  exact sum_mulVec _ _ _

lemma pencil_square (x : F × F → ℝ) (hx : (∑ i, x i)=0) :
    pencil s *ᵥ (pencil s *ᵥ x) = (Fintype.card F:ℝ) • (pencil s *ᵥ x) := by
  have hh : flat 1 *ᵥ x = 0 := by ext i; simp [mulVec,dotProduct,hx]
  rw [pencil_action s x,mulVec_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro j hj
  rw [pencil_action]
  rw [sum_eq_single_of_mem j hj]
  · rw [mulVec_mulVec,product,if_pos rfl,smul_mulVec]
  intro i _ hn
  rw [mulVec_mulVec,product,if_neg hn,hh]

lemma act (x : F × F → ℝ) :
    net s *ᵥ x = pencil s *ᵥ x - (s.card:ℝ) • x := by
  rw [net,sub_mulVec,smul_mulVec,one_mulVec]

lemma eigen {x : F × F → ℝ} (hx : x ≠ 0) (hz : (∑ i, x i)=0) {a : ℝ}
    (he : net s *ᵥ x = a • x) :
    a = Fintype.card F - (s.card:ℝ) ∨ a = -(s.card:ℝ) := by
  rw [act,sub_eq_iff_eq_add,← add_smul] at he
  have ht := pencil_square s x hz
  rw [he,mulVec_smul,he,smul_smul,smul_smul] at ht
  have hr := smul_left_injective ℝ hx ht
  have hw : (a+s.card-Fintype.card F)*(a+s.card) = 0 := by linarith
  rcases mul_eq_zero.mp hw with h|h
  · exact .inl (by linarith)
  exact .inr (by linarith)

end Net

end FlatGraphs.Appendix
