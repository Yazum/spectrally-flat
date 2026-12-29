import Papers.SpectrallyFlatRegularGraphs.Appendix.PolyTensor
import Papers.SpectrallyFlatRegularGraphs.Appendix.FourCycle
import Papers.SpectrallyFlatRegularGraphs.Appendix.Bipartite

/-! # Raising a degree by h with a cyclic block of size 4h -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

open scoped Kronecker
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} {h d : ℕ}
namespace Raise
open Turn

abbrev Layer (h : ℕ) := Fin 4 × Fin h

def turn (h : ℕ) : Matrix (Layer h) (Layer h) ℝ := P ⊗ₖ flat 1

def block (A : Matrix I I ℝ) (h : ℕ) :=
  A ⊗ₖ (1:Matrix (Layer h) (Layer h) ℝ) + (1:Matrix I I ℝ) ⊗ₖ turn h

lemma turn_bit (x y : Layer h) : turn h x y = 0 ∨ turn h x y = 1 := by
  rcases x with ⟨i,j⟩; rcases y with ⟨k,l⟩
  simpa only [turn,kronecker_apply,flat_apply,mul_one] using Turn.bit i k

lemma rows (x : Layer h) : ∑ y, turn h x y = h := by
  obtain ⟨i,j⟩ := x
  simp only [turn,Fintype.sum_prod_type,kronecker_apply,flat_apply,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,Turn.right,mul_one]

lemma cols (x : Layer h) : ∑ y, turn h y x = h := by
  obtain ⟨i,j⟩ := x
  simp only [turn,Fintype.sum_prod_type,kronecker_apply,flat_apply,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,Turn.left,mul_one]

lemma binary (ha : Adjacency A d) (h : ℕ) (x y : I × Layer h) :
    block A h x y = 0 ∨ block A h x y = 1 := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,l⟩ := y
  by_cases e : i=k
  · subst k; simpa only [block,add_apply,kronecker_apply,ha.loop,zero_mul,
      one_apply_eq,one_mul,zero_add] using turn_bit j l
  by_cases f : j=l <;> simp [block,e,f,ha.bit i k]

lemma out (ha : Adjacency A d) (h : ℕ) (x : I × Layer h) :
    ∑ y, block A h x y = (d:ℝ)+h := by
  obtain ⟨i,j⟩ := x
  rw [Fintype.sum_prod_type]
  simp only [block,add_apply,kronecker_apply,sum_add_distrib]
  simp [one_apply,mul_ite,ite_mul,ha.rows,rows]

lemma incoming (ha : Adjacency A d) (h : ℕ) (x : I × Layer h) :
    ∑ y, block A h y x = (d:ℝ)+h := by
  obtain ⟨i,j⟩ := x
  rw [Fintype.sum_prod_type]
  simp only [block,add_apply,kronecker_apply,sum_add_distrib]
  simp [one_apply,mul_ite,ite_mul,ha.symm _ i,ha.rows,cols]

lemma graph (ha : Adjacency A d) (h : ℕ) : Adjacency (bip (block A h)) (d+h) where
  herm := bip_herm _
  bit := by
    rintro (x|x) (y|y)
    · exact Or.inl rfl
    · exact binary ha h x y
    · exact binary ha h y x
    · exact Or.inl rfl
  loop := by rintro (x|x) <;> rfl
  rows := by rintro (x|x) <;> simp [bip,Fintype.sum_sum_type,out ha,incoming ha]

lemma gram (ha : A.IsHermitian) (h : ℕ) :
    block A h * (block A h)ᵀ = polyTensor A 1 (turn h + (turn h)ᵀ) (turn h * (turn h)ᵀ) := by
  have hs : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using ha.eq
  simp only [block,transpose_add,trans_kron,hs,transpose_one,add_mul,mul_add,
    ← mul_kronecker_mul,mul_one,one_mul,polyTensor,sq,kronecker_add]
  abel

lemma turn_gram (h : ℕ) :
    turn h * (turn h)ᵀ =
      (1:Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ ((h:ℝ) • (flat 1 : Matrix (Fin h) (Fin h) ℝ)) := by
  have ht : (flat 1 : Matrix (Fin h) (Fin h) ℝ)ᵀ = flat 1 := rfl
  rw [turn,trans_kron,ht,← mul_kronecker_mul,PPt,flat_mul_flat]
  simp [show (flat h : Matrix (Fin h) (Fin h) ℝ) = (h:ℝ) • flat 1 by ext; simp]

lemma turn_normal (h : ℕ) : (turn h)ᵀ * turn h = turn h * (turn h)ᵀ := by
  have ht : (flat 1 : Matrix (Fin h) (Fin h) ℝ)ᵀ = flat 1 := rfl
  rw [turn,trans_kron,ht,← mul_kronecker_mul,← mul_kronecker_mul,PPt,PtP]

lemma normal (ha : A.IsHermitian) (h : ℕ) :
    (block A h)ᵀ * block A h = block A h * (block A h)ᵀ := by
  have hs : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using ha.eq
  simp only [block,transpose_add,trans_kron,hs,transpose_one,add_mul,mul_add,
    ← mul_kronecker_mul,mul_one,one_mul,turn_normal]
  abel

lemma onMode_turn (t : ℝ) (h : ℕ) :
    onMode t 1 (turn h + (turn h)ᵀ) (turn h * (turn h)ᵀ) =
      polyTensor L 0 (t • flat 1) (t^2 • (1:Matrix (Fin h) (Fin h) ℝ) + (h:ℝ) • flat 1) := by
  have ht : (flat 1 : Matrix (Fin h) (Fin h) ℝ)ᵀ = flat 1 := rfl
  rw [turn_gram]
  simp only [onMode,polyTensor,L,turn,trans_kron,ht,kronecker_zero,zero_add,kronecker_add,
    kronecker_smul,one_kronecker_one,add_kronecker,smul_add]
  abel

end Raise

end FlatGraphs.Appendix
