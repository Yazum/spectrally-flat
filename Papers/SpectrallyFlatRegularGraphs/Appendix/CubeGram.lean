import Papers.SpectrallyFlatRegularGraphs.Appendix.CubeFace
import Papers.SpectrallyFlatRegularGraphs.Appendix.Factors

/-! # The signed cube squares to s times the identity -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Cube
open Fourier
variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L]

def edges (I : Type) [DecidableEq I] : Factors (Vertex I) I :=
  ⟨flip,flip_inj,flip_ne,flip_flip⟩

def signed (c : Vertex I → Label L) : Matrix (Vertex I) (Vertex I) ℝ :=
  of fun x y => (edges I).matrix x y * sign (form (c x) (c y))

lemma signed_symm (c : Vertex I → Label L) : (signed c)ᵀ = signed c := by
  ext i j
  simp only [transpose_apply,signed,of_apply,(edges I).full.symm j i,skew (c j) (c i)]

lemma signed_action (c : Vertex I → Label L) (x : Vertex I) (f : Vertex I → ℝ) :
    ∑ y, signed c x y * f y = ∑ i, sign (form (c x) (c (flip x i))) * f (flip x i) := by
  simp only [signed,of_apply,mul_assoc]
  exact (edges I).action x (fun y => sign (form (c x) (c y))*f y)

lemma double {x : Vertex I} (c : Vertex I → Label L) (f : Vertex I → ℝ) :
    ∑ y, signed c x y * (∑ z, signed c y z * f z) =
    ∑ i, ∑ j, (sign (form (c x) (c (flip x i))) *
      sign (form (c (flip x i)) (c (flip (flip x i) j)))) * f (flip (flip x i) j) := by
  rw [signed_action]
  simp only [signed_action,mul_sum,mul_assoc]

omit [DecidableEq I] in
lemma half_swap (p : I → I → ℝ) (k : ℝ)
    (h : ∀ i j, i ≠ j → p i j+p j i=0) (hd : ∀ i, p i i = k) :
    ∑ i, ∑ j, p i j = (Fintype.card I:ℝ)*k := by
  have ht : (∑ i, ∑ j, p i j) + (∑ i, ∑ j, p j i) = Fintype.card I * (2*k) := by
    rw [← sum_add_distrib]
    have hh (i : I) : ∑ j, (p i j+p j i) = 2*k := by
      rw [sum_eq_single i,hd,two_mul]
      · exact fun j _ hj => h i j (Ne.symm hj)
      simp
    simp only [← sum_add_distrib,hh,sum_const,card_univ,nsmul_eq_mul]
  rw [← sum_comm (f:=p)] at ht
  linarith

theorem signed_square {c : Vertex I → Label L} (hc : Valid c) :
    signed c * signed c = (Fintype.card I : ℝ) • (1:Matrix (Vertex I) (Vertex I) ℝ) := by
  ext x z
  let f (u : Vertex I) : ℝ := if u=z then 1 else 0
  have h := double (x:=x) c f
  have hf (y : Vertex I) : ∑ w, signed c y w * f w = signed c y z := by simp [f,mul_ite]
  simp only [hf] at h
  rw [mul_apply,h,Matrix.smul_apply,smul_eq_mul,one_apply]
  apply half_swap _ (f x)
  · intro i j hne
    rw [flip_comm x j i,← add_mul]
    have he := hc.cancel x i j hne
    rw [flip_comm x j i] at he
    rw [he,zero_mul]
  intro i
  rw [flip_flip,skew (c (flip x i)) (c x),sq_sign,one_mul]

end Cube

end FlatGraphs.Appendix
