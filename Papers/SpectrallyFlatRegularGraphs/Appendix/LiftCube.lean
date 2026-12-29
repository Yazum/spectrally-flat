import Papers.SpectrallyFlatRegularGraphs.Appendix.DualLabels
import Papers.SpectrallyFlatRegularGraphs.Appendix.Factors
import Papers.SpectrallyFlatRegularGraphs.Appendix.Bipartite
import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Transfer

/-! # A color-resolved unsigned lift of the cube -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Cube
open Fourier Strips.Quad
variable {E I : Type} [Field E] [Algebra Bit E] [DecidableEq I]

abbrev Base (I E : Type) := Vertex I × E
abbrev Cover (I E : Type) := Base I E × E

def shift (l : Vertex I → E) (u v : Base I E) :=
  u.2 * v.2 + (l v.1 * u.2)^2 + (l u.1 * v.2)^2

omit [Algebra Bit E] [DecidableEq I] in
lemma reverse_shift (l : Vertex I → E) (u v : Base I E) :
    shift l v u = shift l u v := by unfold shift; ring

variable [Fintype I] [Fintype E] [DecidableEq E]

def matching (l : Vertex I → E) (p : Cover I E) (t : I × E) : Cover I E :=
  let y := (flip p.1.1 t.1,p.1.2+t.2)
  (y,p.2 + shift l p.1 y)

/-- Color (i,z) chooses the i-th flip and y=x+z. Characteristic two
makes this the same color on the return trip. -/
def lift (l : Vertex I → E) : Factors (Cover I E) (I × E) where
  step := matching l
  inj x := by
    intro i j e
    have h : flip x.1.1 i.1 = flip x.1.1 j.1 := congrArg (fun p => p.1.1) e
    have g : x.1.2+i.2 = x.1.2+j.2 := congrArg (fun p => p.1.2) e
    exact Prod.ext (flip_inj _ h) (add_left_cancel g)
  simple x i e := flip_ne x.1.1 i.1 (congrArg (fun p => p.1.1) e)
  back := by
    rintro ⟨⟨x,t⟩,u⟩ ⟨i,z⟩
    simp only [matching,flip_flip,add_assoc,Twisted.twice,add_zero]
    rw [reverse_shift l (flip x i,t+z) (x,t),Twisted.twice,add_zero]

lemma lift_paired (l : Vertex I → E) : Paired (lift l).matrix := by
  refine paired_of_sign (fun p => sign (parity p.1.1)) (fun _ => sq_sign _) ?_
  intro x y h
  obtain ⟨i,_,rfl⟩ := ((lift l).support univ x y).mp h
  change sign (parity (flip x.1.1 i.1)) = -sign (parity x.1.1)
  rw [parity_flip,sign_add,sign_one,mul_neg_one]

lemma lift_row (l : Vertex I → E) (p : Base I E) (u : E) (f : Cover I E → ℝ) :
    ∑ y, (lift l).matrix (p,u) y * f y =
      ∑ i, ∑ t : E, f ((flip p.1 i,t),u+shift l p (flip p.1 i,t)) := by
  rw [Factors.action,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  exact Equiv.sum_comp (Equiv.addLeft p.2) (fun t => f ((flip p.1 i,t),u+shift l p (flip p.1 i,t)))

def phase (a t : E) := sign (tr (a*t))

omit [Fintype E] [DecidableEq E] in
lemma phase_add (a u v : E) : phase a (u+v) = phase a u * phase a v := by
  rw [phase,mul_add,tr,map_add,sign_add]; rfl

lemma phase_fourier (u v : E) :
    ∑ a, phase a u * phase a v = if u=v then (Fintype.card E : ℝ) else 0 := by
  simp only [← phase_add]
  simp only [phase,mul_comm _ (u+v),full]
  have he : u+v=0 ↔ u=v := ⟨fun e => add_right_cancel (e.trans (Twisted.twice v).symm),
    fun e => e ▸ Twisted.twice v⟩
  simp only [he]

end Cube

end FlatGraphs.Appendix
