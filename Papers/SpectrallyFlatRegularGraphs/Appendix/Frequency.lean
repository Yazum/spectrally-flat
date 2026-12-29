import Papers.SpectrallyFlatRegularGraphs.Appendix.CubeGram
import Papers.SpectrallyFlatRegularGraphs.Appendix.LiftCube
import Papers.SpectrallyFlatRegularGraphs.Appendix.Plateau

/-! # Frequency blocks of the translation lift, including frequency zero -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Cube
open Fourier Strips.Quad
variable {E I : Type} [Field E] [Algebra Bit E] [DecidableEq I] [Fintype I]
  [Fintype E] [DecidableEq E]

def mode (l : Vertex I → E) (a : E) : Matrix (Base I E) (Base I E) ℝ :=
  of fun p q => (edges I).matrix p.1 q.1 * phase a (shift l p q)

omit [Fintype E] [DecidableEq E] in
lemma mode_herm (l : Vertex I → E) (a : E) : (mode l a).IsHermitian := by
  ext p q
  simp only [conjTranspose_apply,star_trivial,mode,of_apply,(edges I).full.symm q.1 p.1,
    reverse_shift l p q]

omit [DecidableEq E] in
lemma mode_action (l : Vertex I → E) (a : E) (p : Base I E) (g : Base I E → ℝ) :
    ∑ y, mode l a p y * g y =
      ∑ i, ∑ t : E, phase a (shift l p (flip p.1 i,t))*g (flip p.1 i,t) := by
  rw [Fintype.sum_prod_type]
  simp only [mode,of_apply,mul_assoc,← mul_sum]
  exact (edges I).action p.1
    (fun v => ∑ t : E, phase a (shift l p (v,t))*g (v,t))

lemma mode_intertwine (l : Vertex I → E) (a : E) (p : Base I E) (u : E)
    (g : Base I E → ℝ) :
    ∑ y, (lift l).matrix (p,u) y * (phase a y.2 * g y.1) =
      phase a u * ∑ q, mode l a p q * g q := by
  rw [lift_row l p u (fun y => phase a y.2 * g y.1),mode_action]
  simp only [phase_add,mul_assoc,mul_sum]

lemma mode_action_pow (l : Vertex I → E) (a : E) (k : ℕ) (p q : Base I E) (u : E) :
    ∑ v, ((lift l).matrix ^ k) (p,u) (q,v) * phase a v =
      phase a u * (mode l a ^ k) p q := by
  induction k generalizing p u with
  | zero =>
    by_cases h : p=q
    · subst p
      simp [one_apply,ite_mul]
    simp [h]
  | succ k ih =>
    rw [pow_succ',pow_succ' (mode l a),mul_apply]
    simp only [Matrix.mul_apply,sum_mul]
    rw [sum_comm]
    simp only [mul_assoc,← mul_sum]
    have he (z : Cover I E) :
        ∑ v, ((lift l).matrix ^ k) z (q,v) * phase a v =
          phase a z.2 * (mode l a ^ k) z.1 q := ih z.1 z.2
    simp only [he]
    exact mode_intertwine l a p u (fun y => (mode l a ^ k) y q)

lemma lift_trace (l : Vertex I → E) (k : ℕ) :
    ((lift l).matrix ^ k).trace = ∑ a : E, (mode l a ^ k).trace := by
  have hh (p : Base I E) (a : E) (u : E) :
      ∑ v, ((lift l).matrix ^ k) (p,u) (p,v) * (phase a v * phase a u) =
      (mode l a ^ k) p p := by
    simp only [← mul_assoc,← sum_mul,mode_action_pow]
    rw [mul_right_comm,show phase a u * phase a u = 1 from sq_sign _,one_mul]
  have hu (p : Base I E) (u : E) :
      ((lift l).matrix ^ k) (p,u) (p,u) * Fintype.card E =
        ∑ a : E, (mode l a ^ k) p p := by
    simp only [← hh p _ u]
    rw [sum_comm]
    simp only [← mul_sum,phase_fourier]
    simp [mul_ite]
  simp only [Matrix.trace,diag_apply]
  rw [Fintype.sum_prod_type,sum_comm (s:=univ) (t:=univ)
    (f:=fun (a : E) (p : Base I E) => (mode l a ^ k) p p)]
  apply sum_congr rfl
  intro p _
  apply mul_right_cancel₀ (show (Fintype.card E:ℝ) ≠ 0 by positivity)
  rw [sum_mul]
  simp only [hu,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem lift_spectrum (l : Vertex I → E) (f : ℝ → ℝ) :
    ∑ i, f ((lift l).full.herm.eigenvalues i) =
      ∑ a : E, ∑ j, f ((mode_herm l a).eigenvalues j) := by
  let v (x : E × Base I E) := (mode_herm l x.1).eigenvalues x.2
  have ht (k : ℕ) : ((lift l).matrix ^ k).trace = ∑ x, v x^k := by
    rw [lift_trace,Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => trace_pow_spectral (mode_herm l a) k
  simpa only [Fintype.sum_prod_type,v] using traces_spectrum (lift l).full.herm ht f

end Cube

end FlatGraphs.Appendix
