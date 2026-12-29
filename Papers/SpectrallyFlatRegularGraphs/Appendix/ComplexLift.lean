import Papers.SpectrallyFlatRegularGraphs.Appendix.FourierFour
import Papers.SpectrallyFlatRegularGraphs.Appendix.OnesFrame

/-! # All complex eigenvalues and their relation to the singular values -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Raise
open scoped Kronecker
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} {h : ℕ}

def shift (t : ℝ) (h : ℕ) (x : Layer h) : ℂ :=
  if x.2.val=0 then (t:ℂ) + h*zeta x.1 else t

lemma tensor_frame (ha : A.IsHermitian) (hh : 0<h) :
    ∃ U, Frame (liftC (block A h)) U
      (fun x => shift (ha.eigenvalues x.1) h x.2) := by
  obtain ⟨V,hv⟩ := real_basis ha
  obtain ⟨W,hw⟩ := ones_frame hh
  have hb : liftC (block A h) = liftC A ⊗ₖ (1:Matrix (Layer h) (Layer h) ℂ) +
      (1:Matrix I I ℂ) ⊗ₖ (liftC Turn.P ⊗ₖ liftC (flat 1:Matrix (Fin h) (Fin h) ℝ)) := by
    have hl (X Y : Matrix (I × Layer h) (I × Layer h) ℝ) : liftC (X+Y) = liftC X+liftC Y := by
      ext; simp [liftC]
    rw [block,turn,hl,lift_tensor,lift_tensor,lift_tensor,lift_one,lift_one]
  rw [hb]
  have hx := hv.sum (wave_frame.tensor hw)
  have he : (fun x : I × Layer h =>
        (ha.eigenvalues x.1:ℂ) + zeta x.2.1 * (if x.2.2.val=0 then (h:ℂ) else 0)) =
      (fun x => shift (ha.eigenvalues x.1) h x.2) := by
    ext1 x
    by_cases e : x.2.2.val=0 <;> simp [shift,e,mul_comm]
  rw [← he]
  exact ⟨_,hx⟩

/-- The four shifts θ + h ζ and 4h−4 unchanged copies for each θ, with multiplicity. -/
theorem polynomial (ha : A.IsHermitian) (hh : 0<h) :
    (liftC (block A h)).charpoly = ∏ i, ∏ x : Layer h,
      (Polynomial.X - Polynomial.C (shift (ha.eigenvalues i) h x)) := by
  obtain ⟨U,hU⟩ := tensor_frame ha hh
  rw [hU.polynomial,Fintype.prod_prod_type]

theorem absolute (t : ℝ) (x : Layer h) :
    ‖shift t h x‖ = Real.sqrt (value t h x) := by
  rw [Complex.norm_def]
  congr 1
  obtain ⟨j,k⟩ := x
  by_cases e : k.val=0
  · fin_cases j <;> simp +decide [shift,e,Complex.normSq_apply,zeta,value,Turn.modes] <;> ring
  simp [shift,e,Complex.normSq_apply,value,sq]

theorem singular (ha : A.IsHermitian) (hh : 0<h) (f : ℝ → ℝ) :
    ∑ j, f (sigma (block A h) j) =
      ∑ i, ∑ x : Layer h, f ‖shift (ha.eigenvalues i) h x‖ := by
  simp only [absolute]
  exact singular_sum ha hh f

end Raise

end FlatGraphs.Appendix
