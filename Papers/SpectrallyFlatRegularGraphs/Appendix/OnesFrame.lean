import Papers.SpectrallyFlatRegularGraphs.Appendix.TensorBasis

/-! # Placing the constant eigenvector of the all-ones factor first -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Raise
variable {I : Type*} [Fintype I] [DecidableEq I] {A U : Matrix I I ℂ} {a : I → ℂ}

lemma Frame.permute (h : Frame A U a) (e : I ≃ I) :
    Frame A (U.submatrix id e) (a ∘ e) where
  ortho := by
    ext i j
    have he := congrFun (congrFun h.ortho (e i)) (e j)
    simpa only [mul_apply,conjTranspose_apply,submatrix_apply,id,one_apply,Equiv.apply_eq_iff_eq]
      using he
  acts := by
    ext i j
    have he := congrFun (congrFun h.acts i) (e j)
    rw [mul_diagonal] at he ⊢
    simpa only [mul_apply,submatrix_apply,id,Function.comp_apply]
      using he

theorem ones_frame {h : ℕ} (hh : 0<h) :
    ∃ U, Frame (liftC (flat 1:Matrix (Fin h) (Fin h) ℝ)) U
      (fun j => if j.val=0 then (h:ℂ) else 0) := by
  letI : NeZero h := ⟨hh.ne'⟩
  let J : Matrix (Fin h) (Fin h) ℝ := flat 1
  have ha : J.IsHermitian := by ext; simp [J]
  obtain ⟨p,hp⟩ := (spectral_iff ha (h:ℝ)).mpr
    ⟨1,one_ne_zero,by ext; simp [J,mulVec,dotProduct]⟩
  have hz : ∑ j ∈ univ.erase p, (ha.eigenvalues j)^2 = 0 := by
    rw [sum_erase_eq_sub (mem_univ p),hp,← trace_pow_spectral ha,ones_powers]
    norm_num
  have hn (i : Fin h) (hi : i≠p) : ha.eigenvalues i = 0 := by
    apply sq_eq_zero_iff.mp
    apply le_antisymm _ (sq_nonneg _)
    exact le_trans (single_le_sum (f:=fun j => (ha.eigenvalues j)^2)
      (fun _ _ => sq_nonneg _) (mem_erase.mpr ⟨hi,mem_univ _⟩)) hz.le
  obtain ⟨U,hU⟩ := real_basis ha
  let e := Equiv.swap (0:Fin h) p
  have he : e 0 = p := Equiv.swap_apply_left _ _
  refine ⟨U.submatrix id e,?_⟩
  have hu : (fun i => (ha.eigenvalues i:ℂ)) ∘ e =
      (fun j : Fin h => if j.val=0 then (h:ℂ) else 0) := by
    funext i
    by_cases hi : i=0
    · simp [hi,he,hp]
    have hv : e i ≠ p := by rw [← he]; exact e.injective.ne hi
    simp [hn _ hv,show i.val≠0 from fun eq => hi (Fin.ext eq)]
  rw [← hu]
  exact hU.permute e
end Raise

end FlatGraphs.Appendix
