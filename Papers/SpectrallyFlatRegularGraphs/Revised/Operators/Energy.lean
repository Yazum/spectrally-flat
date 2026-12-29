import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Center

/-! ## Matrix norm and Euclidean sums of squares -/

noncomputable section
namespace FlatGraphs
open Matrix Finset
open scoped Matrix.Norms.L2Operator
variable {I J : Type*} [Fintype I] [Fintype J]

def sqsum (x : I → ℝ) := ∑ i, x i ^ 2

lemma sqsum_dot (x : I → ℝ) : sqsum x = x ⬝ᵥ x := by
  simp only [sqsum, dotProduct, sq]

lemma sqsum_nonneg (x : I → ℝ) : 0 ≤ sqsum x :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma norm_sq_eq (x : EuclideanSpace ℝ I) : ‖x‖ ^ 2 = sqsum (⇑x) := by
  simp [EuclideanSpace.norm_sq_eq, sqsum]

variable [DecidableEq J]

theorem sqsum_mulVec (A : Matrix I J ℝ) (x : J → ℝ) :
    sqsum (A *ᵥ x) ≤ ‖A‖ ^ 2 * sqsum x := by
  have e := pow_le_pow_left₀ (norm_nonneg _)
    (l2_opNorm_mulVec A ((EuclideanSpace.equiv J ℝ).symm x)) 2
  rw [norm_sq_eq, mul_pow, norm_sq_eq] at e
  exact e

theorem norm_le_via_sqsum {A : Matrix I J ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : J → ℝ, sqsum (A *ᵥ x) ≤ c^2 * sqsum x) : ‖A‖ ≤ c := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [norm_sq_eq, mul_pow, norm_sq_eq]
  exact h x

theorem col_sqsum (A : Matrix I J ℝ) (j : J) :
    sqsum (fun i => A i j) ≤ ‖A‖ ^ 2 := by
  have e := sqsum_mulVec A (Pi.single j 1)
  have he : sqsum (Pi.single j 1) = 1 := by simp [sqsum_dot]
  rw [he, mul_one, mulVec_single_one] at e
  exact e

theorem row_sqsum [DecidableEq I] (A : Matrix I J ℝ) (i : I) :
    sqsum (A i) ≤ ‖A‖ ^ 2 := by
  have he := col_sqsum Aᴴ i
  classical
  rw [l2_opNorm_conjTranspose] at he
  simpa only [Matrix.conjTranspose_apply, star_trivial] using he

end FlatGraphs
end

/-! ## Viewing real entries in the complex numbers -/

noncomputable section
namespace FlatGraphs.Fourier
open Matrix Finset
open scoped Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I]

def liftReal (A : Matrix I I ℝ) := A.map Complex.ofReal

omit [Fintype I] [DecidableEq I] in
@[simp] lemma liftReal_entry (A : Matrix I I ℝ) (i j : I) :
    liftReal A i j = (A i j : ℂ) := rfl

end FlatGraphs.Fourier
end

/-! ## Complex Euclidean bounds in coordinate form -/
noncomputable section
namespace FlatGraphs.Character
open Finset Matrix
open scoped Matrix.Norms.L2Operator

variable {I J : Type*} [Fintype I] [Fintype J]

def energy (v : I → ℂ) := ∑ i, ‖v i‖^2

theorem positive (v : I → ℂ) : 0 ≤ energy v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem energy_norm (v : EuclideanSpace ℂ I) : ‖v‖^2 = energy (⇑v) :=
  EuclideanSpace.norm_sq_eq _

theorem energy_reindex (e : I ≃ J) (v : J → ℂ) :
    energy (fun i => v (e i)) = energy v :=
  Equiv.sum_comp e (fun j => ‖v j‖^2)

variable [DecidableEq J]

theorem matrix_energy (A : Matrix I J ℂ) (x : J → ℂ) :
    energy (A *ᵥ x) ≤ ‖A‖^2 * energy x := by
  have he := pow_le_pow_left₀ (norm_nonneg _)
    (l2_opNorm_mulVec A ((EuclideanSpace.equiv J ℂ).symm x)) 2
  rw [energy_norm,mul_pow,energy_norm] at he
  exact he

theorem norm_of_energy {A : Matrix I J ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : J → ℂ, energy (A *ᵥ x) ≤ c^2 * energy x) : ‖A‖ ≤ c := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [energy_norm,mul_pow,energy_norm]
  exact h x

theorem real_le_complex [DecidableEq I] (A : Matrix I I ℝ) :
    ‖A‖ ≤ ‖Fourier.liftReal A‖ := by
  apply norm_le_via_sqsum (norm_nonneg _)
  intro v
  have he := matrix_energy (Fourier.liftReal A) (fun i => (v i:ℂ))
  have eq : Fourier.liftReal A *ᵥ (fun i => (v i:ℂ)) = fun i => ((A *ᵥ v) i:ℂ) := by
    funext i
    simp only [mulVec,dotProduct,Fourier.liftReal_entry,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [eq] at he
  simpa [energy,sqsum,sq_abs] using he

end FlatGraphs.Character
end

/-! ## Operator norms under restriction -/
noncomputable section
namespace FlatGraphs
open Finset Matrix
open scoped Matrix.Norms.L2Operator

variable {I J : Type*} [Fintype I] [Fintype J]

theorem norm_of_row_bound [DecidableEq I] {A : Matrix I I ℝ} (hs : A.IsHermitian)
    {C : ℝ} (hc : 0 ≤ C) (h : ∀ i, ∑ j, |A i j| ≤ C) : ‖A‖ ≤ C := by
  rw [norm_spectral hs, pi_norm_le_iff_of_nonneg hc]
  intro i
  rw [Real.norm_eq_abs]
  obtain ⟨x, hx, he⟩ := (spectral_iff hs (hs.eigenvalues i)).mp ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun i => |x i|) (univ_nonempty_iff.mpr ⟨j⟩)
  have hp : 0 < |x k| := (abs_pos.mpr hj).trans_le (hk j (mem_univ _))
  apply le_of_mul_le_mul_right _ hp
  rw [← abs_mul, ← smul_eq_mul, ← Pi.smul_apply, ← he, mulVec, dotProduct]
  calc
    _ ≤ ∑ j, |A k j * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A k j| * |x k| := sum_le_sum fun j hj => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hk j hj) (abs_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (h k) hp.le

theorem flat_norm [DecidableEq I] (c : ℝ) :
    ‖(flat c : Matrix I I ℝ)‖ ≤ (Fintype.card I : ℝ) * |c| := by
  apply norm_of_row_bound _ (by positivity)
  · intro i
    simp
  · unfold Matrix.IsHermitian
    ext i j
    simp

def selectRows [DecidableEq J] (e : I ↪ J) : Matrix I J ℝ :=
  of fun i j => if e i = j then 1 else 0

theorem norm_selectRows [DecidableEq I] [DecidableEq J] [Nonempty I] (e : I ↪ J) :
    ‖selectRows e‖ ≤ 1 := by
  have eq : selectRows e * (selectRows e)ᴴ = 1 := by
    ext i j
    simp [Matrix.mul_apply, selectRows, Matrix.one_apply, e.injective.eq_iff, eq_comm]
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self (selectRows e)ᴴ
  rw [conjTranspose_conjTranspose, eq, l2_opNorm_conjTranspose, norm_one] at hn
  nlinarith

theorem norm_compress [DecidableEq I] [DecidableEq J] [Nonempty I]
    (A : Matrix J J ℝ) (e : I ↪ J) : ‖A.submatrix e e‖ ≤ ‖A‖ := by
  have eq : A.submatrix e e = selectRows e * A * (selectRows e)ᴴ := by
    ext i j
    simp [selectRows, Matrix.mul_apply]
  rw [eq]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  calc
    _ ≤ (‖selectRows e‖ * ‖A‖) * ‖selectRows e‖ :=
      mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * ‖A‖) * 1 := by
      gcongr <;> exact norm_selectRows e
    _ = _ := by ring

end FlatGraphs
end
