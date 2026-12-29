import Papers.SpectrallyFlatRegularGraphs.Revised.Switching.Positions

/-! ## Entrywise domination and a nonnegative maximizing vector -/
noncomputable section
namespace FlatGraphs.Reflection
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] {A C : Matrix I I ℝ}

omit [DecidableEq I] in
lemma abs_action (hc : ∀ i j, |A i j| ≤ C i j) (x : I → ℝ) (i : I) :
    |(A *ᵥ x) i| ≤ (C *ᵥ (fun j => |x j|)) i := by
  unfold mulVec dotProduct
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hc i j) (abs_nonneg _)

theorem dominates (hc : ∀ i j, |A i j| ≤ C i j) : ‖A‖ ≤ ‖C‖ := by
  apply norm_le_via_sqsum (norm_nonneg _)
  intro x
  calc
    _ ≤ sqsum (C *ᵥ (fun j => |x j|)) := by
      refine sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_action hc x i) 2
    _ ≤ _ := by simpa only [sqsum,sq_abs] using sqsum_mulVec C (fun j => |x j|)

theorem attains [Nonempty I] (hs : C.IsHermitian) :
    ∃ (t : ℝ) (x : I → ℝ), |t| = ‖C‖ ∧ sqsum x = 1 ∧ C *ᵥ x = t • x := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => |hs.eigenvalues i|) univ_nonempty
  refine ⟨hs.eigenvalues i,(hs.eigenvectorBasis i).ofLp,
    le_antisymm (spectral_le hs i) ?_,?_,hs.mulVec_eigenvectorBasis i⟩
  · rw [norm_spectral hs,pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    exact fun j => hi j (mem_univ _)
  · rw [← norm_sq_eq (hs.eigenvectorBasis i),hs.eigenvectorBasis.norm_eq_one,one_pow]

/-- Taking absolute values of a maximizing eigenvector gives componentwise
domination. Strict domination anywhere would increase the squared norm. -/
theorem perron [Nonempty I] (hs : C.IsHermitian) (hn : ∀ i j, 0 ≤ C i j) :
    ∃ v : I → ℝ, (∀ i, 0 ≤ v i) ∧ sqsum v = 1 ∧ C *ᵥ v = ‖C‖ • v := by
  obtain ⟨t,x,ht,hx,he⟩ := attains hs
  let v (i : I) := |x i|
  have hv : sqsum v = 1 := by simpa only [sqsum,v,sq_abs] using hx
  have h (i : I) : ‖C‖ * v i ≤ (C *ᵥ v) i := by
    have hm := abs_action (A := C) (C := C) (fun i j => (abs_of_nonneg (hn i j)).le) x i
    rwa [he,Pi.smul_apply,smul_eq_mul,abs_mul,ht] at hm
  refine ⟨v,fun _ => abs_nonneg _,hv,?_⟩
  ext i
  rw [Pi.smul_apply,smul_eq_mul]
  refine le_antisymm ?_ (h i)
  by_contra! hi
  have hp (j : I) : 0 ≤ ‖C‖ * v j := mul_nonneg (norm_nonneg _) (abs_nonneg _)
  have he' : (∑ j, (‖C‖ * v j)^2) < sqsum (C *ᵥ v) :=
    sum_lt_sum (fun j _ => pow_le_pow_left₀ (hp j) (h j) 2)
      ⟨i,mem_univ _,pow_lt_pow_left₀ hi (hp i) (by decide : (2:ℕ) ≠ 0)⟩
  simp only [mul_pow,← Finset.mul_sum] at he'
  exact (sqsum_mulVec C v).not_gt he'

end FlatGraphs.Reflection
end

/-! ## Operator bounds for absolute differences of partial permutations -/
noncomputable section
namespace FlatGraphs.Reflection
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem schur {c : ℝ} (hc : 0 ≤ c) (M : Matrix I I ℝ)
    (rows : ∀ i, ∑ j, |M i j| ≤ c) (cols : ∀ j, ∑ i, |M i j| ≤ c) :
    ‖M‖ ≤ c := by
  apply (sq_le_sq₀ (norm_nonneg _) hc).mp
  rw [sq,← l2_opNorm_conjTranspose_mul_self]
  apply norm_of_row_bound (isHermitian_conjTranspose_mul_self _) (sq_nonneg _)
  intro j
  calc
    _ ≤ ∑ k, ∑ i, |M i j| * |M i k| := by
      refine sum_le_sum fun k _ => ?_
      rw [Matrix.mul_apply]
      simp only [conjTranspose_apply,star_trivial,← abs_mul]
      apply abs_sum_le_sum_abs
    _ ≤ c^2 := by
      rw [sum_comm]
      simp_rw [← Finset.mul_sum]
      refine (sum_le_sum (s := univ)
        (fun i _ => mul_le_mul_of_nonneg_left (rows i) (abs_nonneg (M i j)))).trans ?_
      rw [← Finset.sum_mul,sq]
      exact mul_le_mul_of_nonneg_right (cols j) hc

def block {F J : Type*} (A : Matrix (F × J) (F × J) ℝ) (a b : F) : Matrix J J ℝ :=
  Matrix.of fun i j => A (a,i) (b,j)

namespace Layer
variable {F : Type*} {D k : ℕ} [NeZero D] (M : Layer F D) (H : First F D k)

omit [NeZero D] in
theorem incidence_swap (a b : F) : M.incidence a b = M.incidence b a := by
  simp only [incidence,of_apply,M.symm a b]

theorem block_bound (a b : F) :
    ‖block (M.absolute H) a b‖ ≤ 2*M.incidence a b := by
  have hi : 0 ≤ M.incidence a b := nonneg _
  apply schur (by positivity)
  · intro i
    simp only [block,of_apply,abs_of_nonneg (M.positive H _ _)]
    exact M.row_control H a b i
  · intro j
    rw [M.incidence_swap a b]
    simp only [block,of_apply,abs_of_nonneg (M.positive H _ _)]
    simp_rw [M.symmetric H (a,_) (b,j)]
    exact M.row_control H b a j

theorem signed [Fintype F] [DecidableEq F] : ‖M.delta H‖ ≤ ‖M.absolute H‖ :=
  dominates (fun _ _ => le_rfl)

end Layer

end FlatGraphs.Reflection
end
