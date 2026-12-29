import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Modes

/-! # Recovering spectral sums and shifting the constant mode -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

/-- Finite spectra with the same power sums have identical sums of every observable.
The zeroth moment records dimension. -/
theorem sums_of_powers {I J : Type*} [Fintype I] [Fintype J] {x : I → ℝ} {y : J → ℝ}
    (hp : ∀ k : ℕ, ∑ i, x i ^ k = ∑ j, y j ^ k) (f : ℝ → ℝ) :
    ∑ i, f (x i) = ∑ j, f (y j) := by
  classical
  have hpoly (p : Polynomial ℝ) : ∑ i, p.eval (x i) = ∑ j, p.eval (y j) := by
    induction p using Polynomial.induction_on' with
    | add p q h₁ h₂ => simp only [Polynomial.eval_add,sum_add_distrib,h₁,h₂]
    | monomial k a => simp only [Polynomial.eval_monomial,← mul_sum,hp]
  let s := univ.image x ∪ univ.image y
  let p := Lagrange.interpolate s id f
  have he {z : ℝ} (hz : z ∈ s) : p.eval z = f z :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hz
  have hl (i : I) : p.eval (x i) = f (x i) :=
    he (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  have hr (j : J) : p.eval (y j) = f (y j) :=
    he (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
  simpa only [hl,hr] using hpoly p

theorem sums_of_powers_add {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    {x : I → ℝ} {y : J → ℝ} {z : K → ℝ}
    (hp : ∀ k : ℕ, ∑ i, x i ^ k = (∑ j, y j ^ k) + ∑ i, z i ^ k) (f : ℝ → ℝ) :
    ∑ i, f (x i) = (∑ j, f (y j)) + ∑ i, f (z i) := by
  have h : ∀ k : ℕ, ∑ i, x i ^ k = ∑ j, (Sum.elim y z j) ^ k := by
    intro k
    simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,hp]
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using sums_of_powers h f

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I I ℝ} {B : Matrix J J ℝ}

omit [DecidableEq J] in
lemma traces_spectrum {x : J → ℝ} (hA : A.IsHermitian)
    (hx : ∀ k : ℕ, (A^k).trace = ∑ j, x j ^ k) (f : ℝ → ℝ) :
    ∑ i, f (hA.eigenvalues i) = ∑ j, f (x j) :=
  sums_of_powers (fun k => (trace_pow_spectral hA k).symm.trans (hx k)) f

omit [DecidableEq I] [DecidableEq J] in
lemma trace_blocks (A : Matrix I I ℝ) (B : Matrix J J ℝ) :
    (fromBlocks A 0 0 B).trace = A.trace + B.trace := by
  simp [Matrix.trace,Fintype.sum_sum_type]

lemma spectrum_sum (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : (fromBlocks A 0 0 B).IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (h.eigenvalues i) = (∑ i, f (hA.eigenvalues i)) + ∑ j, f (hB.eigenvalues j) := by
  apply sums_of_powers_add _ f
  intro k
  rw [← trace_pow_spectral h,fromBlocks_diagonal_pow,trace_blocks,trace_pow_spectral hA,
    trace_pow_spectral hB]

lemma spectrum_relabel (hA : A.IsHermitian) (hB : B.IsHermitian)
    (e : I ≃ J) (he : ∀ i j, A i j = B (e i) (e j)) (f : ℝ → ℝ) :
    ∑ i, f (hA.eigenvalues i) = ∑ j, f (hB.eigenvalues j) := by
  have h : A = reindexAlgEquiv ℝ ℝ e.symm B := by ext i j; exact he i j
  apply sums_of_powers _ f
  intro k
  rw [← trace_pow_spectral hA,← trace_pow_spectral hB,h,← map_pow]
  exact e.sum_comp (fun j => (B^k) j j)

lemma shifted_spectrum (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f ((isHermitian_one.add hA).eigenvalues i) = ∑ i, f (1 + hA.eigenvalues i) := by
  apply traces_spectrum (isHermitian_one.add hA) _ f
  intro k
  have h : 1 + A = Unitary.conjStarAlgAut ℝ (Matrix I I ℝ) hA.eigenvectorUnitary
      (diagonal (fun i => (1:ℝ) + hA.eigenvalues i)) := by
    have ha : diagonal (fun i => (1:ℝ) + hA.eigenvalues i) =
        1 + diagonal (fun i => hA.eigenvalues i) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [ha,map_add,map_one]
    exact congrArg (1 + ·) hA.spectral_theorem
  rw [h,← map_pow,Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,
    one_mul,diagonal_pow,trace_diagonal]
  rfl

/-- Shifted trace norm, before division by the order in the paper's Φ. -/
def shiftMass (hA : A.IsHermitian) := energy (isHermitian_one.add hA)

lemma shiftMass_eq (hA : A.IsHermitian) :
    shiftMass hA = ∑ i, |1+hA.eigenvalues i| := shifted_spectrum hA (abs ·)

lemma shiftMass_lower (hA : A.IsHermitian) (ht : A.trace = 0) :
    (Fintype.card I : ℝ) ≤ shiftMass hA := by
  rw [shiftMass_eq]
  have h := trace_pow_spectral hA 1
  simp only [pow_one,ht] at h
  apply le_trans _ (sum_le_sum (s:=univ) (f:=fun i => 1+hA.eigenvalues i)
    (fun i _ => le_abs_self _))
  simp [sum_add_distrib,← h]

end FlatGraphs.Appendix
