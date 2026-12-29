import Papers.SpectrallyFlatRegularGraphs.Appendix.Adjacency
import Mathlib.Analysis.Matrix.Order

/-! # Absolute and shifted spectra of a bipartite graph -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}

lemma abs_pair (z : ℝ) : |1+z| + |1 + -z| = 2 * max 1 |z| := by
  rcases le_total 1 z with h|h
  · rw [abs_of_nonneg (by linarith : 0 ≤ z),max_eq_right h,
      abs_of_nonneg (by linarith),abs_of_nonpos (by linarith)]; ring
  rcases le_total (-1) z with g|g
  · rw [max_eq_left (abs_le.mpr ⟨g,h⟩),abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; ring
  rw [abs_of_nonpos (by linarith : z ≤ 0),max_eq_right (by linarith),
    abs_of_nonpos (by linarith),abs_of_nonneg (by linarith)]
  ring

/-- A two-coloring, expressed by a diagonal involution. -/
def Paired (A : Matrix I I ℝ) : Prop :=
  ∃ D : Matrix I I ℝ, D * D = 1 ∧ D * A * D = -A

lemma paired_of_sign (c : I → ℝ) (hc : ∀ i, c i*c i = 1)
    (h : ∀ i j, A i j ≠ 0 → c j = -c i) : Paired A := by
  refine ⟨diagonal c,?_,?_⟩
  · rw [diagonal_mul_diagonal]; ext i j
    by_cases e : i=j <;> simp [e,hc,Matrix.one_apply]
  ext i j
  simp only [mul_diagonal,diagonal_mul,neg_apply]
  by_cases e : A i j = 0
  · simp [e]
  rw [h i j e]
  linear_combination -A i j * hc i

lemma Paired.scaled (h : Paired A) (t : ℝ) : Paired (t • A) := by
  obtain ⟨D,hd,ha⟩ := h
  exact ⟨D,hd,by rw [Matrix.mul_smul,Matrix.smul_mul,ha,smul_neg]⟩

lemma Paired.negate (h : Paired A) (ha : A.IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (ha.eigenvalues i) = ∑ i, f (-ha.eigenvalues i) := by
  obtain ⟨D,hd,he⟩ := h
  have hh (k : ℕ) : (-A)^k = D * A^k * D := by
    induction k with
    | zero => simp [hd]
    | succ k ih =>
      rw [pow_succ,ih,← he,pow_succ,← Matrix.mul_assoc,← Matrix.mul_assoc,
        Matrix.mul_assoc (D * A^k),hd,mul_one,Matrix.mul_assoc D]
  apply traces_spectrum ha _ f
  intro k
  calc
    (A^k).trace = ((-A)^k).trace := by rw [hh,trace_mul_cycle,hd,one_mul]
    _ = _ := by
      rw [show -A = (-1:ℝ) • A by simp,smul_pow,trace_smul,smul_eq_mul,trace_pow_spectral ha,
        mul_sum]
      apply sum_congr rfl
      intro i _
      rw [← mul_pow,neg_one_mul]

lemma Paired.shift (h : Paired A) (ha : A.IsHermitian) :
    shiftMass ha = ∑ i, max 1 |ha.eigenvalues i| := by
  have hh := h.negate ha (fun t => |1+t|)
  rw [shiftMass_eq]
  have he : (∑ i, |1+ha.eigenvalues i|) + (∑ i, |1 + -ha.eigenvalues i|) =
      2 * ∑ i, max 1 |ha.eigenvalues i| := by
    simp only [← sum_add_distrib,abs_pair,mul_sum]
  linarith

lemma Paired.dilation (h : Paired A) (ha : A.IsHermitian) (t : ℝ)
    (ht : (t • A).IsHermitian) :
    shiftMass ht = ∑ i, max 1 |t*ha.eigenvalues i| := by
  rw [(h.scaled t).shift ht]
  apply traces_spectrum ht (x:=fun i => t*ha.eigenvalues i) _ (fun z => max 1 |z|)
  intro k
  rw [smul_pow,trace_smul,smul_eq_mul,trace_pow_spectral ha,mul_sum]
  simp only [mul_pow]

def bip (B : Matrix I I ℝ) := fromBlocks 0 B Bᵀ 0

omit [Fintype I] [DecidableEq I] in
lemma bip_herm (B : Matrix I I ℝ) : (bip B).IsHermitian := by
  ext (i|i) (j|j) <;> simp [bip]

omit [DecidableEq I] in
lemma gram_psd (B : Matrix I I ℝ) : (B * Bᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B

/-- Singular values in a square biadjacency block, with multiplicities. -/
def sigma (B : Matrix I I ℝ) (i : I) := Real.sqrt ((gram_psd B).isHermitian.eigenvalues i)

lemma sigma_sq (B : Matrix I I ℝ) (i : I) :
    sigma B i ^ 2 = (gram_psd B).isHermitian.eigenvalues i :=
  Real.sq_sqrt ((gram_psd B).eigenvalues_nonneg i)

lemma exchange_trace (U V : Matrix I I ℝ) (k : ℕ) :
    ((U*V)^k).trace = ((V*U)^k).trace := by
  have hh (l : ℕ) : (U*V)^l*U = U*(V*U)^l := by
    induction l with
    | zero => simp
    | succ l ih => rw [pow_succ',pow_succ',Matrix.mul_assoc,ih]; simp only [Matrix.mul_assoc]
  cases k with
  | zero => simp
  | succ k =>
    rw [pow_succ,← Matrix.mul_assoc,hh,trace_mul_cycle,pow_succ']

lemma bip_even (B : Matrix I I ℝ) (k : ℕ) :
    bip B ^ (2*k) = fromBlocks ((B*Bᵀ)^k) 0 0 ((Bᵀ*B)^k) := by
  rw [pow_mul,← fromBlocks_diagonal_pow]
  simp [sq,bip,fromBlocks_multiply]

theorem bip_spectrum (B : Matrix I I ℝ) (f : ℝ → ℝ) :
    ∑ i, f ((bip_herm B).eigenvalues i) =
      (∑ i, f (sigma B i)) + ∑ i, f (-sigma B i) := by
  apply sums_of_powers_add (y:=sigma B) (z:=fun i => -sigma B i) _ f
  intro k
  rw [← trace_pow_spectral (bip_herm B)]
  rcases Nat.even_or_odd k with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [← two_mul,bip_even,trace_blocks,exchange_trace Bᵀ B,
      trace_pow_spectral (gram_psd B).isHermitian]
    simp only [pow_mul,neg_sq,sigma_sq]
  rw [pow_succ,bip_even]
  have hzero (U V : Matrix I I ℝ) :
      (fromBlocks U 0 0 V * bip B).trace = 0 := by
    simp [bip,fromBlocks_multiply,Matrix.trace,Fintype.sum_sum_type]
  rw [hzero]
  have ho : Odd (2*j+1) := ⟨j,rfl⟩
  simp only [ho.neg_pow,sum_neg_distrib,add_neg_cancel]

theorem bip_shift (B : Matrix I I ℝ) :
    shiftMass (bip_herm B) = 2 * ∑ i, max 1 (sigma B i) := by
  rw [shiftMass_eq,bip_spectrum B (fun z => |1+z|),← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  have hp : 0 ≤ sigma B i := Real.sqrt_nonneg _
  rw [abs_pair,abs_of_nonneg hp]

end FlatGraphs.Appendix
