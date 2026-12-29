import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

section
open Matrix Finset
open scoped Matrix.Norms.L2Operator

/-! ## Centering a regular simple graph

The matrix norm is the unnormalised Euclidean operator norm. Closed walks have a
marked start and a direction, with no restriction on repeated vertices or edges.
-/

noncomputable section
namespace FlatGraphs

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

/-- Constant matrix, including diagonal entries. -/
def flat (a : ℝ) : Matrix V V ℝ := of (fun _ _ => a)

omit [Fintype V] [DecidableEq V] in
@[simp] lemma flat_apply (a : ℝ) (i j : V) : flat a i j = a := rfl

def centered (d : ℕ) : Matrix V V ℝ :=
  G.adjMatrix ℝ - flat (d / (Fintype.card V : ℝ))

def radius (d : ℕ) : ℝ := ‖centered G d‖

/-- Homomorphisms from a labelled cycle, encoded by their image walk. -/
def cycleHom (k : ℕ) : ℕ :=
  ∑ i, Fintype.card {p : G.Walk i i | p.length = k}

theorem cycleHom_trace (k : ℕ) :
    (cycleHom G k : ℝ) = (G.adjMatrix ℝ ^ k).trace := by
  simp only [cycleHom, Matrix.trace, diag_apply, Nat.cast_sum,
    SimpleGraph.adjMatrix_pow_apply_eq_card_walk]

omit [DecidableEq V] in
lemma centered_hermitian (d : ℕ) : (centered G d).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [centered, SimpleGraph.adj_comm]

variable {G}

omit [DecidableEq V] in
lemma adj_flat (hd : G.IsRegularOfDegree d) (a : ℝ) :
    G.adjMatrix ℝ * flat a = flat (d * a) := by
  ext i j
  simp [hd i]

omit [DecidableEq V] in
lemma flat_adj (hd : G.IsRegularOfDegree d) (a : ℝ) :
    flat a * G.adjMatrix ℝ = flat (d * a) := by
  ext i j
  simp [hd j]

omit [DecidableEq V] in
lemma flat_mul_flat (a b : ℝ) :
    (flat a : Matrix V V ℝ) * flat b = flat ((Fintype.card V : ℝ) * (a * b)) := by
  ext i j
  simp [Matrix.mul_apply]

lemma adj_pow_flat (hd : G.IsRegularOfDegree d) (a : ℝ) (k : ℕ) :
    G.adjMatrix ℝ ^ k * flat a = flat ((d : ℝ) ^ k * a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Matrix.mul_assoc, ih, adj_flat hd, pow_succ', mul_assoc]

lemma centered_pow [Nonempty V] (hd : G.IsRegularOfDegree d) {k : ℕ} (hk : 0 < k) :
    centered G d ^ k =
      G.adjMatrix ℝ ^ k - flat ((d : ℝ)^k / Fintype.card V) := by
  induction k, hk using Nat.le_induction with
  | base => simp [centered]
  | succ k _ ih =>
    rw [pow_succ, ih, centered, sub_mul, mul_sub, mul_sub, pow_succ, adj_pow_flat hd,
      flat_adj hd, flat_mul_flat, pow_succ]
    have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
    rw [show (Fintype.card V : ℝ) * ((d ^ k / (Fintype.card V : ℝ)) *
        (d / (Fintype.card V : ℝ))) = (d : ℝ) * (d ^ k / (Fintype.card V : ℝ)) by
          field_simp, sub_self, sub_zero, ← mul_div_assoc]

theorem cycleHom_centered [Nonempty V] (hd : G.IsRegularOfDegree d)
    {k : ℕ} (hk : 0 < k) :
    (cycleHom G k : ℝ) = (d : ℝ)^k + (centered G d ^ k).trace := by
  rw [cycleHom_trace, centered_pow hd hk, trace_sub]
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  simp [Matrix.trace]
  field_simp
  ring

theorem centered_square_trace [Nonempty V] (hd : G.IsRegularOfDegree d) :
    (centered G d ^ 2).trace = (Fintype.card V : ℝ) * d - (d : ℝ)^2 := by
  rw [centered_pow hd (by decide : 0 < 2), trace_sub, sq (G.adjMatrix ℝ)]
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  simp only [Matrix.trace, diag_apply, SimpleGraph.adjMatrix_mul_self_apply_self, hd _,
    flat_apply, sum_const, card_univ, nsmul_eq_mul]
  field_simp

end FlatGraphs
end
end

/-! ## The full centered spectrum

We retain a zero for the constant vector in moment sums. For the extreme
eigenvalue the test vectors sum to zero. There is no connectedness hypothesis.
-/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator
namespace FlatGraphs

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

theorem trace_pow_spectral (h : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i, h.eigenvalues i ^ k := by
  conv_lhs => rw [h.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  rfl

theorem norm_spectral (h : A.IsHermitian) : ‖A‖ = ‖h.eigenvalues‖ := by
  conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  rfl

theorem spectral_le (h : A.IsHermitian) (i : V) : |h.eigenvalues i| ≤ ‖A‖ := by
  rw [norm_spectral h]
  exact norm_le_pi_norm h.eigenvalues i

theorem spectral_iff (h : A.IsHermitian) (a : ℝ) :
    (∃ i, h.eigenvalues i = a) ↔ ∃ x : V → ℝ, x ≠ 0 ∧ A *ᵥ x = a • x := by
  change a ∈ Set.range h.eigenvalues ↔ _
  rw [← h.spectrum_real_eq_range_eigenvalues, ← Matrix.spectrum_toLin',
    ← Module.End.hasEigenvalue_iff_mem_spectrum]
  constructor
  · intro ha
    obtain ⟨x, hx⟩ := ha.exists_hasEigenvector
    exact ⟨x, hx.2, hx.apply_eq_smul⟩
  · rintro ⟨x, hx, ha⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := x)
      ⟨Module.End.mem_eigenspace_iff.mpr ha, hx⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

def eig (d : ℕ) := (centered_hermitian G d).eigenvalues

lemma eig_bound (d : ℕ) (i : V) : |eig G d i| ≤ radius G d :=
  spectral_le (centered_hermitian G d) i

variable {G} [Nonempty V]

theorem cycleHom_spectral (hd : G.IsRegularOfDegree d) {k : ℕ} (hk : 0 < k) :
    (cycleHom G k : ℝ) = (d : ℝ)^k + ∑ i, eig G d i ^ k := by
  rw [cycleHom_centered hd hk, trace_pow_spectral (centered_hermitian G d)]
  rfl

theorem square_sum (hd : G.IsRegularOfDegree d) :
    ∑ i, eig G d i ^ 2 = (Fintype.card V : ℝ) * d - (d : ℝ)^2 := by
  rw [← centered_square_trace hd, trace_pow_spectral (centered_hermitian G d)]
  rfl

omit [DecidableEq V] in
theorem centered_const (hd : G.IsRegularOfDegree d) : centered G d *ᵥ 1 = 0 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  ext i
  rw [centered, sub_mulVec, Pi.sub_apply, SimpleGraph.adjMatrix_mulVec_apply]
  simp [mulVec, dotProduct, hd i]
  field_simp
  ring

theorem eig_zero (hd : G.IsRegularOfDegree d) : ∃ i, eig G d i = 0 := by
  apply (spectral_iff (centered_hermitian G d) _).mpr
  exact ⟨1, one_ne_zero, by rw [zero_smul, centered_const hd]⟩

theorem radius_bound (hd : G.IsRegularOfDegree d) :
    (Fintype.card V : ℝ) * d - (d : ℝ)^2 ≤
      ((Fintype.card V : ℝ) - 1) * radius G d ^ 2 := by
  obtain ⟨i, hi⟩ := eig_zero hd
  rw [← square_sum hd, ← add_sum_erase _ _ (mem_univ i), hi, zero_pow (by decide : 2 ≠ 0),
    zero_add]
  refine (sum_le_card_nsmul _ _ (radius G d ^ 2) (fun j _ => ?_)).trans_eq ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (eig_bound G d j) _
  · rw [nsmul_eq_mul, card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub (Fintype.card_pos : 0 < Fintype.card V), Nat.cast_one]

omit [DecidableEq V] in
theorem sum_centered_mulVec (hd : G.IsRegularOfDegree d) (x : V → ℝ) :
    ∑ i, (centered G d *ᵥ x) i = 0 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  have hh : flat 1 * centered G d = 0 := by
    rw [centered, mul_sub, flat_adj hd, flat_mul_flat]
    ext i j
    simp
    field_simp
    ring
  obtain ⟨i⟩ := ‹Nonempty V›
  have e := congrFun (congrArg (fun A : Matrix V V ℝ => A *ᵥ x) hh) i
  dsimp only at e
  rw [← mulVec_mulVec, zero_mulVec] at e
  simpa [mulVec, dotProduct] using e

omit [DecidableEq V] [Nonempty V] in
lemma centered_on_perp (d : ℕ) (x : V → ℝ) (hx : ∑ i, x i = 0) :
    centered G d *ᵥ x = G.adjMatrix ℝ *ᵥ x := by
  rw [centered, sub_mulVec]
  have e : (flat (d / (Fintype.card V : ℝ)) : Matrix V V ℝ) *ᵥ x = 0 := by
    ext i
    simp [mulVec, dotProduct, ← Finset.mul_sum, hx]
  rw [e, sub_zero]

/-- The maximum is taken on the entire orthogonal complement. The test
with a nonnegative bound works also for the one-vertex graph. -/
theorem radius_le_iff (hd : G.IsRegularOfDegree d) {b : ℝ} (hb : 0 ≤ b) :
    radius G d ≤ b ↔ ∀ (a : ℝ) (x : V → ℝ), x ≠ 0 → (∑ i, x i) = 0 →
      G.adjMatrix ℝ *ᵥ x = a • x → |a| ≤ b := by
  constructor
  · intro H a x hx hsum he
    obtain ⟨i, rfl⟩ := (spectral_iff (centered_hermitian G d) a).mpr
      ⟨x, hx, by rw [centered_on_perp d x hsum, he]⟩
    exact (eig_bound G d i).trans H
  · intro H
    rw [radius, norm_spectral (centered_hermitian G d), pi_norm_le_iff_of_nonneg hb]
    intro i
    rw [Real.norm_eq_abs]
    let a := (centered_hermitian G d).eigenvalues i
    by_cases ha : a = 0
    · change |a| ≤ b
      rwa [ha, abs_zero]
    obtain ⟨x, hx, he⟩ := (spectral_iff (centered_hermitian G d) a).mp ⟨i, rfl⟩
    have hs := sum_centered_mulVec hd x
    rw [he] at hs
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hs
    have hz := (mul_eq_zero.mp hs).resolve_left ha
    rw [centered_on_perp d x hz] at he
    exact H a x hx hz he

theorem fourth_upper (hd : G.IsRegularOfDegree d) :
    (cycleHom G 4 : ℝ) - (d : ℝ)^4 ≤
      ((Fintype.card V : ℝ)*d - (d : ℝ)^2) * radius G d ^ 2 := by
  rw [cycleHom_spectral hd (by decide : 0 < 4), add_sub_cancel_left, ← square_sum hd,
    Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
  exact mul_le_mul_of_nonneg_left
    (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (eig_bound G d i) _) (sq_nonneg _)

end FlatGraphs
end
