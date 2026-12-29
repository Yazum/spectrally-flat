import Papers.SpectrallyFlatRegularGraphs.Revised.Operators.Energy

/-! ## Energy as a maximum of trace pairings -/
noncomputable section
namespace FlatGraphs
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] {A K : Matrix I I ℝ}

def energy (h : A.IsHermitian) := ∑ i, |h.eigenvalues i|

lemma entry_bound (hK : ‖K‖ ≤ 1) (i j : I) : |K i j| ≤ 1 := by
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  exact le_trans (single_le_sum (f := fun j => (K i j)^2) (fun _ _ => sq_nonneg _) (mem_univ j))
    ((row_sqsum K i).trans (pow_le_pow_left₀ (norm_nonneg _) hK 2))

lemma pairing (h : A.IsHermitian) (K : Matrix I I ℝ) :
    (K*A).trace = ∑ i, (star (h.eigenvectorUnitary : Matrix I I ℝ) * K *
        (h.eigenvectorUnitary : Matrix I I ℝ)) i i * h.eigenvalues i := by
  conv_lhs => rw [h.spectral_theorem,Unitary.conjStarAlgAut_apply,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc]
  simp [Matrix.trace]

lemma pairing_le (h : A.IsHermitian) (hK : ‖K‖ ≤ 1) : (K*A).trace ≤ energy h := by
  rw [pairing h]
  let U := h.eigenvectorUnitary
  have hu : ‖star (U : Matrix I I ℝ) * K * (U : Matrix I I ℝ)‖ ≤ 1 := by
    rwa [← Unitary.coe_star,CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]
  apply sum_le_sum
  intro i _
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (entry_bound hu i i)

theorem energy_witness (h : A.IsHermitian) :
    ∃ K : Matrix I I ℝ, ‖K‖ ≤ 1 ∧ (K*A).trace = energy h := by
  let s := fun i => if 0 ≤ h.eigenvalues i then (1:ℝ) else -1
  let U := h.eigenvectorUnitary
  let K := (U : Matrix I I ℝ) * diagonal s * star (U : Matrix I I ℝ)
  refine ⟨K,?_,?_⟩
  · unfold K
    rw [← Unitary.coe_star,CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,
      l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    unfold s
    split <;> simp
  · rw [pairing h]
    have he : star (U : Matrix I I ℝ) * K * (U : Matrix I I ℝ) = diagonal s := by
      unfold K
      rw [Matrix.mul_assoc,Matrix.mul_assoc,Unitary.coe_star_mul_self,mul_one,
        ← Matrix.mul_assoc,Unitary.coe_star_mul_self,one_mul]
    change (∑ i, (star (U : Matrix I I ℝ) * K * (U : Matrix I I ℝ)) i i * h.eigenvalues i) = _
    rw [he]
    apply sum_congr rfl
    intro i _
    simp only [diagonal_apply_eq,s]
    split
    next ha => simp [abs_of_nonneg ha]
    next ha => simp [abs_of_neg (not_le.mp ha)]

end FlatGraphs
end

/-! ## Energy bounds for a rank-one shift and a small set of edits -/
noncomputable section
namespace FlatGraphs
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] {A B K : Matrix I I ℝ}

theorem energy_frobenius (h : A.IsHermitian) :
    energy h ≤ Real.sqrt (Fintype.card I * (A^2).trace) := by
  apply Real.le_sqrt_of_sq_le
  rw [trace_pow_spectral h]
  simpa only [energy,one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,sq_abs]
    using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (fun i => |h.eigenvalues i|)

theorem energy_compare (hA : A.IsHermitian) (hB : B.IsHermitian) :
    energy hA ≤ energy hB + Real.sqrt (Fintype.card I * ((A-B)^2).trace) := by
  obtain ⟨K,hK,h⟩ := energy_witness hA
  have he := (pairing_le (hA.sub hB) hK).trans (energy_frobenius (hA.sub hB))
  rw [mul_sub,trace_sub,h] at he
  linarith [pairing_le hB hK]

lemma pairing_flat (hK : ‖K‖ ≤ 1) (p : ℝ) :
    |(K * flat p).trace| ≤ Fintype.card I * |p| := by
  let x := K *ᵥ (1 : I → ℝ)
  have he : (K * flat p).trace = (∑ i, x i)*p := by
    simp [Matrix.trace,Matrix.mul_apply,x,mulVec,dotProduct,sum_mul]
  have hx := sqsum_mulVec K 1
  rw [show sqsum (1 : I → ℝ) = Fintype.card I by simp [sqsum]] at hx
  have hx' : sqsum x ≤ Fintype.card I := hx.trans (mul_le_of_le_one_left (Nat.cast_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hK))
  have hb : (∑ i, x i)^2 ≤ (Fintype.card I : ℝ) * sqsum x := by
    simpa [sqsum] using sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) x
  rw [he,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg _)).mp
  rw [sq_abs,sq (Fintype.card I:ℝ)]
  exact hb.trans (mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg _))

theorem energy_center (hA : A.IsHermitian) {p : ℝ} (hB : (A - flat p).IsHermitian) :
    |energy hA - energy hB| ≤ Fintype.card I * |p| := by
  obtain ⟨K,hK,h⟩ := energy_witness hA
  obtain ⟨L,hL,h'⟩ := energy_witness hB
  have hm := pairing_le hB hK
  rw [mul_sub,trace_sub,h] at hm
  rw [mul_sub,trace_sub] at h'
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp (pairing_flat hL p)).1,pairing_le hA hL]
  · linarith [(abs_le.mp (pairing_flat hK p)).2]

end FlatGraphs
end
