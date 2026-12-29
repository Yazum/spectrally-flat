import Papers.SpectrallyFlatRegularGraphs.Revised.Switching.Reflection
import Papers.SpectrallyFlatRegularGraphs.Revised.Operators.Energy

/-! ## Positions in a fiber and overlap witnesses -/
noncomputable section
namespace FlatGraphs.Reflection
open Matrix Finset
open scoped Matrix.Norms.L2Operator

def indicator (b : Bool) : ℝ := if b then 1 else 0

@[simp] lemma yes : indicator true = 1 := rfl
@[simp] lemma no : indicator false = 0 := rfl
lemma nonneg (b : Bool) : 0 ≤ indicator b := by unfold indicator; split <;> norm_num
lemma at_most (b : Bool) : indicator b ≤ 1 := by unfold indicator; split <;> norm_num
lemma switch_bound (b c : Bool) : |indicator b - indicator c| ≤ indicator b + indicator c := by
  cases b <;> cases c <;> norm_num

abbrev Site (F : Type*) (D : ℕ) := F × Fin D

def mass {I : Type*} [Fintype I] (A : Matrix I I ℝ) (x : I) := ∑ y, A x y

namespace Layer
variable {F : Type*} {D k : ℕ} (M : Layer F D) (H : First F D k)

/-- Dummy slots are zero rows and columns. -/
def actual : Matrix (Site F D) (Site F D) ℝ :=
  Matrix.of fun x y => indicator (M.realEdge H x.1 y.1 x.2 y.2)

def incidence : Matrix F F ℝ := Matrix.of fun a b => indicator (M.onPair a b)

theorem actual_symm (x y : Site F D) : M.actual H x y = M.actual H y x := by
  simp only [actual,of_apply,M.real_swap H x.1 y.1]

lemma partial_row (a b : F) (i : Fin D) :
    ∑ j, M.actual H (a,i) (b,j) ≤ M.incidence a b := by
  rw [sum_eq_single (M.next a b i)]
  · by_cases h : M.onPair a b
    · rw [incidence,of_apply,show M.onPair a b = true from h,yes]
      exact at_most _
    · have he : M.onPair a b = false := by simpa using h
      simp [actual,realEdge,old,incidence,he]
  · intro j _ hj
    simp [actual,realEdge,old,Ne.symm hj]
  · simp

variable [NeZero D]

def delta : Matrix (Site F D) (Site F D) ℝ := (M.switched H).actual H - M.actual H

def absolute : Matrix (Site F D) (Site F D) ℝ := Matrix.of fun x y => |M.delta H x y|

theorem symmetric (x y : Site F D) : M.absolute H x y = M.absolute H y x := by
  rw [absolute,of_apply,of_apply,delta,Matrix.sub_apply,Matrix.sub_apply,
    M.actual_symm H x y,(M.switched H).actual_symm H x y]

theorem hermitian : (M.absolute H).IsHermitian := by
  ext x y
  rw [conjTranspose_apply,star_trivial,M.symmetric]

theorem positive (x y : Site F D) : 0 ≤ M.absolute H x y := abs_nonneg _

lemma row_control (a b : F) (i : Fin D) :
    ∑ j, M.absolute H (a,i) (b,j) ≤ 2*M.incidence a b := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add ((M.switched H).partial_row H a b i) (M.partial_row H a b i))
  rw [← sum_add_distrib]
  exact sum_le_sum fun j _ => switch_bound _ _

lemma block_control (a b : F) (i : Fin D) :
    ∑ j, M.absolute H (a,i) (b,j) ≤ 2*indicator (M.triggered H a b) := by
  cases h : M.triggered H a b
  · have hn := M.untouched H h
    simp [absolute,delta,actual,realEdge,old,same_links,hn]
  · rw [yes,mul_one]
    exact (M.row_control H a b i).trans (mul_le_of_le_one_right (by norm_num) (at_most _))

omit [NeZero D] in
lemma witnessed (a b : F) : indicator (M.triggered H a b) ≤
    ∑ i, ∑ j, indicator (M.conflict H a b i j) := by
  have hn (i : Fin D) : 0 ≤ ∑ j, indicator (M.conflict H a b i j) :=
    sum_nonneg fun _ _ => nonneg _
  cases h : M.triggered H a b
  · rw [no]; exact sum_nonneg fun _ _ => hn _
  · obtain ⟨i,j,he⟩ := (M.triggered_iff H a b).mp h
    refine le_trans ?_ (single_le_sum (fun i _ => hn i) (mem_univ i))
    rw [← he]
    exact single_le_sum (f := fun j => indicator (M.conflict H a b i j))
      (fun _ _ => nonneg _) (mem_univ j)

variable [Fintype F]

def witnesses (x : Site F D) := ∑ y : Site F D, indicator (M.conflict H x.1 y.1 x.2 y.2)

theorem row_witness (a : F) (i : Fin D) :
    mass (M.absolute H) (a,i) ≤ 2*∑ l, M.witnesses H (a,l) := by
  rw [mass,Fintype.sum_prod_type]
  simp only [witnesses,Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm,Finset.mul_sum]
  exact sum_le_sum fun b _ => (M.block_control H a b i).trans
    (mul_le_mul_of_nonneg_left (M.witnessed H a b) (by norm_num))

theorem row_second_moment :
    sqsum (mass (M.absolute H)) ≤ 4*(D:ℝ)^2 * sqsum (M.witnesses H) := by
  rw [sqsum,sqsum,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_le_sum
  intro a _
  have ha (i : Fin D) : 0 ≤ mass (M.absolute H) (a,i) :=
    sum_nonneg fun _ _ => M.positive H _ _
  have hs : (∑ l, M.witnesses H (a,l))^2 ≤ (D:ℝ) * ∑ l, (M.witnesses H (a,l))^2 := by
    simpa only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin D => (1:ℝ)) (fun l => M.witnesses H (a,l))
  apply (sum_le_sum (s := univ) (fun i _ => pow_le_pow_left₀ (ha i) (M.row_witness H a i) 2)).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (sq_nonneg (2:ℝ)))
    (Nat.cast_nonneg D)).trans_eq
  ring

end Layer

end FlatGraphs.Reflection
end
