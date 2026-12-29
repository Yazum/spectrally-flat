import Papers.SpectrallyFlatRegularGraphs.Revised.Arithmetic.Width
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Cells

/-! ## Integer width bounds for a root test -/
namespace FlatGraphs.Trial
open Uniform
variable {x N m : ℕ}

lemma fits.divisor (h : fits N x) (m : ℕ) : fits N (x/m) := h.le (Nat.div_le_self _ _)

lemma fits.difference (h : fits N x) (m : ℕ) : fits N (x-m) := h.le (Nat.sub_le _ _)

end FlatGraphs.Trial

/-! ## Prefix counts for groups of regular rows of equal length -/
namespace FlatGraphs.Rect
open Finset

structure Grouped (B : ℕ → ℕ → ℕ) (S w : ℕ) : Prop where
  symm : ∀ i j, B i j = B j i
  uniform : ∀ i j, ∑ t ∈ range S, B i (j*S+t) = w

namespace Grouped
variable {B : ℕ → ℕ → ℕ} {S w : ℕ} (h : Grouped B S w)
include h

lemma whole (i j : ℕ) : ∑ t ∈ range (j*S), B i t = j*w := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul,sum_range_add,ih,h.uniform,Nat.succ_mul]

lemma row (i y : ℕ) : ∑ t ∈ range y, B i t =
    y/S*w + ∑ t ∈ range (y%S), B i (y/S*S+t) := by
  rw [← h.whole i (y/S),← sum_range_add,Summaries.chop]

lemma pair (x y : ℕ) :
    ∑ i ∈ range x, ∑ j ∈ range y, B i j =
      x*(y/S*w) + y%S*(x/S*w) +
        ∑ i ∈ range (x%S), ∑ j ∈ range (y%S), B (x/S*S+i) (y/S*S+j) := by
  calc
    _ = x*(y/S*w) + ∑ j ∈ range (y%S), ∑ i ∈ range x, B (y/S*S+j) i := by
      simp_rw [h.row _ y]
      rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,sum_comm]
      exact congrArg (_+·) (sum_congr rfl fun j _ => sum_congr rfl fun i _ => h.symm _ _)
    _ = _ := by
      simp_rw [h.row _ x]
      rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← add_assoc,sum_comm]
      exact congrArg (_+·) (sum_congr rfl fun i _ => sum_congr rfl fun j _ => h.symm _ _)

end Grouped
end FlatGraphs.Rect
