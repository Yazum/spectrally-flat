import Papers.SpectrallyFlatRegularGraphs.Revised.Energy.Graphs
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.LinearAlgebra.Lagrange

/-! ## Removing exactly one constant mode, including repeated degrees and bipartite spectra -/
noncomputable section
namespace FlatGraphs.Revised
open Finset
namespace Modes
variable {n d : ℕ} [NeZero n] (G : Regular n d)

def actual := (adjHermitian G.graph).eigenvalues

theorem powers (k : ℕ) :
    (∑ i, actual G i ^ k) + (0:ℝ)^k = (d:ℝ)^k + ∑ i, eig G.graph d i ^ k := by
  rcases k.eq_zero_or_pos with rfl|hk
  · simp [add_comm]
  rw [zero_pow hk.ne',add_zero,← cycleHom_spectral G.regular hk,cycleHom_trace,
    trace_pow_spectral (adjHermitian G.graph)]
  rfl

theorem polynomial (p : Polynomial ℝ) :
    (∑ i, p.eval (actual G i)) + p.eval 0 = p.eval (d:ℝ) + ∑ i, p.eval (eig G.graph d i) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add,sum_add_distrib]
    linarith
  | monomial k a =>
    simp only [Polynomial.eval_monomial,← mul_sum,← mul_add,powers G]

theorem remove_one (f : ℝ → ℝ) :
    (∑ i, f (actual G i)) + f 0 = f d + ∑ i, f (eig G.graph d i) := by
  classical
  let t := insert (0:ℝ) (insert (d:ℝ) (univ.image (actual G) ∪ univ.image (eig G.graph d)))
  let p := Lagrange.interpolate t id f
  have he {z : ℝ} (hz : z ∈ t) : p.eval z = f z :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) hz
  rw [← he (show (0:ℝ) ∈ t by simp [t]),← he (show (d:ℝ) ∈ t by simp [t])]
  have hl (i : Fin n) : p.eval (actual G i) = f (actual G i) :=
    he (by exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))))
  have hr (i : Fin n) : p.eval (eig G.graph d i) = f (eig G.graph d i) :=
    he (by exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))))
  simpa only [hl,hr] using polynomial G p

theorem energy_eq : graphEnergy G.graph = d + G.moment 1 := by
  have h := remove_one G (fun a => |a|)
  simpa only [actual,graphEnergy,energy,abs_zero,add_zero,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d),
    Regular.moment,Real.rpow_one] using h

end Modes

end FlatGraphs.Revised
end

/-! ## Normalize every eigenvalue, retaining a nonconstant eigenvalue of either sign -/
noncomputable section
namespace FlatGraphs.Revised
open Finset
namespace Normalized

variable {n d : ℕ} (G : Regular n d) {u ε : ℝ}
def x (i : Fin n) := |eig G.graph d i| / scale n d

lemma nonneg (i : Fin n) : 0 ≤ x G i :=
  div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

lemma sum (hs : 0 < scale n d) (u : ℝ) :
    G.momentRatio u = (∑ i, x G i ^ u)/n := by
  simp only [x,Real.div_rpow (abs_nonneg _) hs.le,← Finset.sum_div,
    Regular.momentRatio,Regular.moment,div_div,mul_comm (scale n d ^ u)]

lemma total (hd : d < n) (hs : 0 < scale n d) : ∑ i, x G i ^ 2 = n := by
  letI : NeZero n := ⟨by omega⟩
  simp only [x,div_pow,sq_abs,← Finset.sum_div,square_sum G.regular,
    Fintype.card_fin,← scale_sq hd,mul_div_cancel_right₀ _ (pow_ne_zero _ hs.ne')]

lemma factored {t : ℝ} (ht : 0 < t) :
    t^u = t^2 * t^(u-2) := by
  rw [← Real.rpow_two,← Real.rpow_add ht,show 2+(u-2) = u by ring]

theorem cap (hd : d < n) (hs : 0 < scale n d)
    (hg : radius G.graph d ≤ (1+ε)*scale n d) (hu : 0 < u) :
    (2 ≤ u → G.momentRatio u ≤ (1+ε)^(u-2)) ∧
    (u ≤ 2 → (1+ε)^(u-2) ≤ G.momentRatio u) := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hd
  have hx (i : Fin n) : x G i ≤ 1+ε :=
    (div_le_iff₀ hs).mpr ((eig_bound _ _ i).trans hg)
  rw [sum G hs]
  constructor
  · intro h
    rw [div_le_iff₀ hn,mul_comm,← total G hd hs,Finset.sum_mul]
    apply sum_le_sum
    intro i _
    rcases (nonneg G i).eq_or_lt with hi|hi
    · rw [← hi,Real.zero_rpow hu.ne',zero_pow (by decide : 2 ≠ 0),zero_mul]
    rw [factored hi]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hi.le (hx i) (sub_nonneg.mpr h)) (sq_nonneg _)
  intro h
  rw [le_div_iff₀ hn,mul_comm,← total G hd hs,Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rcases (nonneg G i).eq_or_lt with hi|hi
  · rw [← hi,Real.zero_rpow hu.ne',zero_pow (by decide : 2 ≠ 0),zero_mul]
  rw [factored hi]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hi (hx i) (sub_nonpos.mpr h)) (sq_nonneg _)
end Normalized

end FlatGraphs.Revised
end

/-! ## Concentration of the nonconstant spectrum for any asymptotically flat sequence -/
noncomputable section
namespace FlatGraphs.Revised
open Finset Filter Topology

namespace Modes

variable {n d : ℕ} (G : Regular n d) {ε : ℝ}

def flag (s ε a : ℝ) : ℝ :=
  if |a| < (1-ε)*s ∨ (1+ε)*s < |a| then 1 else 0

def outside (ε : ℝ) : ℝ :=
  (∑ i, flag (scale n d) ε (eig G.graph d i)) - flag (scale n d) ε 0

theorem outside_actual [NeZero n] :
    outside G ε = (∑ i, flag (scale n d) ε (actual G i)) - flag (scale n d) ε d := by
  unfold outside
  linarith only [remove_one G (flag (scale n d) ε)]

lemma outside_bound (hd : d < n) (hs : 0 < scale n d) (hε : 0 < ε)
    (hp : G.flatRatio ≤ 1+ε) :
    0 ≤ outside G ε/n ∧ outside G ε/n ≤ (G.flatRatio^2-1)/min ε 1 := by
  letI : NeZero n := ⟨by omega⟩
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hd
  have hz (x : ℝ) : 0 ≤ flag (scale n d) ε x := by unfold flag;split <;> norm_num
  have hc : 0 < min ε 1 := by positivity
  have hr : 1 ≤ G.flatRatio := (one_le_div hs).mpr (G.lower hd)
  have hb (i : Fin n) : min ε 1 * flag (scale n d) ε (eig G.graph d i)
      ≤ G.flatRatio^2 - Normalized.x G i ^ 2 := by
    have hx : Normalized.x G i ≤ G.flatRatio :=
      div_le_div_of_nonneg_right (eig_bound _ _ _) hs.le
    have hx₀ := Normalized.nonneg G i
    have hu : |eig G.graph d i| ≤ (1+ε)*scale n d := (div_le_iff₀ hs).mp (hx.trans hp)
    rw [flag]
    split
    next h =>
      have hl : Normalized.x G i < 1-ε := (div_lt_iff₀ hs).mpr (h.resolve_right hu.not_gt)
      rw [mul_one]
      nlinarith only [hx₀,hl,min_le_left ε (1:ℝ),
        mul_le_mul_of_nonneg_left (by linarith : Normalized.x G i ≤ 1) hx₀,
        one_le_pow₀ hr (n:=2)]
    rw [mul_zero]
    exact sub_nonneg.mpr (pow_le_pow_left₀ hx₀ hx 2)
  have he := sum_le_sum (s:=univ) (fun i _ => hb i)
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Normalized.total G hd hs] at he
  constructor
  · apply div_nonneg _ hn.le
    obtain ⟨i,hi⟩ := eig_zero G.regular
    rw [outside,← add_sum_erase _ _ (mem_univ i),hi,add_sub_cancel_left]
    exact sum_nonneg fun _ _ => hz _
  rw [div_le_div_iff₀ hn hc,outside]
  linarith only [he,mul_nonneg hc.le (hz 0)]

theorem concentration {a b : ℕ → ℕ} (families : ∀ j, Regular (a j) (b j))
    (hd : ∀ᶠ j in atTop, b j < a j) (hs : ∀ᶠ j in atTop, 0 < scale (a j) (b j))
    (hf : Tendsto (fun j => (families j).flatRatio) atTop (𝓝 1)) (hε : 0 < ε) :
    Tendsto (fun j => outside (families j) ε / a j) atTop (𝓝 0) := by
  have hl := ((hf.pow 2).sub_const 1).div_const (min ε 1)
  simp only [one_pow,sub_self,zero_div] at hl
  have he := hf.eventually (gt_mem_nhds (show (1:ℝ) < 1+ε by linarith))
  have ht := (hd.and (hs.and he)).mono fun j h =>
    outside_bound (families j) h.1 h.2.1 hε h.2.2.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (ht.mono fun _ h => h.1) (ht.mono fun _ h => h.2)

end Modes

end FlatGraphs.Revised
end

/-! ## Equality in the root mean square bound forces constant codegrees -/
noncomputable section
namespace FlatGraphs.Revised
open Matrix Finset

namespace Modes

variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

omit [Nonempty V] in
lemma variance_identity (hd : G.IsRegularOfDegree d) (hn : 1 < Fintype.card V) (i : V) :
    let n := Fintype.card V
    ∑ j ∈ univ.erase i, ((codeg G i j:ℝ) - beta n d)^2 =
      ∑ j ∈ univ.erase i, ((codeg G i j:ℝ) - offMean n d)^2 +
      ((n:ℝ)-1)*(offMean n d-beta n d)^2 := by
  dsimp only
  have h (x y z : ℝ) : (x-z)^2 = (x-y)^2 + (y-z)^2 + 2*(y-z)*(x-y) := by ring
  rw [sum_congr rfl (fun j _ => h (codeg G i j) (offMean (Fintype.card V) d) (beta (Fintype.card V) d)),
    sum_add_distrib,sum_add_distrib,← mul_sum,sum_sub_distrib,codeg_mean hd hn i,sum_const,
    sum_const,nsmul_eq_mul,nsmul_eq_mul,sub_self,mul_zero,add_zero,card_erase_of_mem (mem_univ i),
    card_univ,Nat.cast_sub (by omega),Nat.cast_one]

lemma min_fourth (n d : ℕ) (hn : 1 < n) :
    n*((d:ℝ)-beta n d)^2 + n*((n:ℝ)-1)*(offMean n d-beta n d)^2 =
    (n*(d:ℝ)-(d:ℝ)^2)^2 / ((n:ℝ)-1) := by
  have hp : (0:ℝ) < n := by positivity
  have hq : (0:ℝ) < n-1 := sub_pos.mpr (by exact_mod_cast hn)
  unfold beta offMean
  field_simp
  ring

theorem deviation (hd : G.IsRegularOfDegree d) (hn : 1 < Fintype.card V) :
    let n := Fintype.card V
    (cycleHom G 4:ℝ) - (d:ℝ)^4 =
      (n*(d:ℝ)-(d:ℝ)^2)^2 / ((n:ℝ)-1) +
      ∑ i, ∑ j ∈ univ.erase i, ((codeg G i j:ℝ) - offMean n d)^2 := by
  dsimp only
  rw [fourth_identity hd,← min_fourth _ _ hn]
  simp_rw [variance_identity hd hn]
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]
  ring

theorem uniform_codegrees (hd : G.IsRegularOfDegree d) (hn : 1 < Fintype.card V)
    (he : (Fintype.card V:ℝ)*d-(d:ℝ)^2 = ((Fintype.card V:ℝ)-1)*radius G d^2)
    {i j : V} (hij : i ≠ j) : (codeg G i j:ℝ) = offMean (Fintype.card V) d := by
  have hh := fourth_upper hd
  rw [deviation hd hn,he] at hh
  have hp : (0:ℝ) < Fintype.card V-1 := sub_pos.mpr (by exact_mod_cast hn)
  have heq (x y : ℝ) (hx : 0 < x) : (x*y)^2/x = x*y*y := by field_simp
  rw [heq _ _ hp] at hh
  have ht := single_le_sum
    (f:=fun x => ∑ y ∈ univ.erase x, ((codeg G x y:ℝ)-offMean (Fintype.card V) d)^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  have hz := single_le_sum (f:=fun y => ((codeg G i y:ℝ)-offMean (Fintype.card V) d)^2)
    (fun _ _ => sq_nonneg _) (mem_erase.mpr ⟨hij.symm,mem_univ j⟩)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    ((hz.trans ht).trans (by linarith only [hh])) (sq_nonneg _)))

theorem scalar_square (hd : G.IsRegularOfDegree d) (hn : 1 < Fintype.card V)
    (he : (Fintype.card V:ℝ)*d-(d:ℝ)^2 = ((Fintype.card V:ℝ)-1)*radius G d^2) :
    let μ := offMean (Fintype.card V) d
    (∃ k : ℕ, μ = k) ∧ (G.adjMatrix ℝ)^2 = ((d:ℝ)-μ) • (1 : Matrix V V ℝ) + flat μ ∧
    ∀ x : V → ℝ, (∑ i, x i) = 0 → (G.adjMatrix ℝ)^2 *ᵥ x = ((d:ℝ)-μ) • x := by
  dsimp only
  have hi : (G.adjMatrix ℝ)^2 =
      ((d:ℝ)-offMean (Fintype.card V) d) • (1 : Matrix V V ℝ) + flat (offMean (Fintype.card V) d) := by
    ext i j
    rw [codeg_entry,Matrix.add_apply,Matrix.smul_apply,flat_apply,smul_eq_mul]
    by_cases e : i=j
    · subst j;rw [codeg_self hd,Matrix.one_apply_eq,mul_one,sub_add_cancel]
    rw [Matrix.one_apply_ne e,mul_zero,zero_add,uniform_codegrees hd hn he e]
  refine ⟨?_,hi,?_⟩
  · obtain ⟨i,j,hij⟩ := Fintype.one_lt_card_iff_nontrivial.mp hn |>.exists_pair_ne
    exact ⟨codeg G i j,(uniform_codegrees hd hn he hij).symm⟩
  intro x hx
  rw [hi,add_mulVec,smul_mulVec,one_mulVec]
  have hz (a : ℝ) : flat a *ᵥ x = 0 := by
    ext i
    simp [mulVec,dotProduct,← mul_sum,hx]
  rw [hz,add_zero]

end Modes

end FlatGraphs.Revised
end
