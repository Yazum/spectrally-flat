import Papers.SpectrallyFlatRegularGraphs.Appendix.RaiseBlock
import Papers.SpectrallyFlatRegularGraphs.Appendix.Gain
import Papers.SpectrallyFlatRegularGraphs.Appendix.Plateau

/-! # Singular-value list and shifted energy after raising the degree -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Raise
open Turn
variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ} {h q d : ℕ} {a : ℝ}

/-- One exceptional mode in each of the four groups and h−1 unchanged moduli. -/
def value (t : ℝ) (h : ℕ) (x : Layer h) : ℝ :=
  if x.2.val = 0 then t^2 + h*(modes x.1*t+h) else t^2

lemma eval_list (hh : 0 < h) (t : ℝ) (f : ℝ → ℝ) :
    ∑ x : Layer h, f (value t h x) =
      ∑ j, (f (t^2+h*(modes j*t+h)) + ((h:ℝ)-1)*f (t^2)) := by
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  let o : Fin h := ⟨0,hh⟩
  rw [← add_sum_erase _ _ (mem_univ o)]
  have he (i : Fin h) (hi : i ∈ univ.erase o) : value t h (j,i) = t^2 :=
    if_neg (show i.val ≠ 0 from fun e => (mem_erase.mp hi).1 (Fin.ext e))
  rw [sum_congr rfl (fun i hi => congrArg f (he i hi)),sum_const,
    card_erase_of_mem (mem_univ o),card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_sub hh,Nat.cast_one]
  simp [value,o]

lemma mode_moment (t : ℝ) (hh : 0 < h) (k : ℕ) :
    (onMode t 1 (turn h + (turn h)ᵀ) (turn h * (turn h)ᵀ) ^ k).trace =
      ∑ x : Layer h, value t h x ^ k := by
  rw [onMode_turn,trace_modes Turn.powers,eval_list hh t (fun z => z^k)]
  apply sum_congr rfl
  intro j _
  have he : onMode (modes j) 0 (t • flat 1)
      (t^2 • (1:Matrix (Fin h) (Fin h) ℝ) + (h:ℝ) • flat 1) =
      t^2 • (1:Matrix (Fin h) (Fin h) ℝ) + (modes j*t+h) • flat 1 := by
    rw [onMode,smul_zero,zero_add,smul_smul,add_smul]; abel
  rw [he,ones_shift_powers h hh]

theorem singular_sum (ha : A.IsHermitian) (hh : 0 < h) (f : ℝ → ℝ) :
    ∑ j, f (sigma (block A h) j) =
      ∑ i, ∑ x : Layer h, f (Real.sqrt (value (ha.eigenvalues i) h x)) := by
  let z (p : I × Layer h) := value (ha.eigenvalues p.1) h p.2
  have he (k : ℕ) : ((block A h * (block A h)ᵀ)^k).trace = ∑ p, z p ^ k := by
    rw [gram ha,trace_modes (trace_pow_spectral ha),Fintype.sum_prod_type]
    exact sum_congr rfl fun i _ => mode_moment (ha.eigenvalues i) hh k
  simpa only [sigma,Fintype.sum_prod_type,z] using
    traces_spectrum (gram_psd (block A h)).isHermitian he (fun z => f (Real.sqrt z))

lemma moduli (t : ℝ) (hh : 0 < h) :
    (∑ x : Layer h, Real.sqrt (value t h x)) =
      4*((h:ℝ)-1)*|t| + 2*max |t| h + 2*Real.sqrt (t^2+(h:ℝ)^2) := by
  have hp : t^2+h*(2*t+h) = (t+h)^2 := by ring
  have hn : t^2+h*(-2*t+h) = (t-h)^2 := by ring
  rw [eval_list hh t Real.sqrt,Fin.sum_univ_four]
  have h2 : modes 2 = 0 := by simp +decide [modes]
  have h3 : modes 3 = 0 := by simp +decide [modes]
  rw [show modes 0 = 2 by simp [modes],show modes 1 = -2 by simp [modes],h2,h3,hp,hn,
    zero_mul,zero_add,← sq,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs,Real.sqrt_sq_eq_abs]
  linarith only [real_pair t h (Nat.cast_nonneg (α:=ℝ) h)]

/-- The mean at |θ| = a before replacing each modulus by its maximum with 1. -/
theorem mean_modulus (hh : 0 < h) (ha : 0 < a) (t : ℝ) (he : |t|=a) :
    (∑ x : Layer h, Real.sqrt (value t h x)) / (4*(h:ℝ)) =
      a + increase (h/a) := by
  have hs : t^2 = a^2 := by rw [← he,sq_abs]
  have hsq : Real.sqrt (1+((h:ℝ)/a)^2) = Real.sqrt (a^2+(h:ℝ)^2) / a := by
    apply (eq_div_iff ha.ne').mpr
    rw [mul_comm,← Real.sqrt_sq ha.le,← Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]
    congr 1
    field_simp
  have hm : max 1 ((h:ℝ)/a) = max a (h:ℝ)/a := by
    apply (eq_div_iff ha.ne').mpr
    rw [mul_comm,mul_max_of_nonneg _ _ ha.le,mul_one,mul_div_cancel₀ _ ha.ne']
  rw [moduli t hh,hs,he,increase,hsq,hm]
  field_simp
  ring

def shiftedSum (h : ℕ) (t : ℝ) := ∑ x : Layer h, max 1 (Real.sqrt (value t h x))

lemma base (h : ℕ) (t : ℝ) : 4*(h:ℝ) ≤ shiftedSum h t := by
  have he := sum_le_sum (s:=univ) (fun (x : Layer h) _ =>
    le_max_left (1:ℝ) (Real.sqrt (value t h x)))
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_ofNat] using he

lemma exceptional (hh : 0 < h) (ha : 0 < a) (ht : (h:ℝ) ≤ 2*a) (t : ℝ) (he : |t|=a) :
    4*(h:ℝ)*(a+h/(5*a)) ≤ shiftedSum h t := by
  have hc := moduli t hh
  have hs : t^2 = a^2 := by rw [← he,sq_abs]
  rw [he,hs] at hc
  refine le_trans ((gain ha (by positivity : 0 < (h:ℝ)) ht).trans_eq hc.symm) ?_
  exact sum_le_sum (fun _ _ => le_max_right _ _)

theorem raised [Nonempty I] (hg : Adjacency A d) (hh : 0 < h)
    (ha : 0 < a) (ht : (h:ℝ) ≤ 2*a) (hp : Plateau hg.herm q a) :
    Achieves (d+h) (schedule q a h) := by
  letI : NeZero h := ⟨hh.ne'⟩
  apply achieved (graph hg h)
  rw [show shiftMass (graph hg h).herm = _ from bip_shift (block A h),
    singular_sum hg.herm hh (fun x => max 1 x)]
  have he := hp.floor (shiftedSum h) (base h) (exceptional hh ha ht)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,
    Nat.cast_ofNat,schedule,gamma,if_neg (not_lt.mpr (Nat.cast_nonneg (α:=ℝ) h))]
  exact le_of_eq (by ring)

end Raise

end FlatGraphs.Appendix
