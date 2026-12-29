import Papers.SpectrallyFlatRegularGraphs.Appendix.RmsScale
import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Extrema

/-! # Sharp finite fourth-moment inequalities and the Frobenius identity -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Four
variable {n d : ℕ} (G : Regular n d)

theorem sandwich (hn : 1<n) :
    ((d:ℝ)*(n-d))^2/((n:ℝ)-1) ≤ (cycleHom G.graph 4:ℝ)-(d:ℝ)^4 ∧
    (cycleHom G.graph 4:ℝ)-(d:ℝ)^4 ≤ radius G.graph d ^ 2 * (d*(n-d:ℝ)) := by
  letI : NeZero n := ⟨by omega⟩
  have hp : (0:ℝ)<n-1 := sub_pos.mpr (by exact_mod_cast hn)
  constructor
  · obtain ⟨i,hi⟩ := eig_zero G.regular
    have h := sum_mul_sq_le_sq_mul_sq (univ.erase i)
      (fun _ => (1:ℝ)) (fun j => eig G.graph d j ^ 2)
    simp only [one_mul,one_pow,sum_const,card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_sub (NeZero.pos n),Nat.cast_one,
      ← pow_mul] at h
    rw [sum_erase_eq_sub (mem_univ i),sum_erase_eq_sub (mem_univ i),hi,
      square_sum G.regular,Fintype.card_fin] at h
    norm_num at h
    rw [div_le_iff₀ hp,cycleHom_spectral G.regular (by decide : 0<4),add_sub_cancel_left]
    linarith
  have hs := fourth_upper G.regular
  rw [Fintype.card_fin] at hs
  exact hs.trans_eq (by ring)

open scoped Matrix.Norms.Frobenius

lemma norm_square (A : Matrix (Fin n) (Fin n) ℝ) : ‖A‖^2 = ∑ i, ∑ j, A i j ^ 2 := by
  simp only [frobenius_norm_def,Real.norm_eq_abs,Real.rpow_two,sq_abs,← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem frobenius (hn : 0<n) :
    (cycleHom G.graph 4:ℝ)-(d:ℝ)^4 =
      ‖G.graph.adjMatrix ℝ ^ 2 - flat (beta n d)‖^2 := by
  letI : NeZero n := ⟨hn.ne'⟩
  rw [fourth_identity G.regular,Fintype.card_fin,norm_square]
  simp only [sub_apply,codeg_entry,flat_apply]
  have he (x : ℝ) : (n:ℝ)*x = ∑ _i : Fin n, x := by simp
  rw [he,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [← add_sum_erase _ _ (mem_univ i),codeg_self G.regular]

theorem normalized (hd : 0<d) (h : d<n) :
    fourRatio G.graph d = ‖G.graph.adjMatrix ℝ ^ 2 - flat (beta n d)‖^2/(n*(d:ℝ)^2) ∧
    (1-density n d)^2+(1-1/(n:ℝ))*psi (offMean n d)/beta n d ≤ fourRatio G.graph d := by
  letI : NeZero n := ⟨by omega⟩
  have hp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [fourRatio,Fintype.card_fin]
  constructor
  · rw [frobenius G (by omega)]
  have hx := fourth_lower G.regular (by rw [Fintype.card_fin]; omega)
  simp only [Fintype.card_fin] at hx
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ hx
  rw [density,beta]
  field_simp
  exact le_of_eq (by ring)

end Four

end FlatGraphs.Appendix
