import Papers.SpectrallyFlatRegularGraphs.Appendix.TensorBasis

/-! # A complex Fourier basis of the four-cycle permutation -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Raise
open scoped ComplexConjugate
open Turn

def zeta : Fin 4 → ℂ := ![1,-1,Complex.I,-Complex.I]

def wave : Matrix (Fin 4) (Fin 4) ℂ := of fun i j => zeta j ^ i.val / 2

lemma fourth (j : Fin 4) : zeta j ^ 4 = 1 := by
  have hi : Complex.I^4=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq]; norm_num
  fin_cases j <;> norm_num [zeta,hi,neg_pow]

lemma advance (i j : Fin 4) : wave (i+1) j = wave i j * zeta j := by
  have hh : zeta j ^ (i+1).val = zeta j ^ (i.val+1) := by
    fin_cases i
    · rfl
    · rfl
    · rfl
    change zeta j ^ 0 = zeta j ^ 4
    rw [pow_zero,fourth]
  simp only [wave,of_apply,hh,pow_succ]
  ring

lemma zeta_pair (j : Fin 4) : star (zeta j)*zeta j = 1 := by
  fin_cases j <;> norm_num [zeta,Complex.I_mul_I]

lemma zeta_inj : Function.Injective zeta := by
  intro i j h
  have hx := congrArg Complex.re h
  have hy := congrArg Complex.im h
  fin_cases i <;> fin_cases j <;>
    first | rfl | (norm_num [zeta] at hx; done) | norm_num [zeta] at hy

lemma wave_power (i j : Fin 4) (k : Fin 4) :
    star (wave k i)*wave k j = (star (zeta i)*zeta j)^k.val/4 := by
  simp only [wave,of_apply,star_div₀,star_pow,star_ofNat,mul_pow]
  ring

theorem wave_orthogonal : waveᴴ * wave = 1 := by
  ext i j
  rw [mul_apply]
  simp only [conjTranspose_apply,wave_power,Matrix.one_apply]
  rw [Fin.sum_univ_four]
  let c := star (zeta i)*zeta j
  change c^0/4 + c^1/4 + c^2/4 + c^3/4 = _
  have h : c^4=1 := by unfold c; rw [mul_pow,← star_pow,fourth,fourth,star_one,one_mul]
  by_cases e : i=j
  · subst j
    have ho : c=1 := zeta_pair _
    rw [if_pos rfl,ho]
    norm_num
  have hc : c≠1 := by
    intro he
    have hk : zeta i≠0 := fun hz => by simpa [hz] using zeta_pair i
    exact e (zeta_inj (mul_left_cancel₀ (star_ne_zero.mpr hk) ((zeta_pair i).trans he.symm)))
  rw [if_neg e]
  apply mul_left_cancel₀ (sub_ne_zero.mpr hc)
  rw [mul_zero]
  linear_combination (norm := ring) h/4

theorem wave_frame : Frame (liftC P) wave zeta := by
  refine ⟨wave_orthogonal,?_⟩
  ext i j
  rw [mul_diagonal,mul_apply]
  have he (k) : liftC P i k * wave k j = if k=i+1 then wave k j else 0 := by
    by_cases h : k=i+1 <;> simp [liftC,P,h]
  simp only [he]
  rw [Fintype.sum_ite_eq',advance]

end Raise

end FlatGraphs.Appendix
