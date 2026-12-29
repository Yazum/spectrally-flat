import Papers.SpectrallyFlatRegularGraphs.Revised.Operators.Characters

/-! ## Contraction to disjoint equal-size orbits -/
noncomputable section
namespace FlatGraphs.Orbit
open Matrix Finset Character
open scoped Matrix.Norms.L2Operator
variable {K I C : Type*} [Fintype C] [Fintype K] [DecidableEq K] (f : I × C → K)

def mark : Matrix K I ℂ := .of fun z i => ∑ c, if z = f (i,c) then 1 else 0

lemma on_right {J : Type*} (U : Matrix J K ℂ) (j : J) (i : I) :
    (U * mark f) j i = ∑ c, U j (f (i,c)) := by
  simp only [Matrix.mul_apply,mark,of_apply,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  simp

lemma on_left {J : Type*} (U : Matrix K J ℂ) (i : I) (j : J) :
    ((mark f)ᴴ * U) i j = ∑ c, U (f (i,c)) j := by
  simp only [Matrix.mul_apply,mark,of_apply,conjTranspose_apply,star_sum,apply_ite star,star_one,
    star_zero,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  simp

variable [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem disjoint_mark (hf : Function.Injective f) :
    (mark f)ᴴ * mark f = (Fintype.card C:ℂ) • (1 : Matrix I I ℂ) := by
  ext i j : 1
  rw [on_left]
  classical
  have he (c d : C) : f (i,c) = f (j,d) ↔ i = j ∧ c = d := by rw [hf.eq_iff,Prod.mk.injEq]
  simp only [mark,Matrix.of_apply,he]
  by_cases h : i = j <;> simp [h]

theorem mark_norm (hf : Function.Injective f) :
    ‖mark f‖ * ‖mark f‖ ≤ (Fintype.card C:ℝ) := by
  cases isEmpty_or_nonempty I with
  | inl h => rw [show mark f = 0 by ext i j;exact isEmptyElim j];simp
  | inr h =>
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,disjoint_mark f hf,norm_smul,
      Complex.norm_natCast,norm_one,mul_one]

theorem compress (hf : Function.Injective f) [Nonempty C] (U : Matrix K K ℂ)
    (A : Matrix I I ℂ) (he : ∀ i j, ∑ c, ∑ d, U (f (i,c)) (f (j,d)) =
      (Fintype.card C:ℂ) * A i j) :
    ‖A‖ ≤ ‖U‖ := by
  have hm : (mark f)ᴴ * (U * mark f) = (Fintype.card C:ℂ) • A := by
    ext i j : 1
    rw [on_left]
    simp_rw [on_right]
    exact he i j
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card C:ℝ) by positivity)
  rw [← Complex.norm_natCast (Fintype.card C),← norm_smul,← hm]
  apply (Matrix.l2_opNorm_mul _ _).trans
  rw [Matrix.l2_opNorm_conjTranspose]
  apply (mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans
  rw [mul_comm ‖U‖,← mul_assoc,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (mark_norm f hf) (norm_nonneg _)

end FlatGraphs.Orbit
end

/-! ## Fourier blocks of a multiplicative orbit -/
noncomputable section
namespace FlatGraphs.Orbit
open Matrix Finset Character Layer
open scoped Matrix.Norms.L2Operator
variable {I K C G : Type*} [Group C] [Fintype C] [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a : C →* K) (x : I → K) (P : K →+ G)

def act (z : I × C) := a z.2 * x z.1
def band (i j : I) (c : C) := P (a c * (x i*x j))
def family (i j : I) (y : G) := ∑ c, Layer.centered {band a x P i j c} 0 y

omit [Fintype K] [DecidableEq K] in
theorem split (χ : AddChar G ℂ) (i j : I) :
    block (family a x P) χ i j =
      ∑ c, transform (Layer.centered {band a x P i j c} 0) χ := by
  simp only [block,of_apply,family,transform,mul_sum]
  rw [sum_comm]

omit [Fintype K] [DecidableEq K] in
theorem lifted {χ : AddChar G ℂ} (hn : χ ≠ 0) (i j : I) :
    ∑ c, ∑ d, wave (· * ·) (χ.compAddMonoidHom P) (act a x (i,c)) (act a x (j,d)) =
      (Fintype.card C:ℂ) * block (family a x P) χ i j := by
  have he (c : C) : ∑ d,
      wave (· * ·) (χ.compAddMonoidHom P) (act a x (i,c)) (act a x (j,d)) =
      block (family a x P) χ i j := by
    rw [split]
    simp only [frequency,AddChar.sum_eq_zero_iff_ne_zero.mpr hn,zero_mul,sub_zero,
      sum_singleton,AddChar.map_zero_eq_one,one_mul]
    rw [← Equiv.sum_comp (Equiv.mulLeft c) (fun d => χ (band a x P i j d))]
    apply sum_congr rfl
    intro d _
    change χ (P ((a c*x i)*(a d*x j))) = χ (P (a (c*d)*(x i*x j)))
    rw [map_mul a,mul_mul_mul_comm (a c)]
  simp_rw [he]
  rw [sum_const,card_univ,nsmul_eq_mul]

variable [Fintype I] [DecidableEq I]

theorem seed (hx : Function.Injective (act a x)) (hp : Function.Surjective P) :
    ‖stacked (family a x P)‖ ≤ Real.sqrt (Fintype.card K) := by
  apply stacked_bound _ (by positivity)
  intro χ
  by_cases h : χ = 0
  · have he : block (family a x P) χ = 0 := by
      ext i j
      simp [split,h,no_dc]
    rw [he,norm_zero]
    positivity
  have hn : χ.compAddMonoidHom P ≠ 0 := by
    intro he
    apply h
    ext y
    obtain ⟨v,rfl⟩ := hp y
    exact congrArg (fun q : AddChar K ℂ => q v) he
  apply (compress _ hx _ _ (lifted a x P h)).trans
  exact (wave_norm (B := (· * ·)) (fun v w u => sub_mul v w u)
    (fun v hv => (Equiv.mulLeft₀ v hv).bijective) hn).le

end FlatGraphs.Orbit
end

/-! ## Norm bounds for an orbit matrix and its restriction -/
noncomputable section
namespace FlatGraphs.Orbit
open Matrix Finset Character Layer
open scoped Matrix.Norms.L2Operator
variable {I K C G Z : Type*} [Group C] [Fintype C] [Field K] [Fintype K] [DecidableEq K]
    [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]
    (a : C →* K) (x : I → K) (P : K →+ G)

def raw : Matrix (I × G) (I × G) ℝ := .of fun i j =>
  (∑ c, if i.2 + j.2 = band a x P i.1 j.1 c then 1 else 0) -
    Fintype.card C / (Fintype.card G:ℝ)

theorem seed_bound (hx : Function.Injective (act a x)) (hp : Function.Surjective P) :
    ‖raw a x P‖ ≤ Real.sqrt (Fintype.card K) := by
  apply (real_le_complex _).trans
  have he : Fourier.liftReal (raw a x P) = stacked (family a x P) := by
    ext i j : 1
    simp only [Fourier.liftReal_entry,raw,Matrix.of_apply,Complex.ofReal_sub,Complex.ofReal_sum,
      Complex.ofReal_div,Complex.ofReal_natCast,apply_ite Complex.ofReal,Complex.ofReal_one,
      Complex.ofReal_zero,stacked,family,Layer.centered,sub_zero,mem_singleton,card_singleton,
      sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_one,mul_one_div]
  rw [he]
  exact seed a x P hx hp

variable [Fintype Z] [DecidableEq Z] [Nonempty Z]

def shifted (i : Z → I) (y : Z → G) (b : I → G) : Matrix Z Z ℝ := .of fun u v =>
  (∑ c, if y u + y v = band a x P (i u) (i v) c + (b (i u)+b (i v)) then 1 else 0) -
    Fintype.card C / (Fintype.card G:ℝ)

theorem crop (hx : Function.Injective (act a x)) (hp : Function.Surjective P)
    {i : Z → I} {y : Z → G} (hi : Function.Injective fun z => (i z,y z)) (b : I → G) :
    ‖shifted a x P i y b‖ ≤ Real.sqrt (Fintype.card K) := by
  let e : Z ↪ I × G := ⟨fun z => (i z,y z-b (i z)),by
    intro z w h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    rw [h₁] at h₂
    exact hi (Prod.ext h₁ (sub_left_inj.mp h₂))⟩
  have he : shifted a x P i y b = (raw a x P).submatrix e e := by
    ext u v
    simp only [shifted,raw,of_apply,submatrix_apply,e,Function.Embedding.coeFn_mk,
      sub_add_sub_comm,sub_eq_iff_eq_add]
  rw [he]
  exact (norm_compress _ e).trans (seed_bound a x P hx hp)

end FlatGraphs.Orbit
end
