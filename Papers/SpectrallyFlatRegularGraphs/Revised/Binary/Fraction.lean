import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Activation

/-! ## The norm of a rectangular block assembly on one product space -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

open scoped Matrix.Norms.L2Operator
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
abbrev Square (I : Type*) := Matrix I I ℝ

def cut (A : Square (I × J)) (i j : I) : Square J :=
  of fun x y => A (i,x) (j,y)

theorem via_cuts [Nonempty I] {A : Square (I × J)} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ i j, ‖cut A i j‖ ≤ B) : ‖A‖ ≤ (Fintype.card I:ℝ)*B := by
  apply by_slices Prod.fst _ hb
  rintro ⟨i,j⟩
  refine (slice_le Prod.fst Prod.snd (fun _ _ he => he) _ (cut A i j) _ ?_).trans (h i j)
  rintro ⟨x,v⟩ ⟨y,w⟩ hx hy
  change x=i at hx
  change y=j at hy
  subst x y
  rfl

theorem split_bound {A : Square (I × J)} {B : ℝ} (hb : 0 ≤ B)
    (hz : ∀ i j, i ≠ j → ∀ x y, A (i,x) (j,y) = 0)
    (h : ∀ i, ‖cut A i i‖ ≤ B) : ‖A‖ ≤ B := by
  apply norm_le_via_sqsum hb
  intro v
  have hh (i : I) (x : J) :
      (A *ᵥ v) (i,x) = (cut A i i *ᵥ (fun y => v (i,y))) x := by
    rw [mulVec,dotProduct,Fintype.sum_prod_type, sum_eq_single i]
    · rfl
    · intro j _ hj;simp [hz i j (Ne.symm hj)]
    simp
  simp only [sqsum,Fintype.sum_prod_type,hh,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← Finset.mul_sum]
  exact (sqsum_mulVec (cut A i i) (fun y => v (i,y))).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i) _) (sqsum_nonneg _))

end FlatGraphs.Strips
end

/-! ## Operator bounds in fiberwise orthogonal Fourier bases -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Modes
open scoped Matrix.Norms.L2Operator
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J]

def lift (φ : I → J → J → ℝ) : Square (I × J) :=
  of fun x y => if x.1=y.1 then φ x.1 y.2 x.2 else 0

def sections (B : J → Square I) : Square (I × J) :=
  of fun x y => if x.2=y.2 then B x.2 x.1 y.1 else 0

lemma section_norm {B : J → Square I} {R : ℝ} (hr : 0 ≤ R)
    (hb : ∀ j, ‖B j‖ ≤ R) : ‖sections B‖ ≤ R := by
  let D : Square (J × I) := of fun x y => if x.1=y.1 then B x.1 x.2 y.2 else 0
  refine (via_relabel _ D (Equiv.prodComm _ _) (fun x y => rfl)).trans
    (split_bound hr ?_ ?_)
  · intro i j hij x y; simp [D,hij]
  intro i
  have he : cut D i i = B i := by ext; simp [D,cut]
  rw [he]; exact hb i

omit [Nonempty I] [Nonempty J] in
lemma left_orth {φ : I → J → J → ℝ}
    (h : ∀ i y z, ∑ x, φ i y x*φ i z x = if y=z then (Fintype.card J:ℝ) else 0) :
    (lift φ)ᵀ * lift φ = (Fintype.card J:ℝ) • (1:Square (I × J)) := by
  ext ⟨i,y⟩ ⟨j,z⟩
  rw [mul_apply,Fintype.sum_prod_type,sum_eq_single i]
  · by_cases hi : i=j
    · subst j; simp [lift,h,one_apply,mul_ite]
    simp [lift,hi]
  · intro k _ hk;simp [lift,hk]
  simp

lemma orth_cancel {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    {A H D : Square X} (h : A*H=H*D) {q : ℝ} (hq : 0 < q) (hH : Hᵀ*H=q • (1:Square X)) :
    ‖A‖ ≤ ‖D‖ := by
  have hg : H*Hᵀ=q • (1:Square X) := by
    have hz : (q⁻¹ • Hᵀ)*H=1 := by rw [Matrix.smul_mul,hH,inv_smul_smul₀ hq.ne']
    have ht := mul_eq_one_comm.mp hz
    rw [Matrix.mul_smul] at ht
    exact (inv_smul_eq_iff₀ hq.ne').mp ht
  have hs : ‖H‖*‖Hᵀ‖ = q := by
    have hh : ‖Hᵀ‖=‖H‖ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose H
    rw [hh,← sq,norm_gram,hg,norm_smul,norm_one,Real.norm_eq_abs,abs_of_pos hq,mul_one]
  have he : q • A=H*D*Hᵀ := by rw [← h,mul_assoc,hg,Matrix.mul_smul,mul_one]
  apply le_of_mul_le_mul_left _ hq
  rw [← abs_of_pos hq,← Real.norm_eq_abs,← norm_smul,he]
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _)
    (norm_nonneg _)).trans ?_)
  rw [mul_right_comm,hs,Real.norm_eq_abs,abs_of_pos hq]

end Modes

end FlatGraphs.Strips
end

/-! ## A frequency-dependent shift is allowed in each fiber -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Modes
open scoped Matrix.Norms.L2Operator
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Nonempty I] [Nonempty J]

omit [Nonempty I] [Nonempty J] in
lemma intertwine {A : Square (I × J)} {φ : I → J → J → ℝ} {B : J → Square I}
    (hb : ∀ i k x w, ∑ y, A (i,x) (k,y)*φ k w y = φ i w x*B w i k) :
    A*lift φ = lift φ*sections B := by
  ext ⟨i,x⟩ ⟨k,w⟩
  rw [mul_apply,mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
  conv_lhs => rw [sum_eq_single k (fun a _ h => by simp [lift,h]) (by simp)]
  conv_rhs => rw [sum_eq_single i (fun a _ h => by simp [lift,Ne.symm h]) (by simp)]
  simp [lift,sections,hb,mul_ite]

theorem by_mode {A : Square (I × J)} {φ : I → J → J → ℝ} {B : J → Square I}
    (h : ∀ i y z, ∑ x, φ i y x*φ i z x = if y=z then (Fintype.card J:ℝ) else 0)
    (hb : ∀ i k x w, ∑ y, A (i,x) (k,y)*φ k w y = φ i w x*B w i k)
    {R : ℝ} (hr : 0 ≤ R) (hn : ∀ j, ‖B j‖ ≤ R) : ‖A‖ ≤ R :=
  (orth_cancel (intertwine hb) (by positivity) (left_orth h)).trans (section_norm hr hn)

omit [Nonempty I] in
theorem signed (A : Square I) (f g : I → ℝ) (hf : ∀ i, |f i|=1) (hg : ∀ i, |g i|=1) :
    ‖(of fun i j => f i*A i j*g j : Square I)‖ ≤ ‖A‖ := by
  have ht (u : I → ℝ) (hu : ∀ i, |u i|=1) : ‖diagonal u‖ ≤ 1 := by
    rw [l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (Real.norm_eq_abs _).trans_le (hu i).le
  have he : (of fun i j => f i*A i j*g j : Square I) = diagonal f * A * diagonal g := by
    ext;rw [of_apply,mul_diagonal,diagonal_mul]
  rw [he]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (ht g hg)).trans ?_)
  exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (ht f hf))

end Modes

end FlatGraphs.Strips
end

/-! ## Diagonalizing the actual sum-of-labels graph, with the principal correction -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]

open scoped Matrix.Norms.L2Operator Kronecker

variable {j : ℕ}

lemma pair_columns (u v : Letter E j) :
    ∑ x, sign (pairing u x)*sign (pairing v x) =
      if u=v then (Fintype.card (Letter E j):ℝ) else 0 := by
  have h : u+v=0 ↔ u=v := ⟨fun he => add_right_cancel (he.trans (Twisted.twice _).symm),
    by rintro rfl;exact Twisted.twice _⟩
  have ht := pair_card (u+v)
  simp only [h] at ht
  refine Eq.trans (sum_congr rfl fun x _ => ?_) ht
  rw [pair_sym u,pair_sym v,pair_sym (u+v),pair_sum,sign_add]

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
def sheetGraph (g : I → I → Letter E j → ℕ) : Square (I × Letter E j) :=
  Matrix.of fun x y => g x.1 y.1 (x.2+y.2)

theorem by_letters {g : I → I → Letter E j → ℕ} {B : Letter E j → Square I}
    (he : ∀ i k μ, ∑ z, (g i k z:ℝ)*sign (pairing μ z) = B μ i k)
    (c R : ℝ) (hr : 0 ≤ R)
    (h : ∀ μ, ‖B μ - flat (if μ=0 then c else 0)‖ ≤ R) :
    ‖sheetGraph g - flat (c/Fintype.card (Letter E j))‖ ≤ R := by
  refine Modes.by_mode (φ:=fun _ μ x => sign (pairing μ x))
    (fun _ => pair_columns) ?_ hr h
  intro i k x μ
  rw [← Equiv.sum_comp (Equiv.addLeft x)]
  simp only [sheetGraph,Matrix.sub_apply,of_apply,flat_apply,Equiv.coe_addLeft,← add_assoc,
    Twisted.twice,zero_add,pair_sum,sign_add]
  rw [Finset.sum_congr rfl (g:=fun z =>
    sign (pairing μ x)*((g i k z:ℝ)*sign (pairing μ z) -
      c/Fintype.card (Letter E j)*sign (pairing μ z))) (by intro z _;ring),
    ← Finset.mul_sum,sum_sub_distrib,he,← Finset.mul_sum,pair_card]
  split
  · rw [div_mul_cancel₀ _ (by positivity)]
  rw [mul_zero]

end Quad

end FlatGraphs.Strips
end

/-! ## Moving the input frequency at u to the matching output frequency at x -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

open Digits

def shiftedSign (a x τ v : E) := sign (tr ((τ+a*x)*v))

lemma shifted_orth (a x τ τ' : E) :
    ∑ v, shiftedSign a x τ v*shiftedSign a x τ' v =
      if τ=τ' then (Fintype.card E:ℝ) else 0 := by
  have h : (τ+a*x)+(τ'+a*x)=τ+τ' := by rw [add_add_add_comm,Twisted.twice,add_zero]
  simp only [shiftedSign,← sign_add,tr,← map_add,← add_mul,h]
  have ht := full (τ+τ')
  have hz : τ+τ'=0 ↔ τ=τ' := ⟨fun hv => add_right_cancel
    (hv.trans (Twisted.twice _).symm),by rintro rfl;exact Twisted.twice _⟩
  simpa only [hz,tr] using ht

def pure (a c : E) : Square (Cell E) :=
  Matrix.of fun x y => if d.paid x y then
    sign (tr (a*base x y+c*((x.1+y.1)^4*slot x y))) else 0

def band (a c τ : E) : Square E := Matrix.of fun x u =>
  sign (tr (a*x*u)) * sumAt d.ord d.quota (coefficient τ a c (x+u))

omit [Fintype E] in
lemma align_terms (a c τ x u v w : E) :
    a*base (x,v) (u,target (x+u) v w) + c*((x+u)^4*w) +
      (τ+a*u)*target (x+u) v w =
    (τ+a*x)*v+(a*x*u+coefficient τ a c (x+u)*w) := by
  have he : target (x+u) v w = v+upr (x+u)*w := rfl
  rw [he,coefficient]
  simp only [base]
  linear_combination Twisted.twice (a*u*v)

lemma on_frequency (a c τ x u v : E) :
    (∑ y, d.pure a c (x,v) (u,y)*shiftedSign a u τ y) =
      shiftedSign a x τ v * d.band a c τ x u := by
  rw [← Equiv.sum_comp (target (x+u) v)]
  simp only [band,of_apply,sumAt,Finset.mul_sum,pure,paid,at_target]
  refine sum_congr rfl fun w _ => ?_
  split
  · simp only [shiftedSign,tr,← sign_add,← map_add,align_terms]
  simp

end Deck

end FlatGraphs.Strips
end

/-! ## Uniform norm per type pair, including the principal correction -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

lemma band_norm {a c τ : E} (h : ¬(τ=0 ∧ a=0 ∧ c=0)) :
    ‖d.band a c τ‖ ≤ quotaBound d.ord := by
  have hs (x u : E) : |d.band a c τ x u| =
      |Digits.sumAt d.ord d.quota (coefficient τ a c (x+u))| := by
    rw [band,of_apply,abs_mul,abs_sign,one_mul]
  apply by_totals
  · unfold quotaBound;positivity
  · intro x
    simp only [hs]
    exact (Equiv.sum_comp (Equiv.addLeft x) (fun z =>
      |Digits.sumAt d.ord d.quota (coefficient τ a c z)|)).le.trans (d.quota_mass h)
  intro u
  simp only [hs]
  exact (Equiv.sum_comp (Equiv.addRight u) (fun z =>
    |Digits.sumAt d.ord d.quota (coefficient τ a c z)|)).le.trans (d.quota_mass h)

def center (a c : E) :=
  if a=0 ∧ c=0 then (d.quota:ℝ)/Fintype.card E else 0

def shiftedMean (a c τ : E) := if τ=0 ∧ a=0 ∧ c=0 then (d.quota:ℝ) else 0

lemma wipe (a c τ : E) :
    ‖d.band a c τ - flat (d.shiftedMean a c τ)‖ ≤ quotaBound d.ord := by
  unfold shiftedMean
  split
  · next h =>
    obtain ⟨rfl,rfl,rfl⟩ := h
    have he : d.band 0 0 0 = flat d.quota := by
      ext x y
      simp only [band,coefficient,of_apply,flat_apply,zero_mul,zero_add,d.mean_value,
        tr,map_zero,sign_zero,one_mul]
    rw [he,sub_self,norm_zero]
    unfold quotaBound;positivity
  next h =>
    rw [show (flat 0:Square E) = 0 by ext;simp,sub_zero]
    exact d.band_norm h

lemma sum_center (a c τ x u v : E) :
    (∑ y, d.center a c*shiftedSign a u τ y) =
      shiftedSign a x τ v*d.shiftedMean a c τ := by
  by_cases h : a=0 ∧ c=0
  · obtain ⟨rfl,rfl⟩ := h
    by_cases ht : τ=0
    · subst τ
      simp [center,shiftedMean,shiftedSign,tr,mul_div_cancel₀ _ (show (Fintype.card E:ℝ) ≠ 0 by positivity)]
    rw [← Finset.mul_sum]
    simp [shiftedSign,full,ht,shiftedMean]
  simp [center,shiftedMean,h]

theorem pure_bound (a c : E) :
    ‖d.pure a c-flat (d.center a c)‖ ≤ quotaBound d.ord := by
  refine Modes.by_mode (shifted_orth a) ?_ (by unfold quotaBound; positivity) (d.wipe a c)
  intro x u v τ
  simp only [Matrix.sub_apply,flat_apply,sub_mul,sum_sub_distrib,d.on_frequency,d.sum_center a c τ x u v,mul_sub]

end Deck

end FlatGraphs.Strips
end
