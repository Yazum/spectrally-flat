import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Transfer
import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Prefixes

/-! ## The unique reserved matching chosen by the fractional quota -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

def upr (z : E) := if z=0 then (1:E) else z

omit [Algebra Bit E] [Fintype E] in
lemma upr_ne (z : E) : upr z ≠ 0 := by unfold upr;split <;> simp_all

def slot (x y : Cell E) := (x.2+y.2)/upr (x.1+y.1)
def paid (x y : Cell E) := d.ord.no (slot x y) < d.quota
instance slotDecidable (x y : Cell E) : Decidable (d.paid x y) := by unfold paid;infer_instance

def missing (x y : Site s E) (w : E) : Letter E j :=
  (d.spare x y, d.tail.take ((x.2.1+y.2.1)^4*w))

def auxiliary (x y : Site s E) (v : Letter E j) : ℕ :=
  if d.paid x.2 y.2 ∧ d.missing x y (slot x.2 y.2)=v then 1 else 0

omit [Algebra Bit E] [Fintype E] in
lemma slot_sym (x y : Cell E) : slot y x = slot x y := by
  rw [slot,slot,add_comm y.2,add_comm y.1]

lemma aux_sym (x y : Site s E) (v : Letter E j) :
    d.auxiliary y x v=d.auxiliary x y v := by
  simp only [auxiliary,paid,missing,slot_sym x.2 y.2,d.spare_sym x y,add_comm y.2.1 x.2.1]
  split_ifs <;> rfl

lemma aux_sum (x y : Site s E) :
    ∑ v, d.auxiliary x y v = if d.paid x.2 y.2 then 1 else 0 := by
  by_cases h : d.paid x.2 y.2 <;> simp [auxiliary,h]

def target (ζ v : E) : E ≃ E :=
  (Equiv.mulLeft₀ (upr ζ) (upr_ne ζ)).trans (Equiv.addLeft v)

omit [Fintype E] in
lemma at_target (x u v w : E) :
    slot (x,v) (u,target (x+u) v w) = w := by
  change (v+(v+upr (x+u)*w))/upr (x+u)=w
  rw [← add_assoc,Twisted.twice,zero_add,mul_div_cancel_left₀ _ (upr_ne _)]

lemma one_strip (x u v : E) :
    (∑ w, if d.paid (x,v) (u,w) then (1:ℕ) else 0) = d.quota := by
  rw [← Equiv.sum_comp (target (x+u) v)]
  simp only [paid,at_target]
  exact Strip.pfx_size d.ord d.quota (by rw [← d.ord.card];exact d.below.le)

lemma aux_character (x y : Site s E) (μ : Letter E j) :
    ∑ v, (d.auxiliary x y v:ℝ)*sign (pairing μ v) = if d.paid x.2 y.2 then
      sign (pairing μ (d.missing x y (slot x.2 y.2))) else 0 := by
  by_cases h : d.paid x.2 y.2 <;> simp [auxiliary,h,ite_mul]

end Deck

end FlatGraphs.Strips
end

/-! ## Each value of the quota polynomial has at most four preimages -/
noncomputable section
namespace FlatGraphs.Strips
open Polynomial Finset

variable {E : Type*} [Field E] [Fintype E] [DecidableEq E]

def quartic (τ a c z : E) := τ*z + a*z^2 + c*z^4

theorem fibers {τ a c : E} (h : ¬(τ=0 ∧ a=0 ∧ c=0)) (v : E) :
    (univ.filter fun z => quartic τ a c z=v).card ≤ 4 := by
  let P := C τ*X + C a*X^2 + C c*X^4 - C v
  have hd : P.natDegree ≤ 4 := by unfold P;compute_degree!
  let I := univ.filter fun z => quartic τ a c z=v
  have hz (z : I) : P.eval z.val = 0 := by
    have hv := (mem_filter.mp z.property).2
    simpa [P,sub_eq_zero,quartic] using hv
  by_contra! hh
  have ht : P = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (f:=fun z : I => z.val) (fun _ _ h => Subtype.ext h) hz (by rw [Fintype.card_coe];exact hd.trans_lt hh)
  apply h
  have he (i : ℕ) : P.coeff i = 0 := by rw [ht,coeff_zero]
  exact ⟨by simpa [P,coeff_C_mul,coeff_X_pow,coeff_C] using he 1,
    by simpa [P,coeff_C_mul,coeff_X_pow,coeff_C] using he 2,
    by simpa [P,coeff_C_mul,coeff_X_pow,coeff_C] using he 4⟩

lemma push_four {τ a c : E} (h : ¬(τ=0 ∧ a=0 ∧ c=0)) (g : E → ℝ) :
    (∑ z, |g (quartic τ a c z)|) ≤ 4*∑ y, |g y| := by
  rw [← sum_fiberwise univ (quartic τ a c),Finset.mul_sum]
  refine sum_le_sum fun y _ => ?_
  have he := sum_congr (s₁:=univ.filter fun z => quartic τ a c z=y) rfl
    (fun z hz => congrArg (fun x => |g x|) (mem_filter.mp hz).2)
  rw [he,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast fibers h y) (abs_nonneg _)

end FlatGraphs.Strips
end

/-! ## The ℓ¹ cost of a binary prefix in its given order -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Coarse Words LexBits

namespace Cyl
variable {k : ℕ} [Fintype (Labels (Word k))]

theorem piece_mass (l : Labels (Word k)) (i : Fin k) : ∑ c, |coeff (piece l i) c| ≤ 1 := by
  by_cases h : word l i = 1
  · have hx (c : Word k) :
        |coeff (piece l i) c| =
          if c ∈ prefixSpace k (i.val+1) then (1:ℝ)/2^(i.val+1) else 0 := by
      rw [coeff_piece];simp only [h,true_and]
      split <;> simp [abs_mul,abs_div]
    simp only [hx,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    rw [prefixSpace,region_card (by omega)]
    push_cast
    exact le_of_eq (by field_simp)
  simp [coeff_piece,h]

theorem all_mass (l : Labels (Word k)) :
    ∑ c, |coeff (initial l) c| ≤ (k:ℝ) := by
  simp_rw [coeff_initial]
  refine (sum_le_sum fun c _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  simpa using sum_le_sum (s:=univ) (fun i _ => piece_mass l i)

end Cyl

end FlatGraphs.Strips
end

/-! ## Identify field characters with the Walsh coefficients of the actual digit order -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]

open scoped Matrix.Norms.L2Operator Kronecker

open Coarse LexBits
namespace Digits
variable (o : Tape E)
def convert := o.link.trans (sequence o.width).symm

omit [Fintype E] [DecidableEq E] in
lemma preserves (z : E) : rank (convert o z)=o.no z := by
  rw [LexBits.rank,convert,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply];rfl

def frequencies (a : E) := (dot E a).comp (convert o).symm.toLinearMap
def labels (a : E) : Word o.width := fun i => frequencies o a (test i)

omit [Fintype E] [DecidableEq E] in
lemma active (x a : E) : convert o x (labels o a) = tr (a*x) := by
  have h (l : Labels (Word o.width)) :
      (∑ i, word l i • test i) = l := by
    apply LinearMap.ext;intro v
    rw [LinearMap.sum_apply,apply_eq l]
    apply sum_congr rfl
    intro i _
    change word l i*v i=v i*word l i
    exact mul_comm _ _
  have h' := congrArg (frequencies o a) (h (convert o x))
  simp only [map_sum,map_smul,smul_eq_mul] at h'
  rw [apply_eq]
  unfold labels
  simp_rw [mul_comm (frequencies o a (test _))]
  rw [h']
  simp only [frequencies, LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,dot_at]

omit [DecidableEq E] in
lemma identify : Function.Bijective (labels o) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,Fintype.card_congr o.link.toEquiv⟩
  intro x y h
  by_contra hh
  obtain ⟨u,hu⟩ := detects (sub_ne_zero.mpr hh)
  rw [tr,sub_mul,map_sub,show Algebra.trace Bit E (x*u) = Algebra.trace Bit E (y*u)
    from by change tr (x*u) = tr (y*u); rw [← active o _ x,← active o _ y,h],sub_self] at hu
  exact zero_ne_one hu

end Digits

end Quad

end FlatGraphs.Strips
end

/-! ## Absolute Walsh mass of the actual quota prefix, without a cardinality factor loss -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]

open scoped Matrix.Norms.L2Operator Kronecker

open Coarse LexBits
namespace Digits
variable (o : Tape E)

def sumAt (t : ℕ) (a : E) := ∑ w, if o.no w < t then sign (tr (a*w)) else 0

omit [DecidableEq E] in
theorem single [Fintype (Labels (Word o.width))] (t : E) (a : E) :
    sumAt o (o.no t) a =
      (Fintype.card E:ℝ)*coeff (initial (convert o t)) (labels o a) := by
  rw [coeff,← Equiv.sum_comp (convert o).toEquiv]
  have he : Fintype.card (Word o.width)=Fintype.card E :=
    (Fintype.card_congr o.link.toEquiv).symm
  rw [he,mul_div_cancel₀ _ (by positivity)]
  unfold sumAt
  apply sum_congr rfl
  intro x _
  simp only [initial, LinearEquiv.coe_toEquiv,preserves,active,ite_mul,one_mul,zero_mul]

omit [DecidableEq E] in
theorem mass {t : ℕ} (ht : t < Fintype.card E) :
    (∑ a, |sumAt o t a|) ≤ o.width*(Fintype.card E:ℝ) := by
  letI : Fintype (Labels (Word o.width)) := Fintype.ofEquiv E (convert o).toEquiv
  let y := o.read t
  have he : o.no y=t := o.no_read (by rwa [← o.card])
  have hb := Cyl.all_mass (convert o y)
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (identify o))] at hb
  rw [← he]
  simp only [single,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card E)),← Finset.mul_sum]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hb (by positivity)

omit [DecidableEq E] in
lemma crude (t : ℕ) (a : E) : |sumAt o t a| ≤ (Fintype.card E:ℝ) := by
  unfold sumAt
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : E, (1:ℝ) := sum_le_sum fun i _ => by split <;> simp
    _ = _ := by simp

end Digits

end Quad

end FlatGraphs.Strips
end

/-! ## Fiber count for the nonconstant quartic and the zero-shift correction -/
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
def coefficient (τ a c z : E) := (τ+a*z)*upr z+c*z^4

omit [Fintype E] [Algebra Bit E] in
lemma plain {z : E} (h : z≠0) (τ a c : E) : coefficient τ a c z = quartic τ a c z := by
  rw [coefficient,upr,if_neg h,quartic];ring

lemma mean_value :
    sumAt d.ord d.quota 0 = d.quota := by
  simp only [sumAt,zero_mul,tr,map_zero,sign_zero]
  exact_mod_cast Strip.pfx_size d.ord d.quota (by rw [← d.ord.card];exact d.below.le)

def quotaBound (o : Tape E) := (4*(o.width:ℝ)+6)*Fintype.card E

lemma quota_mass {τ a c : E} (h : ¬(τ=0 ∧ a=0 ∧ c=0)) :
    ∑ z, |sumAt d.ord d.quota (coefficient τ a c z)| ≤ quotaBound d.ord := by
  let g := sumAt d.ord d.quota
  have hq (z : E) :
      |g (coefficient τ a c z)| ≤ |g (quartic τ a c z)| +
        (if z=0 then (Fintype.card E:ℝ) else 0) := by
    by_cases hz : z=0
    · rw [if_pos hz]
      exact (crude _ _ _).trans (le_add_of_nonneg_left (abs_nonneg _))
    rw [plain hz,if_neg hz,add_zero]
  refine (sum_le_sum fun z _ => hq z).trans ?_
  rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ _)]
  have hv := (push_four h g).trans (mul_le_mul_of_nonneg_left (mass d.ord d.below)
    (show (0:ℝ) ≤ 4 by norm_num))
  unfold quotaBound
  linarith only [hv,Nat.cast_nonneg (α:=ℝ) (Fintype.card E)]

end Deck

end FlatGraphs.Strips
end
