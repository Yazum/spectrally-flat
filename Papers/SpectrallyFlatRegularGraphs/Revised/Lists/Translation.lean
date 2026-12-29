import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Words
import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Twist

/-! ## Translated full suffixes, including the terminal plane -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset Twisted

open scoped Matrix.Norms.L2Operator
namespace Tape
variable {X I : Type*} [AddCommGroup X] [Module Bit X] [Fintype I] [DecidableEq I]
  (v : Tape X) {T : X → Matrix I I ℝ} {B : LinearMap.BilinForm Bit X}

lemma read_shift (r j : ℕ) {x : ℕ} (hx : x < 2^j) :
    v.read (r*2^j+x) = v.read (r*2^j) + v.read x := by
  simp only [read,← map_add]
  apply congrArg
  funext a
  simp only [bitsOf,Pi.add_apply]
  by_cases ha : a.val < j
  · have he := digit_low ha r 0
    rw [add_zero] at he
    rw [digit_low ha,he]
    simp [digit]
  have h := le_of_not_gt ha
  have he := digit_high (show 0 < 2^j by positivity) h r
  have hf := digit_high hx h 0
  rw [add_zero] at he
  rw [zero_mul,zero_add] at hf
  rw [digit_high hx h,he,hf]
  simp [digit]

variable {j : ℕ} {V : Submodule Bit X}
def IsSuffix (j : ℕ) (V : Submodule Bit X) : Prop :=
  ∀ x : X, x ∈ V ↔ v.no x < 4^j

def enumerateSuffix (hw : 4^j ≤ 2^v.width) (hv : v.IsSuffix j V) : Fin (4^j) ≃ V where
  toFun a := ⟨v.read a, (hv _).mpr (by rw [v.no_read (a.isLt.trans_le hw)];exact a.isLt)⟩
  invFun x := ⟨v.no x, (hv _).mp x.property⟩
  left_inv a := Fin.ext (v.no_read (a.isLt.trans_le hw))
  right_inv x := Subtype.ext (v.read_no x)

theorem full_block [Nonempty I] (p : Multiplier B T)
    (hw : 4^j ≤ 2^v.width) (hv : v.IsSuffix j V)
    (hb : (B.restrict V).Nondegenerate) (z : X) (r : ℕ) :
    ‖∑ a ∈ range (4^j), T (z + v.read (r*4^j+a))‖ = (2:ℝ)^j := by
  classical
  let e := v.enumerateSuffix hw hv
  letI : Fintype V := Fintype.ofEquiv _ e
  have he : Fintype.card V = 4^j := (Fintype.card_congr e).symm.trans (Fintype.card_fin _)
  have hq : 4^j = (2:ℕ)^(2*j) := by rw [pow_mul];rfl
  have hs : (∑ a ∈ range (4^j), T (z+v.read (r*4^j+a))) =
      coset T V (z+v.read (r*4^j)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun a => T (z+v.read (r*4^j+a)))]
    refine Fintype.sum_equiv e _ _ fun a => ?_
    change T (z+v.read (r*4^j+a.val)) = T (z+v.read (r*4^j)+v.read a.val)
    have ha : a.val < 2^(2*j) := a.isLt.trans_eq hq
    have heq := v.read_shift r _ ha
    rw [← hq] at heq
    rw [heq,add_assoc]
  rw [hs,p.coset_norm hb,he,Nat.cast_pow,Nat.cast_ofNat,show (4:ℝ)^j = ((2:ℝ)^j)^2 by
    rw [← pow_mul,mul_comm j,pow_mul];norm_num,Real.sqrt_sq (by positivity)]

end Tape

end FlatGraphs.Strips
end

/-! ## The operator estimate for every translated prefix of a nondegenerate suffix -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset Twisted

open scoped Matrix.Norms.L2Operator
namespace Tape

section
variable {Y : Type*} [SeminormedAddCommGroup Y] (f : ℕ → Y)

lemma consecutive (j r : ℕ)
    (h : ∀ q : ℕ, ‖∑ a ∈ range (4^j), f (q*4^j+a)‖ ≤ (2:ℝ)^j) (u : ℕ) :
    ‖∑ a ∈ range (u*4^j), f (r*4^j+a)‖ ≤ u*(2:ℝ)^j := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.succ_mul,sum_range_add,Nat.cast_succ,add_mul,one_mul]
    refine (norm_add_le _ _).trans (add_le_add ih ?_)
    simp_rw [← add_assoc,← Nat.add_mul]
    exact h _

lemma proper (k : ℕ)
    (h : ∀ j ≤ k, ∀ q : ℕ, ‖∑ a ∈ range (4^j), f (q*4^j+a)‖ ≤ (2:ℝ)^j)
    (r n : ℕ) (hn : n < 4^k) :
    ‖∑ a ∈ range n, f (r*4^k+a)‖ ≤ 3*((2:ℝ)^k-1) := by
  induction k generalizing r n with
  | zero =>
    rw [pow_zero] at hn
    simp [show n=0 by omega]
  | succ k ih =>
    have hn' : n/4^k < 4 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by rwa [← pow_succ'] : n < 4*4^k)
    have ha : ((n/4^k:ℕ):ℝ) ≤ 3 := by exact_mod_cast (show n/4^k ≤ 3 by omega)
    have he := ih (fun j hj => h j (hj.trans (Nat.le_succ _))) (r*4+n/4^k)
      (n%4^k) (Nat.mod_lt _ (by positivity))
    rw [pow_succ',← mul_assoc,← Nat.div_add_mod' n (4^k),sum_range_add]
    refine (norm_add_le _ _).trans ?_
    have hu := consecutive f k (r*4) (h k (Nat.le_succ _)) (n/4^k)
    simp_rw [← add_assoc,← Nat.add_mul]
    refine (add_le_add hu he).trans ?_
    have := mul_le_mul_of_nonneg_right ha (show (0:ℝ) ≤ 2^k by positivity)
    rw [pow_succ]
    linarith

end

variable {X I : Type*} [AddCommGroup X] [Module Bit X] [Fintype I] [DecidableEq I]
  [Nonempty I] (v : Tape X) {T : X → Matrix I I ℝ} {B : LinearMap.BilinForm Bit X}

theorem translated_prefix (p : Multiplier B T) (k : ℕ) (hw : 4^k ≤ 2^v.width)
    (hn : ∀ j ≤ k, ∃ V : Submodule Bit X, v.IsSuffix j V ∧ (B.restrict V).Nondegenerate)
    (z : X) (n : ℕ) (hs : n ≤ 4^k) :
    ‖∑ a ∈ range n, T (z+v.read a)‖ ≤ 3*Real.sqrt ((4:ℝ)^k) := by
  have hb (j : ℕ) (hj : j ≤ k) (q : ℕ) :
      ‖∑ a ∈ range (4^j), T (z+v.read (q*4^j+a))‖ ≤ (2:ℝ)^j := by
    obtain ⟨V,hv,hd⟩ := hn j hj
    exact (v.full_block p ((Nat.pow_le_pow_right (by decide) hj).trans hw) hv hd z q).le
  rw [show (4:ℝ)^k = ((2:ℝ)^k)^2 by
    rw [← pow_mul,mul_comm k,pow_mul];norm_num,Real.sqrt_sq (by positivity)]
  rcases hs.eq_or_lt with rfl|hl
  · simpa only [zero_mul,zero_add] using
      (hb k le_rfl 0).trans (show (2:ℝ)^k ≤ 3 * 2^k by linarith [show (0:ℝ) ≤ 2^k by positivity])
  simpa only [zero_mul,zero_add] using
    (proper (fun a => T (z+v.read a)) k hb 0 n hl).trans (by linarith : 3*((2:ℝ)^k-1) ≤ 3*2^k)

end Tape

end FlatGraphs.Strips
end

/-! ## Finite trace pairing and binary Frobenius, including the nonzero test -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E] [Algebra Bit E]

abbrev tr (x : E) := Algebra.trace Bit E x
abbrev dot (E : Type*) [Field E] [Algebra Bit E] := Algebra.traceForm Bit E

theorem dot_at (x y : E) : dot E x y = tr (x*y) := Algebra.traceForm_apply _ _ _
theorem dot_sym : (dot E).IsSymm := by
  constructor; intro x y
  rw [dot_at,dot_at,mul_comm]

theorem square_add (x y : E) : (x+y)^2 = x^2+y^2 := by
  rw [add_sq,two_mul,add_mul,Twisted.twice,add_zero]

theorem square_inj {x y : E} (h : x^2=y^2) : x=y := by
  have ht : (x+y)^2=0 := by rw [square_add,h,Twisted.twice]
  exact add_right_cancel ((sq_eq_zero_iff.mp ht).trans (Twisted.twice y).symm)

variable [Fintype E]

def root (x : E) := (FiniteField.frobeniusAlgEquivOfAlgebraic Bit E).symm x

lemma root_square (x : E) : root x ^ 2 = x := by
  have h := (FiniteField.frobeniusAlgEquivOfAlgebraic Bit E).apply_symm_apply x
  rw [FiniteField.frobeniusAlgEquivOfAlgebraic_apply] at h
  simpa only [root,Bit,ZMod.card] using h

theorem tr_sq (x : E) : tr (x^2) = tr x := Overlap.trace_sq _

theorem detects {x : E} (hx : x≠0) : ∃ y, tr (x*y) = 1 := by
  obtain ⟨v,hv⟩ := Algebra.trace_surjective Bit E 1
  exact ⟨v/x,by rw [mul_div_cancel₀ _ hx];exact hv⟩

theorem dot_nd : (dot E).Nondegenerate := by
  have hl (x : E) (h : ∀ y, dot E x y = 0) : x = 0 := by
    by_contra hx
    obtain ⟨y,hy⟩ := detects hx
    exact zero_ne_one ((h y).symm.trans hy)
  exact ⟨hl,fun x h => hl x fun y => ((dot_sym (E:=E)).eq _ _).trans (h y)⟩

theorem full [DecidableEq E] (x : E) :
    (∑ y : E, sign (tr (x*y))) = if x=0 then (Fintype.card E:ℝ) else 0 := by
  split
  · next hx => simp [hx,tr]
  next hx =>
    obtain ⟨v,hv⟩ := detects hx
    exact cancel (fun y => tr (x*y)) (fun a b => by simp only [tr,mul_add,map_add])
      (show tr (x*v) ≠ 0 from hv.trans_ne one_ne_zero)

end Quad

end FlatGraphs.Strips
end

/-! ## The actual slope operators and the full trace-pairing sum -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix Twisted

open scoped Matrix.Norms.L2Operator

namespace Slope
variable {X : Type*} [AddCommGroup X] [Module Bit X] [DecidableEq X]
  (B : LinearMap.BilinForm Bit X)

def shift (z : X) : Matrix X X ℝ :=
  Matrix.of fun x y => if y=x+z then sign (B z y) else 0

variable [Fintype X]

lemma shifts (s : B.IsSymm) : Multiplier B (shift B) where
  symm := s
  one := by
    ext x y
    simp [shift,Matrix.one_apply,eq_comm]
  product z w := by
    ext x y
    rw [Matrix.mul_apply,sum_eq_single (x+z)]
    · simp only [shift,of_apply,if_true,Matrix.smul_apply,smul_eq_mul,add_assoc]
      split
      next hy =>
        have he : B z (x+z) + B w y = B z w + B (z+w) y := by
          have : x+z = y+w := by rw [hy,← add_assoc,add_assoc,Twisted.twice,add_zero]
          rw [this,map_add,map_add,LinearMap.add_apply]
          abel
        rw [← sign_add,← sign_add,he]
      simp
    · intro a _ ha; simp [shift,ha]
    simp
  orthogonal z := by
    ext x y
    rw [Matrix.mul_apply,sum_eq_single (x+z)]
    · simp only [transpose_apply,shift,of_apply,add_assoc,twice,add_zero,if_true,Matrix.one_apply]
      by_cases e : x=y
      · subst y;simp
      simp [e,Ne.symm e]
    · intro a _ ha
      have h : x ≠ a+z := by
        intro hx; apply ha;rw [hx,add_assoc,twice,add_zero]
      simp [shift,h]
    simp

lemma sum_at (a : X → ℝ) (x y : X) :
    (∑ z, a z • shift B z) x y = a (x+y) * sign (B (x+y) y) := by
  rw [Matrix.sum_apply,sum_eq_single (x+y)]
  · simp [shift,← add_assoc,twice]
  · intro z _ hz
    have h : y ≠ x+z := by
      intro hy; apply hz;rw [hy,← add_assoc,twice,zero_add]
    simp [shift,h]
  simp

variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]

theorem trace_shifts : Multiplier (Quad.dot E) (shift (Quad.dot E)) := shifts _ Quad.dot_sym

theorem trace_norm : ‖∑ z : E, shift (Quad.dot E) z‖ = Real.sqrt (Fintype.card E) := by
  classical
  let V : Submodule Bit E := ⊤
  let e : V ≃ E := (Submodule.topEquiv (R:=Bit) (M:=E)).toEquiv
  have h (x : V) (hx : ∀ y : V, Quad.dot E x y = 0) : x = 0 := by
    exact Subtype.ext (Quad.dot_nd.1 (x:E) (fun y => hx ⟨y,Submodule.mem_top⟩))
  have hv : ((Quad.dot E).restrict V).Nondegenerate := by
    refine ⟨h,fun x hx => h x fun y => ?_⟩
    rw [Quad.dot_sym.eq]
    exact hx y
  have he : (∑ z : E, shift (Quad.dot E) z) = coset (shift (Quad.dot E)) V 0 := by
    symm
    refine Fintype.sum_equiv e _ _ fun z => ?_
    rw [zero_add]
    rfl
  rw [he,trace_shifts.coset_norm hv,Fintype.card_congr e]

end Slope

end FlatGraphs.Strips
end
