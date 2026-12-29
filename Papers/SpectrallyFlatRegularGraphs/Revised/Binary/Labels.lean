import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Order
import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Packing

/-! ## Decompose the two-coordinate slope matching into its linear characters -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E] [Algebra Bit E]

namespace Constant
variable (K : Constant E)
/-- The linear coefficient of the second coordinate of μ. -/
def radial (x : Cell E) := (1+K.κ)*x.1+x.2

omit [Algebra Bit E] in
lemma lane_product (x y : Cell E) :
    lane (K.times x y) = x.2*lane y+x.1*K.radial y := by
  simp only [lane,radial,times];ring

lemma pairing_square (u x : Cell E) :
    base (K.times u u) x = u.2^2*x.1+u.1^2*K.radial x := by
  simp only [base,times,radial]
  linear_combination Twisted.twice (u.1*u.2*(x.1+x.2))

omit [Algebra Bit E] in
lemma linear (r z : E) (u x : Cell E) :
    enter r z (K.times u x) =
      u.2 * enter r z x + u.1 * (K.κ*r*x.1+z*K.radial x) := by
  simp only [enter,K.lane_product]
  simp only [times]; ring

def phase (u x y : Cell E) (r s z : E) :=
  base (K.times u x) (K.times u y) + enter r z (K.times u x) + enter s z (K.times u y)

/-- The trace argument before permuting Y=μX. -/
theorem expression (u x y : Cell E) (r s z : E) :
    K.phase u x y r s z =
      (K.times (K.times u u) (K.times x y)).1 +
      (K.times u (K.times (r,r) x + K.times (s,s) y + K.times (z,0) (x+y))).1 := by
  rw [phase,K.twist_both,K.head,K.muladd (z,0)]
  have he (r : E) (x : Cell E) :
      K.times (twist r z) x = K.times (r,r) x + K.times (z,0) x := by
    ext <;> simp only [twist,times,Prod.fst_add,Prod.snd_add] <;> ring
  have ht (r : E) (x : Cell E) :
      enter r z (K.times u x) = (K.times u (K.times (twist r z) x)).1 := by
    rw [← enters,K.head,← K.slide,← K.slide, K.exchange (twist r z)]
  rw [ht,ht,he,he,add_assoc]
  rw [← Prod.fst_add,← K.muladd,add_add_add_comm (K.times (r,r) x)]

end Constant

end Quad

end FlatGraphs.Strips
end

/-! ## The label space and its self-dual Fourier indexing -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E] [Algebra Bit E]

open Coarse Strip
abbrev Letter (E : Type*) (j : ℕ) := E × Word j
variable {j : ℕ}

/-- Extending the first j basis vectors to a word of frequencies. -/
structure Portion (E : Type*) [Field E] [Algebra Bit E] (j : ℕ) where
  put : Word j →ₗ[Bit] E
  mono : Function.Injective put

def pairing (x y : Letter E j) := tr (x.1*y.1) + Strip.inner x.2 y.2
lemma pair_sym (x y : Letter E j) : pairing x y = pairing y x := by
  rw [pairing,pairing,mul_comm,Strip.comm]

lemma pair_sum (x y z : Letter E j) : pairing x (y+z) = pairing x y + pairing x z := by
  simp only [pairing,tr,Prod.fst_add,Prod.snd_add,mul_add,map_add,inner_right];abel

lemma pair_zero (x : Letter E j) : pairing 0 x = 0 := by simp [pairing,tr]

theorem pair_card [Fintype E] [DecidableEq E] (x : Letter E j) :
    ∑ y, sign (pairing x y) = if x=0 then (Fintype.card (Letter E j) : ℝ) else 0 := by
  rw [Fintype.sum_prod_type,Fintype.card_prod,show Fintype.card (Word j) = 2^j by
    simp [Word,Bit,ZMod.card]]
  simp only [pairing,sign_add,← Finset.mul_sum,← Finset.sum_mul,duality,full]
  have hx : x=0 ↔ x.1=0 ∧ x.2=0 := Prod.ext_iff
  simp [hx,D,ite_mul,mul_ite,ite_and]
  split_ifs <;> rfl

namespace Portion
variable (u : Portion E j)

def take : E →ₗ[Bit] Word j := linBinary
  (fun v => LexBits.word ((dot E v).comp u.put)) (by
    intro x y;funext k; simp [LexBits.word])

lemma adjoint (w : Word j) (x : E) : Strip.inner w (u.take x) = tr (u.put w * x) := by
  rw [mul_comm]
  exact (LexBits.apply_eq ((dot E x).comp u.put) w).symm

def freq (y : Letter E j) : Cell E := (u.put y.2,y.1)

theorem freq_ne {y : Letter E j} (hy : y ≠ 0) : u.freq y ≠ 0 := by
  intro h
  exact hy (Prod.ext (congrArg Prod.snd h) (u.mono (by rw [Prod.snd_zero,map_zero];exact congrArg Prod.fst h)))

end Portion

end Quad

end FlatGraphs.Strips
end

/-! ## The actual label sum, retaining the prescribed tail coordinates -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E] [Algebra Bit E]

open Coarse
variable [Fintype E] {j : ℕ}
lemma linearize (a x : E) : tr (a^2*x) = tr (a*root x) := by
  rw [← tr_sq (a*root x),mul_pow,root_square]

def first (x y : Cell E) (r s z : E) :=
  root (base x y) + enter r z x + enter s z y

namespace Constant
variable (K : Constant E) (u : Portion E j)
def last (x y : Cell E) (r s z : E) :=
  root (K.radial (K.times x y)) + (K.κ*r*x.1+z*K.radial x) + (K.κ*s*y.1+z*K.radial y)

def func (x y : Cell E) (r s z : E) : Letter E j :=
  (first x y r s z,u.take (K.last x y r s z))

lemma symm (x y : Cell E) (r s z : E) :
    K.func u y x s r z = K.func u x y r s z := by
  simp only [func,first,last,same y x,K.exchange y x,add_right_comm]

theorem func_character (μ : Letter E j) (x y : Cell E) (r s z : E) :
    pairing μ (K.func u x y r s z) = tr (K.phase (u.freq μ) x y r s z) := by
  rw [phase,K.twist_both,K.pairing_square,K.linear,K.linear,K.head]
  simp only [pairing,func,u.adjoint,first,last,Portion.freq]
  simp only [mul_add,show ∀ a b : E, tr (a+b) = tr a + tr b from fun a b => map_add _ a b,linearize]
  abel

end Constant

lemma apart (x y : Cell E) (r s z : E) :
    first x y r s z = first x y r s 0 + z*(lane x + lane y) := by
  simp only [first,enter];ring

lemma first_ne {x y : Cell E} (h : lane x ≠ lane y) (r s : E) :
    Function.Injective (first x y r s) := by
  intro z z' he
  rw [apart x y r s z,apart x y r s z'] at he
  exact mul_right_cancel₀ (show lane x+lane y ≠ 0 from fun hn =>
    h (add_right_cancel (hn.trans (Twisted.twice _).symm))) (add_left_cancel he)

end Quad

end FlatGraphs.Strips
end

/-! ## The prescribed table of directed words, symmetric lists and their distinct reserves -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Finset Fourier Weyl.Frame Chain Quad

set_option synthInstance.maxSize 32000
set_option maxHeartbeats 700000

open scoped Matrix.Norms.L2Operator

structure Board (E : Type*) [Field E] [Algebra Bit E] (s : Sheet) (e : ℕ) where
  ok : s.Valid
  axes : Weyl.Frame (Quad.dot E) (intervals s.m) (height s.m)
  coord : E ≃ₗ[Bit] s.Space e
  lastPlane : Terminal
  split : ∀ x y, Quad.tr (x*y) = s.slope e lastPlane (coord x) (coord y)

namespace Board
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E] {s : Sheet} {e : ℕ} (b : Board E s e)

abbrev code (i j : Label s.m) := b.axes.directed i j

def mask (k : Sheet.Key s.m) (z : E) := s.chosen e k (b.coord z)
def uses (i j : Label s.m) (z : E) := b.mask (Sheet.key i j) z

omit [Fintype E] [DecidableEq E] in
lemma same (i j : Label s.m) : b.uses i j = b.uses j i := by
  funext z
  rw [uses,uses,Sheet.key_flip]

def reserved (i j : Label s.m) := b.coord.symm (b.ok.reserve e (Sheet.key i j))

omit [Fintype E] [DecidableEq E] in
lemma same_spare (i j : Label s.m) : b.reserved i j = b.reserved j i := by
  rw [reserved,reserved,Sheet.key_flip]

omit [Fintype E] [DecidableEq E] in
theorem disjoint (i j : Label s.m) : b.uses i j (b.reserved i j) = false := by
  rw [reserved,uses,mask,LinearEquiv.apply_symm_apply,b.ok.outside]

omit [DecidableEq E] in
lemma uses_card (i j : Label s.m) : (∑ z, if b.uses i j z then (1:ℕ) else 0) = s.t :=
  (Equiv.sum_comp b.coord.toEquiv (fun v => if s.chosen e (Sheet.key i j) v then (1:ℕ) else 0)).trans
    (b.ok.actual_list _ _)

include b in
omit [DecidableEq E] in
lemma card : Fintype.card E = s.size e :=
  (Fintype.card_congr b.coord.toEquiv).trans (s.cardinal e)

def diff (i j : Label s.m) (z : E) :=
  (if b.uses i j z then (1:ℝ) else 0) - s.trueP e

end Board

end FlatGraphs.Strips
end
