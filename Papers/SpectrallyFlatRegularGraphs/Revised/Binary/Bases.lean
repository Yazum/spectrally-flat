import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Words
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! ## Orthogonal multipliers on a binary space -/
noncomputable section
namespace FlatGraphs.Twisted
open LinearMap Matrix Finset Fourier
open scoped Matrix.Norms.L2Operator

variable {E I : Type*} [AddCommGroup E] [Module Bit E] [Fintype I] [DecidableEq I]

/-- B need only be symmetric on the ambient space. Nondegeneracy below
is imposed on the subspace that is used for cancellation. -/
structure Multiplier (B : LinearMap.BilinForm Bit E) (T : E → Matrix I I ℝ) : Prop where
  symm : B.IsSymm
  one : T 0 = 1
  product : ∀ z w, T z * T w = Fourier.sign (B z w) • T (z+w)
  orthogonal : ∀ z, (T z)ᵀ * T z = 1

variable {B : LinearMap.BilinForm Bit E} {T : E → Matrix I I ℝ}

lemma twice (z : E) : z+z = 0 := by
  have hz : (1:Bit) + 1 = 0 := by decide
  simpa only [add_smul,one_smul,zero_smul] using congrArg (fun t : Bit => t • z) hz

lemma character {V : Submodule Bit E} [Fintype V]
    (h : (B.restrict V).Nondegenerate) {d : V} (hd : d ≠ 0) :
    ∑ x : V, Fourier.sign (B d x) = 0 := by
  have he : ∃ z : V, B d z ≠ 0 := by
    by_contra! hn
    exact hd (h.1 d hn)
  obtain ⟨z,hz⟩ := he
  exact Fourier.cancel (fun x : V => B d x) (fun x y => map_add (B d) (x:E) (y:E)) (b := z) hz

namespace Multiplier
variable (p : Multiplier B T)
include p

theorem difference (z d : E) :
    (T z)ᵀ * T (z+d) = Fourier.sign (B z d) • T d := by
  have ht := congrArg (fun A : Matrix I I ℝ => (T z)ᵀ * A) (p.product z d)
  dsimp only at ht
  rw [← Matrix.mul_assoc,p.orthogonal,Matrix.one_mul,Matrix.mul_smul] at ht
  calc
    _ = (Fourier.sign (B z d) * Fourier.sign (B z d)) • ((T z)ᵀ * T (z+d)) := by
      rw [sq_sign,one_smul]
    _ = _ := by rw [mul_smul,← ht]

end Multiplier

end FlatGraphs.Twisted
end

/-! ## Most-significant-bit first order on binary labels -/
noncomputable section
namespace FlatGraphs.LexBits
open Fourier Coarse Finset
variable {k : ℕ}

def axis (i : Fin k) : Word k := Pi.single i 1

def test (i : Fin k) : Labels (Word k) := LinearMap.proj i

def word (y : Labels (Word k)) : Word k := fun i => y (axis i)

lemma from_axes (x : Word k) : ∑ i, x i • axis i = x := by
  funext i
  rw [sum_apply]
  simp [axis,Pi.single_apply]

lemma apply_eq (y : Labels (Word k)) (x : Word k) :
    y x = ∑ i, x i * word y i := by
  calc
    _ = y (∑ i, x i • axis i) := by rw [from_axes]
    _ = _ := by simp [word]

def dual (k : ℕ) : Labels (Word k) ≃ₗ[Bit] Word k :=
  LinearEquiv.ofBijective (linBinary word (fun _ _ => rfl)) (by
    constructor
    · intro f g he
      change word f = word g at he
      apply LinearMap.ext
      intro x
      rw [apply_eq,apply_eq g,he]
    · intro y
      refine ⟨∑ i, y i • test i,?_⟩
      change word _ = _
      funext i
      simp [word,LinearMap.sum_apply,test,axis,Pi.single_apply])

def reverse (k : ℕ) : Word k ≃ₗ[Bit] Word k where
  toFun x i := x i.rev
  invFun x i := x i.rev
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sequence (k : ℕ) := (dual k).trans (reverse k)
def rank (y : Labels (Word k)) := index (sequence k y)

lemma index_split (x : Word (k+1)) :
    index x = index (fun i : Fin k => x i.castSucc) + (x (Fin.last k)).val * 2^k := by
  rw [index,Fin.sum_univ_castSucc]
  rfl

lemma index_lt {x y : Word k} (i : Fin k) (hx : x i = 0) (hy : y i = 1)
    (he : ∀ l, i < l → x l = y l) : index x < index y := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [index_split,index_split y]
    cases i using Fin.lastCases with
    | last =>
      have hb := (bits_index (fun i : Fin k => x i.castSucc)).2
      rw [hx,hy,ZMod.val_zero,ZMod.val_one,zero_mul,one_mul]
      omega
    | cast i =>
      rw [he _ (Fin.castSucc_lt_last i)]
      exact Nat.add_lt_add_right (ih (x := fun j => x j.castSucc) (y := fun j => y j.castSucc)
        i hx hy (fun j hj => he _ (Fin.castSucc_lt_castSucc_iff.mpr hj))) _

def Earlier (x y : Labels (Word k)) (i : Fin k) : Prop :=
  word x i = 0 ∧ word y i = 1 ∧ ∀ j, j < i → word x j = word y j

variable {x y : Labels (Word k)} {i j : Fin k}

theorem Earlier.lt (h : Earlier x y i) : rank x < rank y := by
  apply index_lt i.rev
  · change word x i.rev.rev = _
    rw [Fin.rev_rev];exact h.1
  · change word y i.rev.rev = _
    rw [Fin.rev_rev];exact h.2.1
  · intro l hl
    exact h.2.2 l.rev (by simpa using Fin.rev_lt_rev.mpr hl)

lemma Earlier.unique (h : Earlier x y i) (h' : Earlier x y j) : i = j := by
  rcases lt_trichotomy i j with hj|hj|hj
  · exact (zero_ne_one (h.1.symm.trans ((h'.2.2 _ hj).trans h.2.1))).elim
  · exact hj
  · exact (zero_ne_one (h'.1.symm.trans ((h.2.2 _ hj).trans h'.2.1))).elim

theorem earlier_iff : rank x < rank y ↔ ∃ i, Earlier x y i := by
  refine ⟨fun h => ?_,fun ⟨_,he⟩ => he.lt⟩
  have hx : word x ≠ word y := fun he =>
    h.ne (congrArg rank ((dual k).injective he))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  let S := univ.filter fun j => word x j ≠ word y j
  have hn : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let j := S.min' hn
  have he : word x j ≠ word y j := (mem_filter.mp (S.min'_mem hn)).2
  have hh (l : Fin k) (hl : l < j) : word x l = word y l := by
    by_contra ht
    exact hl.not_ge (min'_le S _ (mem_filter.mpr ⟨mem_univ _,ht⟩))
  rcases binary (word x j) with ht|ht
  · exact ⟨j,ht,(binary _).resolve_left (fun e => he (ht.trans e.symm)),hh⟩
  · have h' : Earlier y x j :=
      ⟨(binary _).resolve_right (fun e => he (ht.trans e.symm)),ht,fun l hl => (hh l hl).symm⟩
    exact (h.not_ge h'.lt.le).elim

end FlatGraphs.LexBits
end
