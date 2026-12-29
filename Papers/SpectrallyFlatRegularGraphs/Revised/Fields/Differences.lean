import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Digits
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.NormNum.Prime

/-! ## Bounding every row moment by coding pairs separately in each case -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Finset

namespace Witnesses
variable {I J E : Type*} [Fintype I] [Fintype J] [Fintype E]
variable (hit : J → I → I → Prop)
open scoped Classical

def weight (j : J) (x : I) := ∑ y, if hit j x y then 1 else 0

omit [Fintype J] in
lemma pairs (j : J) (encode : I → I → I → E)
    (h : ∀ x y z w u v : I, hit j x y → hit j x z → hit j w u → hit j w v →
      encode x y z = encode w u v → x = w ∧ y = u ∧ z = v) :
    ∑ x, (weight hit j x)^2 ≤ Fintype.card E := by
  let P : Finset (I × I × I) := univ.filter fun p => hit j p.1 p.2.1 ∧ hit j p.1 p.2.2
  let f : I × I × I → E := fun p => encode p.1 p.2.1 p.2.2
  have he : Set.InjOn f ↑P := by
    rintro ⟨x,y,z⟩ hx ⟨w,u,v⟩ hw hc
    simp only [P,mem_coe,mem_filter,mem_univ,true_and] at hx hw
    obtain ⟨rfl,rfl,rfl⟩ := h x y z w u v hx.1 hx.2 hw.1 hw.2 hc
    rfl
  apply le_trans _ (card_le_univ (P.image f))
  rw [card_image_of_injOn he]
  have hcount : P.card = ∑ x : I × I × I, if hit j x.1 x.2.1 ∧ hit j x.1 x.2.2 then 1 else 0 :=
    by simp [P]
  rw [hcount,Fintype.sum_prod_type]
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type,weight,sq,sum_mul]
  apply sum_congr rfl
  intro y _
  rw [Finset.mul_sum]
  exact sum_congr rfl fun z _ => by by_cases hh : hit j x y <;> simp [hh]

theorem moment (g : I → ℕ) (h : ∀ x, g x ≤ ∑ j, weight hit j x)
    (encode : J → I → I → I → E)
    (hi : ∀ j x y z w u v, hit j x y → hit j x z → hit j w u → hit j w v →
      encode j x y z = encode j w u v → x = w ∧ y = u ∧ z = v) :
    ∑ x, (g x)^2 ≤ Fintype.card J ^ 2 * Fintype.card E := by
  calc
    _ ≤ ∑ x : I, Fintype.card J * ∑ j, (weight hit j x)^2 := by
      apply sum_le_sum
      intro x _
      exact (Nat.pow_le_pow_left (h x) 2).trans (by
        simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => weight hit j x))
    _ ≤ _ := by
      rw [← Finset.mul_sum,sum_comm,sq,mul_assoc]
      apply Nat.mul_le_mul_left
      simpa using sum_le_sum (s := univ) (fun j _ => pairs hit j (encode j) (hi j))

end Witnesses

end FlatGraphs.OrbitPlane
end

/-! ## Integer differences determine word differences up to one borrow per position -/
namespace FlatGraphs.Digit
variable {x y u v k p a : ℕ}

lemma divide_le (hk : 0 < k) (he : x+v = y+u)
    (hb : x%k < y%k ↔ u%k < v%k) : x/k+v/k ≤ y/k+u/k := by
  by_contra! hh
  have ht := Nat.mul_le_mul_left k hh
  rw [Nat.mul_succ,Nat.mul_add,Nat.mul_add] at ht
  have hx := Nat.mod_add_div x k
  have hy := Nat.mod_add_div y k
  have hu := Nat.mod_add_div u k
  have hv := Nat.mod_add_div v k
  have h₁ := Nat.mod_lt y hk
  have h₂ := Nat.mod_lt u hk
  omega

lemma divide_eq (hk : 0 < k) (he : x+v = y+u)
    (hb : x%k < y%k ↔ u%k < v%k) : x/k+v/k = y/k+u/k := by
  apply le_antisymm (divide_le hk he hb)
  rw [add_comm,add_comm (x/k)]
  exact divide_le hk (by omega) hb.symm

def borrow (p a x y : ℕ) (i : Fin a) := decide (x%p^i.val < y%p^i.val)

lemma difference [NeZero p] (he : x+v = y+u)
    (hb : borrow p a x y = borrow p a u v) :
    digits p a x - digits p a y = digits p a u - digits p a v := by
  funext i
  have ht := congrFun hb i
  simp only [borrow,decide_eq_decide] at ht
  have hh := divide_eq (pow_pos (NeZero.pos p) i.val) he ht
  rw [Pi.sub_apply,Pi.sub_apply,sub_eq_sub_iff_add_eq_add]
  simp only [digits,← Nat.cast_add]
  congr 1
  omega

end FlatGraphs.Digit

/-! ## Word differences determine integer differences after fixing the signs -/
namespace FlatGraphs.Digit
variable {x y u v k p a : ℕ} [NeZero p]

def signs (p a x y : ℕ) (i : Fin a) :=
  decide ((digits p a x i).val < (digits p a y i).val)

lemma diff_val {w x y z : ZMod p} (he : w-x = y-z)
    (h : w.val < x.val ↔ y.val < z.val) :
    w.val+z.val = x.val+y.val := by
  rcases lt_or_ge w.val x.val with ht|ht
  · have he' : x-w = z-y := by simpa using congrArg Neg.neg he
    have hh := congrArg ZMod.val he'
    rw [ZMod.val_sub ht.le, ZMod.val_sub (h.mp ht).le] at hh
    omega
  · have hh := congrArg ZMod.val he
    rw [ZMod.val_sub ht,ZMod.val_sub (le_of_not_gt (mt h.mpr ht.not_gt))] at hh
    omega

lemma difference_back (hx : x < p^a) (hy : y < p^a) (hu : u < p^a) (hv : v < p^a)
    (he : digits p a x - digits p a y = digits p a u - digits p a v)
    (hb : signs p a x y = signs p a u v) : x+v = y+u := by
  have ht (j : ℕ) (hj : j ≤ a) :
      x/p^j+v/p^j = y/p^j+u/p^j := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [Nat.div_eq_of_lt hx,Nat.div_eq_of_lt hy,Nat.div_eq_of_lt hu,Nat.div_eq_of_lt hv]
    | of_succ j hj ih =>
      let i : Fin a := ⟨j,hj⟩
      have hm := congrFun hb i
      simp only [signs,decide_eq_decide] at hm
      have hf := congrFun he i
      simp only [Pi.sub_apply] at hf
      have hh := diff_val hf hm
      simp only [val_digits,i] at hh
      simp only [pow_succ,← Nat.div_div_eq_div_mul] at ih
      have hp := congrArg (p*·) ih
      simp only [mul_add] at hp
      have := Nat.mod_add_div (x/p^j) p
      have := Nat.mod_add_div (v/p^j) p
      have := Nat.mod_add_div (y/p^j) p
      have := Nat.mod_add_div (u/p^j) p
      omega
  simpa using ht 0 (Nat.zero_le _)

end FlatGraphs.Digit
