import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Words

/-! ## Prefix counts for translations -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Digit Finset

namespace Words
variable {a b : ℕ} {X Y : Type*} [AddCommGroup X] [Module (ZMod base) X]
    [AddCommGroup Y] [Module (ZMod base) Y]
    (e : Model a X) (f : Model b Y)

def transCount (z : X) (x y : ℕ) := unary LinearMap.id (-e z) x y

def pencil (u : Y →ₗ[ZMod base] X) (z : X) (x y h : ℕ) :=
  joint LinearMap.id (-(e.toLinearMap.comp (u.comp f.symm.toLinearMap))) (-e z) x h y

variable [Fintype X] [Fintype Y]

lemma trans_eq (z : X) (x y : ℕ) :
    transCount e z x y = ∑ v, before x (e v) * before y (e (v-z)) := by
  rw [transCount,unary_eq,← Equiv.sum_comp e.toEquiv]
  simp only [LinearEquiv.coe_toEquiv,LinearMap.id_apply,← sub_eq_add_neg,map_sub]

lemma pencil_eq (u : Y →ₗ[ZMod base] X) (z : X) (x y : ℕ) {h : ℕ} (hh : h ≤ base^b) :
    pencil e f u z x y h = ∑ i ∈ range h, transCount e (z+u (get f i)) x y := by
  rw [pencil,joint_eq,← Equiv.sum_comp e.toEquiv,sum_get f
    (fun v => transCount e (z+u v) x y) hh]
  simp_rw [trans_eq,Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset Y))]
  apply sum_congr rfl
  intro v _
  rw [← Equiv.sum_comp f.toEquiv]
  apply sum_congr rfl
  intro w _
  simp only [LinearEquiv.coe_toEquiv,LinearMap.id_apply,LinearMap.neg_apply,
    LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rw [show e (v-(z+u w)) = e v + -e (u w) + -e z by rw [map_sub,map_add];abel]
  ring

variable [DecidableEq X]

theorem pair_sum (z : X) {x y : ℕ} (hx : x ≤ base^a) (hy : y ≤ base^a) :
    transCount e z x y = ∑ i ∈ range x, ∑ j ∈ range y,
      if get e i - get e j = z then 1 else 0 := by
  rw [trans_eq,sum_get e (fun v => ∑ j ∈ range y, if v - get e j = z then 1 else 0) hx]
  apply sum_congr rfl
  intro v _
  rw [sum_get e (fun w => if v - w = z then 1 else 0) hy]
  have hr (w : X) : v-w = z ↔ w = v-z := by
    rw [sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm z w,eq_comm]
  simp [hr,mul_ite]

end Words

end FlatGraphs.OrbitPlane
end

/-! ## Splitting a translation into the orbit of a fiber and its internal permutation -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Digit

namespace Words
variable {j b : ℕ}

def low (hj : j ≤ b) := Digit.cut base hj

lemma low_digits (hj : j ≤ b) (x : ℕ) :
    low hj (digits base b x) = digits base j x := by
  funext i
  rfl

lemma by_parts (hj : j ≤ b) {x y : Word base b}
    (hh : high (show b-j ≤ b by omega) x = high (show b-j ≤ b by omega) y)
    (hl : low hj x = low hj y) : x = y := by
  funext i
  by_cases hi : i.val < j
  · exact congrFun hl ⟨i.val,hi⟩
  · have he := congrFun hh ⟨i.val-j,by omega⟩
    rw [high_apply,high_apply] at he
    simpa only [Nat.sub_sub_self hj,Nat.add_sub_of_le (le_of_not_gt hi)] using he

def translate (w : Word base j) : Equiv.Perm (Fin (base^j)) :=
  ((decode base j).trans (Equiv.addRight (-w))).trans (decode base j).symm

theorem translate_iff (w : Word base j) (i l : Fin (base^j)) :
    translate w i = l ↔ w = decode base j i - decode base j l := by
  rw [← (decode base j).apply_eq_iff_eq]
  change decode base j ((decode base j).symm (decode base j i + -w)) = _ ↔ _
  rw [Equiv.apply_symm_apply,← sub_eq_add_neg,sub_eq_iff_eq_add,eq_sub_iff_add_eq,
    add_comm w,eq_comm]

theorem translate_symm (w : Word base j) : (translate w).symm = translate (-w) := by
  apply Equiv.ext
  intro i
  rw [Equiv.symm_apply_eq,eq_comm,translate_iff]
  have ht := (translate_iff (-w) i (translate (-w) i)).mp rfl
  exact neg_injective (ht.trans (neg_sub _ _).symm)

end Words

end FlatGraphs.OrbitPlane
end
