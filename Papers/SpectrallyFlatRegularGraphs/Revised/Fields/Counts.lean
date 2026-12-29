import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Systems
import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Coordinates

/-! ## Counting simultaneous affine prefix tests -/
namespace FlatGraphs.Digit
open Finset

variable {p a : ℕ} [Fact p.Prime]

structure Test (p a : ℕ) where
  width : ℕ
  affine : Fin width → Equation (ZMod p) a
  bound : ℕ

namespace Test

def image (u : Test p a) (v : Word p a) : Word p u.width := fun i => (u.affine i).eval v

def rule (e : Equation (ZMod p) a) : Option (ZMod p) → Equation (ZMod p) a
  | none => ⟨0,0⟩
  | some t => ⟨e.coeff,e.rhs+t⟩

def rows (u : Test p a) (c : Cylinder p u.width) :=
  List.ofFn (fun i => rule (u.affine i) (c i))

theorem row_eq (e : Equation (ZMod p) a) (t : Option (ZMod p)) (v : Word p a) :
    (rule e t).eval v = 0 ↔ t = none ∨ t = some (e.eval v) := by
  cases t with
  | none => simp [rule,Equation.eval]
  | some t =>
    simp only [rule,Equation.eval,sub_eq_zero,Option.some.injEq,reduceCtorEq,false_or]
    rw [eq_sub_iff_add_eq,add_comm,eq_comm]

theorem rows_eq (u : Test p a) (c : Cylinder p u.width) (v : Word p a) :
    Equation.Sat (u.rows c) v ↔ Accept c (u.image v) := by
  simp only [Equation.Sat,rows,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff,
    row_eq,Accept,image]

def flag (u : Test p a) (v : Word p a) : ℕ :=
  if (encode (u.image v)).val < u.bound then 1 else 0

theorem split (u : Test p a) (s : List (Equation (ZMod p) a)) (v : Word p a) :
    ∑ z ∈ parts p u.width u.bound,
        Equation.weight (u.rows (cyl u.bound z) ++ s) v =
      u.flag v * Equation.weight s v := by
  rw [flag,← cover]
  rw [sum_mul]
  apply sum_congr rfl
  intro z _
  have hs : Equation.Sat (u.rows (cyl u.bound z) ++ s) v ↔
      Accept (cyl u.bound z) (u.image v) ∧ Equation.Sat s v := by
    rw [← rows_eq]
    simp only [Equation.Sat,List.forall_mem_append]
  simp only [Equation.weight,hs]
  split_ifs <;> simp_all

def tally (s : List (Equation (ZMod p) a)) : List (Test p a) → ℕ
  | [] => Equation.count p a s
  | u :: us => ∑ z ∈ parts p u.width u.bound,
      tally (u.rows (cyl u.bound z) ++ s) us

theorem tally_eq (s : List (Equation (ZMod p) a)) (us : List (Test p a)) :
    tally s us = ∑ v : Word p a,
      (us.map (fun u => u.flag v)).prod * Equation.weight s v := by
  induction us generalizing s with
  | nil =>
    simp only [tally,List.map_nil,List.prod_nil,one_mul]
    simpa only [ZMod.card,Equation.volume] using Equation.count_eq s
  | cons u us ih =>
    rw [tally]
    simp_rw [ih]
    rw [sum_comm]
    apply sum_congr rfl
    intro v _
    rw [← mul_sum,split,List.map_cons,List.prod_cons]
    ring

end Test
end FlatGraphs.Digit

/-! ## Query procedures for affine images of a pair of digit prefixes -/
namespace FlatGraphs.Digit
open Finset

variable {p a b c : ℕ} [Fact p.Prime]

def affine (f : Word p a →ₗ[ZMod p] Word p b) (z : Word p b) (t : ℕ) : Test p a :=
  ⟨b,fun i => ⟨fun j => f (Pi.single j 1) i, -z i⟩,t⟩

def before (t : ℕ) (v : Word p a) : ℕ := if (encode v).val < t then 1 else 0

theorem affine_flag (f : Word p a →ₗ[ZMod p] Word p b) (z : Word p b) (t : ℕ)
    (v : Word p a) : (affine f z t).flag v = before t (f v + z) := by
  have he : (affine f z t).image v = f v + z := by
    funext i
    change (∑ j, f (Pi.single j 1) i * v j) - -z i = f v i + z i
    rw [sub_neg_eq_add]
    congr 1
    simp only [← LinearMap.toMatrix'_apply]
    exact congrFun (LinearMap.toMatrix'_mulVec f v) i
  rw [Test.flag,he]
  rfl

def first (p a b : ℕ) [Fact p.Prime] : Word p (a+b) →ₗ[ZMod p] Word p a :=
  LinearMap.pi (fun i => LinearMap.proj (i.castAdd b))

def last (p a b : ℕ) [Fact p.Prime] : Word p (a+b) →ₗ[ZMod p] Word p b :=
  LinearMap.pi (fun i => LinearMap.proj (i.natAdd a))

theorem first_append (v : Word p a) (w : Word p b) :
    first p a b (Fin.append v w) = v := funext (Fin.append_left v w)

theorem last_append (v : Word p a) (w : Word p b) :
    last p a b (Fin.append v w) = w := funext (Fin.append_right v w)

def joint (f : Word p a →ₗ[ZMod p] Word p c) (g : Word p b →ₗ[ZMod p] Word p c)
    (z : Word p c) (x y t : ℕ) :=
  Test.tally [] [affine (first p a b) 0 x,affine (last p a b) 0 y,
    affine (f.comp (first p a b) + g.comp (last p a b)) z t]

theorem joint_eq (f : Word p a →ₗ[ZMod p] Word p c) (g : Word p b →ₗ[ZMod p] Word p c)
    (z : Word p c) (x y t : ℕ) :
    joint f g z x y t = ∑ v : Word p a, ∑ w : Word p b,
      before x v * (before y w * before t (f v + g w + z)) := by
  rw [joint,Test.tally_eq,← Equiv.sum_comp (Fin.appendEquiv (α := ZMod p) a b),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  have he : (Fin.appendEquiv a b) (v,w) = Fin.append v w := rfl
  simp only [he,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,affine_flag,
    LinearMap.add_apply,LinearMap.comp_apply,first_append,last_append,add_zero,mul_one,
    Equation.weight,Equation.Sat,List.not_mem_nil,IsEmpty.forall_iff,implies_true,if_true]

def unary (f : Word p a →ₗ[ZMod p] Word p b) (z : Word p b) (x t : ℕ) :=
  Test.tally [] [affine LinearMap.id 0 x,affine f z t]

theorem unary_eq (f : Word p a →ₗ[ZMod p] Word p b) (z : Word p b) (x t : ℕ) :
    unary f z x t = ∑ v : Word p a, before x v * before t (f v + z) := by
  rw [unary,Test.tally_eq]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,affine_flag,
    LinearMap.id_apply,add_zero,mul_one,Equation.weight,Equation.Sat,List.not_mem_nil,
    IsEmpty.forall_iff,implies_true,if_true]

end FlatGraphs.Digit

/-! ## Splitting and packing digit words -/
namespace FlatGraphs.Digit
variable {p a b m D : ℕ} [Fact p.Prime]

def splitWords (p a b : ℕ) [Fact p.Prime] :
    Word p (a+b) ≃ₗ[ZMod p] Word p a × Word p b where
  toFun x := (first p a b x,last p a b x)
  invFun x := Fin.append x.1 x.2
  left_inv x := (Fin.appendEquiv a b).apply_symm_apply x
  right_inv _ := Prod.ext (first_append _ _) (last_append _ _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cut (p : ℕ) [Fact p.Prime] (h : b ≤ a) : Word p a →ₗ[ZMod p] Word p b :=
  LinearMap.pi (fun i => LinearMap.proj (Fin.castLE h i))

variable {U G : Type*} [Field U] [Algebra (ZMod p) U] [AddCommGroup G] [Module (ZMod p) G]

def pack (D : ℕ) (e : Basis p a U) : (Fin D → U) ≃ₗ[ZMod p] Word p (D*a) where
  toFun x i := e (x (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2
  invFun y j := e.symm (fun i => y (finProdFinEquiv (j,i)))
  left_inv _ := by funext j; simp
  right_inv _ := by
    funext i
    simp only [LinearEquiv.apply_symm_apply,Prod.mk.eta,Equiv.apply_symm_apply]
  map_add' _ _ := by funext i; simp
  map_smul' _ _ := by funext i; simp

end FlatGraphs.Digit
