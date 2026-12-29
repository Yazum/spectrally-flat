import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Translations

/-! ## Count the systems actually solved for digit-prefix constraints -/
namespace FlatGraphs.Digit.Test
open Finset
variable {p a : ℕ} [Fact p.Prime]

/-- Pair the original sum with one unit for each call to elimination. -/
def measured (s : List (Equation (ZMod p) a)) : List (Test p a) → ℕ × ℕ
  | [] => (Equation.count p a s,1)
  | u :: us => ∑ z ∈ parts p u.width u.bound,
      measured (u.rows (cyl u.bound z) ++ s) us

theorem measured_eq (us : List (Test p a)) (s : List (Equation (ZMod p) a)) :
    (measured s us).1 = tally s us := by
  induction us generalizing s with
  | nil => rfl
  | cons u us ih => simp only [measured,Prod.fst_sum,ih,tally]

def budget (p : ℕ) (us : List (Test p a)) := (us.map fun u => u.width*p+1).prod

theorem measured_le (us : List (Test p a)) (s : List (Equation (ZMod p) a)) :
    (measured s us).2 ≤ budget p us := by
  induction us generalizing s with
  | nil => exact le_rfl
  | cons u us ih =>
    rw [measured,Prod.snd_sum]
    calc
      _ ≤ ∑ _z ∈ parts p u.width u.bound, budget p us := sum_le_sum fun _ _ => ih _
      _ ≤ budget p (u :: us) := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (size _ _ _)

def height (us : List (Test p a)) := (us.map Test.width).sum

theorem tally_value (us : List (Test p a)) (s : List (Equation (ZMod p) a)) :
    tally s us ≤ p^a := by
  rw [tally_eq]
  have h (v : Word p a) : (us.map fun u => u.flag v).prod ≤ 1 := by
    induction us with
    | nil => exact le_rfl
    | cons u us ih =>
      rw [List.map_cons,List.prod_cons]
      exact (Nat.mul_le_mul (show u.flag v ≤ 1 by unfold flag;split <;> decide) ih).trans_eq
        (one_mul _)
  calc
    _ ≤ ∑ _v : Word p a, (1:ℕ) := sum_le_sum fun v _ =>
      (Nat.mul_le_mul (h v) (show Equation.weight s v ≤ 1 by
        unfold Equation.weight;split <;> decide)).trans_eq (one_mul _)
    _ = _ := by simp [Word,ZMod.card]

variable {b c : ℕ}

theorem joint_size (f : Word p a →ₗ[ZMod p] Word p c)
    (g : Word p b →ₗ[ZMod p] Word p c) (z : Word p c) (x y t : ℕ) :
    let tests := [Digit.affine (first p a b) 0 x,Digit.affine (last p a b) 0 y,
      Digit.affine (f.comp (first p a b) + g.comp (last p a b)) z t]
    (measured [] tests).1 = joint f g z x y t ∧
      (measured [] tests).2 ≤ (a*p+1)*((b*p+1)*(c*p+1)) ∧
      height tests = a+b+c ∧ joint f g z x y t ≤ p^(a+b) := by
  intro tests
  refine ⟨measured_eq tests [],(measured_le tests []).trans_eq ?_,?_,tally_value tests []⟩
  · simp [tests,budget,Digit.affine]
  · simp [tests,height,Digit.affine,add_assoc]

theorem unary_size (f : Word p a →ₗ[ZMod p] Word p b) (z : Word p b) (x t : ℕ) :
    let tests := [Digit.affine LinearMap.id 0 x,Digit.affine f z t]
    (measured [] tests).1 = unary f z x t ∧
      (measured [] tests).2 ≤ (a*p+1)*(b*p+1) ∧
      height tests = a+b ∧ unary f z x t ≤ p^a := by
  intro tests
  refine ⟨measured_eq tests [],(measured_le tests []).trans_eq ?_,?_,tally_value tests []⟩
  · simp [tests,budget,Digit.affine]
  · simp [tests,height,Digit.affine]

end FlatGraphs.Digit.Test

/-! ## Instrumentation for the two affine probes of a directional cell -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Digit Words

namespace Meter

structure Sample where
  value : ℕ
  solves : ℕ
  rows : ℕ
  vars : ℕ

def run {a : ℕ} (ts : List (Test base a)) : Sample :=
  let m := Test.measured [] ts
  ⟨m.1, m.2, Test.height ts, a⟩

def allowance (N : ℕ) := (2*N*base+1)^3

structure Within (N : ℕ) (v : Sample) : Prop where
  calls : v.solves ≤ allowance N
  row : v.rows ≤ 5*N
  col : v.vars ≤ 3*N
  value : v.value ≤ base^(3*N)

variable {a b : ℕ} {X Y : Type*} [AddCommGroup X] [Module (ZMod base) X]
    [AddCommGroup Y] [Module (ZMod base) Y] (e : Model a X) (f : Model b Y)

def sample (z : X) (x y : ℕ) :=
  run (a:=a) [Digit.affine LinearMap.id 0 x,Digit.affine LinearMap.id (-e z) y]

def sampleLine (u : Y →ₗ[ZMod base] X) (z : X) (x y h : ℕ) :=
  let g := -(e.toLinearMap.comp (u.comp f.symm.toLinearMap))
  run [Digit.affine (Digit.first base a b) 0 x,Digit.affine (Digit.last base a b) 0 h,
    Digit.affine ((Digit.first base a b) + g.comp (Digit.last base a b)) (-e z) y]

variable {N : ℕ}

theorem measured_unary (z : X) (x y : ℕ) (ha : a ≤ 2*N) :
    (sample e z x y).value = transCount e z x y ∧ Within N (sample e z x y) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Test.unary_size LinearMap.id (-e z) x y
  refine ⟨h₁, h₂.trans ?_,h₃.trans_le (by omega),show a ≤ 3*N by omega, h₁.le.trans
    (h₄.trans (Nat.pow_le_pow_right base_prime.pos (by omega)))⟩
  change (a*base+1)*(a*base+1) ≤ _
  rw [← sq,allowance]
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ ha) _) 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

theorem measured_line (u : Y →ₗ[ZMod base] X) (z : X) (x y h : ℕ)
    (ha : a ≤ 2*N) (hb : b ≤ N) :
    (sampleLine e f u z x y h).value = pencil e f u z x y h ∧
      Within N (sampleLine e f u z x y h) := by
  let g := -(e.toLinearMap.comp (u.comp f.symm.toLinearMap))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Test.joint_size LinearMap.id g (-e z) x h y
  refine ⟨h₁,h₂.trans ?_,h₃.trans_le (by omega),show a+b ≤ 3*N by omega,h₁.le.trans
    (h₄.trans (Nat.pow_le_pow_right base_prime.pos (by omega)))⟩
  rw [allowance,pow_succ',sq]
  gcongr
  omega

end Meter

end FlatGraphs.OrbitPlane
end
