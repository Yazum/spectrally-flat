import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-! ## Single-pivot elimination and exact solution counts for digit tests -/
namespace FlatGraphs.Digit
open Finset

structure Equation (K : Type*) (a : ℕ) where
  coeff : Fin a → K
  rhs : K

namespace Equation
variable {K : Type*} [Field K] {a : ℕ}

def eval (e : Equation K a) (v : Fin a → K) :=
  (∑ i, e.coeff i * v i) - e.rhs

def drop (e : Equation K (a+1)) : Equation K a :=
  ⟨fun i => e.coeff i.succ, e.rhs⟩

def reduce (p e : Equation K (a+1)) : Equation K a where
  coeff i := p.coeff 0 * e.coeff i.succ - e.coeff 0 * p.coeff i.succ
  rhs := p.coeff 0 * e.rhs - e.coeff 0 * p.rhs

theorem drop_eval (e : Equation K (a+1)) (x : K) (v : Fin a → K) :
    e.eval (Fin.cons x v) = e.coeff 0*x + e.drop.eval v := by
  simp only [eval,drop,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,add_sub_assoc]

theorem reduce_eval (p e : Equation K (a+1)) (x : K) (v : Fin a → K) :
    (p.reduce e).eval v =
      p.coeff 0 * e.eval (Fin.cons x v) - e.coeff 0 * p.eval (Fin.cons x v) := by
  rw [drop_eval,drop_eval]
  simp only [eval,drop,reduce,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
  ring

def root (p : Equation K (a+1)) (v : Fin a → K) := -p.drop.eval v / p.coeff 0

theorem root_iff {p : Equation K (a+1)} (hp : p.coeff 0 ≠ 0) (v : Fin a → K) (x : K) :
    p.eval (Fin.cons x v) = 0 ↔ x = p.root v := by
  rw [drop_eval,root,eq_div_iff hp,mul_comm x,eq_neg_iff_add_eq_zero]

def Sat (s : List (Equation K a)) (v : Fin a → K) : Prop := ∀ e ∈ s, e.eval v = 0

theorem pivot {p : Equation K (a+1)} {s : List (Equation K (a+1))}
    (hp : p.coeff 0 ≠ 0) (hm : p ∈ s) (x : K) (v : Fin a → K) :
    Sat s (Fin.cons x v) ↔ x = p.root v ∧ Sat (s.map p.reduce) v := by
  constructor
  · intro h
    refine ⟨(root_iff hp v x).mp (h p hm),?_⟩
    intro e he
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    rw [reduce_eval _ _ x,h f hf,h p hm,mul_zero,mul_zero,sub_zero]
  · rintro ⟨hx,h⟩ e he
    have hv := h _ (List.mem_map_of_mem (f := p.reduce) he)
    rw [reduce_eval _ _ x,(root_iff hp v x).mpr hx,mul_zero,sub_zero] at hv
    exact (mul_eq_zero.mp hv).resolve_left hp

theorem free {s : List (Equation K (a+1))} (hs : ∀ e ∈ s, e.coeff 0 = 0)
    (x : K) (v : Fin a → K) : Sat s (Fin.cons x v) ↔ Sat (s.map drop) v := by
  simp only [Sat,List.forall_mem_map]
  exact forall_congr' fun e => forall_congr' fun he => by rw [drop_eval,hs e he,zero_mul,zero_add]

end Equation
end FlatGraphs.Digit

/-! ## Exact elimination over finite fields, without branching on field assignments -/
namespace FlatGraphs.Digit.Equation
open Finset
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] {a : ℕ}

def count (q : ℕ) : (a : ℕ) → List (Equation K a) → ℕ
  | 0, s => if s.all (fun e => decide (e.rhs = 0)) then 1 else 0
  | a+1, s =>
    match s.find? (fun e => decide (e.coeff 0 ≠ 0)) with
    | none => q * count q a (s.map drop)
    | some p => count q a (s.map p.reduce)

instance (s : List (Equation K a)) (v : Fin a → K) : Decidable (Sat s v) := by
  unfold Sat
  infer_instance

def weight (s : List (Equation K a)) (v : Fin a → K) : ℕ :=
  if Sat s v then 1 else 0

def volume (s : List (Equation K a)) := ∑ v, weight s v

theorem head_sum (s : List (Equation K (a+1))) :
    volume s = ∑ v : Fin a → K, ∑ x : K, weight s (Fin.cons x v) := by
  rw [volume,← Equiv.sum_comp (Fin.consEquiv (n := a) fun _ => K),
    Fintype.sum_prod_type,sum_comm]
  rfl

theorem fixed_sum (s : List (Equation K (a+1))) (p : Equation K (a+1))
    (hp : p.coeff 0 ≠ 0) (hm : p ∈ s) (v : Fin a → K) :
    ∑ x, weight s (Fin.cons x v) = weight (s.map p.reduce) v := by
  rw [Fintype.sum_eq_single (p.root v)]
  · simp only [weight,pivot hp hm,true_and]
  · intro x hx
    exact if_neg fun h => hx ((pivot hp hm _ _).mp h).1

theorem count_eq (s : List (Equation K a)) :
    count (Fintype.card K) a s = volume s := by
  induction a with
  | zero =>
    rw [count,volume,Fintype.sum_unique,weight]
    simp only [Sat,eval,Fin.sum_univ_zero,zero_sub,neg_eq_zero,List.all_eq_true,
      decide_eq_true_eq]
  | succ a ih =>
    rw [count,head_sum]
    cases h : s.find? (fun e => decide (e.coeff 0 ≠ 0)) with
    | none =>
      have h0 : ∀ e ∈ s, e.coeff 0 = 0 := by
        simpa only [List.find?_eq_none,decide_eq_true_eq,not_not] using h
      rw [ih,volume,mul_sum]
      apply sum_congr rfl
      intro v _
      have hw (x : K) : weight s (Fin.cons x v) = weight (s.map drop) v := by
        simp only [weight,free h0]
      simp only [hw,sum_const,card_univ,smul_eq_mul]
    | some p =>
      have hf := List.find?_some h
      have hp : p.coeff 0 ≠ 0 := of_decide_eq_true hf
      change count (Fintype.card K) a (s.map p.reduce) = _
      rw [ih,volume]
      exact sum_congr rfl fun v _ => (fixed_sum s p hp (List.mem_of_find?_eq_some h) v).symm

end FlatGraphs.Digit.Equation
