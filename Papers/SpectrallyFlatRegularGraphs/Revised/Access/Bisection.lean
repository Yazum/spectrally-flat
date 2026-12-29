import Papers.SpectrallyFlatRegularGraphs.Revised.Arithmetic.Width
import Papers.SpectrallyFlatRegularGraphs.Revised.Repair.Calls

/-! ## Prefix reads made by an increasing neighbor query -/
namespace FlatGraphs
open Uniform Finset

namespace Prefix

/-- Result together with the list of requested endpoints, repeats included. -/
def readings (f : ℕ → ℕ) (x : ℕ) : ℕ → ℕ → ℕ → ℕ × List ℕ
  | 0, lo, _ => (lo, [])
  | k+1, lo, hi =>
    let m := (lo+hi)/2
    let r := if f m ≤ x then readings f x k m hi else readings f x k lo m
    (r.1,m :: r.2)

theorem readings_spec (f : ℕ → ℕ) (x k : ℕ) {lo hi n : ℕ} (hl : lo ≤ n) (hh : hi ≤ n) :
    let r := readings f x k lo hi
    r.1 = locate f x k lo hi ∧ r.2.length = k ∧ ∀ t ∈ r.2, t ≤ n := by
  induction k generalizing lo hi with
  | zero => simp [readings,locate]
  | succ k ih =>
    have hm : (lo+hi)/2 ≤ n := by omega
    by_cases h : f ((lo+hi)/2) ≤ x
    · obtain ⟨hr,hs,ht⟩ := ih hm hh
      simp only [readings,locate,if_pos h,List.length_cons,hr,hs,true_and]
      exact List.forall_mem_cons.mpr ⟨hm,ht⟩
    · obtain ⟨hr,hs,ht⟩ := ih hl hm
      simp only [readings,locate,if_neg h,List.length_cons,hr,hs,true_and]
      exact List.forall_mem_cons.mpr ⟨hm,ht⟩

lemma depth (n : ℕ) : n.log2+1 ≤ bits n+1 := by
  rw [Nat.log2_eq_log_two]
  exact Nat.add_le_add (Nat.log_le_clog _ _) le_rfl

end Prefix

namespace Rect.Sorted
variable {n d : ℕ} (S : Sorted n d)

theorem rank_bound (v : Fin n) (t : ℕ) : S.rank v t ≤ d := by
  rw [S.rank_sum]
  exact (sum_le_sum_of_subset (subset_univ _)).trans_eq (S.simple.degree v)

def history (v : Fin n) (i : Fin d) := Prefix.readings (S.rank v) i (n.log2+1) 0 n

theorem lookup_cost (v : Fin n) (i : Fin d) :
    (S.history v i).1 = (S.oracle.get v i).val ∧
    (S.history v i).2.length ≤ bits n+1 ∧
    ∀ t ∈ (S.history v i).2, t ≤ n ∧ S.rank v t ≤ d := by
  obtain ⟨ha,hb,hc⟩ := Prefix.readings_spec (S.rank v) i (n.log2+1) (Nat.zero_le n) le_rfl
  exact ⟨ha,hb.trans_le (Prefix.depth _),fun t ht => ⟨hc t ht,S.rank_bound v t⟩⟩

end Rect.Sorted
end FlatGraphs

/-! ## One counter for the requested degree -/
namespace FlatGraphs.Uniform
open Rect
variable {n d e : ℕ}

theorem transport_count (h : e = d) (s : Sorted n e) :
    (transport h s).count = s.count := by subst d; rfl

def readSmall (n d : ℕ) (c : Counter) : Counter :=
  if d ≤ n-1-d then c else complementCount n c

theorem restore_count (hd : d < n) (s : Sorted n (small n d)) :
    (restore hd s).count = readSmall n d s.count := by
  unfold restore readSmall
  split
  · exact transport_count _ _
  · exact transport_count _ _

end FlatGraphs.Uniform

/-! ## Using the requested entries to replay a query -/
namespace FlatGraphs.Rect

def record (raw : Counter) (s : List Request) : List (Request × ℕ) :=
  s.map fun q => (q,Request.ask q raw)

def recall (q : Request) : List (Request × ℕ) → ℕ
  | [] => 0
  | (t,z) :: l => if q = t then z else recall q l

def replay (table : List (Request × ℕ)) : Counter :=
  fun a b x y => recall (a,b,x,y) table

theorem record_length (raw : Counter) (s : List Request) :
    (record raw s).length = s.length := by simp [record]

theorem replay_agrees (raw : Counter) (s : List Request) :
    Agree raw (replay (record raw s)) s := by
  intro q h
  change Request.ask q raw = recall q (record raw s)
  induction s with
  | nil => contradiction
  | cons t ts ih =>
    rw [record,List.map_cons,recall]
    by_cases hq : q = t
    · subst t; rw [if_pos rfl]
    · rw [if_neg hq]
      exact ih ((List.mem_cons.mp h).resolve_left hq)

end FlatGraphs.Rect

/-! ## Adaptive prefix addresses for both degree choices -/
namespace FlatGraphs
open Uniform

theorem Prefix.readings_congr {f g : ℕ → ℕ} {x k lo hi : ℕ}
    (h : ∀ t ∈ (readings f x k lo hi).2, f t = g t) :
    readings f x k lo hi = readings g x k lo hi := by
  induction k generalizing lo hi with
  | zero => rfl
  | succ k ih =>
    let t := (lo+hi)/2
    have ht : f t = g t := h t (by rw [readings];exact List.mem_cons_self)
    by_cases w : f t ≤ x
    · have v : g t ≤ x := ht ▸ w
      rw [readings,if_pos w] at h
      rw [readings,if_pos w,readings,if_pos v]
      rw [ih (lo:=t) (hi:=hi) (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    · have v : ¬ g t ≤ x := ht ▸ w
      rw [readings,if_neg w] at h
      rw [readings,if_neg w,readings,if_neg v]
      rw [ih (lo:=lo) (hi:=t) (fun u hu => h u (List.mem_cons_of_mem _ hu))]

namespace Rect
variable {n d : ℕ}

def traceRow (c : Counter) (v : Fin n) (j : Fin d) :=
  Prefix.readings (fun t => c v (v.val+1) 0 t) j (n.log2+1) 0 n

def lookups (c : Counter) (v : Fin n) (j : Fin d) : List Request :=
  (traceRow c v j).2.map fun i => (v.val,v.val+1,0,i)

theorem lookups_le (c : Counter) (v : Fin n) (j : Fin d) :
    (lookups c v j).length ≤ Uniform.bits n+1 := by
  rw [lookups,List.length_map,traceRow]
  exact (Prefix.readings_spec _ _ _ (Nat.zero_le n) le_rfl).2.1.trans_le (Prefix.depth _)

theorem trace_agree (c e : Counter) (v : Fin n) (j : Fin d) (h : Agree c e (lookups c v j)) :
    traceRow c v j = traceRow e v j :=
  Prefix.readings_congr fun t ht => h (v.val,v.val+1,0,t)
    (List.mem_map.mpr ⟨t,ht,rfl⟩)

theorem small_agree {s : List Request} (n d : ℕ) {c e : Counter} (h : Agree c e s) :
    Agree (readSmall n d c) (readSmall n d e) s := by
  unfold readSmall
  split
  · exact h
  · intro q hq
    simpa only [Request.ask,complementCount] using
      congrArg (fun y => span n q.1 q.2.1 * span n q.2.2.1 q.2.2.2 -
        span n (max q.1 q.2.2.1) (min q.2.1 q.2.2.2) - y) (h q hq)

end Rect
end FlatGraphs
