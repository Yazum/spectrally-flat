import Papers.SpectrallyFlatRegularGraphs.Revised.LocalGraph

/-! ## An absolute polynomial for the key loops and adaptive calls, including initialization -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Strips Rect Filter Topology

open OrbitPlane (ThornerZaman)
set_option exponentiation.threshold 9000

def PowerBound (f : ℕ → ℕ) := ∃ k : ℕ, ∀ x, f x ≤ (x+2)^k

namespace PowerBound
variable {f g : ℕ → ℕ}

lemma constant (k : ℕ) : PowerBound (fun _ => k) := by
  exact ⟨k,fun _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)⟩

lemma input : PowerBound (fun x => x) := ⟨1,fun _ => by simp only [pow_one];omega⟩

lemma product (a : PowerBound f) (b : PowerBound g) :
    PowerBound (fun x => f x*g x) := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  exact ⟨i+j,fun x => (Nat.mul_le_mul (hi x) (hj x)).trans_eq (pow_add _ _ _).symm⟩

lemma pair (a : PowerBound f) (b : PowerBound g) :
    PowerBound (fun x => f x+g x) := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  refine ⟨max i j+1,fun x => ?_⟩
  rw [pow_succ]
  apply le_trans _ (Nat.mul_le_mul_left _ (by omega : 2 ≤ x+2))
  rw [mul_two]
  exact Nat.add_le_add ((hi x).trans (Nat.pow_le_pow_right (by omega) (le_max_left i j)))
    ((hj x).trans (Nat.pow_le_pow_right (by omega) (le_max_right i j)))

lemma raised (k : ℕ) (a : PowerBound f) : PowerBound (fun x => (f x)^k) := by
  obtain ⟨i,hi⟩ := a
  exact ⟨i*k,fun x => (Nat.pow_le_pow_left (hi x) _).trans_eq (pow_mul _ _ _).symm⟩

open OrbitPlane.Cayley
theorem cayley (c : ℕ) : PowerBound (fun N => account N c) := by
  have a := input.raised c
  have b := input.raised 64
  have z := (input.pair (constant 2)).product a
  have l := (constant (16*OrbitPlane.base)).product (b.pair (constant 1))
  have r := b.product ((z.pair (constant 1)).product ((z.pair (constant 1)).product z))
  have v := (constant 5).pair ((constant 4).product
    (((constant 1).pair ((constant 3).product l)).pair ((l.raised 2).product b)))
  have u := (((((constant 2).product input).product (constant OrbitPlane.base)).pair
    (constant 1)).raised 3)
  have m := (v.pair ((constant 4).product ((constant 6).product u))).pair ((constant 4).product r)
  have p := (a.pair (constant 1)).product (((constant 1).pair a).pair (input.pair (constant 2)))
  exact p.pair (((input.pair (constant 1)).product (constant 1168)).product m)

theorem strips : PowerBound binaryCharge := by
  have t := (constant 2).product input
  have a := t.pair (constant 2)
  have b := t.pair (constant 1)
  have v := ((constant 2).product (a.raised 6)).pair
    ((input.pair (constant 1)).product ((constant 256).product (a.raised 36)))
  have z := (((a.raised 3).pair (a.raised 2)).pair (a.raised 2)).pair ((b.raised 2).product v)
  have w := ((input.pair (constant 1)).product (constant 1168)).product ((constant 4).product z)
  have m := input.product input
  have g := ((input.product ((m.pair input).pair (constant 5))).pair (constant 1)).pair
    (input.product (m.pair (constant 4)))
  have h := ((constant 3).pair g).pair ((constant 1024).product (input.pair (constant 4)))
  exact (((constant 6).product b).pair h).pair w
end PowerBound

theorem work_poly (tz : ThornerZaman) :
    ∃ k : ℕ, ∀ (f : Engine) {n d} (hd : d < n) (he : Even (n*d)),
      (reader f hd he).Bound n ((bits n+2)^k) := by
  obtain ⟨c,hc⟩ := small_cost tz
  obtain ⟨k,hk⟩ := (PowerBound.cayley c).pair PowerBound.strips
  refine ⟨k,fun f n d hd he => ?_⟩
  apply Reader.Bound.extend _ (hk (bits n))
  rw [reader,route]
  split
  · next hh =>
    exact (large_direct (i:=params n (small n d) hh) (small_even hd he) d f
      (small_lt hd)).2.2.extend (Nat.le_add_left _ _)
  exact (hc _ _ _ _).extend (Nat.le_add_right _ _)

end FlatGraphs.Revised
end

/-! ## Cold requests, independent bisection steps and full sorted output -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Strips Rect Filter Topology

open OrbitPlane (ThornerZaman)
set_option exponentiation.threshold 9000

namespace Reader
variable (r : Reader) {n k : ℕ}

/-- Even the setup can be paid again at every comparison. -/
def cold (qs : List Request) := r.work qs + qs.length * r.init

lemma cold_le (h : r.Bound n ((bits n+2)^k)) {qs : List Request} (hq : qs.length ≤ bits n+1) :
    r.cold qs ≤ (bits n+2)^(k+1) := by
  have hp := h qs hq
  have hi := (Nat.le_add_right r.init _).trans hp
  have hc := Nat.add_le_add hp (Nat.mul_le_mul hq hi)
  exact hc.trans_eq (by rw [pow_succ];ring)

def allRows (n d : ℕ) :=
  ∑ v : Fin n, (1+bits n + ∑ i : Fin d, r.cold (lookups r.ask v i))

theorem rows_le (h : r.Bound n ((bits n+2)^k)) (d : ℕ) :
    r.allRows n d ≤ n*(1+d)*(bits n+2)^(k+1) := by
  have ha (v : Fin n) (i : Fin d) := r.cold_le h (lookups_le r.ask v i)
  have hb : 1+bits n ≤ (bits n+2)^(k+1) :=
    le_trans (by omega : 1+bits n ≤ bits n+2) (Nat.le_self_pow (by omega) _)
  rw [mul_assoc,add_mul,one_mul,allRows]
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun v _ =>
    Nat.add_le_add hb (Finset.sum_le_sum (fun i _ => ha v i))))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,le_refl]

end Reader

theorem cold_queries (tz : ThornerZaman) :
    ∃ k : ℕ, ∀ (f : Engine) {n d} (hd : d < n) (he : Even (n*d)),
      let r := reader f hd he
      Local f hd he ∧ r.Paths n ∧
      (∀ q, r.cold [q] ≤ (bits n+2)^k) ∧
      (∀ (v : Fin n) (i : Fin d), r.cold (lookups r.ask v i) ≤ (bits n+2)^k) ∧
      r.allRows n d ≤ n*(1+d)*(bits n+2)^k := by
  obtain ⟨k,hk⟩ := work_poly tz
  refine ⟨k+1,?_⟩
  intro f n d hd he r
  have hp : r.Bound n ((bits n+2)^k) := hk f hd he
  exact ⟨local_graph f hd he,paths f hd he,fun _ => r.cold_le hp (by simp),
    fun v i => r.cold_le hp (lookups_le _ v i),r.rows_le hp _⟩

end FlatGraphs.Revised
end
