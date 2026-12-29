import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Primes

/-! ## Counting failed trials and the first terminal hit on all inputs -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology

variable {n d p a : ℕ}

def reach (n d : ℕ) := (chosenPrime n d).getD (ceiling n d)
def probes (n d : ℕ) := steps (usable n d) (start n d) (fuel n d)
def inner (n d p : ℕ) :=
  if admissible n d p then steps (fun j => within n d (p^j)) 1 (bits n+2) else 0

/-- Trial division with divisors 2 through p−1 is sufficient (with
an empty list at 2). Inner comparisons stop at the successful exponent. -/
def work (n d : ℕ) :=
  ∑ i ∈ Finset.range (probes n d),
    let p := start n d + i
    1 + p + inner n d p

theorem reach_cap (n d : ℕ) :
    reach n d ≤ ceiling n d ∧ probes n d ≤ reach n d + 1 ∧
      ∀ i < probes n d, start n d + i ≤ reach n d := by
  unfold reach
  cases h : chosenPrime n d with
  | none =>
    simp only [Option.getD_none]
    have ha : probes n d = fuel n d := calls_missed h
    unfold fuel at ha
    exact ⟨le_rfl,by omega,fun i hi => by omega⟩
  | some p =>
    simp only [Option.getD_some]
    obtain ⟨hl,hu,_,_,he⟩ := chosen h
    unfold fuel at hu
    change probes n d = _ at he
    exact ⟨by omega,by omega,fun i hi => by omega⟩

theorem actual_steps (h : firstPair n d = some (p,a)) :
    reach n d = p ∧ probes n d = p-start n d+1 ∧ inner n d p = a ∧
    ∀ q, start n d ≤ q → q < p → admissible n d q → inner n d q = bits n+2 := by
  obtain ⟨hp,ha,_⟩ := success h
  have hu := (chosen hp).2.2.1
  have ht : admissible n d p := by
    by_contra h'
    simp [usable,h'] at hu
  refine ⟨by simp [reach,hp],(chosen hp).2.2.2.2,?_,?_⟩
  · rw [inner,if_pos ht]
    obtain ⟨hl,_,_,_,he⟩ := chosen ha
    exact he.trans (by omega)
  · intro q hl hq hv
    have hg := (chosen hp).2.2.2.1 _ hl hq
    rw [inner,if_pos hv]
    apply calls_missed
    simpa [usable,hv,powers] using hg

theorem work_le (n d : ℕ) :
    work n d ≤ (reach n d + 1) * (1 + reach n d + (bits n+2)) := by
  have hr := reach_cap n d
  unfold work
  apply le_trans (Finset.sum_le_card_nsmul _ _ (1+reach n d+(bits n+2)) ?_)
  · rw [Finset.card_range,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hr.2.1
  · intro i hi
    apply Nat.add_le_add (Nat.add_le_add_left (hr.2.2 i (Finset.mem_range.mp hi)) _)
    unfold inner
    split
    · exact calls_le _ _ _
    exact Nat.zero_le _

namespace Input

lemma uniform_threshold {P : Input → Prop} (he : ∀ᶠ i in large, P i) :
    ∃ T : ℕ, ∀ i : Input, T ≤ i.n → P i := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (eventually_comap.mp he)
  exact ⟨T,fun i h => ht _ h i rfl⟩

theorem reach_poly (H : ThornerZaman) :
    ∃ b : ℕ, ∀ i : Input, reach i.n i.d ≤ i.N^b := by
  obtain ⟨B,hB⟩ := first_found H
  obtain ⟨T,hT⟩ := uniform_threshold hB
  refine ⟨max (B+1) (3*T),fun i => ?_⟩
  by_cases h : T ≤ i.n
  · obtain ⟨p,a,hp,hu⟩ := hT i h
    rw [(actual_steps hp).1]
    exact hu.le.trans (Nat.pow_le_pow_right i.Npos (le_max_left _ _))
  calc
    _ ≤ ceiling i.n i.d := (reach_cap _ _).1
    _ ≤ 3*i.d := min_le_left _ _
    _ ≤ 3*T := by have := i.valid.lt; omega
    _ ≤ 2^(3*T) := Nat.lt_two_pow_self.le
    _ ≤ i.N^(3*T) := Nat.pow_le_pow_left i.Nlarge _
    _ ≤ _ := Nat.pow_le_pow_right i.Npos (le_max_right _ _)

theorem search_bound (H : ThornerZaman) :
    ∃ b : ℕ, ∀ i : Input,
      work i.n i.d ≤ (i.N^b + 1) * (1+i.N^b+(i.N+2)) ∧
      (∀ j < probes i.n i.d, start i.n i.d + j ≤ i.N^b) ∧
      (∀ p a, firstPair i.n i.d = some (p,a) → p ≤ i.N^b ∧ a ≤ i.N+2) := by
  obtain ⟨b,hb⟩ := reach_poly H
  refine ⟨b, fun i => ⟨(work_le i.n i.d).trans ?_,fun j hj =>
    ((reach_cap _ _).2.2 j hj).trans (hb i),fun p a hp => ?_⟩⟩
  · have := hb i
    gcongr
  · exact ⟨(actual_steps hp).1 ▸ hb i,(success hp).2.2.height⟩

end Input
end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Bit budgets at the written cap, including unsuccessful power tests -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Trial
set_option exponentiation.threshold 1024

variable {n d p a : ℕ}

def capBits (n : ℕ) := bits (bits n)*(bits (bits n)+20)

theorem cap_fits (n d : ℕ) : fits (capBits n) (ceiling n d) :=
  ((fit_input (bits n)).power (le_refl (bits (bits n)+20))).le (min_le_right _ _)

theorem power_bits (hp : p ≤ ceiling n d) (ha : a ≤ bits n+2) :
    bits (p^a) ≤ capBits n * (bits n + 2) :=
  (((cap_fits n d).le hp).power ha).bits_le

lemma mass_le (s : Range n d) : mass n d ≤ 2*n^2 := by
  have h := Nat.pow_le_pow_left s.lt.le 2
  exact max_le (by omega) (s.rounded.2.2.trans (by omega))

lemma fixed_one : fits 1 1 := by unfold fits;decide

lemma fixed_two : fits 1 2 := by unfold fits;decide

theorem test_bits (s : Range n d) (hp : p ≤ ceiling n d) (ha : a ≤ bits n+2) :
    let N := bits n
    let l := bits N
    bits ((N^2+1)*mass n d) ≤ (l*2+1)+(1+N*2) ∧
    bits ((N^2+2)*mass n d) ≤ (l*2+1)+(1+N*2) ∧
    bits (p^a*d*N^2) ≤ capBits n * (N+2)+N+l*2 := by
  have hm := (fixed_two.product ((fit_input n).power (le_refl 2))).le (mass_le s)
  have ht := (fit_input (bits n)).power (le_refl 2)
  have hl : 1 ≤ bits (bits n) * 2 := by
    have := Nat.clog_pos (by decide : 1 < 2) (show 1 < bits n from s.large)
    change 0 < bits (bits n) at this;omega
  have hv := ((cap_fits n d).le hp).power ha
  exact ⟨((ht.max (fixed_one.inc hl)).product hm).bits_le,
    ((ht.max (fixed_two.inc hl)).product hm).bits_le,
    ((hv.product ((fit_input n).le s.lt.le)).product ht).bits_le⟩

theorem round_bits (s : Range n d) :
    let L := bits n
    bits ((ceilQuot (d^2) n*n - d^2)^2) ≤ (L*2+1)*2 ∧
    bits (d^2 * (d^2 - d^2/n*n)) ≤ L*2 + L*2 := by
  have hd := ((fit_input n).le s.lt.le).power (le_refl 2)
  have hn := (fit_input n).inc (show bits n ≤ bits n*2 by omega)
  have hc := (hd.max hn).le (ceilQuot_lt (d^2) s.npos).le
  exact ⟨((hc.le (Nat.sub_le _ (d^2))).power (le_refl 2)).bits_le,
    (hd.product (hd.le (Nat.sub_le _ (d^2/n*n)))).bits_le⟩

theorem init_bits (s : Range n d) :
    let L := bits (bits n)
    bits (fiber (count n d)) ≤ 22+L*64 ∧
    bits (start n d) ≤ 24+L*64+1 ∧
    depth (count n d) ≤ 22+L*64 := by
  have hbase : fits 22 (32*base) := by unfold fits base;decide
  have hf := (hbase.product ((fit_input (bits n)).power (le_refl 64))).le
    (Input.Dsmall ⟨n,d,s⟩).le
  change fits _ (fiber (count n d)) at hf
  have hf' := (show fits 2 4 from by unfold fits;decide).product hf
  have hl := (fit_input (bits n)).power (le_refl 20)
  refine ⟨hf.bits_le,?_,?_⟩
  · have hh : bits (bits n)*20 ≤ 2+(22+bits (bits n)*64) := by omega
    have hu := ((hl.inc hh).max hf').bits_le
    simpa only [start,← add_assoc] using hu
  · apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ base) _).trans hf

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Fused prime and exponent traversal, with an actual counter and early return -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology

namespace Init
variable (n d p : ℕ)

def test (k p : ℕ) :=
  decide (2 < p ∧ k ∣ p-1) &&
    (List.range p).all (fun z => decide (2 ≤ z → ¬z ∣ p))

theorem test_eq : test (count n d) p = admissible n d p := by
  apply Bool.eq_iff_iff.mpr
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    admissible,Nat.prime_def_lt']
  exact ⟨fun ⟨⟨ht,hk⟩,hm⟩ => ⟨ht,⟨ht.le,fun z hz h => hm z h hz⟩,hk⟩,
    fun ⟨ht,⟨_,hm⟩,hk⟩ => ⟨⟨ht,hk⟩,fun z h hz => hm z hz h⟩⟩

def tryPowers (ok : ℕ → Bool) : ℕ → ℕ → Option ℕ × ℕ
  | _,0 => (none,0)
  | c,f+1 =>
    if ok c then (some c,1)
    else
      let z := tryPowers ok (c+1) f
      (z.1,z.2+1)

lemma inner_eq (ok : ℕ → Bool) (c f : ℕ) :
    tryPowers ok c f = (scan ok c f,steps ok c f) := by
  induction f generalizing c with
  | zero => rfl
  | succ f ih =>
    rw [tryPowers,scan,steps,ih]
    split <;> rfl

def trial (k : ℕ) :=
  if test k p then tryPowers (fun a => within n d (p^a)) 1 (bits n+2)
  else (none,0)

def candidate := if admissible n d p then powers n d p else none

theorem trial_eq : trial n d p (count n d) = (candidate n d p,inner n d p) := by
  rw [trial,test_eq,inner_eq,candidate,inner]
  split <;> rfl

theorem can_try : usable n d p = (candidate n d p).isSome := by
  rw [candidate,usable]
  split <;> rfl

/-- The fuel may have superpolynomial value. There is no traversal
after the first hit and no recomputation of the winning exponent.
The second projection charges the full divisor list at each probe. -/
def loop (k : ℕ) : ℕ → ℕ → Option (ℕ × ℕ) × ℕ
  | _,0 => (none,0)
  | c,f+1 =>
    let a := trial n d c k
    let w := 1+c+a.2
    match a.1 with
    | some j => (some (c,j),w)
    | none =>
      let z := loop k (c+1) f
      (z.1,w+z.2)

def answer (c f : ℕ) :=
  (scan (usable n d) c f).bind (fun q => (powers n d q).map fun a => (q,a))

def total (c f : ℕ) :=
  ∑ i ∈ Finset.range (steps (usable n d) c f), (1+(c+i)+inner n d (c+i))

theorem loop_eq (c f : ℕ) :
    loop n d (count n d) c f = (answer n d c f,total n d c f) := by
  induction f generalizing c with
  | zero => simp [loop,answer,total,scan,steps]
  | succ f ih =>
    rw [loop,trial_eq,answer,total,scan,steps,can_try]
    cases h : candidate n d c with
    | none =>
      rw [ih]
      simp only [Option.isSome_none, Bool.false_eq_true, if_false, answer,total]
      rw [Finset.sum_range_succ']
      rw [Nat.add_zero,add_comm (1+c+_)]
      congr 2
      apply Finset.sum_congr rfl
      intro i _
      rw [show c+1+i = c+(i+1) by omega]
    | some a =>
      obtain ⟨_,hp⟩ : admissible n d c ∧ powers n d c = some a := by
        unfold candidate at h
        split at h
        · exact ⟨by assumption,h⟩
        contradiction
      simp [hp]

def search := loop n d (count n d) (start n d) (fuel n d)

theorem search_eq : search n d = (firstPair n d,work n d) :=
  loop_eq _ _ _ _

end Init

end FlatGraphs.OrbitPlane.Cayley
end
