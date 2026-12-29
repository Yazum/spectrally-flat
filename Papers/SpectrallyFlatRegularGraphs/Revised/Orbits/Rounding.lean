import Papers.SpectrallyFlatRegularGraphs.Revised.Arithmetic.Scale
import Papers.SpectrallyFlatRegularGraphs.Revised.Arithmetic.Scans

/-! ## Scalar orbits on the closed lower range of §3.2 -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform
set_option exponentiation.threshold 1024

variable {n d : ℕ}

structure Range (n d : ℕ) : Prop where
  lt : d < n
  large : 2 ≤ bits n
  bot : n ≤ 2*d^2
  top : d^2 ≤ n * (bits n)^64

def inRange (n d : ℕ) : Bool :=
  decide (d < n ∧ 2 ≤ bits n ∧ n ≤ 2*d^2 ∧ d^2 ≤ n * (bits n)^64)

lemma inRange_iff : inRange n d ↔ Range n d := by
  rw [inRange,decide_eq_true_eq]
  exact ⟨fun ⟨a,b,c,e⟩ => ⟨a,b,c,e⟩,fun r => ⟨r.lt,r.large,r.bot,r.top⟩⟩

def eta (n : ℕ) := ((bits n:ℝ)^2)⁻¹
def lower (n d : ℕ) := (1+eta n)*target n d
def upper (n d : ℕ) := (1+2*eta n)*target n d

namespace Range
variable (s : Range n d)
include s

/-- The elementary rounding and target lemmas hold on a wider domain.
The algorithm tests the exponent 64 in the present range. -/
theorem common : OrbitPlane.Range n d :=
  ⟨s.lt,s.large,s.bot,s.top.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.zero_lt_of_lt s.large) (by decide)))⟩

lemma npos : 0 < n := s.common.npos
lemma dpos : 0 < d := s.common.dpos
lemma limits : 1/2 ≤ beta n d ∧ beta n d ≤ (bits n:ℝ)^64 :=
  (between s.lt _).mpr ⟨s.bot,s.top⟩
lemma pos : 0 < beta n d := s.common.pos

theorem rounded : 1 ≤ count n d ∧ count n d ≤ (bits n)^64 ∧ count n d*n ≤ 2*d^2 := by
  refine ⟨s.common.rounded.1,?_,s.common.rounded.2.2⟩
  have ht := s.top
  rw [mul_comm n] at ht
  unfold count
  split
  · exact (ceilQuot_le _ s.npos _).mpr ht
  · exact le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans ht) s.npos

theorem rounding :
    (up n d ∧ count n d = ⌈beta n d⌉₊ ∧ penalty (beta n d) = above (beta n d)) ∨
    (up n d = false ∧ 1 ≤ beta n d ∧ count n d = ⌊beta n d⌋₊ ∧
      penalty (beta n d) = below (beta n d)) := s.common.rounding

lemma target_eq : target n d = max (d:ℝ) (count n d*(n:ℝ)/d) := s.common.target_eq
lemma target_bounds : (d:ℝ) ≤ target n d ∧ target n d ≤ 2*d := s.common.target_bounds
lemma target_pos : 0 < target n d := s.common.target_pos
lemma target_sq : count n d*(n:ℝ) ≤ target n d ^ 2 := s.common.target_sq

lemma eta_pos : 0 < eta n := by
  have h : 0 < bits n := by have := s.large; omega
  unfold eta
  positivity

lemma eta_bound : eta n ≤ 1/4 := by
  have h : (2:ℝ) ≤ bits n := by exact_mod_cast s.large
  have ht := pow_le_pow_left₀ (by norm_num) h 2
  rw [eta,inv_eq_one_div]
  gcongr
  norm_num at ht
  linarith

lemma band : d ≤ lower n d ∧ lower n d ≤ upper n d ∧ upper n d ≤ 3*(d:ℝ) := by
  have hp := mul_pos s.eta_pos s.target_pos
  have hb := mul_le_mul_of_nonneg_right s.eta_bound s.target_pos.le
  unfold lower upper
  constructor
  · linarith [s.target_bounds.1]
  constructor <;> linarith [s.target_bounds.2]

end Range
end FlatGraphs.OrbitPlane.Cayley
end

/-! ## §3.2, (3.1). Actual nested search, before any post-selection guards -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology

variable {n d p a r : ℕ}

def start (n d : ℕ) := (bits n)^20 + 4*fiber (count n d)
def ceiling (n d : ℕ) := min (3*d) ((bits n)^(bits (bits n)+20))
def fuel (n d : ℕ) := ceiling n d + 1 - start n d

def admissible (n d p : ℕ) := decide
  (2 < p ∧ p.Prime ∧ count n d ∣ p-1)

def within (n d r : ℕ) :=
  let E := (bits n)^2
  let T := mass n d
  decide ((E+1)*T ≤ r*d*E ∧ r*d*E ≤ (E+2)*T)

def powers (n d p : ℕ) := scan (fun j => within n d (p^j)) 1 (bits n+2)

def usable (n d p : ℕ) : Bool :=
  if admissible n d p then (powers n d p).isSome else false

def chosenPrime (n d : ℕ) := scan (usable n d) (start n d) (fuel n d)

/-- Cache the exponent returned by the successful trial. -/
def firstPair (n d : ℕ) : Option (ℕ × ℕ) :=
  (chosenPrime n d).bind fun p => (powers n d p).map fun a => (p,a)

structure Hit (n d p a : ℕ) : Prop where
  left : start n d ≤ p
  right : p ≤ ceiling n d
  odd : 2 < p
  prime : p.Prime
  divides : count n d ∣ p - 1
  pos : 1 ≤ a
  height : a ≤ bits n + 2
  size : within n d (p^a)

theorem success (h : firstPair n d = some (p,a)) :
    chosenPrime n d = some p ∧ powers n d p = some a ∧ Hit n d p a := by
  rw [firstPair,Option.bind_eq_some_iff] at h
  obtain ⟨x,hx,h⟩ := h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨y,hy,he⟩ := h
  cases he
  obtain ⟨hl,hr,hp,_⟩ := chosen hx
  obtain ⟨ha,hb,hc,_⟩ := chosen hy
  simp [usable,admissible,hy] at hp
  have ht : 2 < p ∧ p.Prime ∧ count n d ∣ p-1 := hp
  unfold fuel at hr
  exact ⟨hx,hy,hl,by omega,ht.1,ht.2.1,ht.2.2,ha,by omega,hc⟩

theorem skipped (h : firstPair n d = some (p,a)) :
    (∀ q j, q < p → ¬Hit n d q j) ∧ (∀ j < a, ¬Hit n d p j) := by
  obtain ⟨hp,ha,_⟩ := success h
  constructor
  · intro q j hq hj
    have hs := (chosen hp).2.2.2.1 _ hj.left hq
    have hk := hj.height
    obtain ⟨b,hb,_⟩ := bounded (ok := fun i => within n d (q^i))
      hj.pos (show j < 1 + (bits n+2) by omega) hj.size
    change powers n d q = some b at hb
    simp [usable,admissible,hj.odd,hj.prime,hj.divides,hb] at hs
  · intro j hj h'
    have hs := (chosen ha).2.2.2.1 j h'.pos hj
    exact Bool.noConfusion (h'.size.symm.trans hs)

theorem Hit.provides (h : Hit n d p a) :
    ∃ u v, firstPair n d = some (u,v) ∧ u ≤ p := by
  have ha := h.height
  obtain ⟨b,hb,_⟩ := bounded (ok := fun i => within n d (p^i))
    h.pos (show a < 1+(bits n+2) by omega) h.size
  change powers n d p = some b at hb
  have hp : usable n d p := by
    simp [usable,admissible,h.odd,h.prime,h.divides,hb]
  have hr := h.right
  obtain ⟨u,hu,hl⟩ := bounded h.left (show p < start n d + fuel n d by unfold fuel;omega) hp
  have hu' := (chosen hu).2.2.1
  cases he : powers n d u with
  | none => simp [usable,he] at hu'
  | some v => exact ⟨u,v,by simp [firstPair,chosenPrime,hu,he],hl⟩

theorem real_test (s : Range n d) :
    within n d r ↔ lower n d ≤ r ∧ (r:ℝ) ≤ upper n d := by
  have hp : (0:ℝ) < d := by exact_mod_cast s.dpos
  have ht : (0:ℝ) < bits n := by exact_mod_cast (show 0 < bits n from Nat.zero_lt_of_lt s.large)
  simp only [within,decide_eq_true_eq,lower,upper,target,eta]
  constructor
  · rintro ⟨h,k⟩
    have h' : ((bits n:ℝ)^2+1)*mass n d ≤ r*(d:ℝ)*(bits n:ℝ)^2 := by exact_mod_cast h
    have k' : r*(d:ℝ)*(bits n:ℝ)^2 ≤ ((bits n:ℝ)^2+2)*mass n d := by exact_mod_cast k
    constructor <;> field_simp <;> linarith
  · rintro ⟨h,k⟩
    field_simp at h k
    have h' : ((bits n:ℝ)^2+1)*mass n d ≤ r*(d:ℝ)*(bits n:ℝ)^2 := by linarith
    have k' : r*(d:ℝ)*(bits n:ℝ)^2 ≤ ((bits n:ℝ)^2+2)*mass n d := by linarith
    exact ⟨by exact_mod_cast h',by exact_mod_cast k'⟩

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Uniform growth over the entire closed lower range -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology
set_option exponentiation.threshold 1024

/-- No convergence-rate or parity assumptions are needed for parameter selection. -/
structure Input where
  n : ℕ
  d : ℕ
  valid : Range n d

namespace Input

def large : Filter Input := Filter.comap Input.n atTop

abbrev N (i : Input) := bits i.n
abbrev k (i : Input) := count i.n i.d
abbrev D (i : Input) := fiber i.k
abbrev targetR (i : Input) := target i.n i.d
abbrev bottom (i : Input) := lower i.n i.d
abbrev topR (i : Input) := upper i.n i.d

variable (i : Input)

theorem nPos : 0 < i.n := i.valid.npos
theorem dPos : 0 < i.d := i.valid.dpos
theorem Nlarge : 2 ≤ i.N := i.valid.large
theorem Npos : 0 < i.N := Nat.zero_lt_of_lt i.Nlarge
theorem kPos : 1 ≤ i.k := i.valid.rounded.1
theorem kBound : i.k ≤ i.N^64 := i.valid.rounded.2.1

theorem large_n : Tendsto Input.n large atTop := tendsto_comap
theorem large_N : Tendsto N large atTop := bits_grow.comp large_n
theorem large_real : Tendsto (fun j : Input => (j.N:ℝ)) large atTop :=
  tendsto_natCast_atTop_atTop.comp large_N

lemma long (C e : ℕ) : ∀ᶠ j : Input in large, C * j.N^e < j.n := by
  filter_upwards [large_N.eventually (fraction_room C e 2 (by decide))] with j h
  exact h.trans_lt (below_bits (show j.N / 2 < j.N from Nat.div_lt_self j.Npos (by decide)))

lemma room (C e : ℕ) : ∀ᶠ j : Input in large, C * j.N^e < j.d := by
  filter_upwards [long (2*C^2) (e*2)] with j h
  have ht := h.trans_le j.valid.bot
  rw [pow_mul,mul_assoc,← mul_pow] at ht
  exact (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    (lt_of_mul_lt_mul_left ht (by decide))

lemma roomy (e : ℕ) : ∀ᶠ j : Input in large, j.N^e < j.d := by
  simpa using room 1 e

theorem large_d : Tendsto Input.d large atTop := by
  apply tendsto_atTop.2
  intro c
  filter_upwards [room c 0] with j h
  simpa using h.le

theorem Dsmall : i.D < 32 * base * i.N^64 := by
  have h : i.k+1 ≤ 2*i.N^64 :=
    (Nat.add_le_add i.kBound (i.kPos.trans i.kBound)).trans_eq (two_mul _).symm
  exact (fiber_bounds i.k).2.trans_le
    ((Nat.mul_le_mul_left _ h).trans_eq (by ring))

theorem start_le {B : ℕ} (hB : 65 ≤ B) :
    ∀ᶠ j : Input in large, start j.n j.d < j.N^B := by
  filter_upwards [large_N.eventually (eventually_gt_atTop (1+128*base))] with j h
  have h₁ : j.N^20 ≤ j.N^64 := Nat.pow_le_pow_right j.Npos (by decide)
  calc
    _ ≤ j.N^64 + 4*(32*base*j.N^64) := Nat.add_le_add h₁ (Nat.mul_le_mul_left _ j.Dsmall.le)
    _ = (1+128*base) * j.N^64 := by ring
    _ < j.N * j.N^64 := Nat.mul_lt_mul_of_pos_right h (pow_pos j.Npos _)
    _ = j.N^65 := (pow_succ' _ _).symm
    _ ≤ j.N^B := Nat.pow_le_pow_right j.Npos hB

end Input

end FlatGraphs.OrbitPlane.Cayley
end
