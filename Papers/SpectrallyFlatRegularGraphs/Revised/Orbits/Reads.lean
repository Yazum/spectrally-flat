import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Coordinates
import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Prices
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Degree

/-! ## Five direction pencils and one optional label translation per corner -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Words Digit Rect Finset Meter

namespace Pay
abbrev Address := Option (Fin 5)

def corners (i j : ℕ) : Fin 5 → ℕ × ℕ :=
  ![(i,j),(j+1,i),(j,i),(i+1,j),(i,j)]

def decodeCells (P h x y z : ℕ) :=
  cellHead P (Across.total h) (Across.row h) (fun _ _ _ _ => z) x y

def decodeRaw (S Q t x y : ℕ) (v : Address → ℕ) :=
  let i := x/Q
  let j := y/Q
  let u := x%Q
  let w := y%Q
  let L := fun z =>
    decodeCells S t (corners i j z).1 (corners i j z).2 (v (some z))
  Q*L 0 + (if w = 0 then 0 else w*(L 1-L 2)) +
    ((if u = 0 then 0 else u*(L 3-L 4)) + if u = 0 ∨ w = 0 then 0 else v none)

def capacity (N : ℕ) := 6*allowance N
end Pay

open Pay
namespace Scheme
variable (s : Scheme)

def labelReading (i j x y : ℕ) : Sample :=
  match s.offset i j with
  | none => ⟨0,0,0,0⟩
  | some z => sample (idWord _) z x y

lemma labelReading_eq (i j x y : ℕ) :
    (s.labelReading i j x y).value = s.readLabel i j x y ∧ Within s.N (s.labelReading i j x y) := by
  have hh : s.len ≤ 2*s.N := s.l_length.trans (by omega)
  rw [labelReading,readLabel]
  cases s.offset i j with
  | none => exact ⟨rfl,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  | some z => exact measured_unary _ z x y hh

def cellRead (u v : ℕ) : Sample :=
  let c := s.push (u/s.P) (v/s.P)
  if c = 0 then ⟨0,0,0,0⟩ else
    sampleLine s.kWords s.kWords (Curve.stretch c) 0 (u%s.P) (v%s.P) s.h

theorem read_cell (u v : ℕ) :
    (s.cellRead u v).value = s.readDirections (u/s.P) (v/s.P) (u%s.P) (v%s.P) ∧
      Within s.N (s.cellRead u v) := by
  unfold cellRead readDirections Curve.read
  dsimp only
  split
  · exact ⟨rfl,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  · exact measured_line _ _ _ _ _ _ _ (s.k_length.trans (by omega)) s.k_length

def rawPacket (x y : ℕ) : Pay.Address → Sample
  | none => s.labelReading (x/s.Q) (y/s.Q) (x%s.Q) (y%s.Q)
  | some i =>
    let w := Pay.corners (x/s.Q) (y/s.Q) i
    s.cellRead w.1 w.2

theorem raw_size (x y : ℕ) (i : Pay.Address) :
    Within s.N (s.rawPacket x y i) := by
  cases i
  · exact (s.labelReading_eq _ _ _ _).2
  · exact (s.read_cell _ _).2

theorem raw_solves (x y : ℕ) :
    (∑ i, (s.rawPacket x y i).solves) ≤ Pay.capacity s.N := by
  apply le_trans (sum_le_sum (g := fun _ => allowance s.N)
    (fun i _ => (s.raw_size x y i).calls))
  rw [sum_const,card_univ,smul_eq_mul,Pay.capacity]
  simp [Pay.Address]

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Decode the same table from the six bounded samples per corner -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Pay Rect Reflection Uniform Stage

namespace Scheme
variable (s : Scheme)

lemma replay_cell (x y : ℕ) :
    decodeCells s.P s.h x y (s.cellRead x y).value = s.cellsCount x y := by
  simp only [decodeCells,cellsCount,cellHead,(s.read_cell _ _).1]

theorem replay_head (x y : ℕ) :
    decodeRaw s.P s.Q s.h x y (fun i => (s.rawPacket x y i).value) = s.rawHead x y := by
  simp only [decodeRaw,rawPacket,s.replay_cell,(s.labelReading_eq _ _ _ _).1]
  rfl

/-- Replace all four head evaluations inside the actual reflection reader. -/
def measuredHead (x y : ℕ) :=
  decodeRaw s.P s.Q s.h x y (fun i => (s.rawPacket x y i).value)

def measuredMix := fun a b x y =>
  (packet s.layer s.watcher s.n s.frontCount s.measuredHead a b x y).decode s.n false a b x y

theorem measured_eq : s.measuredMix = s.readMix := by
  have he : s.measuredHead = s.rawHead := funext fun x => funext (s.replay_head x)
  unfold measuredMix
  rw [he]
  rfl

theorem corner_words (x y : ℕ) (hx : x ≤ s.n) (hy : y ≤ s.n) :
    let h := obtainHead s.layer s.watcher s.rawHead x y
    bits h.value ≤ 2*bits s.n ∧
    (∀ u, h.pair = some u →
      bits (h.value + u.snapshot.after (x%s.D) (y%s.D)) ≤
        max (2*bits s.n) (bits s.D) + 1) ∧
    bits (h.decode false x y) ≤ 2*bits s.n := by
  exact Reflection.head_budget s.layer s.watcher s.fit_slots
    (s.toStage.clips _ _) false s.doublePrefix x y hx hy

def solvesAt (x y : ℕ) := ∑ i, (s.rawPacket x y i).solves

/-- Four, even with repeated corners. -/
def solves (a b x y : ℕ) :=
  let f := fun i j => s.solvesAt (min s.n i) (min s.n j)
  f b y + f a x + f a y + f b x

theorem solves_le (a b x y : ℕ) : s.solves a b x y ≤ 4*capacity s.N := by
  have hu (i j : ℕ) : s.solvesAt i j ≤ capacity s.N := s.raw_solves i j
  unfold solves
  dsimp only
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hu _ _) (hu _ _)) (hu _ _))
    (hu _ _)).trans_eq (by omega)

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Combined reflection, orbit and direction tasks at a single pre-repair address -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Rect Uniform Stage Pay
set_option exponentiation.threshold 1024

namespace Pay

def slotCharge (N : ℕ) :=
  let L := 16*base*(N^64+1)
  5 + 4*(1+3*L+L^2*N^64)

def orbitCharge (N c : ℕ) :=
  let w := (N+2)*N^c
  N^64*((w+1)*((w+1)*w))

def charge (N c : ℕ) := slotCharge N + 4 * capacity N + 4 * orbitCharge N c

def spent (price : Request → ℕ) (t : List (Request × ℕ)) :=
  (t.map fun w => price w.1).sum

theorem spent_le (price : Request → ℕ) (l : List (Request × ℕ))
    {M : ℕ} (h : ∀ q, price q ≤ M) : spent price l ≤ l.length*M := by
  induction l with
  | nil => simp [spent]
  | cons a l ih =>
    rw [spent,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (h a.1)

end Pay

namespace Scheme

variable (s : Scheme) {c : ℕ}

/-- A possibly empty cut pair is charged in full. -/
def firstCharge (x y : ℕ) :=
  ∑ _t ∈ s.toStage.shifts s.gWords (x/s.r) (y/s.r),
    Digit.comparisons s.p s.a (x%s.r) (y%s.r)

theorem first_charge (hp : s.p ≤ s.N^c) (x y : ℕ) :
    s.firstCharge x y ≤ orbitCharge s.N c := by
  have h := s.toStage.one_cut s.gWords (x/s.r) (y/s.r) (x%s.r) (y%s.r)
  have hu := Nat.mul_le_mul s.toStage.exponent_le hp
  apply h.1.trans
  exact Nat.mul_le_mul s.toInput.kBound (Nat.mul_le_mul (Nat.add_le_add_right hu _)
    (Nat.mul_le_mul (Nat.add_le_add_right hu _) hu))

def firstFour (a b x y : ℕ) :=
  let F := fun u v => s.firstCharge (min s.n u) (min s.n v)
  F b y + F a x + F a y + F b x

def price (q : Request) :=
  let (a,b,x,y) := q
  (s.bundle a b x y).cost + s.solves a b x y + s.firstFour a b x y

lemma four_le (hp : s.p ≤ s.N^c) (a b x y : ℕ) :
    s.firstFour a b x y ≤ 4*orbitCharge s.N c := by
  have h := s.first_charge hp
  unfold firstFour
  dsimp only
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h _ _) (h _ _))
    (h _ _)) (h _ _)).trans_eq (by omega)

theorem price_le (hp : s.p ≤ s.N^c) (q : Request) : s.price q ≤ charge s.N c := by
  obtain ⟨a,b,x,y⟩ := q
  exact Nat.add_le_add (Nat.add_le_add (s.read_cost a b x y) (s.solves_le a b x y))
    (s.four_le hp a b x y)

theorem spent_le (hp : s.p ≤ s.N^c) (l : List (Request × ℕ)) :
    spent s.price l ≤ l.length * charge s.N c := Pay.spent_le _ _ (s.price_le hp)

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## All local reads of an arbitrary list and of an adaptive neighbor lookup -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Rect Uniform Pay Triangle

namespace Scheme
variable (s : Scheme) (he : Even (s.n*s.d)) (j : ℕ)

def boxList (qs : List Request) := Access.table (s.validRepair he).wide s.measuredMix qs
def fromList (raw : Counter) :=
  Access.read (s.validRepair he).wide s.d j (rationalLevel s.R 0 1) raw

theorem data_path :
    s.fromList he j s.measuredMix = readSmall s.n j (s.output he).count := by
  rw [fromList,measured_eq,Access.read,(s.local_queries he).2.1]

theorem uses (qs : List Request) :
    Agree (readSmall s.n j (s.output he).count)
      (s.fromList he j (replay (s.boxList he qs))) qs := by
  rw [← data_path]
  exact Access.recorded _ _ _ _ _ _

theorem address_size (qs : List Request) {q : Request} {z : ℕ}
    (h : (q,z) ∈ s.boxList he qs) :
    q.ShortAddress s.n ∧ bits z ≤ 2*s.N := by
  unfold boxList at h
  rw [s.measured_eq] at h
  exact Access.entries _ _ _ s.mix_binary s.read_eq h

theorem box_length (qs : List Request) : (s.boxList he qs).length ≤ qs.length*1168 :=
  Access.length _ _ _

theorem usage {c : ℕ} (hp : s.p ≤ s.N^c) (qs : List Request) :
    let t := s.boxList he qs
    t.length ≤ qs.length*1168 ∧ spent s.price t ≤ qs.length*1168*charge s.N c ∧
    ∀ z ∈ t, z.1.ShortAddress s.n ∧ bits z.2 ≤ 2*s.N :=
  ⟨s.box_length he qs,(s.spent_le hp _).trans (Nat.mul_le_mul_right _ (s.box_length he qs)),
    fun _ hz => s.address_size he qs hz⟩

theorem arbitrary (v : Fin s.n) (i : Fin j) :
    let c := readSmall s.n j (s.output he).count
    let t := s.boxList he (lookups c v i)
    t.length ≤ (s.N+1)*1168 ∧
      traceRow (s.fromList he j (replay t)) v i = traceRow c v i := by
  rw [← s.data_path he j]
  exact Access.bisect _ _ _ _ _ _ _

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end
