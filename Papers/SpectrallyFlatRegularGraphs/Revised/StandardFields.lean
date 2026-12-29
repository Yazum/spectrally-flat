import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Cells
import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Tower
import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Repair

/-! ## The three fixed polynomial calls completely specify the high-input table -/
noncomputable section
namespace FlatGraphs.Strips
open OrbitPlane Quad Fourier

set_option synthInstance.maxSize 25000
set_option maxHeartbeats 850000

namespace Input
structure Approved (i : Input) : Prop extends i.Pass where
  axes : i.directions ≤ i.ell

def test (i : Input) := i.gate && decide (i.directions ≤ i.ell)

lemma test_iff (i : Input) : i.test ↔ i.Approved := by
  rw [test,Bool.and_eq_true,i.gate_iff,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.toPass,h.axes⟩⟩

namespace Approved
variable {i : Input} (a : i.Approved)
include a

lemma ell_pos : 0 < i.ell := a.toPass.ell_pos

lemma half_pos : 0 < i.planes := by have := a.ell_pos;have := i.planes_exact;omega

lemma room : Chain.intervals a.toPass.sheet.m+Chain.height a.toPass.sheet.m+4 ≤ i.ell := by
  have h := a.axes
  unfold directions at h
  change Chain.intervals i.m+Chain.height i.m+4 ≤ i.ell
  omega
end Approved
end Input

structure Settings (i : Input) where
  field : Modulus 2 i.ell
  plane : Modulus 2 i.planes
  quadratic : Tower (GaloisField 2 i.ell)

namespace Settings
variable {i : Input} (s : Settings i)

abbrev finiteE := Fintype.ofEquiv _ (Digit.listEquiv s.field.digits)
abbrev finiteL := Fintype.ofEquiv _ (Digit.listEquiv s.plane.digits)
abbrev compareE := Cayley.digitEq s.field.digits

def table (a : i.Approved) : @Trial (GaloisField 2 i.ell) (GaloisField 2 i.planes)
    _ _ s.finiteE s.compareE _ _ s.finiteL i := by
  letI := s.finiteE
  letI := s.finiteL
  letI := s.compareE
  let o := Tape.pull s.field.digits (Tape.word i.ell)
  have hn : Fintype.card (GaloisField 2 i.ell) = i.S := o.card
  let K := s.quadratic.constant
  let p := a.toPass
  let b := Ordered.board s.field.digits p.sheet i.precede K
    (Ordered.start_at _ a.ell_pos) i.even p.actual_size p.certified a.room
  exact ⟨p,⟨b,Coordinate.fan s.field.digits s.plane.digits (by rw [i.planes_exact,two_mul]),
    K,Coordinate.leading s.field.digits (by have := a.extension;omega),
    o,i.quota,by rw [hn];exact i.rem_lt a.cells⟩,rfl⟩
end Settings

end FlatGraphs.Strips
end

/-! ## Specialization to fixed prime-field and relative polynomial routines -/
noncomputable section
namespace FlatGraphs.Strips
open OrbitPlane Quad Fourier

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 700000
set_option exponentiation.threshold 9000

/-- Only the characteristic and degree enter the prime field routine.
The extension routine gets the actual base modulus and degree two.
No graph, rank or auxiliary advice is an argument of either call. -/
structure Engine extends FieldRoutine where
  quadratic : ∀ {k : ℕ}, Modulus 2 k → Tower (GaloisField 2 k)

/-- Non-vacuity only. No execution of the graph reader uses this proof. -/
theorem engine_exists : Nonempty Engine := by
  classical
  refine ⟨⟨⟨fun _ _ _ h => Classical.choice (Modulus.available h)⟩,?_⟩⟩
  intro k m
  letI := Fintype.ofEquiv _ (Digit.listEquiv m.digits)
  exact Classical.choice Ordered.available

namespace Input
variable {i : Input}

theorem Long.pass (g : i.Long) : i.Approved := by
  have h := all_gates g
  have hw : 16 ≤ i.w :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp g.big
  exact ⟨h,by have := i.records_bound;have := h.depth;have := i.w_bound;omega⟩

end Input

def Settings.output {i : Input} (s : Settings i) (a : i.Approved) (he : Even (i.n*i.d)) :
    Rect.Sorted i.n i.d := by
  letI := s.finiteE
  letI := s.finiteL
  letI := s.compareE
  exact (s.table a).out he

namespace Engine
variable (f : Engine) {i : Input}

def prepare (a : i.Approved) : Settings i :=
  let E := f.get 2 a.ell_pos
  ⟨E,f.get 2 a.half_pos,f.quadratic E⟩

def choose (i : Input) : Option (Settings i) :=
  if h : i.test then some (f.prepare (i.test_iff.mp h)) else none

theorem selected (a : i.Approved) : f.choose i = some (f.prepare a) :=
  dif_pos (i.test_iff.mpr a)

theorem rejected (h : ¬ i.Approved) : f.choose i = none :=
  dif_neg (fun hh => h (i.test_iff.mp hh))

def run (i : Input) : Cayley.Procedure i.n i.d :=
  if h : i.test then
    let a := i.test_iff.mp h
    fun _ he => (f.prepare a).output a he
  else Cayley.fallback i.n i.d

theorem applied (a : i.Approved) (hd : i.d < i.n) (he : Even (i.n*i.d)) :
    f.run i hd he = (f.prepare a).output a he := by
  rw [run,dif_pos (i.test_iff.mpr a)]

theorem failed (h : ¬ i.Approved) : f.run i = Cayley.fallback i.n i.d :=
  dif_neg (fun hh => h (i.test_iff.mp hh))

end Engine

end FlatGraphs.Strips
end
