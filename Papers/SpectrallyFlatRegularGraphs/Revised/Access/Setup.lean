import Papers.SpectrallyFlatRegularGraphs.Revised.Access.BitLength
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Reads
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Counts

/-! ## Field calls, word bounds and setup charge from a cold start -/
noncomputable section
namespace FlatGraphs.Strips
open OrbitPlane Fourier

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 800000
set_option exponentiation.threshold 9000
namespace Settings
variable {i : Input} (s : Settings i)

def basisWork : ℕ := by
  letI := s.finiteE
  exact Ordered.amount s.field.digits s.quadratic.constant

theorem basis_charge (a : i.Approved) : s.basisWork ≤ Ordered.basisBudget i.N := by
  letI := s.finiteE
  exact Ordered.amount_le s.field.digits s.quadratic.constant a.ei

theorem compact (a : i.Approved) :
    0 < i.planes ∧ i.planes+i.planes = i.ell ∧ i.ell ≤ i.N ∧
    s.field.poly.natDegree = i.ell ∧ s.plane.poly.natDegree = i.planes ∧
    s.quadratic.poly.natDegree = 2 ∧
    (∀ j, 2 < j → s.quadratic.poly.coeff j = 0) ∧
    (∀ j, i.ell < j → s.field.poly.coeff j = 0) ∧
    (∀ j, i.planes < j → s.plane.poly.coeff j = 0) :=
  ⟨a.half_pos,by rw [← two_mul,← i.planes_exact],a.ei,s.field.degree,s.plane.degree,
    s.quadratic.two,fun _ h => Polynomial.coeff_eq_zero_of_natDegree_lt (s.quadratic.two.trans_lt h),
    s.field.stored.2.1,s.plane.stored.2.1⟩
end Settings

namespace Engine
variable (f : Engine) {i : Input}

theorem data (a : i.Approved) :
    (f.prepare a).field = f.get 2 a.ell_pos ∧
    (f.prepare a).plane = f.get 2 a.half_pos ∧
    (f.prepare a).quadratic = f.quadratic (f.get 2 a.ell_pos) := ⟨rfl,rfl,rfl⟩

theorem fixed (g : Engine) (a : i.Approved)
    (he : f.get 2 a.ell_pos = g.get 2 a.ell_pos)
    (hl : f.get 2 a.half_pos = g.get 2 a.half_pos)
    (hq : f.quadratic (f.get 2 a.ell_pos) = g.quadratic (g.get 2 a.ell_pos)) :
    f.run i = g.run i := by
  have hs : f.prepare a = g.prepare a := by
    simp only [prepare]
    rw [hq,he,hl]
  funext hd hp
  rw [f.applied a,g.applied a,hs]

def cold (i : Input) :=
  6*i.probes.card + match f.choose i with
    | none => 0
    | some s => 3 + s.basisWork + (Chain.bands i.m).length

def ceiling (N : ℕ) := 6*(2*N+1)+(3+Ordered.basisBudget N+1024*(N+4))

theorem initial (i : Input) : f.cold i ≤ ceiling i.N := by
  rw [cold,ceiling,i.trial_count]
  apply Nat.add_le_add_left
  by_cases h : i.Approved
  · rw [f.selected h]
    exact Nat.add_le_add (Nat.add_le_add_left ((f.prepare h).basis_charge h) _) i.enumeration.2.2
  rw [f.rejected h]
  exact Nat.zero_le _
end Engine

end FlatGraphs.Strips
end

/-! ## Apply the same high table to every rectangle in a request path -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Strips Rect Filter Topology

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 950000

variable {i : Input} (s : Settings i) (a : i.Approved) (he : Even (i.n*i.d))
    (j w : ℕ)

def binaryRead : Reader := by
  letI := s.finiteE
  letI := s.finiteL
  letI := s.compareE
  let r := s.table a
  exact ⟨readSmall i.n j (s.read a he),w,r.rawReads he,r.reconstruct he j,r.cost⟩

theorem high_direct : (binaryRead s a he j w).ask =
    readSmall i.n j (s.output a he).count ∧ (binaryRead s a he j w).Paths i.n := by
  letI := s.finiteE
  letI := s.finiteL
  letI := s.compareE
  let r := s.table a
  have h : (binaryRead s a he j w).ask = readSmall i.n j (s.output a he).count :=
    congrArg (readSmall i.n j) (s.read_eq a he)
  refine ⟨h,fun qs => ?_,fun qs => (r.words he qs).1,fun qs => (r.words he qs).2⟩
  rw [h]
  exact r.replay_path he j qs

theorem high_cost : (binaryRead s a he j w).Bound i.n (w+Strips.Meter.budget i.N) := by
  intro qs hq
  exact Nat.add_le_add_left (s.charged a he j qs hq).2.1 _

variable (f : Engine)
def largeRun (i : Input) (he : Even (i.n*i.d)) (j : ℕ) : Reader :=
  if h : i.test then
    let a := i.test_iff.mp h
    binaryRead (f.prepare a) a he j (f.cold i)
  else Reader.easy i.n j i.d (f.cold i)

def binaryCharge (N : ℕ) := Engine.ceiling N + Strips.Meter.budget N

theorem large_direct (hd : i.d < i.n) :
    (largeRun f i he j).ask = readSmall i.n j (f.run i hd he).count ∧
    (largeRun f i he j).Paths i.n ∧ (largeRun f i he j).Bound i.n (binaryCharge i.N) := by
  by_cases h : i.Approved
  · rw [largeRun,dif_pos (i.test_iff.mpr h),f.applied h]
    have ha := high_direct (f.prepare h) h he j (f.cold i)
    exact ⟨ha.1,ha.2,(high_cost _ _ _ _ _).extend (Nat.add_le_add_right (f.initial i) _)⟩
  rw [largeRun,dif_neg (fun ht => h (i.test_iff.mp ht)),f.failed h]
  exact ⟨rfl,Reader.easy_paths _ _ _ _,Reader.easy_bound _ _ _ _ _
    ((f.initial i).trans (Nat.le_add_right _ _))⟩

end FlatGraphs.Revised
end
