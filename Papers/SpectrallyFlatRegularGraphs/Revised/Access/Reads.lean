import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Entries
import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Reads
import Papers.SpectrallyFlatRegularGraphs.Revised.StandardFields
import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Estimates

/-! ## All threshold widths are bounded by the actual input length -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Coarse Quad Deck

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option exponentiation.threshold 9000
open scoped Matrix.Norms.L2Operator

namespace Trial
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {i : Input} (r : Trial E L i)

lemma read_length : r.d.reader.width = i.b := by
  apply Nat.pow_right_injective (by decide : 2≤2)
  exact r.d.reader.card.symm.trans r.labels

lemma list_length : (r.p.sheet.order i.precede).width = i.ell := by
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  exact (r.p.sheet.full_power i.precede).trans r.p.actual_size

lemma fan_length : r.d.f.order.width ≤ i.N := by
  have ht : 2*r.d.f.order.width = i.ell := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    change 2^(2*r.d.f.order.width) = i.S
    rw [two_mul,pow_add,← r.d.f.order.card,← r.d.f.area]
    exact r.base
  have := r.p.ei;omega

lemma depth_bound : r.d.depth ≤ i.N := by
  rw [Deck.depth,r.read_length,r.list_length]
  exact max_le r.p.ei r.p.bi

include r in
lemma field_length : Uniform.bits (Fintype.card E) ≤ i.N := by
  rw [r.base,Uniform.bits]
  exact (Nat.clog_le_of_le_pow (Nat.pow_le_pow_right (by decide : 0<2) r.p.ei))

lemma quota_line (a b c : ℕ) :
    (r.d.grantRow a b c).2 ≤ (2*i.N+2)^2 := by
  have h := r.width.le.trans r.p.ei
  have ho (x y : E) : (r.d.grantTest x y).Fits i.N 1 :=
    ((Guard.Tree.prefix_size r.d.ord _).along _ _).relax h le_rfl
  exact (((Guard.Tree.prefix_size r.d.ord _).relax h le_rfl).combine
    ((ho _ _).along _ _)).work r.d.ord

lemma quota_box (a b c h : ℕ) :
    (r.d.grantPair a b c h).2 ≤ (2*i.N+2)^3 := by
  have ho := r.width.le.trans r.p.ei
  have he (x y : E) : (r.d.grantTest x y).Fits i.N 1 :=
    ((Guard.Tree.prefix_size r.d.ord _).along _ _).relax ho le_rfl
  exact Guard.Tree.box_work _ _ _ (he _ _) ho ho _ _

end Trial

end FlatGraphs.Strips
end

/-! ## Actual calls to elimination made while retrieving a prefix or a single slope -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Coarse Quad Deck

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option exponentiation.threshold 9000
open scoped Matrix.Norms.L2Operator

namespace Meter
def one (N : ℕ) := 256*(2*N+2)^36
def atCap (N : ℕ) := 2*(2*N+2)^6 + (N+1)*one N
end Meter

namespace Trial
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {i : Input} (r : Trial E L i)

lemma lookup_le (k : Sheet.Key i.m) (a : ℕ) :
    (r.d.b.lookup k r.d.ord a).2 ≤ Meter.one i.N := by
  apply (r.d.b.lookup_work k r.d.ord a).trans
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (r.list_length.le.trans r.p.ei)) _) _

def inverseCalls (k : Sheet.Key i.m) (a : ℕ) :=
  ((r.d.b.walk k r.d.ord a).2.map fun n => (r.d.b.lookup k r.d.ord n).2).sum

lemma inverse_calls (k : Sheet.Key i.m) (a : ℕ) :
    r.inverseCalls k a ≤ (i.N+1)*Meter.one i.N := by
  have hm (l : List ℕ) : (l.map fun n => (r.d.b.lookup k r.d.ord n).2).sum ≤
      l.length*Meter.one i.N := by
    induction l with
    | nil => simp
    | cons b l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add ih (r.lookup_le k b)
  have he := (r.d.b.walks k r.d.ord a).2.1
  exact (hm _).trans (Nat.mul_le_mul_right _ (he.trans (Nat.add_le_add_right r.field_length _)))

abbrev Addr := Site r.p.sheet E
abbrev Mark (_ : Trial E L i) := Letter E (i.b-i.ell)

/-- Also charge one full inversion on a failed first-part check. -/
def pay (x y : r.Addr) (c : r.Mark) (h : ℕ) :=
  if lane x.2 = lane y.2 then
    if i.b-i.ell ≤ h then (r.d.f.charge (r.d.delta x y c) (h-(i.b-i.ell)) i.t).2
    else r.inverseCalls (Sheet.key x.1 y.1) (r.d.f.rank (r.d.delta x y c))
  else (r.d.ordinary x y c h).2

theorem pay_le (x y : r.Addr) (c : r.Mark) (h : ℕ) : r.pay x y c h ≤ Meter.atCap i.N := by
  unfold pay Meter.atCap
  split
  · split
    · apply le_trans _ (Nat.le_add_right _ _)
      refine (r.d.f.cost _ _ _).trans ?_
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.mul_le_mul_left _ r.fan_length) _) _)
    exact (r.inverse_calls _ _).trans (Nat.le_add_left _ _)
  apply le_trans _ (Nat.le_add_left _ _)
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  exact (r.d.direct_work x y c h).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ r.depth_bound) _) _))

end Trial

end FlatGraphs.Strips
end

/-! ## Corners use a bounded number of systems even for equal types -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Coarse Quad Deck

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option exponentiation.threshold 9000
open scoped Matrix.Norms.L2Operator

namespace Meter
def corner (N : ℕ) :=
  (2*N+2)^3+(2*N+2)^2+(2*N+2)^2+(2*N+1)^2*atCap N
def four (N : ℕ) := 4*corner N
def budget (N : ℕ) := (N+1)*1168*four N
end Meter

namespace Trial
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {i : Input} (r : Trial E L i)

def atCut (u v a b : ℕ) :=
  let o := r.d.reader
  ∑ x ∈ o.parts a, ∑ y ∈ o.parts b, r.pay (r.d.siteAt u) (r.d.siteAt v)
    (o.representative a x+o.representative b y) (max (o.free x) (o.free y))

lemma probe_limit (u v a b : ℕ) :
    r.atCut u v a b ≤ (2*i.N+1)^2*Meter.atCap i.N := by
  let o := r.d.reader
  calc
    _ ≤ ∑ _x ∈ o.parts a, ∑ _y ∈ o.parts b, Meter.atCap i.N :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => r.pay_le _ _ _ _
    _ ≤ _ := by
      have ha (x : ℕ) : (o.parts x).card ≤ 2*i.N+1 := by
        apply (o.count_parts x).trans
        have : o.width ≤ i.N := r.read_length.le.trans r.p.bi
        omega
      rw [sq,mul_assoc]
      simp only [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul (ha _) (Nat.mul_le_mul_right _ (ha _))

def corner (x y : ℕ) :=
  let u := x/r.d.labels
  let v := y/r.d.labels
  let S := r.d.cells
  (r.d.grantPair (u/S) (v/S) (u%S) (v%S)).2 +
  (r.d.grantRow u (v/S) (v%S)).2 + (r.d.grantRow v (u/S) (u%S)).2 +
  r.atCut u v (x%r.d.labels) (y%r.d.labels)

theorem corner_le (x y : ℕ) : r.corner x y ≤ Meter.corner i.N :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (r.quota_box _ _ _ _)
    (r.quota_line _ _ _)) (r.quota_line _ _ _)) (r.probe_limit _ _ _ _)

end Trial

end FlatGraphs.Strips
end

/-! ## One common repaired graph for all rectangles and ordered neighbor searches -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Coarse Quad Deck

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option exponentiation.threshold 9000
open scoped Matrix.Norms.L2Operator

namespace Trial
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {i : Input} (r : Trial E L i)

open Rect Uniform Triangle OrbitPlane
variable (he : Even (i.n*i.d)) (j : ℕ)

def rawCount := r.d.rectangles i.n

theorem raw_exact (a b x y : ℕ) : r.rawCount a b x y = edges r.raw a b x y :=
  r.d.rectangles_eq _ _ _ _ _

def compute := run (r.ready he).wide i.d (rationalLevel i.R i.d i.n) r.rawCount

theorem paired : r.compute he = (r.out he).count := by
  unfold compute
  have hh : r.rawCount = edges r.raw := by funext;exact r.raw_exact _ _ _ _
  rw [hh]
  exact ((r.ready he).rational_access (a:=i.d) i.npos rfl
    (raw:=edges r.raw) (fun _ _ _ _ => rfl)).1

theorem correct :
    ExactQueries (r.out he) ∧
    (∀ a b x y, r.compute he a b x y = edges ((r.out he).oracle.graph.adjMatrix ℕ) a b x y) ∧
    ∀ v (u : Fin i.d), (traceRow (r.compute he) v u).1 =
      ((r.out he).oracle.get v u).val := by
  rw [r.paired he]
  exact ⟨(r.out he).exact_queries,(r.out he).counts,fun x a => ((r.out he).lookup_cost x a).1⟩

def rawReads (qs : List Request) := Access.table (r.ready he).wide r.rawCount qs
def reconstruct (f : Counter) :=
  Access.read (r.ready he).wide i.d j (rationalLevel i.R i.d i.n) f

theorem replay_path (qs : List Request) :
    Agree (readSmall i.n j (r.out he).count)
      (r.reconstruct he j (replay (r.rawReads he qs))) qs := by
  rw [← r.paired he]
  exact Access.recorded _ _ _ _ _ _

theorem words (qs : List Request) :
    (r.rawReads he qs).length ≤ qs.length*1168 ∧
    ∀ z ∈ r.rawReads he qs, z.1.ShortAddress i.n ∧ bits z.2 ≤ 2*i.N :=
  ⟨Access.length _ _ _, fun _ hz => Access.entries _ _ _ (r.d.binary _) r.raw_exact hz⟩

theorem bisect_path (x : Fin i.n) (a : Fin j) :
    let c := readSmall i.n j (r.out he).count
    let t := r.rawReads he (lookups c x a)
    t.length ≤ (i.N+1)*1168 ∧
      traceRow (r.reconstruct he j (replay t)) x a = traceRow c x a := by
  rw [← r.paired he]
  exact Access.bisect _ _ _ _ _ _ _

end Trial

end FlatGraphs.Strips
end

/-! ## All raw addresses, with the actual request list of the repaired and complemented reader -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Coarse Quad Deck

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option exponentiation.threshold 9000
open scoped Matrix.Norms.L2Operator

namespace Trial
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {i : Input} (r : Trial E L i)

open Rect Uniform Triangle OrbitPlane

def cost (q : Request) :=
  let (a,b,x,y) := q
  let h := fun u v => r.corner (min i.n u) (min i.n v)
  h b y+h a x+h a y+h b x

theorem cost_le (q : Request) : r.cost q ≤ Strips.Meter.four i.N := by
  obtain ⟨a,b,x,y⟩ := q
  have h := r.corner_le
  unfold cost
  dsimp only
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h _ _) (h _ _)) (h _ _)) (h _ _)).trans
  unfold Strips.Meter.four
  omega

theorem receipt (he : Even (i.n*i.d)) (j : ℕ) (qs : List Request) (hq : qs.length ≤ i.N+1) :
    let t := r.rawReads he qs
    Agree (readSmall i.n j (r.out he).count)
      (r.reconstruct he j (replay t)) qs ∧
      Cayley.Pay.spent r.cost t ≤ Strips.Meter.budget i.N ∧
      t.length ≤ (i.N+1)*1168 ∧
      ∀ z ∈ t, z.1.ShortAddress i.n ∧ bits z.2 ≤ 2*i.N := by
  intro t
  obtain ⟨hl,hw⟩ := r.words he qs
  have hu : t.length ≤ (i.N+1)*1168 := hl.trans (Nat.mul_le_mul_right _ hq)
  exact ⟨r.replay_path he j qs, (Cayley.Pay.spent_le _ _ r.cost_le).trans
    (Nat.mul_le_mul_right _ hu),hu,hw⟩

end Trial

end FlatGraphs.Strips
end

/-! ## Attach both the spectral proof and the charged reader to the single output -/
noncomputable section
namespace FlatGraphs.Strips
open Rect Uniform OrbitPlane

set_option synthInstance.maxSize 32768
set_option maxHeartbeats 900000
set_option exponentiation.threshold 9000
namespace Settings
variable {i : Input} (s : Settings i) (a : i.Approved) (he : Even (i.n*i.d))

def read : Counter := by
  letI := s.finiteE
  letI := s.finiteL
  letI := s.compareE
  exact (s.table a).compute he

theorem read_eq : s.read a he = (s.output a he).count := by
  letI := s.finiteE
  letI := s.finiteL
  letI := s.compareE
  exact (s.table a).paired he

theorem estimate (g : i.Long) :
    radius (s.output a he).oracle.graph i.d + 1 ≤ (1+5100/i.U)*scale i.n i.d := by
  letI := s.finiteE
  letI := s.finiteL
  letI := s.compareE
  exact (s.table a).improved g he

theorem charged (j : ℕ) (qs : List Request) (hq : qs.length ≤ i.N+1) :
    letI := s.finiteE
    letI := s.finiteL
    letI := s.compareE
    let r := s.table a
    let t := r.rawReads he qs
    Agree (readSmall i.n j (s.output a he).count)
      (r.reconstruct he j (replay t)) qs ∧
      Cayley.Pay.spent r.cost t ≤ Strips.Meter.budget i.N ∧
      t.length ≤ (i.N+1)*1168 ∧
      ∀ z ∈ t, z.1.ShortAddress i.n ∧ bits z.2 ≤ 2*i.N := by
  letI := s.finiteE
  letI := s.finiteL
  letI := s.compareE
  exact (s.table a).receipt he j qs hq

end Settings

namespace Engine
variable (f : Engine) {i : Input}
theorem guaranteed (g : i.Long) (hd : i.d < i.n) (he : Even (i.n*i.d)) :
    radius (f.run i hd he).oracle.graph i.d + 1 ≤ (1+5100/i.U)*scale i.n i.d := by
  rw [f.applied g.pass]
  exact Settings.estimate _ _ he g
end Engine

end FlatGraphs.Strips
end
