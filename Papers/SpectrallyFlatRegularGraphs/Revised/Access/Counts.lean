import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Reads
import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Bounds

/-! ## Cold counts and replay on the actual branch, with a common polynomial in input length -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Rect Uniform

open Pay
def account (N c : ℕ) := Init.searchCharge N c + (N+1)*1168*charge N c

/-- A fixed finite formula, including rejected trials. The nil case needs
only the circulant formula. The request list may itself depend on previous
answers, in particular it may be the one in `Scheme.arbitrary`. -/
theorem low_budget (tz : ThornerZaman) :
    ∃ c : ℕ, ∀ {n d : ℕ} (hd : d < n) (he : Even (n*d)) (f : FieldWords),
      (Init.cold n d).2 ≤ Init.searchCharge (bits n) c ∧
      ((Init.cold n d).1 = none → (low f n d hd he).count = circulantCount n d) ∧
      ∀ v : Plan, (Init.cold n d).1 = some v →
        let s := v.assemble f
        ∃ h : Even (s.n*s.d), (low f n d hd he).count = (s.output h).count ∧
          ∀ (j : ℕ) (qs : List Request), qs.length ≤ bits n + 1 →
            let t := s.boxList h qs
            Agree (readSmall n j (low f n d hd he).count)
              (s.fromList h j (replay t)) qs ∧
            (Init.cold n d).2 + spent s.price t ≤ account (bits n) c ∧
            t.length ≤ (bits n+1)*1168 ∧
            ∀ z ∈ t, z.1.ShortAddress n ∧ bits z.2 ≤ 2*bits n := by
  obtain ⟨c,hc⟩ := Init.bound tz
  refine ⟨c,fun {n d} hd he f => ⟨(hc n d).1,?_,?_⟩⟩
  · intro hn
    rw [Init.cold_eq] at hn
    rw [Init.fallback_eq _ hn]
    rfl
  intro v hv s
  have hp := (hc n d).2 v hv
  rw [Init.cold_eq] at hv
  obtain ⟨rfl,rfl⟩ := Init.identity hv
  rw [plan_output]
  refine ⟨he,rfl,?_⟩
  intro j qs hq t
  obtain ⟨hl,hs,hw⟩ := s.usage he hp qs
  have hu := Nat.mul_le_mul_right 1168 hq
  exact ⟨s.uses he j qs,Nat.add_le_add (hc _ _).1
    (hs.trans (Nat.mul_le_mul_right _ hu)),hl.trans hu,hw⟩

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## A counter with a replayable list of raw requests and an explicit charge -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform OrbitPlane Rect Filter Topology

open Cayley
structure Reader where
  ask : Counter
  init : ℕ
  raw : List Request → List (Request × ℕ)
  back : Counter → Counter
  fee : Request → ℕ

namespace Reader
variable (r : Reader)

def work (qs : List Request) := r.init + Pay.spent r.fee (r.raw qs)
def replayAt (qs : List Request) := r.back (replay (r.raw qs))

structure Paths (n : ℕ) : Prop where
  agrees : ∀ qs, Agree r.ask (r.replayAt qs) qs
  length : ∀ qs, (r.raw qs).length ≤ qs.length*1168
  words : ∀ qs, ∀ z ∈ r.raw qs, z.1.ShortAddress n ∧ bits z.2 ≤ 2*bits n

def Bound (n c : ℕ) := ∀ qs : List Request, qs.length ≤ bits n+1 → r.work qs ≤ c

def easy (n j d w : ℕ) : Reader :=
  let q := readSmall n j (circulantCount n d)
  ⟨q,w,fun _ => [],fun _ => q,fun _ => 0⟩

lemma easy_paths (n j d w : ℕ) : (easy n j d w).Paths n :=
  ⟨fun _ _ _ => rfl,fun _ => Nat.zero_le _,fun _ _ hz => (List.not_mem_nil hz).elim⟩

lemma easy_bound (n j d w c : ℕ) (h : w ≤ c) : (easy n j d w).Bound n c :=
  fun _ _ => h

theorem Paths.bisect {n j : ℕ} {r : Reader} (hp : r.Paths n) (v : Fin n) (i : Fin j) :
    let ps := lookups r.ask v i
    (r.raw ps).length ≤ (bits n+1)*1168 ∧
     traceRow (r.replayAt ps) v i = traceRow r.ask v i :=
  ⟨(hp.length _).trans (Nat.mul_le_mul_right _ (lookups_le _ _ _)),
    (trace_agree _ _ _ _ (hp.agrees _)).symm⟩

lemma Bound.extend {r : Reader} {n a b : ℕ} (h : r.Bound n a) (he : a ≤ b) :
    r.Bound n b := fun qs hq => (h qs hq).trans he
end Reader

end FlatGraphs.Revised
end

/-! ## Cold Cayley branch routed through actual measurements and the integer repair -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Rect OrbitPlane.Cayley
open OrbitPlane (ThornerZaman)

variable {n d : ℕ}

def measured (s : Scheme) (h : Even (s.n*s.d)) (j w : ℕ) : Reader :=
  ⟨s.fromList h j s.measuredMix,w,s.boxList h,s.fromList h j,s.price⟩

theorem measure_path (s : Scheme) (h : Even (s.n*s.d)) (j w : ℕ) :
    (measured s h j w).Paths s.n := by
  constructor
  · intro qs
    change Agree (s.fromList h j s.measuredMix) _ qs
    rw [s.data_path]
    exact s.uses h j qs
  · exact s.box_length h
  exact fun _ _ hz => s.address_size h _ hz

variable (f : FieldWords)
def smallRun (n d j : ℕ) : Reader :=
  let l := Init.cold n d
  match l.1 with
  | none => Reader.easy n j d l.2
  | some p =>
    if h : Even (p.n*p.d) then measured (p.assemble f) h j l.2
    else Reader.easy n j d l.2

lemma cooled {p : Plan} (h : (Init.cold n d).1 = some p) : p.n = n ∧ p.d = d := by
  rw [Init.cold_eq] at h
  exact Init.identity h

theorem low_direct (hd : d < n) (he : Even (n*d)) (j : ℕ) :
    (smallRun f n d j).ask = readSmall n j (low f n d hd he).count ∧
      (smallRun f n d j).Paths n := by
  unfold smallRun
  dsimp only
  cases hw : (Init.cold n d).1 with
  | none =>
    rw [Init.cold_eq] at hw
    rw [Init.fallback_eq f hw]
    exact ⟨rfl,Reader.easy_paths _ _ _ _⟩
  | some s =>
    obtain ⟨rfl,rfl⟩ := cooled hw
    dsimp only
    rw [plan_output,dif_pos he]
    exact ⟨(s.assemble f).data_path he j,measure_path _ _ _ _⟩

theorem small_cost (tz : ThornerZaman) :
    ∃ c, ∀ n d j f, (smallRun f n d j).Bound n (account (bits n) c) := by
  obtain ⟨c,hc⟩ := Init.bound tz
  refine ⟨c,fun n d j a => ?_⟩
  obtain ⟨hw,hv⟩ := hc n d
  have h₁ := Reader.easy_bound n j d _ (account (bits n) c)
    (hw.trans (Nat.le_add_right _ _))
  unfold smallRun
  dsimp only
  cases ht : (Init.cold n d).1 with
  | none => exact h₁
  | some p =>
    dsimp only
    split
    · next he =>
      obtain ⟨rfl,rfl⟩ := cooled ht
      intro qs hq
      have h := (p.assemble a).usage he (hv p ht) qs
      exact Nat.add_le_add hw (h.2.1.trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ hq)))
    exact h₁

end FlatGraphs.Revised
end
