import Papers.SpectrallyFlatRegularGraphs.Revised.Cayley.Perturbation
import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Polynomials

/-! ## The low branch asks for precisely two power-coordinate bases after acceptance -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Rect Uniform

def digitEq {p a : ℕ} [Fact p.Prime] {X : Type} [Field X] [Algebra (ZMod p) X]
    (e : Digit.Basis p a X) : DecidableEq X :=
  fun x y => decidable_of_iff (e x = e y) e.injective.eq_iff

/-- The only service is the same field-coordinate routine at two
parameter pairs. In particular no list, graph, or modulus is advised. -/
def Plan.assemble (i : Plan) (f : FieldWords) : Scheme where
  toPlan := i
  G := GaloisField i.p i.a
  K := GaloisField base i.m
  Gfinite := Fintype.ofEquiv _ (Digit.listEquiv (f.digits i.p i.pos))
  Kfinite := Fintype.ofEquiv _ (Digit.listEquiv (f.digits base i.m_pos))
  Gdec := digitEq (f.digits i.p i.pos)
  Kdec := digitEq (f.digits base i.m_pos)
  gWords := f.digits i.p i.pos
  kWords := f.digits base i.m_pos

abbrev Procedure (n d : ℕ) := d < n → Even (n*d) → Sorted n d
def fallback (n d : ℕ) : Procedure n d := fun hd he => Sorted.fallback hd he

variable (f : FieldWords)

def selected (s : Plan) : Procedure s.n s.d := fun _ he => (s.assemble f).output he
def curve (i : Stage) : Procedure i.n i.d :=
  routeCurve (T := Procedure) i (fallback i.n i.d) (selected f)
def searched (i : Input) : Procedure i.n i.d :=
  routeFirst (T := Procedure) i (fallback i.n i.d) (curve f)

/-- This is only the low component. The outer caller has already
checked the upper endpoint. All failures have exactly the same result. -/
def low (n d : ℕ) : Procedure n d :=
  if h : inRange n d then searched f ⟨n,d,inRange_iff.mp h⟩ else fallback n d

theorem plan_output (s : Plan) :
    low f s.n s.d = selected f s := by
  rw [low,dif_pos (inRange_iff.mpr s.valid)]
  change searched f s.toInput = _
  rw [searched,s.toStage.route]
  rw [curve,s.route]

theorem misses (i : Input)
    (h : ∀ p a, firstPair i.n i.d = some (p,a) → ¬ FirstOK i.n i.d (p^a)) :
    low f i.n i.d = fallback i.n i.d := by
  rw [low,dif_pos (inRange_iff.mpr i.valid)]
  exact first_fallback (T := Procedure) i _ _ h

theorem failed (i : Stage) (h : ¬i.Guard) :
    low f i.n i.d = fallback i.n i.d := by
  rw [low,dif_pos (inRange_iff.mpr i.valid)]
  change searched f i.toInput = _
  rw [searched,i.route]
  exact final_fallback (T := Procedure) i _ _ h

theorem small_fallback (n d : ℕ) (h : d = 0 ∨ bits n < 2 ∨ beta n d < 1/2) :
    low f n d = fallback n d := by
  refine dif_neg (fun hr => ?_)
  have hs := inRange_iff.mp hr
  rcases h with h|h|h
  · exact hs.dpos.ne' h
  · exact h.not_ge hs.large
  · exact h.not_ge hs.limits.1

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Single accept-or-fallback decision at fixed order and degree -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Rect Uniform

namespace Init
variable {n d : ℕ}

def finishCurve (i : Stage) : Option Plan := routeCurve (T:=fun _ _ => Option Plan) i none some

def choose (n d : ℕ) : Option Plan :=
  if h : inRange n d then
    routeFirst (T:=fun _ _ => Option Plan) ⟨n,d,inRange_iff.mp h⟩ none finishCurve
  else none

theorem selected (s : Plan) : choose s.n s.d = some s := by
  rw [choose,dif_pos (inRange_iff.mpr s.valid)]
  change routeFirst (T:=fun _ _ => Option Plan) s.toInput none finishCurve = _
  rw [s.toStage.route,finishCurve,s.route]

lemma for_same {i : Stage} {s : Plan} (h : finishCurve i = some s) : s.toStage = i := by
  unfold finishCurve routeCurve at h
  split at h
  · cases h
    rfl
  contradiction

theorem identity {s : Plan} (h : choose n d = some s) : s.n = n ∧ s.d = d := by
  unfold choose routeFirst at h
  split at h
  · split at h
    · dsimp only at h
      split at h
      · have he := for_same h
        exact ⟨congrArg (fun j : Stage => j.n) he,congrArg (fun j : Stage => j.d) he⟩
      contradiction
    contradiction
  contradiction

theorem unique {s : Plan} : choose n d = some s ↔ s.n = n ∧ s.d = d := by
  refine ⟨identity,?_⟩
  rintro ⟨rfl,rfl⟩
  exact selected s

theorem fallback_eq (f : FieldWords) (h : choose n d = none) :
    low f n d = fallback n d := by
  by_cases hr : inRange n d
  · let i : Input := ⟨n,d,inRange_iff.mp hr⟩
    by_cases hs : ∃ p a, firstPair n d = some (p,a) ∧ FirstOK n d (p^a)
    · obtain ⟨p,a,hp,hok⟩ := hs
      let v : Stage := ⟨i,p,a,hp,hok⟩
      apply failed f v
      intro hg
      have ht : choose n d = some (⟨v,hg⟩ : Plan) := selected ⟨v,hg⟩
      rw [h] at ht
      contradiction
    exact misses f i (fun p a hp hok => hs ⟨p,a,hp,hok⟩)
  simp [low,hr]

theorem output_eq (f : FieldWords) (hd : d < n) (he : Even (n*d))
    {s : Plan} (h : choose n d = some s) :
    ∃ hp : Even (s.n*s.d), (low f n d hd he).count = ((s.assemble f).output hp).count := by
  obtain ⟨rfl,rfl⟩ := identity h
  rw [plan_output]
  exact ⟨he,rfl⟩

end Init

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Size of the actual search including rejected candidates -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology

namespace Init

def consume (i : Input) (z : Option (ℕ × ℕ)) (h : firstPair i.n i.d = z) : Option Plan :=
  if hs : z.isSome then
    let b := z.get hs
    if h' : firstGuard i.n i.d (b.1^b.2) then
      finishCurve ⟨i,b.1,b.2,by simp [b,h],firstGuard_iff.mp h'⟩
    else none
  else none

lemma consume_eq (i : Input) (z : Option (ℕ × ℕ)) (h : firstPair i.n i.d = z) :
    consume i z h = routeFirst (T:=fun _ _ => Option Plan) i none finishCurve := by
  subst z
  rfl

def accept (i : Input) (l : Option (ℕ × ℕ) × ℕ)
    (h : l = (firstPair i.n i.d,work i.n i.d)) :=
  (consume i l.1 (congrArg Prod.fst h.symm), l.2)

theorem accept_eq (i : Input) (l : Option (ℕ × ℕ) × ℕ)
    (h : l = (firstPair i.n i.d,work i.n i.d)) :
    accept i l h = (routeFirst (T:=fun _ _ => Option Plan) i none finishCurve,work i.n i.d) := by
  subst l
  rfl

def cold (n d : ℕ) : Option Plan × ℕ :=
  if h : inRange n d then
    accept ⟨n,d,inRange_iff.mp h⟩ (search n d) (search_eq n d)
  else (none,0)

theorem cold_eq (n d : ℕ) :
    cold n d = (choose n d,if inRange n d then work n d else 0) := by
  by_cases h : inRange n d
  · rw [cold,choose,dif_pos h,dif_pos h,if_pos h]
    exact accept_eq ⟨n,d,inRange_iff.mp h⟩ (search n d) (search_eq n d)
  rw [cold,choose,dif_neg h,dif_neg h,if_neg h]

def searchCharge (N c : ℕ) := (N^c+1)*(1+N^c+(N+2))

/-- The same absolute exponent bounds initialization on success, a complete
miss, and every point of possible failure after the first successful pair. -/
theorem bound (tz : ThornerZaman) :
    ∃ c : ℕ, ∀ n d : ℕ,
      (cold n d).2 ≤ searchCharge (bits n) c ∧
      ∀ s, (cold n d).1 = some s → s.p ≤ s.N^c := by
  obtain ⟨c,hc⟩ := Input.search_bound tz
  refine ⟨c,fun n d => ?_⟩
  rw [cold_eq]
  constructor
  · dsimp only
    split
    · next hr => exact (hc ⟨n,d,inRange_iff.mp hr⟩).1
    exact Nat.zero_le _
  · intro s _
    exact ((hc s.toInput).2.2 s.p s.a s.win).1

end Init

end FlatGraphs.OrbitPlane.Cayley
end
