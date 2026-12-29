import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Search
import Papers.SpectrallyFlatRegularGraphs.Revised.Arithmetic.Growth

/-! ## Post-selection guards of §3.2, with η = N⁻² -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology
set_option exponentiation.threshold 1024

variable {n d p a r : ℕ}

def deficit (n d r : ℕ) := d - count n d*(n/r)

structure FirstOK (n d r : ℕ) : Prop where
  small : d ≤ r
  big : r ≤ 3*d
  capacity : ceilQuot n r ≤ (r-1) / count n d
  enough : d ≤ deficit n d r * ((bits n)^2+1)

def firstGuard (n d r : ℕ) := decide
  (d ≤ r ∧ r ≤ 3*d ∧ ceilQuot n r ≤ (r-1)/count n d ∧
    d ≤ deficit n d r*((bits n)^2+1))

theorem firstGuard_iff : firstGuard n d r ↔ FirstOK n d r := by
  rw [firstGuard,decide_eq_true_eq]
  exact ⟨fun ⟨a,b,c,e⟩ => ⟨a,b,c,e⟩,fun h => ⟨h.small,h.big,h.capacity,h.enough⟩⟩

namespace Range
variable (s : Range n d)
include s

lemma passes_size (h : within n d r) : d ≤ r ∧ r ≤ 3*d := by
  obtain ⟨hl,hu⟩ := (real_test s).mp h
  exact ⟨by exact_mod_cast s.band.1.trans hl,by exact_mod_cast hu.trans s.band.2.2⟩

lemma passes_capacity (h : within n d r) (hgap : count n d * (bits n)^2 ≤ d) :
    ceilQuot n r ≤ (r-1) / count n d := by
  have hd := s.dpos
  have hr := hd.trans_le (s.passes_size h).1
  have hn : 0 < bits n := Nat.zero_lt_of_lt s.large
  have hk := s.rounded.1
  have h₁ : (count n d:ℝ) ≤ eta n * target n d := by
    rw [eta,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    exact le_trans (by exact_mod_cast hgap : (count n d:ℝ)*(bits n:ℝ)^2 ≤ d)
      s.target_bounds.1
  have h₂ : target n d + count n d ≤ (r:ℝ) := by
    have hy := ((real_test s).mp h).1
    rw [lower] at hy
    linarith
  have h₃ : count n d * n + count n d * r ≤ r * r := by
    have ht : count n d*(n:ℝ) + count n d*(r:ℝ) ≤ (r:ℝ)*r := by
      apply le_trans _ (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))
      rw [add_mul]
      apply add_le_add_left
      exact s.target_sq.trans (by
        rw [sq]; exact mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans h₂) s.target_pos.le)
    exact_mod_cast ht
  have h₄ := Nat.mul_lt_mul_of_pos_left (ceilQuot_lt n hr) hk
  rw [← mul_assoc, mul_add] at h₄
  have ht := lt_of_mul_lt_mul_right (h₄.trans_le h₃) (Nat.zero_le r)
  exact (Nat.le_div_iff_mul_le hk).mpr (by rw [mul_comm];omega)

lemma passes_residual (h : within n d r) :
    count n d * (n/r) * ((bits n)^2+1) ≤ d * (bits n)^2 := by
  have hr := s.dpos.trans_le (s.passes_size h).1
  simp only [within,decide_eq_true_eq] at h
  have hl := h.1
  have hb : count n d*(n/r)*r ≤ mass n d := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans (le_max_right _ _)
  apply le_of_mul_le_mul_right _ hr
  calc
    _ = ((bits n)^2+1)*(count n d*(n/r)*r) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ hb).trans hl
    _ = _ := by ring

lemma passes_enough (h : within n d r) :
    d ≤ deficit n d r * ((bits n)^2+1) := by
  have ht := s.passes_residual h
  rw [mul_add,mul_one] at ht
  rw [deficit,Nat.sub_mul,mul_add,mul_one,mul_add,mul_one]
  omega

lemma passes (h : within n d r) (hgap : count n d * (bits n)^2 ≤ d) :
    FirstOK n d r :=
  ⟨(s.passes_size h).1,(s.passes_size h).2,s.passes_capacity h hgap,s.passes_enough h⟩

end Range

theorem Input.all_first :
    ∀ᶠ i in Input.large, ∀ r, within i.n i.d r → FirstOK i.n i.d r := by
  filter_upwards [Input.roomy (64+2)] with i hi r hr
  apply i.valid.passes hr
  rw [pow_add] at hi
  exact (Nat.mul_le_mul_right _ i.kBound).trans hi.le

lemma FirstOK.positive (h : FirstOK n d r) (hd : 0 < d) : 0 < deficit n d r := by
  have := h.enough
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,zero_mul] at this
  omega

lemma FirstOK.residual (h : FirstOK n d r) (hd : 0 < d) :
    deficit n d r + count n d * (n/r) = d := by
  have he := h.positive hd
  unfold deficit at *
  omega

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## The first selected pair is final. Later failures have no continuation -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology

/-- Actual outcomes of the first search and its first-layer guards. -/
structure Stage extends Input where
  p : ℕ
  a : ℕ
  win : firstPair n d = some (p,a)
  ok : FirstOK n d (p^a)

namespace Stage

abbrev r (i : Stage) := i.p^i.a
abbrev H (i : Stage) := deficit i.n i.d i.r
abbrev M₁ (i : Stage) := i.n / i.r
def large : Filter Stage := comap (fun j : Stage => j.n) atTop

variable (i : Stage)

theorem hit : Hit i.n i.d i.p i.a := (success i.win).2.2
theorem prime : i.p.Prime := i.hit.prime
theorem odd : 2 < i.p := i.hit.odd
theorem pos : 0 < i.a := i.hit.pos
theorem divides : i.k ∣ i.p-1 := i.hit.divides
theorem exponent_le : i.a ≤ i.N + 2 := i.hit.height
theorem band : i.bottom ≤ i.r ∧ (i.r:ℝ) ≤ i.topR := (real_test i.valid).mp i.hit.size
theorem Hpos : 0 < i.H := i.ok.positive i.toInput.dPos
theorem sum : i.H + i.k*i.M₁ = i.d := i.ok.residual i.toInput.dPos
theorem hle : i.H ≤ i.d := (Nat.le_add_right _ _).trans_eq i.sum
theorem rpos : 0 < i.r := i.toInput.dPos.trans_le i.ok.small
theorem bridge : i.d ≤ i.H*(i.N^2+1) := i.ok.enough
theorem pbig : i.N^20 + 4*i.D ≤ i.p := i.hit.left
theorem room_fiber : 2*i.D < i.p ∧ 4*i.k < i.D := by
  have h := (fiber_bounds i.k).1
  change 16*(i.k+1) ≤ i.D at h
  have := i.pbig
  omega

theorem large_n : Tendsto (fun j : Stage => j.n) large atTop := tendsto_comap
theorem large_input : Tendsto Stage.toInput large Input.large :=
  tendsto_comap_iff.mpr large_n
theorem large_N : Tendsto (fun j : Stage => j.N) large atTop := Input.large_N.comp large_input
theorem large_d : Tendsto (fun j : Stage => j.d) large atTop := Input.large_d.comp large_input
theorem large_r : Tendsto r large atTop := tendsto_atTop_mono (fun j => j.ok.small) large_d

theorem room (C b : ℕ) : ∀ᶠ j in large, C * j.N^b < j.H := by
  filter_upwards [large_input.eventually (Input.room (2*C) (b+2))] with j hj
  have ht : C * j.N^b * (j.N^2+1) < j.H * (j.N^2+1) := by
    apply lt_of_le_of_lt _ (hj.trans_le j.bridge)
    rw [pow_add]
    have ht := one_le_pow₀ (show 1 ≤ j.N from j.toInput.Npos) (n := 2)
    calc
      _ ≤ C*j.N^b * (2*j.N^2) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  exact lt_of_mul_lt_mul_right ht (by omega)

theorem large_H : Tendsto H large atTop := by
  apply tendsto_atTop.2
  intro C
  filter_upwards [room C 0] with j hj
  simpa using hj.le

theorem polynomial (tz : ThornerZaman) : ∃ b : ℕ, ∀ j : Stage, j.p ≤ j.N^b := by
  obtain ⟨b,hb⟩ := Input.reach_poly tz
  refine ⟨b,fun j => ?_⟩
  exact (actual_steps j.win).1 ▸ hb j.toInput

end Stage

/-- No input to the callback can be a later power after a failed guard.
Its fallback result is returned unchanged. -/
def routeFirst {T : ℕ → ℕ → Type*} (i : Input)
    (back : T i.n i.d) (next : ∀ j : Stage, T j.n j.d) : T i.n i.d :=
  if h : (firstPair i.n i.d).isSome then
    let z := (firstPair i.n i.d).get h
    if h' : firstGuard i.n i.d (z.1^z.2) then
      next ⟨i,z.1,z.2,by simp [z],firstGuard_iff.mp h'⟩
    else back
  else back

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Quantitative versions of (3.2)–(3.3) on selected prime powers -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology
set_option exponentiation.threshold 1024

namespace Stage

variable (i : Stage)

theorem N_le_p : i.N ≤ i.p := by
  have h : i.N^1 ≤ i.N^20 := Nat.pow_le_pow_right i.toInput.Npos (by decide)
  rw [pow_one] at h
  exact h.trans ((Nat.le_add_right _ _).trans i.pbig)

theorem Nslow : Slow large r (fun j => j.N) := by
  intro e
  filter_upwards [large_input.eventually (Input.roomy e)] with j h
  exact h.le.trans j.ok.small

theorem kslow : Slow large r (fun j => j.k) :=
  (Nslow.pow 64).mono (Eventually.of_forall fun j => j.toInput.kBound)

theorem Dslow : Slow large r (fun j => j.D) :=
  ((Slow.const large_r (32*base)).mul (Nslow.pow 64)).mono
    (Eventually.of_forall fun j => j.toInput.Dsmall.le)

theorem pslow (tz : ThornerZaman) : Slow large r Stage.p := by
  obtain ⟨b,hb⟩ := polynomial tz
  exact (Nslow.pow b).mono (Eventually.of_forall hb)

theorem aslow : Slow large r Stage.a :=
  (Nslow.plus (Slow.const large_r 2) large_r).mono (Eventually.of_forall exponent_le)

/-- A fixed power of the carry multiplicity is eventually absorbed
by the characteristic in each factor of the first-field order. -/
theorem carries : Slow large r (fun j => 2^j.a) := by
  intro e
  filter_upwards [large_N.eventually (eventually_ge_atTop (2^e))] with j h
  rw [←pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (h.trans j.N_le_p) _

theorem exp_log :
    (i.a:ℝ) ≤ (i.N+2:ℝ) * Real.log 2 / Real.log i.N := by
  have hn : (1:ℝ) < i.N := by exact_mod_cast (show 1 < i.N from i.toInput.Nlarge)
  have hp : i.N^i.a ≤ 2^(i.N+2) := by
    have hr : i.r ≤ 3*i.n := i.ok.big.trans (Nat.mul_le_mul_left 3 i.valid.lt.le)
    have hu := hr.trans (Nat.mul_le_mul_left 3 (bits_power i.n))
    apply (Nat.pow_le_pow_left i.N_le_p _).trans
    rw [pow_add, mul_comm]
    exact hu.trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 2^2))
  rw [le_div_iff₀ (Real.log_pos hn)]
  have ht := Real.log_le_log (by positivity : 0 < (i.N:ℝ)^i.a)
    (by exact_mod_cast hp : (i.N:ℝ)^i.a ≤ (2:ℝ)^(i.N+2))
  rw [Real.log_pow,Real.log_pow,Nat.cast_add,Nat.cast_ofNat] at ht
  exact ht

theorem n_le : i.n ≤ 2*i.r^2 :=
  i.valid.bot.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left i.ok.small _))

theorem r_sq_le : i.r^2 ≤ i.n * (9*i.N^64) := by
  calc
    _ ≤ (3*i.d)^2 := Nat.pow_le_pow_left i.ok.big _
    _ = 9*i.d^2 := by rw [mul_pow];rfl
    _ ≤ 9*(i.n*i.N^64) := Nat.mul_le_mul_left 9 i.valid.top
    _ = _ := by ac_rfl

theorem r_le : i.r ≤ i.H * (3*(i.N^2+1)) :=
  i.ok.big.trans ((Nat.mul_le_mul_left 3 i.bridge).trans_eq (by ac_rfl))

theorem hslow : Slow large r (fun j => 3*(j.N^2+1)) :=
  (Slow.const large_r 3).mul ((Nslow.pow 2).plus (Slow.const large_r 1) large_r)

theorem nslow : Slow large r (fun j => 9*j.N^64) :=
  (Slow.const large_r 9).mul (Nslow.pow 64)

theorem asymptotic {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in large, (j.r:ℝ)^((2:ℝ)-ε) ≤ j.n ∧ (j.n:ℝ) ≤ (j.r:ℝ)^((2:ℝ)+ε) ∧
      (j.r:ℝ)^((1:ℝ)-ε) ≤ j.H ∧ (j.H:ℝ) ≤ (j.r:ℝ)^((1:ℝ)+ε) ∧
      (2:ℝ)^j.a ≤ (j.r:ℝ)^ε := by
  filter_upwards [hslow.small he,nslow.small he,
    (Slow.const large_r 2).small he,carries.small he] with j hh hn hc ha
  have hp : (0:ℝ) < j.r := by exact_mod_cast j.rpos
  have h₀ : (1:ℝ) ≤ j.r := by exact_mod_cast j.rpos
  rw [Real.rpow_sub hp,Real.rpow_add hp,Real.rpow_sub hp,Real.rpow_add hp,
    Real.rpow_one,Real.rpow_two]
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_,?_,(div_le_iff₀ (by positivity)).mpr ?_,
    ?_,by exact_mod_cast ha⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg j.n))
    exact_mod_cast j.r_sq_le
  · apply le_trans _ (mul_le_mul_of_nonneg_left hc (sq_nonneg (j.r:ℝ)))
    rw [mul_comm]; exact_mod_cast j.n_le
  · apply le_trans _ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg j.H))
    exact_mod_cast j.r_le
  · exact (show (j.H:ℝ) ≤ j.r by exact_mod_cast j.hle.trans j.ok.small).trans
      (le_mul_of_one_le_right hp.le (Real.one_le_rpow h₀ he.le))

end Stage

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Transfer of eventual results through the first-pair decision -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology

theorem Stage.same {i j : Stage} (h : i.toInput = j.toInput) : i = j := by
  cases i with
  | mk u p a win ok =>
    cases j with
    | mk v q b win' ok' =>
      change u = v at h
      subst v
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (win.symm.trans win'))
      rfl

variable {T : ℕ → ℕ → Type*}

theorem Stage.route (j : Stage) (back : T j.n j.d) (next : ∀ i : Stage, T i.n i.d) :
    routeFirst j.toInput back next = next j := by
  have hc : (firstPair j.n j.d).isSome := by rw [j.win];rfl
  have he : (firstPair j.n j.d).get hc = (j.p,j.a) := by
    exact Option.some.inj ((Option.some_get _).trans j.win)
  have hg : firstGuard j.n j.d
      (((firstPair j.n j.d).get hc).1^((firstPair j.n j.d).get hc).2) := by
    rw [he]
    exact firstGuard_iff.mpr j.ok
  unfold routeFirst
  rw [dif_pos hc]
  dsimp only
  rw [dif_pos hg]
  congr <;> simp only [he]

theorem first_fallback (i : Input) (back : T i.n i.d) (next : ∀ j : Stage, T j.n j.d)
    (h : ∀ p a, firstPair i.n i.d = some (p,a) → ¬FirstOK i.n i.d (p^a)) :
    routeFirst i back next = back := by
  unfold routeFirst
  split
  · next hp =>
    dsimp only
    split
    · next hg =>
      exact (h _ _ (by simp) (firstGuard_iff.mp hg)).elim
    · rfl
  · rfl

theorem later_fallback (i : Input) (back : T i.n i.d) (next : ∀ j : Stage, T j.n j.d)
    {p a : ℕ} (hp : firstPair i.n i.d = some (p,a)) (hf : ¬FirstOK i.n i.d (p^a)) :
    routeFirst i back next = back := by
  apply first_fallback
  intro u b h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hp.symm.trans h))
  exact hf

theorem Stage.available (tz : ThornerZaman) :
    ∀ᶠ i in Input.large, ∃ j : Stage, j.toInput = i := by
  obtain ⟨B,hb⟩ := Input.first_found tz
  filter_upwards [hb,Input.all_first] with i hi hg
  obtain ⟨p,a,hp,_⟩ := hi
  exact ⟨⟨i,p,a,hp,hg _ (success hp).2.2.size⟩,rfl⟩

theorem Stage.transfer (tz : ThornerZaman) {P : Input → Prop}
    (h : ∀ᶠ j in Stage.large, P j.toInput) :
    ∀ᶠ i in Input.large, P i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_comap.mp h)
  filter_upwards [Stage.available tz, Input.large_n.eventually (eventually_ge_atTop N)]
    with i hi hn
  obtain ⟨j,rfl⟩ := hi
  exact hN _ hn _ rfl

end FlatGraphs.OrbitPlane.Cayley
end
