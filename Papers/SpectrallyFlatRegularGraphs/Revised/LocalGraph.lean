import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Setup

/-! ## One algorithm for all admissible requests, with a single decision before any query -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Strips Rect Filter Topology

open OrbitPlane (ThornerZaman)
set_option exponentiation.threshold 9000

variable {n d : ℕ}
def params (n d : ℕ) (h : high n d) : Input :=
  let u := of_decide_eq_true (show decide (2*d < n ∧ 2 ≤ bits n ∧ n*(bits n)^64 < d^2) = true from h)
  ⟨n,d,u.1,u.2.1,u.2.2⟩

variable (f : Engine)
def source (hd : d < n) (he : Even (n*d)) :=
  if h : high n d then f.run (params n d h) hd he
  else OrbitPlane.Cayley.low (OrbitPlane.Cayley.polyOrder f.toFieldRoutine) n d hd he

def output (hd : d < n) (he : Even (n*d)) : Sorted n d :=
  restore hd (source f (small_lt hd) (small_even hd he))

def route (n d j : ℕ) (he : Even (n*d)) :=
  if h : high n d then largeRun f (params n d h) he j
  else smallRun (OrbitPlane.Cayley.polyOrder f.toFieldRoutine) n d j

def reader (hd : d < n) (he : Even (n*d)) :=
  route f n (small n d) d (small_even hd he)

theorem same_source (hd : d < n) (he : Even (n*d)) (j : ℕ) :
    (route f n d j he).ask = readSmall n j (source f hd he).count ∧
    (route f n d j he).Paths n := by
  rw [route,source]
  by_cases h : high n d
  · rw [dif_pos h,dif_pos h]
    have hr := large_direct (i:=params n d h) he j f hd
    exact ⟨hr.1,hr.2.1⟩
  rw [dif_neg h,dif_neg h]
  exact low_direct _ hd he j

theorem read_output (hd : d < n) (he : Even (n*d)) :
    (reader f hd he).ask = (output f hd he).count := by
  rw [output,restore_count]
  exact (same_source f _ _ _).1

theorem paths (hd : d < n) (he : Even (n*d)) : (reader f hd he).Paths n :=
  (same_source f (small_lt hd) (small_even hd he) d).2

theorem restore_bound (hd : d < n) (he : Even (n*d)) :
    radius (output f hd he).oracle.graph d ≤
    radius (source f (small_lt hd) (small_even hd he)).oracle.graph (small n d) + 1 :=
  restore_cost _ _

end FlatGraphs.Revised
end

/-! ## Every valid rank and every rectangle belong to the same actual output graph -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Strips Rect Filter Topology

open OrbitPlane (ThornerZaman)
set_option exponentiation.threshold 9000

variable {n d : ℕ} (f : Engine) (hd : d < n) (he : Even (n*d))

def regular : Regular n d :=
  ⟨(output f hd he).oracle.graph,(output f hd he).oracle.regular⟩

structure Local : Prop where
  graph : (regular f hd he).graph.IsRegularOfDegree d
  same : ExactQueries (output f hd he)
  oriented : ∀ a b x y, (reader f hd he).ask a b x y =
    edges ((regular f hd he).graph.adjMatrix ℕ) a b x y
  member : ∀ v w : Fin n, 0 < (reader f hd he).ask v (v.val+1) w (w.val+1) ↔
    (regular f hd he).graph.Adj v w
  rank : ∀ (v : Fin n) t, (reader f hd he).ask v (v.val+1) 0 t =
    ∑ w ∈ slice n 0 t, (regular f hd he).graph.adjMatrix ℕ v w
  increasing : ∀ v : Fin n, StrictMono (fun i : Fin d => (traceRow (reader f hd he).ask v i).1)
  exact_list : ∀ (v w : Fin n) (i : Fin d),
    (traceRow (reader f hd he).ask v i).1 = w.val ↔
      (regular f hd he).graph.Adj v w ∧ (reader f hd he).ask v (v.val+1) 0 w = i.val
  complete : ∀ v : Fin n, ∀ i : Fin d,
    (traceRow (reader f hd he).ask v i).1 = ((output f hd he).oracle.get v i).val
  replay : ∀ v : Fin n, ∀ i : Fin d,
    let r := reader f hd he
    let qs := lookups r.ask v i
    qs.length ≤ bits n+1 ∧ (r.raw qs).length ≤ (bits n+1)*1168 ∧
      traceRow (r.replayAt qs) v i = traceRow r.ask v i

theorem local_graph : Local f hd he := by
  let g := output f hd he
  have hq := g.exact_queries
  have hv (v : Fin n) (i : Fin d) :
      (traceRow (reader f hd he).ask v i).1 = (g.oracle.get v i).val := by
    rw [read_output];exact (g.lookup_cost v i).1
  refine ⟨hq.regular,hq,?_,?_,?_,?_,?_,hv,?_⟩
  · rw [read_output];exact hq.intervals
  · rw [read_output];exact fun v w => (g.adjacent v w).symm
  · rw [read_output];exact hq.rank
  · intro v i j hij
    dsimp only
    rw [hv,hv]
    exact hq.increasing v hij
  · intro v w i
    rw [hv,← Fin.ext_iff,hq.lookup,hq.member,read_output]
    rfl
  exact fun v i => ⟨lookups_le _ _ _,(paths f hd he).bisect v i⟩

end FlatGraphs.Revised
end

/-! ## Only coefficients supplied at the dimensions actually requested can affect an answer -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Strips Rect Filter Topology

open OrbitPlane (ThornerZaman)
set_option exponentiation.threshold 9000

open OrbitPlane (Modulus FieldRoutine)
open OrbitPlane.Cayley (poly_reader)
set_option synthInstance.maxSize 32768

variable {f g : Engine} {i : Input}

/-- For the relative quadratic, compare words of coefficients, not a
choice of isomorphism from a quotient to a model field. -/
def same_fields (f g : Engine) (i : Input) : Prop :=
  ∀ a : i.Approved,
    let s := f.prepare a
    let t := g.prepare a
    s.field.poly = t.field.poly ∧ s.plane.poly = t.plane.poly ∧
      s.field.digits s.quadratic.A = t.field.digits t.quadratic.A ∧
      s.field.digits s.quadratic.B = t.field.digits t.quadratic.B

theorem high_fixed (h : same_fields f g i) : f.run i = g.run i := by
  by_cases ha : i.Approved
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := h ha
    have hb : f.get 2 ha.ell_pos = g.get 2 ha.ell_pos := OrbitPlane.Cayley.Services.same_modulus h₁
    apply f.fixed g ha hb (OrbitPlane.Cayley.Services.same_modulus h₂)
    have hm : (f.prepare ha).field = (g.prepare ha).field := hb
    rw [hm] at h₃ h₄
    have hp : (f.prepare ha).quadratic.poly = (g.prepare ha).quadratic.poly := by
      rw [(f.prepare ha).quadratic.express,(g.prepare ha).quadratic.express,
        (g.prepare ha).field.digits.injective h₃,(g.prepare ha).field.digits.injective h₄]
    have ht : ∀ u v : Quad.Tower (GaloisField 2 i.ell), u.poly = v.poly → u=v := by
      rintro ⟨u,_,_,_⟩ ⟨v,_,_,_⟩ hu
      cases hu
      rfl
    exact ht _ _ hp
  rw [f.failed ha,g.failed ha]

def agrees (f g : Engine) (n d : ℕ) : Prop :=
  if h : high n d then same_fields f g (params n d h)
  else ∀ p a, (p,a) ∈ OrbitPlane.Cayley.Init.fields n d → ∀ (hp : Fact p.Prime) (ha : 0 < a),
    (@FieldRoutine.get f.toFieldRoutine p hp a ha).poly =
    (@FieldRoutine.get g.toFieldRoutine p hp a ha).poly

variable {n d : ℕ}
theorem same_output (hd : d < n) (he : Even (n*d))
    (h : agrees f g n (small n d)) :
    output f hd he = output g hd he ∧ (reader f hd he).ask = (reader g hd he).ask := by
  have hs : output f hd he = output g hd he := by
    unfold output source
    unfold agrees at h
    by_cases hq : high n (small n d)
    · rw [dif_pos hq] at h
      rw [dif_pos hq,dif_pos hq,high_fixed h]
    rw [dif_neg hq] at h
    rw [dif_neg hq,dif_neg hq,poly_reader h]
  exact ⟨hs,by rw [read_output,read_output,hs]⟩

end FlatGraphs.Revised
end

/-! ## Global fallback, empty query set and the two extreme outputs -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Strips Rect Filter Topology

open OrbitPlane (ThornerZaman)
set_option exponentiation.threshold 9000

variable {n d : ℕ} (f : Engine)

lemma choose_small (hd : d < n) : 2*small n d < n ∧
    (d > small n d ↔ ¬ d ≤ n-1-d) := by
  unfold small
  omega

lemma fallback (hd : d < n) (he : Even (n*d))
    (h : d = 0 ∨ bits n < 2 ∨ beta n d < 1/2) :
    source f hd he = Sorted.fallback hd he := by
  have hh : ¬high n d := by
    rw [high,decide_eq_true_eq]
    rintro ⟨_,hb,hz⟩
    rcases h with h|h|h
    · simp [h] at hz
    · exact h.not_ge hb
    have hpow : n ≤ n * bits n^64 := Nat.le_mul_of_pos_right _
      (pow_pos (Nat.zero_lt_of_lt hb) _)
    have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hd
    have ht : (n:ℝ) < (d:ℝ)^2 := by exact_mod_cast hpow.trans_lt hz
    rw [beta,div_lt_iff₀ hn] at h
    linarith
  rw [source,dif_neg hh,OrbitPlane.Cayley.small_fallback (OrbitPlane.Cayley.polyOrder f.toFieldRoutine) _ _ h]
  rfl

private lemma zero_graph {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (h : G.IsRegularOfDegree 0) : G = ⊥ := by
  apply bot_unique
  intro x y e
  have hp := (G.degree_pos_iff_exists_adj x).mpr ⟨y,e⟩
  exact ((h x).not_gt hp).elim

theorem empty_graph (hd : 0 < n) (he : Even (n*0)) :
    (regular f hd he).graph = ⊥ ∧
      ∀ a b x y, (reader f hd he).ask a b x y = 0 := by
  have h := zero_graph (regular f hd he).regular
  refine ⟨h,?_⟩
  intro a b x y
  rw [(local_graph f hd he).oriented]
  simp [edges,h,SimpleGraph.adjMatrix_apply]

theorem full_graph (hd : n-1 < n) (he : Even (n*(n-1))) :
    (regular f hd he).graph = ⊤ := by
  let G := regular f hd he
  have hc : G.graphᶜ.IsRegularOfDegree 0 := by
    intro v
    rw [SimpleGraph.degree_compl,Fintype.card_fin,G.regular v,Nat.sub_self]
  exact compl_eq_bot.mp (zero_graph hc)

end FlatGraphs.Revised
end

/-! ## Eventual success concerns the actual deterministic selector in both ranges -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Strips Rect Filter Topology

open OrbitPlane (ThornerZaman)
set_option exponentiation.threshold 9000

open OrbitPlane.Cayley (Plan)

theorem stable_low (tz : ThornerZaman) :
    ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ) (hd : d < n) (he : Even (n*d)),
      1/2 ≤ beta n d → beta n d ≤ (bits n:ℝ)^64 →
      ∃ s : Plan, ¬high n d ∧ (OrbitPlane.Cayley.Init.cold n d).1 = some s ∧
        s.n = n ∧ s.d = d ∧ ∃ h : Even (s.n*s.d), ∀ f : Engine,
        (source f hd he).count = ((s.assemble (OrbitPlane.Cayley.polyOrder f.toFieldRoutine)).output h).count := by
  obtain ⟨T,hT⟩ := OrbitPlane.Cayley.Input.uniform_threshold (Plan.selected tz)
  filter_upwards [eventually_ge_atTop T,bits_grow.eventually (eventually_ge_atTop 2)] with n hn hN
  intro d hd he lo hi
  obtain ⟨a,b⟩ := (OrbitPlane.between hd 64).mp ⟨lo,hi⟩
  obtain ⟨s,hs⟩ := hT ⟨n,d,hd,hN,a,b⟩ hn
  have hz : s.n = n := congrArg OrbitPlane.Cayley.Input.n hs
  have hw : s.d = d := congrArg OrbitPlane.Cayley.Input.d hs
  have hx : ¬high n d := by simp only [high,decide_eq_true_eq]; exact fun h => h.2.2.not_ge b
  have ho := (OrbitPlane.Cayley.Init.unique (s:=s)).mpr ⟨hz,hw⟩
  refine ⟨s,hx,by rw [OrbitPlane.Cayley.Init.cold_eq]; exact ho,hz,hw,by rw [hz,hw];exact he,?_⟩
  intro f
  rw [source,dif_neg hx]
  exact (OrbitPlane.Cayley.Init.output_eq (OrbitPlane.Cayley.polyOrder f.toFieldRoutine) hd he ho).choose_spec

theorem stable_high :
    ∀ᶠ n : ℕ in atTop, ∀ d, 2*d < n → (bits n:ℝ)^64 < beta n d →
      ∀ (hd : d < n) (he : Even (n*d)), ∃ (h : high n d) (a : (params n d h).Approved),
        ∀ f : Engine, f.choose (params n d h) = some (f.prepare a) ∧
          source f hd he = (f.prepare a).output a he := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_comap.mp Input.eventually_long)
  filter_upwards [eventually_ge_atTop T,bits_grow.eventually (eventually_ge_atTop 2)] with n hn hN
  intro d h₂ hb hd he
  have hx : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hd
  rw [beta,lt_div_iff₀ hx,mul_comm] at hb
  have h : high n d := decide_eq_true ⟨h₂,hN,by exact_mod_cast hb⟩
  have g : (params n d h).Long := hT n hn _ rfl
  refine ⟨h,g.pass,fun f => ⟨f.selected g.pass,?_⟩⟩
  rw [source,dif_pos h]
  exact f.applied g.pass hd he

end FlatGraphs.Revised
end
