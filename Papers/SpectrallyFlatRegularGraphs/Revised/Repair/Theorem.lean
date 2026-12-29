import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Bisection

/-! ## A fixed transcript for rectangles and logarithmic unranking -/
noncomputable section
namespace FlatGraphs.Triangle
open Rect Uniform Trial

variable {n g a b x y d : ℕ} {P : Partition n g} (hw : Wide P)
  {c e : Counter} {u : ℕ → ℕ} {q : Request}

def across (x y : ℕ) :=
  P.boundaryCalls x y ++
    if h : 0 < x ∧ x ≤ n then
      let k := P.locate ⟨x-1,by omega⟩
      let l := P.left k
      boxCalls hw k 0 (x-l) (y-l) (P.right k-l)
    else []

theorem across_length (x y : ℕ) : (across hw x y).length ≤ 292 := by
  rw [across,List.length_append]
  refine Nat.add_le_add (P.boundary_length x y) (show _ ≤ 288 from ?_)
  split
  · exact box_length _ _ _ _ _ _
  · decide

lemma across_addr (hy : y ≤ n) (hq : q ∈ across hw x y) : q.ShortAddress n := by
  rcases List.mem_append.mp hq with h|h
  · exact boundary_addr hy h
  split at h
  · exact box_addr _ h
  · contradiction

def acrossValue (d : ℕ) (u : ℕ → ℕ) (raw : Counter) :=
  P.updated raw (boxes hw d u raw) (switched n d raw)

lemma across_agrees (h : Agree c e (across hw x y)) :
    acrossValue hw d u c x y = acrossValue hw d u e x y := by
  rw [across,agree_append] at h
  apply P.update_agrees h.1
  intro hx
  have hh := h.2
  rw [dif_pos hx] at hh
  exact box_agrees _ hh

def headCalls (x y : ℕ) :=
  let a := min n x
  let b := min n y
  if a ≤ b then across hw a b else across hw b a

theorem head_length (x y : ℕ) : (headCalls hw x y).length ≤ 292 := by
  unfold headCalls; dsimp only; split <;> exact across_length _ _ _

lemma head_addr (hq : q ∈ headCalls hw x y) : q.ShortAddress n := by
  unfold headCalls at hq
  dsimp only at hq
  split at hq <;> exact across_addr _ (min_le_left _ _) hq

lemma head_agrees (h : Agree c e (headCalls hw x y)) :
    separateHead d (acrossValue hw d u c) (min n x) (min n y) =
      separateHead d (acrossValue hw d u e) (min n x) (min n y) := by
  by_cases hu : min n x ≤ min n y
  · simp only [headCalls,separateHead,if_pos hu] at h ⊢
    rw [across_agrees hw h]
  · simp only [headCalls,separateHead,if_neg hu] at h ⊢
    rw [across_agrees hw h]

def requests (a b x y : ℕ) :=
  headCalls hw b y ++ headCalls hw a x ++ headCalls hw a y ++ headCalls hw b x

theorem requests_length (a b x y : ℕ) : (requests hw a b x y).length ≤ 1168 := by
  simp only [requests,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (head_length _ _ _)
    (head_length _ _ _)) (head_length _ _ _)) (head_length _ _ _)

theorem address (hq : q ∈ requests hw a b x y) : q.ShortAddress n := by
  simp only [requests,List.mem_append] at hq
  rcases hq with ((h|h)|h)|h <;> exact head_addr _ h

theorem reader_agrees (h : Agree c e (requests hw a b x y)) :
    reader hw d u c a b x y = reader hw d u e a b x y := by
  simp only [requests,agree_append] at h
  change fromSeparated n d (acrossValue hw d u c) a b x y =
    fromSeparated n d (acrossValue hw d u e) a b x y
  simp only [fromSeparated,head_agrees hw h.1.1.1,head_agrees hw h.1.1.2,
    head_agrees hw h.1.2,head_agrees hw h.2]

def run (d : ℕ) (u : ℕ → ℕ) (raw : Counter) : Counter := fun a b x y =>
  reader hw d u (replay (record raw (requests hw a b x y))) a b x y

theorem run_eq (d : ℕ) (u : ℕ → ℕ) (raw : Counter) :
    run hw d u raw = reader hw d u raw := by
  funext a b x y
  exact (reader_agrees hw (replay_agrees raw _)).symm

theorem replay_words {B : Board n} {raw : Counter} (hb : Binary B)
    (hr : ∀ i j k l, raw i j k l = edges B i j k l) {t : ℕ}
    (ht : (q,t) ∈ record raw (requests hw a b x y)) :
    q.ShortAddress n ∧ bits t ≤ 2*bits n := by
  obtain ⟨w,hw',h⟩ := List.mem_map.mp ht
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  refine ⟨address hw hw',?_⟩
  rw [Request.ask,hr,two_mul]
  exact (((fit_input n).product (fit_input n)).le (raw_le hb _ _ _ _)).bits_le

def expansion (q : Request) := requests hw q.1 q.2.1 q.2.2.1 q.2.2.2

def traceCalls (d : ℕ) (u : ℕ → ℕ) (raw : Counter) (v : Fin n) (j : Fin d) :=
  (lookups (run hw d u raw) v j).flatMap (expansion hw)

theorem trace_length (d : ℕ) (u : ℕ → ℕ) (raw : Counter) (v : Fin n) (j : Fin d) :
    (traceCalls hw d u raw v j).length ≤ (bits n + 1)*1168 := by
  refine (flat_length _ _ 1168 (fun _ => requests_length _ _ _ _ _)).trans ?_
  exact Nat.mul_le_mul_right _ (lookups_le _ _ _)

theorem trace_exact (d : ℕ) (u : ℕ → ℕ) (raw : Counter) (v : Fin n) (j : Fin d) :
    let t := record raw (traceCalls hw d u raw v j)
    traceRow (run hw d u (replay t)) v j = traceRow (run hw d u raw) v j := by
  intro t
  symm
  apply trace_agree
  intro q hq
  rw [Request.ask,Request.ask,run_eq,run_eq]
  exact reader_agrees hw (agree_part (replay_agrees raw (traceCalls hw d u raw v j)) hq)

namespace Valid
variable {B : Board n} {R : ℕ} {ρ : ℝ} (v : Valid B d R ρ)
  {raw : Counter} (hr : ∀ i j k l, raw i j k l = edges B i j k l)

/-- Only the floor parameter is needed in addition to integer operations.
For rational density its exact integer implementation is rationalLevel. -/
theorem count_run :
    run v.wide d (evenLevel R ρ) raw = (v.repair hr).count := run_eq _ _ _ _

theorem lookup (x : Fin n) (j : Fin d) :
    let u := evenLevel R ρ
    let t := record raw (traceCalls v.wide d u raw x j)
    t.length ≤ (bits n + 1)*1168 ∧
      (traceRow (run v.wide d u (replay t)) x j).1 = ((v.repair hr).oracle.get x j).val := by
  intro u t
  refine ⟨(record_length _ _).trans_le (trace_length _ _ _ _ _ _),?_⟩
  have ht := trace_exact v.wide d u raw x j
  change (traceRow (run v.wide d u (replay t)) x j).1 = _
  rw [ht]
  unfold u
  rw [v.count_run hr]
  exact ((v.repair hr).lookup_cost x j).1

end Valid

end FlatGraphs.Triangle
end

/-! ## One repaired graph for every correct implementation of the counter -/
noncomputable section
namespace FlatGraphs.Triangle
open Rect Finset
open scoped Matrix.Norms.L2Operator

variable {n d R : ℕ} {ρ : ℝ} {B : Board n}

/-- The implementation uses addition in the parity test. The paper uses
a signed difference. They agree even before any size estimate. -/
theorem toggle_test (d m : ℕ) (c : Counter) :
    active n d c m ↔ ((m:ℤ)*d - (c 0 m m n:ℤ)) % 2 = 1 := by
  rw [active,decide_eq_true_eq]
  have he : (m:ℤ)*d = ↑(m*d) := by norm_cast
  rw [he]
  omega

namespace Valid
variable (v : Valid B d R ρ)

def output := v.repair (raw := edges B) (fun _ _ _ _ => rfl)

theorem row (i : Fin n) :
    ∑ j, |(v.output.oracle.graph.adjMatrix ℕ i j:ℝ) - B i j| ≤ 60*(R:ℝ)+2 := by
  let c := boxes v.wide d (evenLevel R ρ) (edges B)
  have hw := v.within (raw := edges B) (fun _ _ _ _ => rfl)
  have hs := v.parts.joined_simple c v.near.bin v.fits hw
  rw [output,repair,Partition.fill_matrix]
  apply (v.parts.row_gap ⟨hs.symm,hs.bit⟩ v.near.bin (v.parts.joined_local c B d) i).trans
  exact add_le_add_left (by exact_mod_cast v.sizes _) _

theorem regularize :
    ExactQueries v.output ∧
    ‖v.output.oracle.graph.adjMatrix ℝ - realBoard B‖ ≤ 60*(R:ℝ)+2 ∧
    ∀ raw : Counter, (∀ i j k l, raw i j k l = edges B i j k l) →
      (∀ a b x y, (record raw (requests v.wide a b x y)).length ≤ 1168 ∧
        run v.wide d (evenLevel R ρ) raw a b x y =
          edges (v.output.oracle.graph.adjMatrix ℕ) a b x y) ∧
      (∀ i j,
        let t := record raw (traceCalls v.wide d (evenLevel R ρ) raw i j)
        t.length ≤ (Uniform.bits n + 1)*1168 ∧
          (traceRow (run v.wide d (evenLevel R ρ) (replay t)) i j).1 =
            (v.output.oracle.get i j).val) := by
  obtain ⟨ha,hb⟩ := v.exact (raw := edges B) (fun _ _ _ _ => rfl)
  refine ⟨ha,hb,?_⟩
  intro raw he
  have hr : raw = edges B := by funext; apply he
  subst raw
  refine ⟨?_,v.lookup he⟩
  intro a b x y
  exact ⟨(record_length _ _).trans_le (requests_length v.wide _ _ _ _),by
    rw [v.count_run he]; exact v.output.counts _ _ _ _⟩

end Valid

end FlatGraphs.Triangle
end

/-! ## Word lengths and rational implementation of the repair -/
noncomputable section
namespace FlatGraphs.Triangle
open Finset Rect Trial Uniform

variable {n d R a b : ℕ} {B : Board n} {ρ : ℝ}

theorem load_le {q t z : ℕ} (h : z ≤ q) : loadSum q t z ≤ t := by
  have he := Nat.mul_le_mul_right (t/q) h
  unfold loadSum
  exact (Nat.add_le_add he (min_le_right _ (t%q))).trans_eq (Nat.div_add_mod t q)

theorem rational_size (a b : ℕ) {h : ℕ} (hr : R ≤ n) (hh : h ≤ n) :
    Uniform.bits (a*h+b*R) ≤ max (Uniform.bits a) (Uniform.bits b) + Uniform.bits n + 1 ∧
    Uniform.bits (6*b) ≤ 3 + Uniform.bits b := by
  have ha := (fit_input a).inc (le_max_left (Uniform.bits a) (Uniform.bits b))
  have hb := (fit_input b).inc (le_max_right (Uniform.bits a) (Uniform.bits b))
  exact ⟨((ha.product ((fit_input n).le hh)).max
    (hb.product ((fit_input n).le hr))).bits_le,
    ((show Trial.fits 3 6 by unfold Trial.fits; decide).product (fit_input b)).bits_le⟩

namespace Valid
variable (v : Valid B d R ρ)

include v in
lemma degree_le : d ≤ n := by
  have := v.room
  have := v.big
  let x : Fin n := ⟨0,by omega⟩
  let S := v.repair (raw := edges B) (fun _ _ _ _ => rfl)
  rw [← S.simple.degree x]
  simpa using (sum_le_sum (s := univ) fun j _ => S.simple.bit x j)

lemma cell_amount (raw : Counter) (k : Fin (groups n R)) (i : Cell) {t : ℕ}
    (ht : t ≤ (cells (v.wide k)).size i) :
    subtotals (cells (v.wide k)) (v.parts.demandSum d raw k) i t ≤ n*d := by
  have hh : v.parts.size k ≤ n := (Nat.sub_le _ _).trans (v.parts.upper k)
  have hu := (cells (v.wide k)).upper i
  have hl := (cells (v.wide k)).part i
  have h : (cells (v.wide k)).left i + t ≤ n := by
    exact (Nat.add_le_add_left ht _).trans ((Nat.add_sub_of_le hl.le).le.trans (hu.trans hh))
  unfold subtotals Partition.demandSum
  exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ h))

/-- These estimates hold even for partial replays. The bound on U
is not needed here because the natural-number differences clip at zero. -/
theorem words (raw : Counter) (k : Fin (groups n R)) (i : Cell) (U t : ℕ) :
    let P := cells (v.wide k)
    let Q := P.size
    let s := subtotals P (v.parts.demandSum d raw k)
    let V := residual Q U s
    let A := edgeTotal Q U s
    Uniform.bits (V i + V (i+1)) ≤ 2*Uniform.bits n+1 ∧ Uniform.bits (A i) ≤ 2*Uniform.bits n ∧
    Uniform.bits (sent Q U s i t) ≤ 2*Uniform.bits n ∧
    Uniform.bits (loadSum (Q i) (A (i-1)) (min t (Q i))) ≤ 2*Uniform.bits n := by
  intro P Q s V A
  have hn : Trial.fits (2*Uniform.bits n) (n*d) := by
    rw [two_mul]
    exact (fit_input n).product ((fit_input n).le v.degree_le)
  have hv (j : Cell) : V j ≤ n*d :=
    (Nat.sub_le _ _).trans (v.cell_amount raw k j le_rfl)
  have ha (j : Cell) : A j ≤ n*d := by
    change (V j+V (j+1)-V (j-1))/2 ≤ n*d
    have := hv j
    have := hv (j+1)
    omega
  have hs : sent Q U s i t ≤ n*d :=
    (Nat.sub_le _ _).trans (v.cell_amount raw k i (min_le_right _ _))
  exact ⟨((hn.le (hv i)).max (hn.le (hv _))).bits_le,(hn.le (ha i)).bits_le,
    (hn.le hs).bits_le,(hn.le ((load_le (min_le_right _ _)).trans (ha _))).bits_le⟩

theorem rational_access (hb : 0 < b) (hp : ρ = (a:ℝ) / b)
    {raw : Counter} (hr : ∀ i j k l, raw i j k l = edges B i j k l) :
    run v.wide d (rationalLevel R a b) raw = (v.repair hr).count ∧
    ∀ x (j : Fin d), (traceRow (run v.wide d (rationalLevel R a b) raw) x j).1 =
      ((v.repair hr).oracle.get x j).val := by
  rw [rational_level _ _ hb,← hp,v.count_run hr]
  exact ⟨rfl,fun x j => ((v.repair hr).lookup_cost x j).1⟩

end Valid

end FlatGraphs.Triangle
end
