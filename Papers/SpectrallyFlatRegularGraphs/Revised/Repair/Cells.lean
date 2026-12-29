import Papers.SpectrallyFlatRegularGraphs.Revised.Repair.Assembly
import Papers.SpectrallyFlatRegularGraphs.Revised.Repair.Demands

/-! ## One direction per cell pair, exact debits and symmetric access -/
noncomputable section
namespace FlatGraphs.Triangle
open Finset Rect Prefix

def piece (Q : Cell → ℕ) (U : ℕ) (s : Cell → ℕ → ℕ) (i j : Cell) : Counter :=
  if j = i then circulantCount (Q i) U
  else if j = i+1 then hits (Q i) (Q j) (sent Q U s i)
  else fun a b x y => hits (Q j) (Q i) (sent Q U s j) x y a b

def pair (Q : Cell → ℕ) (U : ℕ) (s : Cell → ℕ → ℕ) (i j : Cell)
    (x : Fin (Q i)) (y : Fin (Q j)) :=
  piece Q U s i j x (x.val+1) y (y.val+1)

lemma three_cases (i j : Cell) : j = i ∨ j = i+1 ∨ i = j+1 := by revert i j; decide
lemma different (i : Cell) : i+1 ≠ i ∧ i ≠ i+1 ∧ i ≠ i+1+1 := by revert i; decide

variable {Q : Cell → ℕ} {R U : ℕ} {D : ℝ} {u : ∀ i, Fin (Q i) → ℕ} {s : Cell → ℕ → ℕ}

namespace Data
variable (p : Data Q R U D u s)
include p

lemma diagonal (i : Cell) (x y : Fin (Q i)) :
    pair Q U s i i x y = circulant (Q i) U x y := by
  rw [pair,piece,if_pos rfl,count_circulant (p.internal_lt i),offset]

lemma clockwise (i : Cell) (x : Fin (Q i)) (y : Fin (Q (i+1))) :
    pair Q U s i (i+1) x y = hit (p.rows i) x y := by
  rw [pair,piece,if_neg (different i).1,if_pos rfl]
  change hits _ _ (p.rows i).f _ _ _ _ = _
  rw [hits_eq,single,single,sum_singleton,sum_singleton]

lemma reverse (i : Cell) (x : Fin (Q i)) (y : Fin (Q (i+1))) :
    pair Q U s (i+1) i y x = hit (p.rows i) x y := by
  rw [pair,piece,if_neg (different i).2.1,if_neg (different i).2.2]
  change hits _ _ (p.rows i).f _ _ _ _ = _
  rw [hits_eq,single,single,sum_singleton,sum_singleton]

lemma internal_simple (i : Cell) : Simple (circulant (Q i) U) U :=
  simple_circulant (p.internal_lt i) (p.even.mul_left _)

theorem symm (i j : Cell) (x : Fin (Q i)) (y : Fin (Q j)) :
    pair Q U s i j x y = pair Q U s j i y x := by
  rcases three_cases i j with rfl | rfl | rfl
  · rw [p.diagonal,p.diagonal]
    exact congrFun (congrFun (p.internal_simple j).symm.eq y) x
  · rw [p.clockwise,p.reverse]
  · rw [p.clockwise,p.reverse]

theorem bit (i j : Cell) (x : Fin (Q i)) (y : Fin (Q j)) :
    pair Q U s i j x y ≤ 1 := by
  rcases three_cases i j with rfl | rfl | rfl
  · rw [p.diagonal]; exact (p.internal_simple _).bit _ _
  · rw [p.clockwise]; apply hit_bit
  · rw [p.reverse]; apply hit_bit

lemma no_loop (i : Cell) (x : Fin (Q i)) : pair Q U s i i x x = 0 := by
  rw [p.diagonal,(p.internal_simple i).loopless]

theorem reads (i j : Cell) (a b x y : ℕ) : piece Q U s i j a b x y =
    ∑ v ∈ slice (Q i) a b, ∑ w ∈ slice (Q j) x y, pair Q U s i j v w := by
  rcases three_cases i j with rfl | rfl | rfl
  · simp only [piece,p.diagonal]
    exact count_circulant (p.internal_lt _) _ _ _ _
  · rw [piece,if_neg (different i).1,if_pos rfl]
    simp only [p.clockwise]
    exact hits_eq (p.rows i) _ _ _ _
  · rw [piece,if_neg (different j).2.1,if_neg (different j).2.2,sum_comm]
    simp only [p.reverse]
    exact hits_eq (p.rows j) _ _ _ _

lemma from_prev (i j : Cell) (h : i = j+1) (x : Fin (Q i)) :
    ∑ y, pair Q U s i j x y = debit Q U s i x := by
  subst i
  simp only [p.reverse,received_all,debit]
  change load _ (sent Q U s j _) _ = _
  rw [p.sent_total,show j+1-1 = j from add_sub_cancel_right j 1]

theorem degree (i : Cell) (x : Fin (Q i)) :
    ∑ j, ∑ y, pair Q U s i j x y = u i x := by
  rw [three _ i,p.from_prev i (i-1) (sub_add_cancel _ _).symm]
  simp only [p.diagonal,p.clockwise,sent_hit,p.count,(p.internal_simple i).degree]
  rw [add_comm U,(p.send_estimate i x).1]

end Data

def localCount {h : ℕ} (P : Partition h 3) (U : ℕ) (f : ℕ → ℕ) : Counter :=
  tiledCount P (piece P.size U (subtotals P f))

theorem fill_group {h : ℕ} (P : Partition h 3) (hp : Budget P.size R U D)
    {w : Fin h → ℕ} {f : ℕ → ℕ}
    (he : Even (∑ x, w x)) (hw : ∀ x, |(w x:ℝ)-3*D| ≤ (R:ℝ)/10+2)
    (hf : ∀ t, t ≤ h → f t = ∑ x ∈ slice h 0 t, w x) :
    Fills w (localCount P U f) := by
  rw [parts_sum P] at he
  have p : Data P.size R U D (fun i y => w (P.place i y)) (subtotals P f) :=
    ⟨hp,he,fun i y => hw (P.place i y),subtotal_eq P hf⟩
  exact paste P (A := pair P.size U (subtotals P f)) p.reads p.symm p.bit p.no_loop p.degree

end FlatGraphs.Triangle
end

/-! ## Exact degrees, ordered neighborhood queries and cost for the three-cell repair -/
noncomputable section
namespace FlatGraphs.Triangle
open Rect Finset
open scoped Matrix.Norms.L2Operator

variable {n d R g : ℕ} {ρ : ℝ} {B : Board n}

abbrev Wide (P : Partition n g) := ∀ k, 3 ≤ P.size k

def boxes {P : Partition n g} (hh : Wide P) (d : ℕ) (U : ℕ → ℕ) (raw : Counter)
    (k : Fin g) : Counter :=
  localCount (cells (hh k)) (U (P.size k)) (P.demandSum d raw k)

def reader {P : Partition n g} (hh : Wide P) (d : ℕ) (U : ℕ → ℕ) (raw : Counter) :=
  P.patched (boxes hh d U raw) d raw

/-- The numerical hypotheses and the row and interval bounds in Lemma 4 suffice. -/
structure Valid (B : Board n) (d R : ℕ) (ρ : ℝ) : Prop where
  big : 500 ≤ R
  room : 30*R ≤ n
  even : Even (n*d)
  nonneg : 0 ≤ ρ
  half : ρ ≤ 1/2
  near : Near B d R (60*R) ρ

def evenLevel (R : ℕ) (ρ : ℝ) (h : ℕ) := internal (level ρ h R)

/-- Integer form for a rational density supplied by the original reader. -/
def rationalLevel (R a b h : ℕ) := 2*((a*h+b*R)/(6*b))

theorem rational_level (R a : ℕ) {b : ℕ} (hb : 0 < b) :
    rationalLevel R a b = evenLevel R ((a:ℝ)/b) := by
  funext h
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hd : (0:ℝ) < 6*b := by positivity
  have hm : level ((a:ℝ)/b) h R / 2 = ((a:ℝ)*h+b*R)/(6*b) := by
    unfold level; field_simp; ring
  rw [rationalLevel,evenLevel,internal,hm]
  congr 1
  symm
  rw [Nat.floor_eq_iff (by positivity),le_div_iff₀ hd,div_lt_iff₀ hd]
  constructor
  · exact_mod_cast Nat.div_mul_le_self (a*h+b*R) (6*b)
  · exact_mod_cast (Nat.div_lt_iff_lt_mul (by omega : 0 < 6*b)).mp
      (Nat.lt_succ_self ((a*h+b*R)/(6*b)))

namespace Valid
variable (v : Valid B d R ρ) {raw : Counter}

def parts (v : Valid B d R ρ) := blocks v.big v.room

theorem wide (k : Fin (groups n R)) : 3 ≤ v.parts.size k := by
  have := (block_size v.big v.room k).1
  have := v.big
  unfold parts
  omega

theorem sizes (k : Fin (groups n R)) : v.parts.size k ≤ 60*R :=
  (block_size v.big v.room k).2.le

theorem fits (x : Fin n) : ∑ j, v.parts.external B d x j ≤ d :=
  v.parts.fits v.near v.sizes v.big v.nonneg x

variable (hr : ∀ a b x y, raw a b x y = edges B a b x y)
include hr in
theorem within (k : Fin (groups n R)) :
    Fills (fun y => v.parts.need B d (v.parts.place k y))
      (boxes v.wide d (evenLevel R ρ) raw k) := by
  have hl := (block_size v.big v.room k).1
  apply fill_group _ (budget v.big hl v.nonneg v.half (v.wide k))
    (v.parts.even_need v.near.bin v.even v.fits k)
  · intro x
    have hx := v.parts.demand_error v.near v.sizes v.big v.nonneg k x
    have ht : 3*level ρ (v.parts.size k) R = ρ*v.parts.size k+R := by unfold level; ring
    change |(_ : ℝ) - 3 * level ρ (v.parts.size k) R| ≤ _
    rw [ht,← sub_sub]
    exact hx
  · intro t ht
    have he : raw = edges B := by funext; apply hr
    subst raw
    exact v.parts.demandSum_eq B d v.near.bin v.fits k ht

def repair (v : Valid B d R ρ) {raw : Counter}
    (hr : ∀ a b x y, raw a b x y = edges B a b x y) : Sorted n d :=
  v.parts.fill (boxes v.wide d (evenLevel R ρ) raw) d raw hr
    v.near.bin v.fits (v.within hr)

/-- The input may have loops. All output intervals, rank and binary-search
queries refer to this one loopless ordinary graph. -/
theorem exact : ExactQueries (v.repair hr) ∧
    ‖(v.repair hr).oracle.graph.adjMatrix ℝ - realBoard B‖ ≤ 60*(R:ℝ)+2 := by
  refine ⟨(v.repair hr).exact_queries,?_⟩
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using
    v.parts.fill_cost _ raw hr v.near.bin v.fits (v.within hr) v.sizes

end Valid

end FlatGraphs.Triangle
end
