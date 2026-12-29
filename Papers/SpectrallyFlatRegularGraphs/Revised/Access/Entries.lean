import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Position
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Lists
import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.FanPrefixes

/-! ## Affine counting of activations on partially used supercells -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator
open Guard.Tree BinaryCount

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

def coordinate (u v : E) (x : E × E) := (x.1+x.2)/upr (u+v)

omit [Fintype E] [Algebra Bit E] in
lemma coord_aff (u v : E) : Affine (coordinate u v) := by
  intro x y
  simp [coordinate,add_div]
  abel

def grantTest (u v : E) := (before d.ord d.quota).along (coordinate u v) (coord_aff _ _)

def grantPair (i k a b : ℕ) :=
  (d.grantTest (d.superAt i).2 (d.superAt k).2).box d.ord d.ord a b

theorem pair_grants {a b : ℕ} (ha : a ≤ d.cells) (hb : b ≤ d.cells) (i k : ℕ) :
    (d.grantPair i k a b).1 =
      ∑ x ∈ range a, ∑ y ∈ range b, d.gifts (i*d.cells+x) (k*d.cells+y) := by
  rw [grantPair,box_sum _ _ _ ha hb]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  rw [gifts,d.site_code ((mem_range.mp hx).trans_le ha),d.site_code ((mem_range.mp hy).trans_le hb)]
  simp only [grantTest,check_along,before_ok]
  rfl

def grantRow (i k b : ℕ) :=
  let w := d.siteAt i
  let g := d.grantTest w.2.1 (d.superAt k).2
  ((before d.ord b).meet (g.along (fun x => (w.2.2,x))
    (by intro x y; apply Prod.ext <;> simp))).run d.ord

theorem row_grants {b : ℕ} (hb : b ≤ d.cells) (i k : ℕ) :
    (d.grantRow i k b).1 = ∑ y ∈ range b, d.gifts i (k*d.cells+y) := by
  let w := d.siteAt i
  let g := d.grantTest w.2.1 (d.superAt k).2
  calc
    _ = ∑ y ∈ range b, if g.check (w.2.2,d.ord.read y) then 1 else 0 := by
      rw [d.ord.read_sum hb (fun v => if g.check (w.2.2,v) then 1 else 0)]
      simp only [grantRow,run_eq,check,Bool.and_eq_true,before_ok,check_along,ite_and,g,w]
    _ = _ := by
      apply sum_congr rfl
      intro y hy
      rw [gifts,d.site_code ((mem_range.mp hy).trans_le hb)]
      simp only [g,grantTest,check_along,before_ok]
      rfl

end Deck

end FlatGraphs.Strips
end

/-! ## Filtered ordinary matchings with their exact label sums -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator
open Guard.Tree BinaryCount

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

lemma affine_origin (x y : Site s E) (c : Letter E j) :
    Affine (fun z => d.origin x y z + c) := by
  intro z z'
  apply Prod.ext
  · simp only [Prod.fst_add,origin,Constant.func,Quad.first,enter,add_mul,zero_mul]
    abel
  simp only [Prod.snd_add,origin,Constant.func,Constant.last,add_mul,zero_mul,map_add,map_zero]
  abel

def fzTest (x y : Site s E) (c : Letter E j) (h : ℕ) :=
  (before d.reader (2^h)).along (fun z => d.origin x y z + c) (d.affine_origin x y c)

def ordinary (x y : Site s E) (c : Letter E j) (h : ℕ) :=
  d.b.filterSum (Sheet.key x.1 y.1) d.ord id (fun _ _ => add_zero _) (d.fzTest x y c h)

lemma sum_whole (x y : Site s E) (c : Letter E j) (h : ℕ) :
    d.reader.evaluate (d.whole x y) c h =
      ∑ z, if d.b.uses x.1 y.1 z then d.reader.hit h (d.actual x y z+c) else 0 := by
  simp only [Tape.evaluate,whole,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases hz : d.b.uses x.1 y.1 z <;> simp [hz,ite_mul]

theorem ordinary_correct {x y : Site s E} (hne : lane x.2 ≠ lane y.2)
    (c : Letter E j) (h : ℕ) :
    (d.ordinary x y c h).1 = d.reader.evaluate (d.whole x y) c h := by
  rw [ordinary,Board.filtered,d.sum_whole]
  simp only [fzTest,check_along,before_ok,Board.uses,actual,if_neg hne,id_eq,Tape.hit,ite_and]

def depth := max (s.order e).width (d.reader.width)

lemma direct_work (x y : Site s E) (c : Letter E j) (h : ℕ) :
    (d.ordinary x y c h).2 ≤ 256*(2*d.depth+2)^36 :=
  d.b.filter_work _ _ _ _ (d.fzTest x y c h) (K:=1) (le_max_left _ _)
    (((prefix_size d.reader (2^h)).along _ _).relax (le_max_right _ _) le_rfl)

end Deck

end FlatGraphs.Strips
end

/-! ## The first coordinate selects a ray and fixes its rank before any tail test -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator
open Guard.Tree BinaryCount

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

def delta (x y : Site s E) (c : Letter E j) := (d.origin x y 0).1+c.1

def code (x y : Site s E) (c : Letter E j) (a : ℕ) : Letter E j :=
  (d.f.point a + d.delta x y c,
    (d.origin x y ((d.b.roster x.1 y.1).pick a)).2 + c.2)

lemma array_entry {x y : Site s E} (he : lane x.2 = lane y.2) (c : Letter E j)
    {a : ℕ} (ha : a < s.t) :
    d.actual x y ((d.b.roster x.1 y.1).pick a) + c = d.code x y c a := by
  rw [actual,if_pos he,((d.b.roster x.1 y.1).exact_at a ha).2.1]
  apply Prod.ext
  · simp only [Prod.fst_add,code,delta];abel
  rfl

lemma plane_sum {x y : Site s E} (he : lane x.2 = lane y.2)
    (c : Letter E j) (h : ℕ) :
    d.reader.evaluate (d.whole x y) c h =
    ∑ a ∈ range s.t, d.reader.hit h (d.code x y c a) := by
  rw [d.sum_whole,← show (d.b.roster x.1 y.1).keep=d.b.uses x.1 y.1 from rfl,
    (d.b.roster x.1 y.1).evaluate]
  exact sum_congr rfl fun a ha => by rw [d.array_entry he c (mem_range.mp ha)]

lemma broad_case {x y : Site s E} (he : lane x.2 = lane y.2)
    (c : Letter E j) {h : ℕ} (hh : j ≤ h) :
    (d.f.charge (d.delta x y c) (h-j) s.t).1 =
      d.reader.evaluate (d.whole x y) c h := by
  rw [d.f.charge_eq _ _ d.b.half,d.plane_sum he]
  apply sum_congr rfl
  intro a _
  unfold Tape.hit
  simp only [reader,code,Tape.split_cap _ _ _ _ (show (Tape.word j).width ≤ h from hh)]
  rfl

lemma thin_case (x y : Site s E) (c : Letter E j) {h : ℕ} (hh : h < j) (a : ℕ) :
    d.reader.hit h (d.code x y c a) =
      if d.f.point a=d.delta x y c then
        (Tape.word j).hit h ((d.origin x y ((d.b.roster x.1 y.1).pick a)).2+c.2)
      else 0 := by
  have ht : d.f.point a+d.delta x y c=0 ↔ d.f.point a=d.delta x y c :=
    ⟨fun ha => add_right_cancel (ha.trans (Twisted.twice _).symm),
      fun ha => by rw [ha,Twisted.twice]⟩
  simp only [Tape.hit,reader,code,Tape.narrow_cap _ _ _ _
    (show h ≤ (Tape.word j).width from hh.le),ht,ite_and]

end Deck

end FlatGraphs.Strips
end

/-! ## At most one rank inversion when the first part is fixed -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator
open Guard.Tree BinaryCount

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

def seek (x y : Site s E) (c : Letter E j) (h : ℕ) :=
  let p := d.delta x y c
  let a := d.f.rank p
  if a < s.t ∧ d.f.point a=p then
    let z := d.b.inverse (Sheet.key x.1 y.1) d.ord a
    (Tape.word j).hit h ((d.origin x y z).2+c.2)
  else 0

lemma retrieve {x y : Site s E} (he : lane x.2 = lane y.2)
    (c : Letter E j) {h : ℕ} (hh : h < j) :
    d.seek x y c h = d.reader.evaluate (d.whole x y) c h := by
  let u := d.delta x y c
  let a := d.f.rank u
  have h₀ (z : ℕ) (hz : z ∈ range s.t) (hp : d.f.point z=u) : z=a :=
    (d.f.bounds d.b.half ⟨z,mem_range.mp hz⟩).symm.trans (congrArg d.f.rank hp)
  rw [d.plane_sum he]
  simp_rw [d.thin_case x y c hh]
  by_cases ha : a<s.t
  · rw [sum_eq_single_of_mem a (mem_range.mpr ha)]
    · have ha' : d.f.rank (d.delta x y c)<s.t := ha
      simp only [seek,ha',true_and,Board.inverse_eq]
      rfl
    intro z hz hza
    exact if_neg fun hp => hza (h₀ z hz hp)
  have h' : ¬ d.f.rank (d.delta x y c)<s.t := ha
  simp only [seek,h',false_and,if_false]
  symm
  apply sum_eq_zero
  exact fun z hz => if_neg fun hp => ha ((h₀ z hz hp) ▸ mem_range.mp hz)

def lookupWhole (x y : Site s E) (c : Letter E j) (h : ℕ) :=
  if lane x.2 = lane y.2 then
    if j ≤ h then (d.f.charge (d.delta x y c) (h-j) s.t).1
    else d.seek x y c h
  else (d.ordinary x y c h).1

theorem lookup_whole (x y : Site s E) (c : Letter E j) (h : ℕ) :
    d.lookupWhole x y c h = d.reader.evaluate (d.whole x y) c h := by
  unfold lookupWhole
  split
  · next he =>
    split
    · exact d.broad_case he c (by assumption)
    exact d.retrieve he c (lt_of_not_ge (by assumption))
  · next he => exact d.ordinary_correct he c h

end Deck

end FlatGraphs.Strips
end

/-! ## Two label fragments in one pair of cells, with a separate test for the extra matching -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator
open Guard.Tree BinaryCount

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

def lookupCell (x y : Site s E) (c : Letter E j) (h : ℕ) :=
  d.lookupWhole x y c h + if d.paid x.2 y.2 then
    d.reader.hit h (d.missing x y (slot x.2 y.2)+c) else 0

theorem lookup_cell (x y : Site s E) (c : Letter E j) (h : ℕ) :
    d.lookupCell x y c h = d.reader.evaluate (d.cell x y) c h := by
  rw [lookupCell,d.lookup_whole]
  simp only [Tape.evaluate,cell,add_mul,sum_add_distrib,auxiliary]
  by_cases hp : d.paid x.2 y.2 <;> simp [hp,ite_mul]

def localCount (i k : ℕ) := d.reader.expand (d.lookupCell (d.siteAt i) (d.siteAt k))

theorem fragments {a b n : ℕ} (ha : a ≤ d.labels) (hb : b ≤ d.labels) (i k : ℕ)
    (hi : i*d.labels+a ≤ n) (hk : k*d.labels+b ≤ n) :
    d.localCount i k a b = Rect.edges (d.matrix n) (i*d.labels) (i*d.labels+a)
      (k*d.labels) (k*d.labels+b) := by
  rw [localCount,d.reader.box _ _ (fun u h _ => d.lookup_cell _ _ u h) ha hb,Rect.edges]
  symm
  let y := fun w => ∑ t ∈ range b, d.line w (k*d.labels+t)
  refine Eq.trans (Rank.piece _ _ hi _ y (fun u => Rank.piece _ _ hk
    (d.matrix n u) (d.line u) (fun _ => rfl))) ?_
  refine sum_congr rfl fun v hv => sum_congr rfl fun w hw => ?_
  unfold line
  rw [d.locate_code ((mem_range.mp hv).trans_le ha),d.locate_code ((mem_range.mp hw).trans_le hb)]
  rfl

end Deck

end FlatGraphs.Strips
end

/-! ## One uniform rectangle counter independent of the number of intervening types -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator
open Guard.Tree BinaryCount

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

def fullPairs (x y : ℕ) :=
  x*(y*s.t) + (x*(y/d.cells*d.quota) + y%d.cells*(x/d.cells*d.quota) +
    (d.grantPair (x/d.cells) (y/d.cells) (x%d.cells) (y%d.cells)).1)

def fullColumn (x y : ℕ) :=
  y*s.t + (y/d.cells*d.quota+(d.grantRow x (y/d.cells) (y%d.cells)).1)

lemma bulk (x y : ℕ) :
    d.fullPairs x y = ∑ i ∈ range x, ∑ k ∈ range y, d.weight i k := by
  have hm (z : ℕ) := (Nat.mod_lt z (show 0 < d.cells from Fintype.card_pos)).le
  simp only [fullPairs,weight,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  rw [d.all_gifts.pair,d.pair_grants (hm x) (hm y)]

lemma single (x y : ℕ) : d.fullColumn x y = ∑ k ∈ range y, d.weight x k := by
  simp only [fullColumn,weight,sum_add_distrib,sum_const,card_range,smul_eq_mul]
  rw [d.all_gifts.row,d.row_grants (Nat.mod_lt y (show 0 < d.cells from Fintype.card_pos)).le]

theorem summary (n : ℕ) :
    Rect.Summaries n d.labels d.weight (d.matrix n) d.fullPairs d.fullColumn d.localCount :=
  ⟨fun x y _ _ => d.bulk x y,fun x y _ _ => d.single x y,
    fun x y _ _ _ ha _ hb => d.fragments ha.le hb.le x y⟩

def pairCount := Rect.cellHead d.labels d.fullPairs d.fullColumn d.localCount

theorem head {n x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) :
    d.pairCount x y = Rect.headCount (d.matrix n) x y :=
  (d.summary n).cellHead_eq (d.rows n) hx hy

def rectangles (n : ℕ) := Rect.fromHeads n d.pairCount

theorem rectangles_eq (n a b c h : ℕ) :
    d.rectangles n a b c h = Rect.edges (d.matrix n) a b c h :=
  Rect.fromHeads_eq (fun _ _ => d.head) _ _ _ _

end Deck

end FlatGraphs.Strips
end
