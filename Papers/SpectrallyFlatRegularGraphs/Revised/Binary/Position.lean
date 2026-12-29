import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Affine
import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Whole
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Rows

/-! ## Coding the first n places in the full product order -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

abbrev cells (_ : Deck E L s e j) := Fintype.card E
abbrev labels (_ : Deck E L s e j) := Fintype.card (Letter E j)
abbrev capacity := s.T*d.cells^2*d.labels

def plane := Tape.pull d.f.split (d.f.order.join d.f.order)
def reader := d.plane.join (Tape.word j)

def superAt (i : ℕ) := (s.typeAt (i/d.cells),d.ord.read (i%d.cells))
def fromSuper (i : ℕ) (w : E) : Site s E := ((d.superAt i).1,(d.superAt i).2,w)
def siteAt (i : ℕ) := d.fromSuper (i/d.cells) (d.ord.read (i%d.cells))
def locate (i : ℕ) : Place s E j := (d.siteAt (i/d.labels),d.reader.read (i%d.labels))
def matrix (n : ℕ) : Rect.Board n := Matrix.of fun x y => d.edge (d.locate x.val) (d.locate y.val)

lemma site_code {a : ℕ} (ha : a < d.cells) (i : ℕ) :
    d.siteAt (i*d.cells+a) = d.fromSuper i (d.ord.read a) := by
  rw [siteAt,(Rank.mulPlus ha _).1,(Rank.mulPlus ha _).2]

lemma locate_code {a : ℕ} (ha : a < d.labels) (i : ℕ) :
    d.locate (i*d.labels+a) = (d.siteAt i,d.reader.read a) := by
  rw [locate,(Rank.mulPlus ha _).1,(Rank.mulPlus ha _).2]

lemma site_inj {a b : ℕ} (ha : a < s.T*d.cells^2) (hb : b < s.T*d.cells^2)
    (he : d.siteAt a = d.siteAt b) : a=b := by
  have hp : 0 < d.cells := Fintype.card_pos
  have hr : a/d.cells/d.cells < s.T := by
    rwa [Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul (Nat.mul_pos hp hp),← sq]
  have hq : b/d.cells/d.cells < s.T := by
    rwa [Nat.div_div_eq_div_mul,Nat.div_lt_iff_lt_mul (Nat.mul_pos hp hp),← sq]
  have h (x y : ℕ) (hx : d.ord.read (x%d.cells) = d.ord.read (y%d.cells)) :
      x%d.cells = y%d.cells :=
    (d.ord.no_read' (Nat.mod_lt _ hp)).symm.trans ((congrArg _ hx).trans
      (d.ord.no_read' (Nat.mod_lt _ hp)))
  refine Rank.merge (Rank.merge ?_ (h _ _ (congrArg (fun z => z.2.1) he)))
    (h _ _ (congrArg (fun z => z.2.2) he))
  have hi : s.typeAt (a/d.cells/d.cells) = s.typeAt (b/d.cells/d.cells) := congrArg Prod.fst he
  exact (s.type_bound hr).symm.trans (by rw [hi,s.type_bound hq])

lemma locate_inj {n : ℕ} (hn : n ≤ d.capacity) :
    Function.Injective (fun i : Fin n => d.locate i.val) := by
  intro a b he
  have hp : 0 < d.labels := Fintype.card_pos
  have h (x : Fin n) : x.val/d.labels < s.T*d.cells^2 :=
    (Nat.div_lt_iff_lt_mul hp).mpr (x.isLt.trans_le hn)
  refine Fin.ext (Rank.merge (d.site_inj (h a) (h b) (congrArg Prod.fst he)) ?_)
  have hl : d.reader.read (a.val%d.labels) = d.reader.read (b.val%d.labels) := congrArg Prod.snd he
  rw [← d.reader.no_read' (Nat.mod_lt a.val hp),hl,d.reader.no_read' (Nat.mod_lt b.val hp)]

end Deck

end FlatGraphs.Strips
end

/-! ## Finite slices and row sums through a partially occupied cell -/
noncomputable section
namespace FlatGraphs.Strips
open Rect Finset

namespace Rank
variable {n : ℕ}

lemma piece (a b : ℕ) (h : a+b ≤ n) (w : Fin n → ℕ) (f : ℕ → ℕ)
    (e : ∀ i, w i=f i.val) :
    ∑ i ∈ slice n a (a+b), w i = ∑ k ∈ range b, f (a+k) := by
  apply sum_bij (fun i _ => i.val-a)
  · intro i hi
    obtain ⟨hl,hr⟩ := mem_slice.mp hi
    exact mem_range.mpr (by omega)
  · intro i hi j hj he
    have := mem_slice.mp hi
    have := mem_slice.mp hj
    apply Fin.ext
    omega
  · intro k hk
    have hx := mem_range.mp hk
    exact ⟨⟨a+k,by omega⟩,mem_slice.mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left hx a⟩,
      Nat.add_sub_cancel_left _ _⟩
  intro i hi
  rw [e,Nat.add_sub_of_le (mem_slice.mp hi).1]

lemma parts {Q : ℕ} (f : ℕ → ℕ) (x : ℕ) :
    (∑ j ∈ range x, f j) =
      (∑ i ∈ range (x/Q), ∑ j ∈ range Q, f (i*Q+j)) +
      ∑ j ∈ range (x%Q), f (x/Q*Q+j) := by
  have he (y : ℕ) : (∑ j ∈ range (y*Q), f j) = ∑ i ∈ range y, ∑ j ∈ range Q, f (i*Q+j) := by
    induction y with
    | zero => simp
    | succ y ih => rw [Nat.succ_mul,sum_range_add,sum_range_succ (n:=y),ih]
  rw [← he,← sum_range_add,Summaries.chop]

lemma row_bounds {Q t : ℕ} (hQ : 0 < Q)  {f : ℕ → ℕ} {g : ℕ → ℕ}
    (he : ∀ i, ∑ j ∈ range Q, f (i*Q+j) = t+g i)
    (x : ℕ) :
    ∃ a, a ≤ t+g (x/Q) ∧
      ∑ j ∈ range x, f j = x/Q*t+(∑ i ∈ range (x/Q), g i)+a := by
  refine ⟨∑ j ∈ range (x%Q), f (x/Q*Q+j),?_,?_⟩
  · rw [← he]
    exact sum_le_sum_of_subset (range_mono (Nat.mod_lt x hQ).le)
  rw [parts (Q:=Q)]
  simp only [he,sum_add_distrib,sum_const,card_range,smul_eq_mul]

end Rank

end FlatGraphs.Strips
end

/-! ## Regular groups of activations and all complete-cell sums -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

def gifts (a b : ℕ) := if d.paid (d.siteAt a).2 (d.siteAt b).2 then 1 else 0
def weight (a b : ℕ) := s.t + d.gifts a b

lemma one (a b : ℕ) : d.gifts a b ≤ 1 := by unfold gifts;split <;> decide

lemma all_gifts : Rect.Grouped d.gifts d.cells d.quota := by
  refine ⟨fun a b => ?_,fun a i => ?_⟩
  · simp only [gifts,paid,slot_sym (d.siteAt a).2 (d.siteAt b).2]
    split_ifs <;> rfl
  refine Eq.trans (sum_congr rfl (g:=fun x =>
    if d.paid (d.siteAt a).2 ((d.superAt i).2,d.ord.read x) then 1 else 0) ?_) ?_
  · intro x hx
    rw [gifts,d.site_code (mem_range.mp hx)]
    rfl
  exact (d.ord.read_all (fun w => if d.paid (d.siteAt a).2 ((d.superAt i).2,w) then 1 else 0)).trans
    (d.one_strip _ _ _)

def line (a b : ℕ) := d.edge (d.locate a) (d.locate b)

lemma at_cell (a i : ℕ) :
    ∑ b ∈ range d.labels, d.line a (i*d.labels+b) = s.t+d.gifts (a/d.labels) i := by
  refine Eq.trans (sum_congr rfl fun b hb => ?_)
    ((d.reader.read_all (fun v => d.edge (d.locate a) (d.siteAt i,v))).trans
      (d.per_cell (d.locate a) (d.siteAt i)))
  rw [line,d.locate_code (mem_range.mp hb)]

lemma binary (n : ℕ) : Rect.Binary (d.matrix n) :=
  ⟨Matrix.IsSymm.ext (fun _ _ => d.edge_sym _ _), fun _ _ => d.simple _ _ _⟩

lemma row_prefix {n : ℕ} (a : Fin n) {x : ℕ} (hx : x ≤ n) :
    Rect.edges (d.matrix n) a (a.val+1) 0 x = ∑ k ∈ range x, d.line a k := by
  rw [Rect.row_sum]
  simpa only [zero_add] using Rank.piece 0 x (by simpa using hx : 0+x ≤ n)
    (d.matrix n a) (d.line a) (fun _ => rfl)

lemma project {n : ℕ} (a : Fin n) {z : ℕ} (hz : z ≤ n) {u : ℕ} (hu : u ≤ z) :
    ↑(Rect.edges (d.matrix n) a (a.val+1) u z) =
      (↑(∑ k ∈ range z, d.line a k):ℝ) - ↑(∑ k ∈ range u, d.line a k) := by
  rw [← d.row_prefix a hz,← d.row_prefix a (hu.trans hz),Rect.right_split _ (Nat.zero_le _) hu]
  push_cast
  ring

theorem rows (n : ℕ) : Rect.CellRows (d.matrix n) d.labels d.weight := by
  refine ⟨Fintype.card_pos,(d.binary n).symm,?_⟩
  intro a i hi
  rw [Nat.succ_mul] at hi ⊢
  rw [Rect.row_sum,Rank.piece _ _ hi (d.matrix n a) (d.line a) (fun _ => rfl),d.at_cell]
  rfl

end Deck

end FlatGraphs.Strips
end

/-! ## Identification of the full and restricted sizes on the accepted branch -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Coarse Quad Deck

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option exponentiation.threshold 9000
open scoped Matrix.Norms.L2Operator

structure Trial (E L : Type*) [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] (i : Input) where
  p : i.Pass
  d : Deck E L p.sheet i.precede (i.b-i.ell)
  share : d.quota = i.quota

namespace Trial
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {i : Input} (r : Trial E L i)

include r in
lemma base : Fintype.card E = i.S := r.d.b.card.trans r.p.actual_size
lemma cells : r.d.cells = i.S := r.base
lemma width : r.d.ord.width = i.ell := by
  apply (Nat.pow_right_injective (by decide : 2 ≤ 2))
  exact r.d.ord.card.symm.trans r.base
lemma labels : r.d.labels = i.Q := by
  unfold Deck.labels Letter
  rw [Fintype.card_prod,r.base,show Fintype.card (Word (i.b-i.ell)) = 2^(i.b-i.ell) by
    simp [Word,Bit,ZMod.card],Input.S,← pow_add,Nat.add_sub_of_le i.ell_le]
  rfl

lemma fits : i.n ≤ r.d.capacity := by
  rw [capacity,r.labels,r.cells,r.p.degree,mul_assoc i.T]
  exact i.cover

abbrev raw := r.d.matrix i.n

lemma density : r.d.average = (i.quota:ℝ)/i.S := by
  rw [average,r.share,r.base]

lemma total : ((r.p.sheet.t:ℝ)+r.d.average)/Fintype.card (Letter E (i.b-i.ell)) = i.load/i.Q := by
  rw [← r.labels,r.density]
  rfl

end Trial

end FlatGraphs.Strips
end
