import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Amplitudes

/-! ## Affine tests for zero axes and for a specified first one -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Guard Guard.Tree Finset BinaryCount

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192

namespace Strip
variable {h : ℕ}

def readAt (j : Fin h) (b : Bit) : Guard.Tree (Word h) :=
  (equal Tape.bit b).along (fun x : Word h => x j) (by intro x y;exact add_zero _)

def headWord (j : Fin h) (x : Word h) : Word h := fun i => if i<j then x i else 0

lemma head_aff (j : Fin h) : Affine (headWord j) := by
  intro x y
  funext i
  by_cases h : i<j <;> simp [headWord,h]

def starts (j : Fin h) :=
  ((equal (Tape.word h) 0).along (headWord j) (head_aff _)).meet (readAt j 1)

lemma starts_iff (j : Fin h) (x : Word h) :
    (starts j).check x ↔ source x j := by
  have he : headWord j x = 0 ↔ first x j.val := by
    constructor
    · intro hx i hij
      have ht : i < j := hij
      simpa [headWord,ht] using congrFun hx i
    intro hx
    funext i
    by_cases hi : i < j
    · simp [headWord,hi,hx i hi]
    simp [headWord,hi]
  simp only [starts,check,Bool.and_eq_true,check_along,equal_ok,he,source,readAt]

def verticalTest : Guard.Tree (Point h) :=
  (equal (Tape.word h) 0).left.meet (equal (Tape.word h) 0).flip.right

def zeroTest : Guard.Tree (Point h) :=
  (equal (Tape.word h) 0).left.meet (equal (Tape.word h) 0).right

@[simp] lemma v_test (x : Point h) : verticalTest.check x ↔ vertical x := by
  simp [verticalTest,vertical,check,left,right,← Bool.not_eq_true]

@[simp] lemma z_test (x : Point h) : zeroTest.check x ↔ x=0 := by
  simp [zeroTest,check,left,right,Prod.ext_iff]

lemma starts_work (j : Fin h) : (starts j).Fits h 2 :=
  ((point_size (Tape.word h) 0).along _ _).combine
    (((point_size Tape.bit 1).along _ _).relax (show 1 ≤ h from Nat.pos_of_ne_zero (by
      intro he;have := j.isLt;omega)) le_rfl)
end Strip

end FlatGraphs.Strips
end

/-! ## The exact ordered partition in each of the three strip rules -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Guard Guard.Tree Finset BinaryCount

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192

namespace Strip
variable {h : ℕ}

def slotCode (k : ℕ) : Shape h → Guard.Tree (Point h)
  | .free => constantTest (0=k)
  | .origin => zeroTest.branch (constantTest (0=k)) (constantTest (1=k))
  | .axis => verticalTest.branch (constantTest (0=k)) (constantTest (1=k))
  | .split j => (starts j).left.branch
      ((readAt j 0).right.branch (constantTest (0=k)) (constantTest (1=k)))
      (constantTest (2=k))

lemma slot_correct (a : Shape h) (k : ℕ) (p : Point h) :
    (slotCode k a).check p ↔ (slot a p).val = k := by
  cases a with
  | split j =>
    simp only [slotCode,check_branch,left,right,check_along,starts_iff,readAt,equal_ok,slot]
    split_ifs <;> simp [check_const]
  | free => exact check_const _ _
  | origin =>
    simp only [slotCode,check_branch,z_test,slot]
    split <;> exact check_const _ _
  | axis =>
    simp only [slotCode,check_branch,v_test,slot]
    split <;> exact check_const _ _

lemma slot_fits (a : Shape h) (k : ℕ) : (slotCode k a).Fits h 14 := by
  have hu : (equal (Tape.word h) 0).Fits h 1 := point_size _ _
  have hz : (zeroTest (h:=h)).Fits h 2 := hu.left.combine hu.right
  have hv : (verticalTest (h:=h)).Fits h 3 := hu.left.combine hu.neg.right
  have hf (b : ℕ) : (constantTest (X:=Point h) (b=k)).Fits h 0 := constant _
  cases a with
  | free => exact constant _
  | origin => exact (hz.branch (hf 0) (hf 1)).relax le_rfl (by decide)
  | axis => exact (hv.branch (hf 0) (hf 1)).relax le_rfl (by decide)
  | split j =>
    have h' : (readAt j 0).Fits h 1 :=
      ((point_size Tape.bit 0).along _ _).relax (by
        change 1 ≤ h;have := j.isLt;omega) le_rfl
    exact (starts_work j).left.branch (h'.right.branch (hf 0) (hf 1)) (hf 2)

end Strip

end FlatGraphs.Strips
end

/-! ## Compiling the two cut points without traversing the axis -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Guard Guard.Tree Finset BinaryCount

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192

namespace Sheet
open Chain Carry
variable (s : Sheet) (i : Piece s.m)

def keepHits (l k δ x y : ℕ) : Guard.Tree s.Axis :=
  constantTest (l < ((step s.a s.D₀ k δ : ℤ)+x-δ*y).toNat)

def carryCode (l k δ : ℕ) : Guard.Tree s.Axis :=
  let a := before (Tape.word (2*s.w)) (residue s.a s.D₀ (δ*k+1))
  let b := before (Tape.word (2*s.w)) (residue s.a s.D₀ k)
  let z := fun x => b.branch (s.keepHits l k δ x 1) (s.keepHits l k δ x 0)
  a.branch (z 1) (z 0)

def useLayer (l : ℕ) := s.carryCode l (prev s.m i.bit i.copy) (ratio i.copy)

lemma carry_test (l k δ : ℕ) (x : s.Axis) :
    (s.carryCode l k δ).check x ↔ l < (Carry.val s.a s.D₀ k δ (s.letter x)).toNat := by
  simp only [carryCode,check_branch,before_ok,keepHits,Carry.val,letter,hit]
  split_ifs <;> simp [check_const]

lemma use_ok (l : ℕ) (x : s.Axis) : (s.useLayer i l).check x ↔ s.allowed i l x :=
  s.carry_test _ _ _ _

lemma use_fits (l : ℕ) : (s.useLayer i l).Fits (2*s.w) 18 := by
  have hp (b : ℕ) : (before (Tape.word (2*s.w)) b).Fits (2*s.w) 1 := prefix_size _ _
  have hc (k δ x y : ℕ) : (s.keepHits l k δ x y).Fits (2*s.w) 0 := constant _
  exact (hp _).branch ((hp _).branch (hc _ _ _ _) (hc _ _ _ _))
    ((hp _).branch (hc _ _ _ _) (hc _ _ _ _))

end Sheet

end FlatGraphs.Strips
end

/-! ## An affine query for each of the actual column rules -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Guard Guard.Tree Finset BinaryCount Strip Chain

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192

namespace Sheet
variable (s : Sheet) (i : Piece s.m)

def firstRule (l k : ℕ) : Guard.Tree s.Column :=
  let a : Guard.Tree s.Column := (slotCode k (s.firstRate.schedule l i)).left
  let b : Guard.Tree s.Column := (equal (stream s.h) 0).left.right
  let c : Guard.Tree s.Column := (s.useLayer i l).left.left.right.right
  a.meet (b.meet c)

def secondRule (l k : ℕ) : Guard.Tree s.Column :=
  (equal (stream s.h) 0).left.meet (slotCode k (s.secondRate.schedule l i)).left.right

def columnRule (r : ℕ) : Guard.Tree s.Column :=
  let l := r/s.stride
  let k := r%s.stride
  if l < s.f+2 then s.firstRule i l k else
    if l < s.f+2+s.g then s.secondRule i (l-(s.f+2)) k else fixed false

lemma first_rule (l k : ℕ) (x : s.Column) :
    (s.firstRule i l k).check x = s.firstTest i l k x := by
  apply Bool.eq_iff_iff.mpr
  simp only [firstRule,firstTest,Guard.Tree.left,Guard.Tree.right,check,Bool.and_eq_true,decide_eq_true_eq,
    check_along,slot_correct,equal_ok,s.use_ok]

lemma second_rule (l k : ℕ) (x : s.Column) :
    (s.secondRule i l k).check x = s.secondTest i l k x := by
  apply Bool.eq_iff_iff.mpr
  simp only [secondRule,secondTest,Guard.Tree.left,Guard.Tree.right,check,Bool.and_eq_true,decide_eq_true_eq,
    check_along,slot_correct,equal_ok]

lemma column_rule (r : ℕ) (x : s.Column) :
    (s.columnRule i r).check x = s.test i r x := by
  dsimp only [columnRule,test]
  split_ifs
  · exact s.first_rule _ _ _ _
  · exact s.second_rule _ _ _ _
  rfl

lemma column_fits (r : ℕ) : (s.columnRule i r).Fits s.columns.width 33 := by
  have ha : s.h ≤ s.columns.width := by rw [s.col_width,colDepth];omega
  have hb : 2*s.w ≤ s.columns.width := by rw [s.col_width,colDepth];omega
  have hc : (stream s.h).width ≤ s.columns.width := by rw [stream_width,s.col_width,colDepth];omega
  have he := (point_size (stream s.h) 0).relax hc le_rfl
  have ht (k : ℕ) (a : Shape s.h) := (slot_fits a k).relax ha le_rfl
  dsimp only [columnRule]
  split_ifs
  · exact (ht _ _).left.combine (he.left.right.combine
      ((s.use_fits i _).relax hb le_rfl).left.left.right.right)
  · exact (he.left.combine (ht _ _).left.right).relax le_rfl (by decide)
  exact constant _

end Sheet

end FlatGraphs.Strips
end

/-! ## A final-row prefix can end inside a terminal plane -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Guard Guard.Tree Finset BinaryCount Strip Chain

set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192

namespace Sheet
variable (s : Sheet) (i : Piece s.m)

variable (e : ℕ)

def endStream := s.columns.join plane

def back (x : s.Space e) := (x.1.2.2,x.2)

lemma back_aff : Affine (s.back e) := by intro x y; exact add_zero _

def rowRule (r : ℕ) : Guard.Tree (s.Space e) :=
  if r=s.rows then (before s.endStream s.v).along (s.back e) (s.back_aff e)
  else (s.columnRule i r).right.right.left

lemma row_correct (r : ℕ) (x : s.Space e) :
    (s.rowRule i e r).check x = s.original i r x.1.2.2 x.2 := by
  rw [rowRule,original]
  split
  · apply Bool.eq_iff_iff.mpr
    rw [check_along,before_ok,decide_eq_true_eq,endStream,back,Tape.no_join]
    rfl
  simp only [Guard.Tree.left,Guard.Tree.right,check_along,column_rule]

lemma stream_widths :
    s.endStream.width ≤ (s.order e).width ∧
    (stream e).width ≤ (s.order e).width ∧ (stream 4).width ≤ (s.order e).width := by
  change 2+s.columns.width ≤ 2+(s.alt e).width ∧
    (stream e).width ≤ 2+(s.alt e).width ∧ (stream 4).width ≤ 2+(s.alt e).width
  rw [s.alt_width,s.col_width,stream_width,stream_width,depth]
  omega

lemma row_fits (r : ℕ) : (s.rowRule i e r).Fits (s.order e).width 33 := by
  rw [rowRule]
  have h := (s.stream_widths e).1
  split
  · exact ((prefix_size s.endStream s.v).along _ _).relax h (by decide)
  have hc : s.columns.width ≤ s.endStream.width := Nat.le_add_left _ _
  exact (s.column_fits i r).right.right.left.relax (hc.trans h) le_rfl

def dispatch (z : Row) : Guard.Tree (s.Space e) :=
  (equal (stream e) 0).left.left.meet
    ((equal (stream 4) z).left.right.left.meet (s.rowRule i e (row z)))

lemma dispatch_iff (z : Row) (x : s.Space e) :
    (s.dispatch i e z).check x ↔
      x.1.1=0 ∧ x.1.2.1=z ∧ s.original i (row z) x.1.2.2 x.2 := by
  simp only [dispatch,Guard.Tree.left,Guard.Tree.right,check,check_along,Bool.and_eq_true,equal_ok,row_correct]

lemma dispatch_fits (z : Row) :
    (s.dispatch i e z).Fits (s.order e).width 35 := by
  obtain ⟨_,ha,hb⟩ := s.stream_widths e
  exact ((point_size (stream e) 0).relax ha le_rfl).left.left.combine
    (((point_size (stream 4) z).relax hb le_rfl).left.right.left.combine (s.row_fits i e (row z)))

end Sheet

end FlatGraphs.Strips
end
