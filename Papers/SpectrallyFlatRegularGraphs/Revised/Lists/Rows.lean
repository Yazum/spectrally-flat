import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Cross

/-! ## Actual table membership before translation, with fresh ordered row slots -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

namespace Sheet
variable (s : Sheet)

abbrev symbol : Row ≃ Fin 256 := byRank 4
abbrev row (x : Row) := (stream 4).no x
abbrev rowOf (k : Fin 256) : Row := symbol.symm k

def allowed (i : Piece s.m) (l : ℕ) (x : s.Axis) := l < s.slots i (s.letter x)
instance (i : Piece s.m) (l : ℕ) (x : s.Axis) : Decidable (s.allowed i l x) := by
  unfold allowed;infer_instance

def firstTest (i : Piece s.m) (l k : ℕ) (z : s.Column) : Bool :=
  decide ((slot (s.firstRate.schedule l i) z.1).val = k ∧ z.2.1 = 0 ∧
    s.allowed i l z.2.2.1.1)

def secondTest (i : Piece s.m) (l k : ℕ) (z : s.Column) : Bool :=
  decide (z.1 = 0 ∧ (slot (s.secondRate.schedule l i) z.2.1).val = k)

def test (i : Piece s.m) (r : ℕ) (z : s.Column) : Bool :=
  let l := r/s.stride
  let k := r%s.stride
  if l < s.f+2 then s.firstTest i l k z else
  if l < s.f+2+s.g then s.secondTest i (l-(s.f+2)) k z else false

def trim (i : Piece s.m) (r : ℕ) (z : s.Column) : Bool :=
  if r=s.rows then decide (s.columns.no z < s.v/4) else s.test i r z

def original (i : Piece s.m) (r : ℕ) (z : s.Column) (b : Point 1) : Bool :=
  if r=s.rows then decide (s.columns.no z*4+(plane.no b) < s.v) else s.test i r z

lemma stride_pos : 0 < s.stride := by unfold stride;split <;> decide

lemma stride_val : s.stride = 1 ∨ s.stride = 3 := by unfold stride;split <;> simp

lemma blank (i : Piece s.m) {r : ℕ} (hr : s.rows ≤ r) (z : s.Column) :
    s.test i r z = false := by
  have ht := (Nat.le_div_iff_mul_le s.stride_pos).mpr
    (show (s.f+2+s.g)*s.stride ≤ r from hr)
  simp [test,not_lt.mpr ht,show ¬r/s.stride<s.f+2 by omega]

lemma in_first (i : Piece s.m) {l k : ℕ} (hl : l < s.f+2) (hk : k < s.stride) :
    s.test i (l*s.stride+k) = s.firstTest i l k := by
  funext z
  rw [test,add_comm (l*s.stride),Nat.add_mul_div_right _ _ s.stride_pos,
    Nat.add_mul_mod_self_right,Nat.div_eq_of_lt hk,Nat.mod_eq_of_lt hk,zero_add]
  simp [hl]

lemma in_second (i : Piece s.m) {l k : ℕ} (hl : l < s.g) (hk : k < s.stride) :
    s.test i ((s.f+2+l)*s.stride+k) = s.secondTest i l k := by
  funext z
  rw [test,add_comm ((s.f+2+l)*s.stride),Nat.add_mul_div_right _ _ s.stride_pos,
    Nat.add_mul_mod_self_right,Nat.div_eq_of_lt hk,Nat.mod_eq_of_lt hk,zero_add]
  rw [if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]

lemma occupied (r : Strip.Rate s.m s.h) (l : ℕ) (i : Piece s.m) (x : Point s.h) :
    (slot (r.schedule l i) x).val < s.stride := by
  rw [stride]
  split
  · next hz =>
    have hn : r.need ≤ l := by simp [Strip.Rate.need,hz]
    rw [r.after hn,slot];decide
  exact (slot _ _).isLt

lemma for_rows {A : Type*} [AddCommMonoid A] (f : ℕ → A) :
    (∑ x : Row, f (row x)) = ∑ r ∈ range 256, f r := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv symbol _ _ (fun _ => rfl)

lemma linear_scan {A : Type*} [AddCommMonoid A] (f : ℕ → A) (d n : ℕ) :
    ∑ r ∈ range (n*d), f r = ∑ l ∈ range n, ∑ k ∈ range d, f (l*d+k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

end Sheet

end FlatGraphs.Strips
end

/-! ## The active slots are contiguous and the reserved row is separate -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

namespace Sheet
variable (s : Sheet)

variable {A : Type*} [AddCommMonoid A]

theorem layers (i : Piece s.m) (F : (s.Column → Bool) → A) :
    ∑ r ∈ range s.rows, F (s.test i r) =
      (∑ l ∈ range (s.f+2), ∑ k ∈ range s.stride, F (s.firstTest i l k)) +
      ∑ l ∈ range s.g, ∑ k ∈ range s.stride, F (s.secondTest i l k) := by
  rw [rows,linear_scan,sum_range_add]
  congr 1
  · refine sum_congr rfl fun l hl => sum_congr rfl fun k hk => ?_
    rw [s.in_first i (mem_range.mp hl) (mem_range.mp hk)]
  refine sum_congr rfl fun l hl => sum_congr rfl fun k hk => ?_
  rw [s.in_second i (mem_range.mp hl) (mem_range.mp hk)]

lemma first_count (i : Piece s.m) (l : ℕ) :
    (∑ k ∈ range s.stride, ∑ z, if s.firstTest i l k z then (1:ℕ) else 0) =
      ∑ z : s.Column, if z.2.1 = 0 ∧ s.allowed i l z.2.2.1.1 then 1 else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : z.2.1 = 0 ∧ s.allowed i l z.2.2.1.1
  · simp [firstTest,he.1,he.2,s.occupied]
  simp only [firstTest,decide_eq_true_eq,he,and_false,if_false,sum_const_zero]

lemma second_count (i : Piece s.m) (l : ℕ) :
    (∑ k ∈ range s.stride, ∑ z, if s.secondTest i l k z then (1:ℕ) else 0) =
      ∑ z : s.Column, if z.1 = 0 then 1 else 0 := by
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : z.1 = 0 <;> simp [secondTest,he,s.occupied]

lemma countBelow {t n : ℕ} (hn : t ≤ n) :
    ∑ i ∈ range n, (if i < t then (1:ℕ) else 0) = t := by
  have he : (range n).filter (fun i => i<t) = range t := by
    ext x; simp only [mem_filter,mem_range]; omega
  rw [← sum_filter,he,sum_const,card_range,smul_eq_mul,mul_one]

namespace Valid
variable {s} (v : s.Valid)
include v

theorem active (i : Piece s.m) (F : (s.Column → Bool) → A) (hn : F (fun _ => false) = 0) :
    (∑ x : Row, F (s.test i (row x))) =
      ∑ r ∈ range s.rows, F (s.test i r) := by
  rw [for_rows (fun r => F (s.test i r))]
  apply Eq.symm
  refine sum_subset (range_mono v.row_limit.le) fun r _ hr => ?_
  rw [show s.test i r = fun _ => false from funext (s.blank i
    (le_of_not_gt (fun h => hr (mem_range.mpr h)))),hn]

theorem slot_total (i : Piece s.m) (z : s.Column) :
    (∑ l ∈ range (s.f+2),
      if z.2.1 = 0 ∧ s.allowed i l z.2.2.1.1 then 1 else 0) =
      if z.2.1 = 0 then s.slots i (s.letter z.2.2.1.1) else 0 := by
  by_cases ht : z.2.1 = 0
  · simp only [ht,true_and,if_true,allowed]
    exact countBelow (Carry.count_bounds _ _ _ _ s.D_pos v.full_count).2
  simp [ht]

theorem total_x (i : Piece s.m) :
    ∑ x : s.Axis, s.slots i (s.letter x) = s.a := by
  rw [← Carry.table_size s.a _ i s.D_pos v.full_count,← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv s.axisOrder _ _ (fun _ => rfl)

end Valid

end Sheet

end FlatGraphs.Strips
end

/-! ## Exact cardinality in rows preceding the final one, for every slope table -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

namespace Sheet
variable (s : Sheet)

lemma row_two :
    (∑ z : s.Column, if z.1 = 0 then (1:ℕ) else 0)*4 = s.cap := by
  have he : (∑ z : s.Column, if z.1 = 0 then (1:ℕ) else 0) =
      Fintype.card (Point s.h × s.XY × s.Rear) := by
    rw [Fintype.sum_prod_type,sum_eq_single (0:Point s.h)]
    · simp
    · intro x _ hx;simp [hx]
    simp
  have hb : s.rear = 4^(s.b-1)*4 := by rw [← pow_succ,Nat.sub_add_cancel s.hb];rfl
  rw [he,Fintype.card_prod, total_card,Fintype.card_prod,total_card,total_card,
    cap,L,D₀,hb,u,show 2*s.w = s.w+s.w by omega,pow_add]
  ring

namespace Valid
variable {s} (v : s.Valid)
include v

lemma row_one (i : Piece s.m) :
    (∑ z : s.Column, if z.2.1 = 0 then s.slots i (s.letter z.2.2.1.1) else 0)*4 =
      s.a*s.piece := by
  have he : ∑ z : Point s.h × s.XY × s.Rear,
      (if z.1 = 0 then s.slots i (s.letter z.2.1.1) else 0) =
        s.a * Fintype.card s.Axis * Fintype.card s.Rear := by
    rw [Fintype.sum_prod_type,sum_eq_single (0:Point s.h)]
    · simp only [if_true]
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
      simp only [sum_const,card_univ,smul_eq_mul]
      rw [← Finset.mul_sum,← Finset.mul_sum,v.total_x]
      ring
    · intro y _ hy; simp [hy]
    simp
  have hb : s.rear = 4^(s.b-1)*4 := by rw [← pow_succ,Nat.sub_add_cancel s.hb];rfl
  rw [Fintype.sum_prod_type]
  simp only [he,sum_const,card_univ,smul_eq_mul]
  rw [total_card,s.area_xy,total_card,piece,u,hb]
  ring

theorem core_amount (i : Piece s.m) :
    (∑ x : Row, ∑ z, if s.test i (row x) z then (1:ℕ) else 0)*4 =
       s.a*s.piece + s.g*s.cap := by
  let cnt := fun T : s.Column → Bool => ∑ z, if T z then (1:ℕ) else 0
  change (∑ x : Row, cnt (s.test i (row x)))*4 = _
  rw [v.active i cnt (by simp [cnt]),s.layers]
  simp only [cnt,s.first_count,s.second_count,sum_const,card_range,smul_eq_mul]
  rw [sum_comm,add_mul,mul_assoc s.g,s.row_two]
  simp only [v.slot_total,v.row_one]

end Valid

end Sheet

end FlatGraphs.Strips
end

/-! ## The actual next point and the temporary omission of fewer than four positions -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

namespace Sheet
variable (s : Sheet)

abbrev FullCol := s.Column × Point 1
def wholeOrder := s.columns.join plane

lemma terminal_width : s.wholeOrder.width = 2 + s.columns.width := rfl
lemma total_width : 2^s.wholeOrder.width = 2^s.columns.width * 4 := by
  rw [s.terminal_width,pow_add,mul_comm];rfl
lemma whole_number (z : s.Column) (b : Point 1) :
    s.wholeOrder.no (z,b) = s.columns.no z*4+plane.no b := Tape.no_join _ _ _ _

def nextCol := s.wholeOrder.read s.v

lemma at_next : s.wholeOrder.no s.nextCol = s.v :=
  s.wholeOrder.no_read (by rw [s.total_width]; exact s.fits)

lemma blank_at (i : Piece s.m) :
    s.original i s.rows s.nextCol.1 s.nextCol.2 = false := by
  rw [original,if_pos rfl,← s.whole_number,Prod.mk.eta,s.at_next]
  simp

lemma keeps (i : Piece s.m) (r : ℕ) (z : s.Column) (b : Point 1)
    (ht : s.trim i r z) : s.original i r z b := by
  by_cases he : r=s.rows
  · rw [trim,if_pos he,decide_eq_true_eq] at ht
    rw [original,if_pos he,decide_eq_true_eq]
    have hb : plane.no b < 4 := plane.number _
    omega
  simpa only [original,trim,if_neg he] using ht

lemma at_last (i : Piece s.m) (x : Row) (z : s.Column) (b : Point 1) :
    s.original i (row x) z b ↔
      s.test i (row x) z ∨ row x = s.rows ∧ s.wholeOrder.no (z,b) < s.v := by
  rw [s.whole_number,original]
  by_cases ht : row x=s.rows
  · simp [ht,s.blank i le_rfl]
  simp [ht]

lemma retained (i : Piece s.m) (x : Row) (z : s.Column) :
    s.trim i (row x) z ↔ s.test i (row x) z ∨
      row x = s.rows ∧ s.columns.no z < s.v/4 := by
  rw [trim]
  by_cases ht : row x=s.rows
  · simp [ht,s.blank i le_rfl]
  simp [ht]

lemma beyond (i : Piece s.m) (x : Row) (z : s.Column) (b : Point 1) :
    (s.original i (row x) z b ∧ ¬s.trim i (row x) z) ↔
      row x = s.rows ∧ s.v/4*4 ≤ s.wholeOrder.no (z,b) ∧ s.wholeOrder.no (z,b) < s.v := by
  by_cases he : row x=s.rows
  · have hb : plane.no b < 4 := plane.number _
    simp only [original,trim,he,if_true,decide_eq_true_eq,s.whole_number,true_and]
    omega
  simp [original,trim,he]

lemma tail_bound : s.v/4 < 4^s.endDepth := by
  rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4),← s.tail_area]
  exact s.small

lemma division : s.t%4 = s.v%4 := s.mod_four.symm

lemma tail_sum (ν : s.Column) :
    |2*s.columns.pfx (s.colSign ν) (s.v/4)| ≤ 3*Real.sqrt s.piece := by
  have he : Real.sqrt s.piece = 2*2^s.endDepth := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),s.tail_area,mul_pow,← pow_mul,mul_comm s.endDepth,
      pow_mul (2:ℝ) 2]
    push_cast
    ring
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),he]
  linarith only [(s.col_bound ν).first_abs s.end_le s.tail_bound]

end Sheet

end FlatGraphs.Strips
end

/-! ## Counting all real list positions, including each one omitted in the estimate -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

namespace Sheet
variable (s : Sheet)

namespace Valid
variable {s} (v : s.Valid)
include v

def lastRow := rowOf ⟨s.rows,v.row_limit⟩

lemma last_no : row v.lastRow = s.rows :=
  congrArg Fin.val (symbol.apply_symm_apply ⟨s.rows,v.row_limit⟩)

lemma last_iff (x : Row) : row x = s.rows ↔ x = v.lastRow :=
  ⟨fun e => (stream 4).injective (e.trans v.last_no.symm),
    fun e => (congrArg row e).trans v.last_no⟩

theorem actual (i : Piece s.m) :
    ∑ x : Row, ∑ c : s.FullCol,
      (if s.original i (row x) c.1 c.2 then (1:ℕ) else 0) = s.t := by
  have hx (x : Row) : (∑ c : s.FullCol,
      if s.original i (row x) c.1 c.2 then (1:ℕ) else 0) =
      (∑ z, if s.test i (row x) z then (1:ℕ) else 0)*4 + if x=v.lastRow then s.v else 0 := by
    by_cases he : row x = s.rows
    · rw [if_pos ((v.last_iff x).mp he),he]
      have ht := pfx_size s.wholeOrder s.v
        (by rw [s.total_width];exact s.fits.le)
      simp only [s.blank i le_rfl,Bool.false_eq_true,if_false,sum_const_zero,zero_mul,
        zero_add,original,if_true,decide_eq_true_eq,← s.whole_number,Prod.mk.eta]
      exact ht
    · rw [if_neg (mt (v.last_iff x).mpr he),add_zero,Fintype.sum_prod_type]
      simp only [original,if_neg he,sum_const,card_univ,total_card,smul_eq_mul,pow_one,
        Finset.sum_mul,mul_comm 4]
  simp_rw [hx]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,v.core_amount,sum_ite_eq',if_pos (mem_univ _)]
  exact s.account

theorem cut_count (i : Piece s.m) :
    ∑ x : Row, ∑ c : s.FullCol,
      (if s.original i (row x) c.1 c.2 ∧ ¬s.trim i (row x) c.1
        then (1:ℕ) else 0) = s.t%4 := by
  have ht : ∀ c : s.FullCol, (if s.v/4*4 ≤ s.wholeOrder.no c ∧ s.wholeOrder.no c < s.v
      then 1 else 0) + (if s.wholeOrder.no c < s.v/4*4 then 1 else 0) =
      (if s.wholeOrder.no c < s.v then (1:ℕ) else 0) := by
    intro c; split_ifs <;> omega
  have hu : s.v ≤ 2^s.wholeOrder.width := by rw [s.total_width];exact s.fits.le
  have hsum := sum_congr (s₁ := univ) rfl (fun c _ => ht c)
  rw [Finset.sum_add_distrib,pfx_size _ _ ((Nat.div_mul_le_self _ _).trans hu),
    pfx_size _ _ hu] at hsum
  rw [sum_comm]
  have hx (c : s.FullCol) :
      (∑ x : Row, if s.original i (row x) c.1 c.2 ∧ ¬s.trim i (row x) c.1 then (1:ℕ) else 0) =
        if s.v/4*4 ≤ s.wholeOrder.no c ∧ s.wholeOrder.no c < s.v then 1 else 0 := by
    rw [sum_eq_single v.lastRow]
    · have he := s.beyond i v.lastRow c.1 c.2
      simp only [v.last_no,true_and,Prod.mk.eta] at he
      rw [v.last_no]
      exact if_congr he rfl rfl
    · intro x _ hx
      exact if_neg (fun ht => hx ((v.last_iff _).mp ((s.beyond i x c.1 c.2).mp ht).1))
    simp
  simp_rw [hx]
  rw [s.division,Nat.mod_eq_sub_div_mul]
  omega

end Valid

end Sheet

end FlatGraphs.Strips
end
