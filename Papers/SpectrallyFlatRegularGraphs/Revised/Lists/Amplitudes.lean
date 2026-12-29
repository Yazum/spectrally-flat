import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Rows
import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Functionals

/-! ## Full slope order, common weights, the working suffix and the actual center -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

namespace Sheet
variable (s : Sheet)

abbrev Alt (e : ℕ) := Point e × Row × s.Column
abbrev Space (e : ℕ) := s.Alt e × Point 1
abbrev Key (m : ℕ) := Option (Piece m × Fin 256)
def untwisted (e : ℕ) : Resolution (s.Alt e) :=
  (Resolution.block e).tensor ((Resolution.block 4).tensor
    ((Resolution.block s.h).tensor ((Resolution.block s.h).tensor
      ((Resolution.block (2*s.w)).tensor (Resolution.block (s.b-1))))))

variable (e : ℕ)
def depth := e+(4+s.colDepth)
def order : Tape (s.Space e) := (s.alt e).join plane
def size := 4^e*s.S

lemma wave_alt (f x : s.Alt e) : (s.untwisted e).wave f x =
    amp f.1 x.1 * (amp f.2.1 x.2.1 * s.colSign f.2.2 x.2.2) := rfl

theorem all_prefix (f : s.Alt e) :
    (s.alt e).Bounded ((s.untwisted e).wave f) (s.depth e) :=
  (stream_ok f.1).prod ((stream_ok f.2.1).prod (s.col_bound f.2.2))

lemma alt_width : (s.alt e).width = 2*s.depth e := (s.all_prefix e 0).digits
lemma alt_power : 2^(s.alt e).width = 4^s.depth e := (s.all_prefix e 0).length

lemma total : 4^s.depth e * 4 = s.size e := by
  rw [depth,pow_add,pow_add,mul_assoc,mul_assoc,s.col_area,size,S]
  ring

lemma full_power : 2^(s.order e).width = s.size e := by
  change 2^(2+(s.alt e).width) = _
  rw [pow_add,mul_comm,s.alt_power]
  exact s.total e

theorem cardinal : Fintype.card (s.Space e) = s.size e :=
  (s.order e).card.trans (s.full_power e)

lemma posSize : 0 < s.size e := Nat.mul_pos (pow_pos (by decide) _) s.S_pos
lemma after : s.S ≤ s.size e := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)

abbrev trueP := (s.t:ℝ)/(s.size e)

def short (k : Key s.m) (z : s.Alt e) : Bool :=
  match k with
  | none => decide ((s.alt e).no z < s.t/4)
  | some (i,σ) => decide (z.1=0) && s.trim i (row (z.2.1+rowOf σ)) z.2.2

def chosen (k : Key s.m) (z : s.Space e) : Bool :=
  match k with
  | none => decide ((s.order e).no z < s.t)
  | some (i,σ) => decide (z.1.1=0) && s.original i (row (z.1.2.1+rowOf σ)) z.1.2.2 z.2

def miss (k : Key s.m) (z : s.Space e) := s.chosen e k z && !(s.short e k z.1)

def shift (σ : Fin 256) (z : s.Space e) : s.Space e :=
  ((z.1.1,z.1.2.1+rowOf σ,z.1.2.2),z.2)

lemma involution (σ : Fin 256) : Function.Involutive (s.shift e σ) := by
  intro z
  simp [shift,add_assoc,Twisted.twice]

lemma number_order (z : s.Space e) :
    (s.order e).no z = (s.alt e).no z.1 * 4 + plane.no z.2 :=
  Tape.no_join _ _ _ _

lemma takes (k : Key s.m) (z : s.Space e) (hz : s.short e k z.1) :
    s.chosen e k z := by
  rcases k with _|⟨i,σ⟩
  · simp only [short,decide_eq_true_eq] at hz
    simp only [chosen,decide_eq_true_eq,s.number_order]
    have : plane.no z.2 < 4 := plane.number _
    omega
  simp only [short,Bool.and_eq_true,decide_eq_true_eq] at hz
  simp only [chosen,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hz.1,s.keeps _ _ _ _ hz.2⟩

end Sheet

end FlatGraphs.Strips
end

/-! ## Evaluating each of the actual rows at a strip frequency -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

namespace Sheet
variable (s : Sheet)

def value (ν : s.Column) (F : s.Column → Bool) : ℝ :=
  2 * ∑ z, if F z then s.colSign ν z else 0

def center (ν : s.Column) :=
  s.p * s.scaleL ν * whole ν.1 * whole ν.2.1

def delta (ν : s.Column) (F : s.Column → Bool) :=
  s.value ν F ^ 2 - 2 * s.center ν * s.value ν F

def wave {h : ℕ} (y : Point h) (r : Shape h) (k : ℕ) :=
  ∑ z, if (slot r z).val = k then amp y z else 0

lemma wave_fin {h : ℕ} (y : Point h) (r : Shape h) (k : Fin 3) :
    wave y r k.val = part y r k := by simp [wave,Strip.part,Fin.val_inj]

lemma zero_delta (ν : s.Column) : s.delta ν (fun _ => false) = 0 := by
  simp [delta,value]

lemma full (ν : s.Column) :
    2*(∑ z, s.colSign ν z) = s.scaleL ν * whole ν.1 * whole ν.2.1 := by
  unfold colSign
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,← Finset.sum_mul,complete]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,← Finset.sum_mul,complete]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,← Finset.sum_mul,complete,scaleL]
  ring

lemma x_sum (ν : s.XY) (p : s.Axis → Prop) [DecidablePred p] :
    (∑ z : s.XY, if p z.1 then amp ν z else 0) = if p ν.2 then whole ν else 0 := by
  rw [Fintype.sum_prod_type,sum_eq_single ν.2]
  · by_cases hh : p ν.2 <;> simp [hh,in_strip]
  · intro y _ hy; by_cases hh : p y <;> simp [hh,hy,in_strip]
  simp

lemma back_sum (ν : s.Column) (p : s.Axis → Prop) [DecidablePred p] :
    (∑ z : s.XY × s.Rear, if p z.1.1 then amp ν.2.2.1 z.1 * amp ν.2.2.2 z.2 else 0) =
      (if p ν.2.2.1.2 then whole ν.2.2.1 else 0) * whole ν.2.2.2 := by
  rw [← s.x_sum _ p,← complete ν.2.2.2,Finset.sum_mul_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases hx : p x.1 <;> simp [hx]

lemma first_value (ν : s.Column) (i : Piece s.m) (l k : ℕ) :
    s.value ν (s.firstTest i l k) =
    if s.allowed i l ν.2.2.1.2 then
      s.scaleL ν * wave ν.1 (s.firstRate.schedule l i) k else 0 := by
  let p := s.allowed i l
  let r := s.firstRate.schedule l i
  have he (x : Point s.h) :
      (∑ z : Point s.h × s.XY × s.Rear, if s.firstTest i l k (x,z) then
        s.colSign ν (x,z) else 0) =
        (if (slot r x).val=k then amp ν.1 x else 0) *
        ((if p ν.2.2.1.2 then whole ν.2.2.1 else 0) * whole ν.2.2.2) := by
    rw [Fintype.sum_prod_type,sum_eq_single (0:Point s.h)]
    · rw [← s.back_sum ν p,Finset.mul_sum]
      refine sum_congr rfl fun y _ => ?_
      change (if (decide ((slot r x).val=k ∧ (0:Point s.h)=0 ∧ p y.1.1)) = true then
        amp ν.1 x * (amp ν.2.1 0 * (amp ν.2.2.1 y.1*amp ν.2.2.2 y.2)) else 0) = _
      by_cases hx : (slot r x).val=k <;> by_cases hy : p y.1.1 <;> simp [hx,hy]
    · intro y _ hy; simp [firstTest,hy]
    simp
  rw [value,Fintype.sum_prod_type]
  simp only [he,← Finset.sum_mul]
  unfold scaleL wave
  dsimp only [p,r]
  split <;> ring

end Sheet

end FlatGraphs.Strips
end

/-! ## Quantitative effect of filling the last row except for its short terminal fragment -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

namespace Sheet
variable (s : Sheet)

lemma sPos : 0 < (s.cap:ℝ) := by exact_mod_cast s.c_pos

lemma c_sq (ν : s.Column) :
    (s.center ν)^2 = s.L*s.p^2*(s.u:ℝ)^2 := by
  have h₁ := (whole_sq ν.1).trans s.sizeH.symm
  have h₂ := (whole_sq ν.2.1).trans s.sizeH.symm
  simp only [center,mul_pow]
  simp only [sq,s.scaleL_sq ν,h₁,h₂]
  ring

lemma piece_scale : Real.sqrt s.piece*(2:ℝ)^s.w = Real.sqrt s.cap := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),← pow_mul,
    mul_comm s.w,pow_mul,← s.cap_eq,D₀]
  push_cast
  norm_num

def insertTail (ν : s.Column) :=
  2*s.columns.pfx (s.colSign ν) (s.v/4)

def cost (ν : s.Column) := s.insertTail ν ^ 2 - 2*s.center ν*s.insertTail ν

namespace Valid
variable {s} (v : s.Valid)
include v

lemma center_le (ν : s.Column) : |s.center ν| ≤ Real.sqrt s.cap := by
  rw [Real.le_sqrt (abs_nonneg _) (Nat.cast_nonneg _), sq_abs,s.c_sq]
  have ht : s.p*s.u ≤ 1/2 := by linarith [v.max_A,s.scale]
  have hr : 1 ≤ (s.u:ℝ) := by exact_mod_cast s.u_pos
  have he : s.p^2*(s.u:ℝ)^2 ≤ (s.u:ℝ) := by
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg s.p_nonneg (by positivity)) ht 2).trans
      (by linarith)
  change _ ≤ ((s.u*s.L:ℕ):ℝ)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) s.L)]

lemma tail_loss (ν : s.Column) : s.cost ν * (2:ℝ)^s.w ≤ 15*s.cap := by
  let x := s.insertTail ν
  let r := Real.sqrt s.cap
  have hx : |x| * (2:ℝ)^s.w ≤ 3*r := by
    have hh := mul_le_mul_of_nonneg_right (s.tail_sum ν) (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) s.w)
    rwa [mul_assoc 3,s.piece_scale] at hh
  have ha : |x| ≤ 3*r := le_trans (le_mul_of_one_le_right (abs_nonneg x)
    (Strip.pow_le _)) hx
  have he := v.center_le ν
  have hr : r*r = s.cap := Real.mul_self_sqrt (by positivity)
  have ht : |s.center ν*x| * (2:ℝ)^s.w ≤ r*(3*r) := by
    rw [abs_mul,mul_assoc]
    exact mul_le_mul he hx (by positivity) (by unfold r; positivity)
  have hb : x^2*(2:ℝ)^s.w ≤ 3*r*(3*r) := by
    rw [← sq_abs,sq,mul_assoc]
    exact mul_le_mul ha hx (by positivity) (by unfold r; positivity)
  have hn := (abs_le.mp (show |s.center ν*x*(2:ℝ)^s.w| ≤ r*(3*r) by
    rwa [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (2:ℝ)^s.w)])).1
  change (x^2-2*s.center ν*x)*(2:ℝ)^s.w ≤ _
  linarith only [ht,hb,hr,hn]

end Valid

end Sheet

end FlatGraphs.Strips
end

/-! ## Evaluating the second family and accounting for empty row slots -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

namespace Sheet
variable (s : Sheet)

lemma second_value (ν : s.Column) (i : Piece s.m) (l k : ℕ) :
    s.value ν (s.secondTest i l k) =
      s.scaleL ν * wave ν.2.1 (s.secondRate.schedule l i) k := by
  rw [value,Fintype.sum_prod_type,sum_eq_single (0:Point s.h)]
  · rw [Fintype.sum_prod_type]
    have he (y : Point s.h) :
        ∑ z : s.XY × s.Rear, (if s.secondTest i l k (0,y,z) then s.colSign ν (0,y,z)
            else 0) =
          (if (slot (s.secondRate.schedule l i) y).val = k then amp ν.2.1 y else 0) *
            (whole ν.2.2.1 * whole ν.2.2.2) := by
      rw [← complete ν.2.2.1,← complete ν.2.2.2,Finset.sum_mul_sum,Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
      by_cases hx : (slot (s.secondRate.schedule l i) y).val = k <;>
        simp [secondTest,colSign,hx]
    simp only [he,← Finset.sum_mul]
    unfold scaleL wave
    ring
  · intro x _ hx;simp [secondTest,hx]
  simp

def flux (L c t : ℝ) := (L*t)^2-2*c*(L*t)

lemma change_sum (L c : ℝ) (y : Point s.h) (r : Rate s.m s.h) (l : ℕ) (i : Piece s.m) :
    (∑ k ∈ range s.stride, flux L c (wave y (r.schedule l i) k)) =
      flux L c (whole y) + L^2*gain y (r.schedule l i) := by
  let f := fun k => flux L c (wave y (r.schedule l i) k)
  have he : (∑ k ∈ range s.stride, f k) = ∑ k ∈ range 3, f k := by
    refine sum_subset (range_mono (by have := s.stride_val;omega)) fun k _ hk => ?_
    have hz (z : Point s.h) : (slot (r.schedule l i) z).val ≠ k :=
      ne_of_lt ((s.occupied r l i z).trans_le (by simpa only [mem_range,not_lt] using hk))
    simp [f,wave,hz,flux]
  change (∑ k ∈ range s.stride, f k) = _
  rw [he,← Fin.sum_univ_eq_sum_range]
  simp only [f,wave_fin,flux,mul_pow,← Finset.mul_sum,Finset.sum_sub_distrib,add_parts,gain]
  rw [sq (whole y),whole_sq]
  ring

def crossValue (ν : s.Column) (f : Point s.h) :=
  flux (s.scaleL ν) (s.center ν) (whole f)

lemma cross_one (ν : s.Column) :
    s.crossValue ν ν.1 = s.L*(s.u*(1-2*s.p*whole ν.2.1)) := by
  have he := s.scaleL_sq ν
  have hh := (whole_sq ν.1).trans s.sizeH.symm
  unfold crossValue flux center
  rw [← he,← hh]
  ring

lemma cross_two (ν : s.Column) :
    s.crossValue ν ν.2.1 = s.L*(s.u*(1-2*s.p*whole ν.1)) := by
  have he := s.scaleL_sq ν
  have hh := (whole_sq ν.2.1).trans s.sizeH.symm
  unfold crossValue flux center
  rw [← he,← hh]
  ring

end Sheet

end FlatGraphs.Strips
end

/-! ## The layers used for corrections lie inside all the actual strip masks -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

namespace Sheet
variable (s : Sheet)

lemma count_delta (ν : s.Column) (r : Rate s.m s.h) (f : Point s.h) (i : Piece s.m)
    {n : ℕ} (hn : r.need ≤ n) (B : ℝ) :
    (∑ l ∈ range n, (B + s.scaleL ν^2 * gain f (r.schedule l i))) =
      n * B + s.L*r.benefit i f := by
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← Finset.mul_sum,
    sq,s.scaleL_sq,Rate.benefit]
  congr 2
  apply Eq.symm
  refine sum_subset (range_mono hn) fun l _ hl => ?_
  rw [r.after (show r.need ≤ l by simpa using hl),free_gain]

lemma first_earned (ν : s.Column) (i : Piece s.m) (l : ℕ) :
    (∑ k ∈ range s.stride, s.delta ν (s.firstTest i l k)) =
      if s.allowed i l ν.2.2.1.2 then
        s.crossValue ν ν.1 + s.scaleL ν ^ 2 * gain ν.1 (s.firstRate.schedule l i)
      else 0 := by
  split
  · next h =>
    simp only [delta,s.first_value,if_pos h]
    exact s.change_sum (s.scaleL ν) (s.center ν) ν.1 s.firstRate l i
  · next h => simp [delta,s.first_value,h]

lemma second_earned (ν : s.Column) (i : Piece s.m) (l : ℕ) :
    (∑ k ∈ range s.stride, s.delta ν (s.secondTest i l k)) =
      s.crossValue ν ν.2.1 + s.scaleL ν ^ 2 * gain ν.2.1 (s.secondRate.schedule l i) := by
  simp only [delta,s.second_value]
  exact s.change_sum (s.scaleL ν) (s.center ν) ν.2.1 s.secondRate l i

namespace Valid
variable {s} (v : s.Valid)
include v

theorem family_sum (i : Piece s.m) (ν : s.Column) :
    let b := s.slots i (s.letter ν.2.2.1.2)
    (∑ x : Row, s.delta ν (s.test i (row x))) =
      (b*s.crossValue ν ν.1 + s.L*s.firstRate.benefit i ν.1) +
      (s.g*s.crossValue ν ν.2.1 + s.L*s.secondRate.benefit i ν.2.1) := by
  dsimp only
  let b := s.slots i (s.letter ν.2.2.1.2)
  have hh : s.f-1 ≤ b ∧ b ≤ s.f+2 := Carry.count_bounds _ _ _ _ s.D_pos v.full_count
  have hp : (range (s.f+2)).filter (fun l => s.allowed i l ν.2.2.1.2) = range b := by
    ext k; simp only [mem_filter,mem_range,allowed];exact and_iff_right_of_imp fun h => lt_of_lt_of_le h hh.2
  rw [v.active i (s.delta ν) (s.zero_delta _),s.layers]
  simp only [s.first_earned,s.second_earned]
  rw [← Finset.sum_filter,hp,s.count_delta ν _ _ _ (v.first_ok.trans hh.1),
    s.count_delta ν _ _ _ v.second_ok]

end Valid

end Sheet

end FlatGraphs.Strips
end

/-! ## Center every row, replace precisely one and sum the variance across the same lengths -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

namespace Sheet
variable (s : Sheet)

def expense (i : Piece s.m) (ν : s.Column) :=
  ∑ x : Row, (s.value ν (s.trim i (row x))-s.center ν)^2

namespace Valid
variable {s} (v : s.Valid)
include v

theorem rows_energy (i : Piece s.m) (ν : s.Column) :
    s.expense i ν =
      s.L*s.corrected ν.1 ν.2.1 (s.letter ν.2.2.1.2) i + s.cost ν := by
  have he (x : Row) : (s.value ν (s.trim i (row x))-s.center ν)^2 =
      s.delta ν (s.test i (row x)) + s.center ν^2 + if x=v.lastRow then s.cost ν else 0 := by
    by_cases hh : x=v.lastRow
    · rw [if_pos hh,hh,v.last_no,show s.test i s.rows = fun _ => false from
        funext (s.blank i le_rfl),s.zero_delta]
      have ht : s.value ν (s.trim i s.rows) = s.insertTail ν := by
        simp [value,trim,insertTail,Tape.pfx]
      rw [ht,cost]
      ring
    simp only [show s.trim i (row x) = s.test i (row x) from funext
      fun z => by rw [trim,if_neg (mt (v.last_iff x).mp hh)],if_neg hh,delta]
    ring
  rw [expense]
  simp_rw [he]
  rw [sum_add_distrib,sum_add_distrib,v.family_sum,sum_const,card_univ,total_card,
    nsmul_eq_mul,sum_ite_eq',if_pos (mem_univ _),s.cross_one,s.cross_two,s.c_sq]
  simp only [corrected,raw]
  push_cast
  ring

theorem rows_bound (ν : s.Column) (hm : s.m ≤ 9*2^s.w) :
    (∑ i : Piece s.m, (i.len:ℝ)*s.expense i ν) ≤
      s.m*s.t*(1-s.p) + 68*s.t := by
  simp_rw [v.rows_energy _ ν,mul_add (R:=ℝ) _ _ (s.cost ν)]
  rw [sum_add_distrib,← Finset.sum_mul,← Nat.cast_sum,length_sum]
  refine (add_le_add (v.scaled ν.1 ν.2.1 (s.letter ν.2.2.1.2)) (le_refl _)).trans ?_
  have ht : (s.m:ℝ)*s.cost ν ≤ 135*s.cap := by
    by_cases hh : 0 ≤ s.cost ν
    · have hb : (s.m:ℝ) ≤ 9*(2:ℝ)^s.w := by exact_mod_cast hm
      linarith only [mul_le_mul_of_nonneg_right hb hh,v.tail_loss ν]
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge hh)).trans (by positivity)
  have hl : 12*(s.cap:ℝ) ≤ s.t := by exact_mod_cast v.lo
  linarith [s.sPos]

end Valid

end Sheet

end FlatGraphs.Strips
end
