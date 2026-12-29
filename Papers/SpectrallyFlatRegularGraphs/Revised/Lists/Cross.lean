import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Schedule
import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Carry
import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Planes

/-! ## The crossed center terms before and after the single-chain correction -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip

namespace Sheet
variable (s : Sheet)

abbrev slots := Carry.slots s.a s.D₀ (m:=s.m)

def raw (y z : Point s.h) (x : ℕ) (i : Piece s.m) : ℝ :=
  s.u*(s.slots i x*(1-2*s.p*whole z)+
        (s.g*(1-2*s.p*whole y) + 256*s.p^2*s.u))

def corrected (y z : Point s.h) (x : ℕ) (i : Piece s.m) : ℝ :=
  s.raw y z x i + s.firstRate.benefit i y + s.secondRate.benefit i z

lemma sizeH : (s.u:ℝ) = vol s.h := by simp [u,vol]

lemma p_nonneg : 0 ≤ s.p := by unfold p;positivity

lemma after_correction (y z : Point s.h) :
    s.u*(s.α*(1-2*s.p*whole z) + (s.g*(1-2*s.p*whole y)+256*s.p^2*s.u)) +
      s.firstRate.γ*(2*(whole y-1)) + s.secondRate.γ*(2*(whole z-1)) =
      s.u*((1-2*s.p)*(s.α+s.g)+256*s.p^2*s.u) := by
  rw [s.one_rate,s.two_rate];ring

namespace Valid
variable {s} (v : s.Valid)
include v

lemma full_count : 1 ≤ s.a/s.D₀ := le_trans (by decide : 1 ≤ 6) v.f6

lemma bounded_rate (r : Rate s.m s.h) (hr : r.γ ≤ s.A*(s.A+2)/512) :
    (r.repeatCount:ℝ) ≤ 66 := by
  have he : r.γ ≤ 65/2 := by
    have hl := v.min_A
    have hu := v.max_A
    nlinarith [sq_nonneg (s.A-128), mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ s.A by linarith)]
  have hb : (s.m:ℝ) ≤ 2*base s.m s.h := by exact_mod_cast (span_bounds s.m s.h).2
  have hp : (0:ℝ) < base s.m s.h := by exact_mod_cast r.positive
  apply le_of_mul_le_mul_right _ hp
  linarith only [r.upper, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) s.m),hb]

lemma paid_split (r : Rate s.m s.h) (hr : r.γ ≤ s.A*(s.A+2)/512) (y : Point s.h) :
    (∑ i : Piece s.m, (i.len:ℝ)*r.benefit i y) ≤
      s.m*r.γ*(2*(whole y-1)) + 334*s.u := by
  have hh := (abs_le.mp (r.adjust y)).2
  rw [← s.sizeH] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right (v.bounded_rate r hr)
    (Nat.cast_nonneg (α:=ℝ) s.u)]

lemma coef (z : Point s.h) : |1-2*s.p*whole z| ≤ 2 := by
  have hi : s.p*s.u ≤ 1/2 := by linarith [s.scale,v.max_A]
  have hp : D s.h ≤ (s.u:ℝ) := by rw [s.sizeH];exact mass s.h
  have he := mul_le_mul_of_nonneg_left hp s.p_nonneg
  have hh : |2*s.p*whole z| ≤ 1 := by
    rw [abs_mul,full_abs,abs_of_nonneg (mul_nonneg (by norm_num) s.p_nonneg)]
    linarith
  rw [abs_le] at hh ⊢
  constructor <;> linarith

lemma main_term :
    (1-2*s.p)*(s.α+s.g)+256*s.p^2*s.u ≤ s.A*(1-s.p) := by
  have hb := mul_le_mul_of_nonneg_left s.legal (show 0 ≤ 1-2*s.p by linarith [v.half])
  linarith only [hb, congrArg (fun x : ℝ => x*s.p) s.scale]

end Valid

end Sheet

end FlatGraphs.Strips
end

/-! ## The joint estimate for every pair of hyperbolic frequencies and every selected strip -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip

namespace Sheet
variable (s : Sheet)

lemma distribute (F : Piece s.m → ℝ) (a b c : ℝ) :
    (∑ i : Piece s.m, (i.len:ℝ)*(a*(F i * b+c))) =
      a*((∑ i : Piece s.m, (i.len:ℝ)*F i)*b + s.m*c) := by
  simp_rw [mul_left_comm _ a (F _ * b+c),mul_add (_:ℝ) (_*b) c,← mul_assoc (_:ℝ) (F _)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
    ← Nat.cast_sum,length_sum]

namespace Valid
variable {s} (v : s.Valid)
include v

lemma raw_sum (y z : Point s.h) (x : ℕ) :
    (∑ i : Piece s.m, (i.len:ℝ)*s.raw y z x i) ≤
      s.m*(s.u*(s.α*(1-2*s.p*whole z)+(s.g*(1-2*s.p*whole y)+256*s.p^2*s.u))) + 2*s.u := by
  unfold raw
  rw [s.distribute (fun i => (s.slots i x : ℝ))]
  have he := Carry.balance s.a s.D₀ s.m x s.D_pos v.full_count
  have ht := mul_le_mul (Carry.bounded s.a s.D₀ s.m x s.D_pos)
    (v.coef z) (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at ht
  rw [slots,he,α]
  linarith only [mul_le_mul_of_nonneg_left (abs_le.mp ht).2 (Nat.cast_nonneg (α:=ℝ) s.u)]

theorem corrected_sum (y z : Point s.h) (x : ℕ) :
    (∑ i : Piece s.m, (i.len:ℝ)*s.corrected y z x i) ≤
      s.u*(s.m*s.A*(1-s.p) + 670) := by
  simp only [corrected,mul_add,Finset.sum_add_distrib]
  refine (add_le_add (add_le_add (v.raw_sum y z x)
    (v.paid_split _ s.rate_le.1 y)) (v.paid_split _ s.rate_le.2 z)).trans ?_
  have he := congrArg (fun z : ℝ => (s.m:ℝ)*z) (s.after_correction y z)
  have hn := mul_le_mul_of_nonneg_left v.main_term
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.u) (Nat.cast_nonneg (α:=ℝ) s.m))
  linarith only [he,hn]

theorem scaled (y z : Point s.h) (x : ℕ) :
    (∑ i : Piece s.m, (i.len:ℝ)*(s.L*s.corrected y z x i)) ≤
      s.m*s.t*(1-s.p) + 670*s.cap := by
  simp_rw [mul_left_comm _ (s.L:ℝ) (s.corrected _ _ _ _)]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (v.corrected_sum y z x)
    (Nat.cast_nonneg (α:=ℝ) s.L)).trans ?_
  have he : s.A * (s.u*s.L) = (s.t:ℝ) := by
    rw [A,← Nat.cast_mul]
    exact div_mul_cancel₀ _ (by exact_mod_cast s.c_pos.ne')
  rw [cap,Nat.cast_mul]
  linarith only [congrArg (fun a : ℝ => a*s.m*(1-s.p)) he]

end Valid

end Sheet

end FlatGraphs.Strips
end

/-! ## Ordered column coordinates after the common terminal plane is removed -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

namespace Sheet
variable (s : Sheet)

abbrev Row := Point 4
abbrev Axis := Word (2*s.w)
abbrev XY := Point (2*s.w)
abbrev Rear := Point (s.b-1)
abbrev Column := Point s.h × Point s.h × s.XY × s.Rear

def columns := (stream s.h).join ((stream s.h).join ((stream (2*s.w)).join
  (stream (s.b-1))))

def alt (l : ℕ) := (stream l).join ((stream 4).join s.columns)

def colSign (ν z : s.Column) :=
  amp ν.1 z.1 * (amp ν.2.1 z.2.1 *
    (amp ν.2.2.1 z.2.2.1 * amp ν.2.2.2 z.2.2.2))

abbrev colDepth := s.h+(s.h+(2*s.w+(s.b-1)))
abbrev endDepth := s.h+s.w+(s.b-1)

lemma col_bound (ν : s.Column) :
    s.columns.Bounded (s.colSign ν) s.colDepth :=
  (stream_ok ν.1).prod ((stream_ok ν.2.1).prod
    ((stream_ok ν.2.2.1).prod (stream_ok ν.2.2.2)))

lemma col_width : s.columns.width = 2*s.colDepth := (s.col_bound 0).digits
lemma col_length : 2^s.columns.width = 4^s.colDepth := (s.col_bound 0).length
lemma end_le : s.endDepth ≤ s.colDepth := by unfold endDepth colDepth;omega

lemma tail_area : s.piece = 4^s.endDepth*4 := by
  have he : s.rear = 4^(s.b-1)*4 := by rw [← pow_succ,Nat.sub_add_cancel s.hb]; rfl
  rw [piece,he,endDepth,pow_add,pow_add,u,D₀]
  ring

lemma fits : s.v < 2^s.columns.width * 4 := by
  rw [s.col_length]
  refine s.small.trans_le ?_
  rw [s.tail_area]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) s.end_le)

lemma col_area : 4^s.colDepth*4 = s.u*s.cap := by
  unfold cap L u D₀
  have he : s.rear = 4^(s.b-1)*4 := by rw [← pow_succ,Nat.sub_add_cancel s.hb]; rfl
  rw [he,colDepth,pow_add,pow_add,pow_add,show 2*s.w=s.w+s.w by omega,pow_add]
  ring

lemma area_xy : Fintype.card s.Axis = s.D₀ := by
  rw [word_count,pow_mul];rfl

def letter (x : s.Axis) := (Tape.word (2*s.w)).no x

def axisOrder : s.Axis ≃ Fin s.D₀ where
  toFun x := ⟨s.letter x, by
    have hx := (Tape.word (2*s.w)).number x
    rwa [← Tape.card,s.area_xy] at hx⟩
  invFun i := (Tape.word (2*s.w)).read i.val
  left_inv _ := Tape.read_no _ _
  right_inv i := Fin.ext ((Tape.word (2*s.w)).no_read (by
    rw [← Tape.card,s.area_xy];exact i.isLt))

def scaleL (ν : s.Column) := 2 * (whole ν.2.2.1 * whole ν.2.2.2)

theorem scaleL_sq (ν : s.Column) : s.scaleL ν * s.scaleL ν = s.L := by
  rw [scaleL,mul_mul_mul_comm, mul_mul_mul_comm (whole _) (whole _),
    whole_sq,whole_sq,L,show s.rear = 4^(s.b-1)*4 by
      rw [← pow_succ,Nat.sub_add_cancel s.hb]; rfl,D₀]
  push_cast
  unfold vol
  ring

end Sheet

end FlatGraphs.Strips
end
