import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Weights
import Mathlib.Data.Real.StarOrdered

/-! ## Uniform rounding error of one repeat, with its actual layer order -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Strip

variable {h : ℕ}

open Chain
variable {m : ℕ}

def single (m : ℕ) : (h : ℕ) → ℕ → Piece m → Shape h
  | 0, _ => fun _ => .free
  | 1, l => fun _ => if l=0 then .axis else .split 0
  | 2, l => fun i => if l=0 then .axis else if l=1 then .split 1
               else if picked (m/2) i then .split 0 else .free
  | _+3, l => fun i => if l=0 then (if i.first then .axis else .free) else big i

def chunk (m : ℕ) (f : Point h) := ∑ l ∈ range (width h), amount f (single m h l)

lemma case_long (m : ℕ) (f : Point h) (hh : 3 ≤ h) :
    |amount f (big (m:=m)) - ((total m:ℝ)-1)*(4*tail f.2)| ≤ 5*vol h := by
  have hh' : |amount f (big (m:=m)) - 4*(total m:ℝ)*tail f.2| ≤ vol h := one_chain f m hh
  have h1 := tail_le f.2
  rw [abs_le] at hh' h1 ⊢
  constructor <;> linarith

theorem unit_error (m : ℕ) (f : Point h) (hh : 0 < h) :
    |chunk m f - base m h * (2*(whole f-1))| ≤ 5*vol h := by
  match h with
  | 0 => omega
  | 1 =>
    unfold chunk
    rw [show width 1 = 3 from rfl,sum_range_succ,sum_range_succ,sum_range_one]
    simp only [single,base,show 1 ≤ 2 by decide,if_true,one_ne_zero,
      show (2:ℕ) ≠ 0 by decide,if_false,each]
    rw [← exact_one]
    ring_nf
    norm_num [vol]
  | 2 =>
    unfold chunk
    rw [show width 2 = 3 from rfl,sum_range_succ,sum_range_succ,sum_range_one]
    simp only [single,base,le_refl,if_true,one_ne_zero,show (2:ℕ) ≠ 0 by decide,
      show (2:ℕ) ≠ 1 by decide,if_false,each]
    rw [by_weight _ _ (show m/2 ≤ m by omega)]
    exact two_error m f
  | a+3 =>
    have hp : 1 ≤ total m := pow_pos (by decide : 0 < (2:ℕ)) _
    have hg := case_long m f (by omega)
    unfold chunk
    rw [show width (a+3) = 2 by simp [width],sum_range_succ,sum_range_one]
    simp only [single,base,show ¬ a+3 ≤ 2 by omega,if_false,one_ne_zero,if_true,
      Nat.cast_sub hp,Nat.cast_one]
    rw [basic,axis_gain]
    convert hg using 2
    ring

end Strip

end FlatGraphs.Strips
end

/-! ## Deterministic order, greedy origin correction and total cost of all layers -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Strip

variable {h : ℕ}

open Chain

lemma periodic (g : ℕ → ℝ) (w n : ℕ) :
    ∑ l ∈ range (n*w), g (l%w) = n * ∑ l ∈ range w, g l := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (mem_range.mp hi)]

namespace Rate
variable {m : ℕ} (s : Rate m h)

def block := s.repeatCount * width h
def need := if h=0 then 0 else s.block+1
def schedule (l : ℕ) : Piece m → Shape h :=
  if h = 0 then fun _ => .free else
  if l < s.block then single m h (l%width h)
  else if l=s.block then fun i => if picked s.last i then .origin else .free
  else fun _ => .free

lemma after {l : ℕ} (hl : s.need ≤ l) : s.schedule l = fun _ => .free := by
  unfold schedule
  unfold need at hl
  split
  · rfl
  next h0 =>
    rw [if_neg h0] at hl
    rw [if_neg (by omega),if_neg (by omega)]

lemma sum_formula (f : Point h) (hh : 0 < h) :
    (∑ l ∈ range s.need, amount f (s.schedule l)) =
      s.repeatCount*chunk m f - s.last*(2*(whole f-1)) := by
  rw [need,if_neg (by omega),sum_range_succ]
  have ht : s.schedule s.block = fun i => if picked s.last i then .origin else .free := by
    simp [schedule,show h ≠ 0 by omega]
  rw [ht,by_weight _ _ s.last_le,origin_gain,neg_mul,mul_neg,← sub_eq_add_neg]
  congr 1
  rw [chunk,← periodic (fun l => amount f (single m h l))]
  refine sum_congr rfl fun l hl => ?_
  rw [schedule,if_neg (by omega),if_pos (show l < s.block from mem_range.mp hl)]

def benefit (i : Piece m) (f : Point h) :=
  ∑ l ∈ range s.need, gain f (s.schedule l i)

lemma weighted_benefit (f : Point h) :
    (∑ i : Piece m, (i.len:ℝ)*s.benefit i f) =
      ∑ l ∈ range s.need, amount f (s.schedule l) := by
  simp only [benefit,Finset.mul_sum, amount]
  rw [sum_comm]

theorem adjust (f : Point h) :
    |(∑ i : Piece m, (i.len:ℝ)*s.benefit i f) - m*s.γ*(2*(whole f-1))| ≤
      (5*s.repeatCount+4)*vol h := by
  rw [s.weighted_benefit]
  by_cases h0 : h=0
  · subst h
    have hw : whole f = 1 := by
      have he : f.1 = 0 := Subsingleton.elim _ _
      rw [whole,he,inner_left_zero,sign_zero,D,pow_zero,mul_one]
    simp only [need,if_true,range_zero,sum_empty,hw,sub_self,mul_zero,abs_zero]
    unfold vol; positivity
  have hh : 0 < h := by omega
  rw [s.sum_formula f hh]
  let u := 2*(whole f-1)
  have ht : (s.repeatCount:ℝ)*chunk m f - s.last*u - m*s.γ*u =
      s.repeatCount*(chunk m f - base m h*u) +
        ((s.repeatCount:ℝ)*base m h - s.last - m*s.γ)*u := by ring
  rw [ht]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,Nat.abs_cast]
  have he := mul_le_mul_of_nonneg_left (unit_error m f hh) (Nat.cast_nonneg (α:=ℝ) s.repeatCount)
  have hf := mul_le_mul s.residue (whole_gap f) (abs_nonneg _) (by norm_num)
  dsimp only [u] at *
  linarith

end Rate

end Strip

end FlatGraphs.Strips
end

/-! ## Two crossed corrections with the exact piecewise capacities of §5.7 -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip

namespace Sheet
variable (s : Sheet)

def firstRate : Strip.Rate s.m s.h :=
  ⟨s.u*s.t*s.g,s.S,s.S_pos,s.hm⟩

def secondRate : Strip.Rate s.m s.h :=
  ⟨s.u*s.t*s.a,s.S*s.D₀,Nat.mul_pos s.S_pos s.D_pos,s.hm⟩

lemma one_rate : s.firstRate.γ = s.u*s.p*s.g := by
  simp only [firstRate,Strip.Rate.γ,Nat.cast_mul,p]
  ring

lemma two_rate : s.secondRate.γ = s.u*s.p*s.α := by
  simp only [secondRate,Strip.Rate.γ,Nat.cast_mul,p,α]
  ring

lemma rate_le : s.firstRate.γ ≤ s.A*(s.A+2)/512 ∧
    s.secondRate.γ ≤ s.A*(s.A+2)/512 := by
  have ha : (s.u:ℝ)*s.p = s.A/256 := by linarith [s.scale]
  rw [s.one_rate,s.two_rate,ha]
  have hp : 0 ≤ s.A := by unfold A; positivity
  constructor <;> nlinarith [s.near.2,s.lower_g]

def stride := if s.h=0 then 1 else 3
def rows := (s.f+2+s.g)*s.stride

namespace Valid
variable {s} (c : s.Valid)
include c

theorem sufficient (r : Strip.Rate s.m s.h) (hr : r.γ ≤ s.A*(s.A+2)/512) :
    r.need ≤ s.f-1 ∧ r.need ≤ s.g := by
  by_cases hz : s.h = 0
  · simp [Strip.Rate.need,hz]
  have lo := c.min_A
  have hi := c.tight_A (Nat.pos_of_ne_zero hz)
  have hw : 0 < (base s.m s.h:ℝ) := by exact_mod_cast r.positive
  have hm : 0 < (s.m:ℝ) := by exact_mod_cast s.hm
  have bound : (r.need:ℝ) ≤ s.A/2-3/2 := by
    rw [Strip.Rate.need,if_neg hz,Strip.Rate.block,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    by_cases hd : s.h ≤ 2
    · have he := r.upper
      rw [Strip.width,if_pos hd,Nat.cast_ofNat]
      rw [base,if_pos hd] at he
      have hu : (r.repeatCount:ℝ) < r.γ+1 :=
        by apply lt_of_mul_lt_mul_right _ hm.le; linarith only [he]
      by_cases h14 : s.A < 14
      · have hx : r.γ < 1 := by nlinarith
        have ht : r.repeatCount < 2 := by exact_mod_cast (show (r.repeatCount:ℝ)<2 by linarith)
        have hu' : (r.repeatCount:ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ ht
        linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_gt h14))
        (sub_nonneg.mpr hi.le)]
    have hs : (s.m:ℝ) ≤ 2*base s.m s.h := by exact_mod_cast (span_bounds s.m s.h).2
    have he := r.upper
    have hu : (r.repeatCount:ℝ) < 2*r.γ+1 := by
      apply lt_of_mul_lt_mul_right _ hw.le
      nlinarith only [he,mul_le_mul_of_nonneg_right hs r.nn]
    rw [Strip.width,if_neg hd,Nat.cast_ofNat]
    nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi.le)]
  have h1 : (r.need:ℝ)+1 ≤ s.f := by linarith [s.spare.1]
  have h2 : (r.need:ℝ) ≤ s.g := by linarith [s.spare.2]
  have : r.need+1 ≤ s.f := by exact_mod_cast h1
  exact ⟨by omega, by exact_mod_cast h2⟩

theorem first_ok : s.firstRate.need ≤ s.f-1 := (c.sufficient _ s.rate_le.1).1
theorem second_ok : s.secondRate.need ≤ s.g := (c.sufficient _ s.rate_le.2).2

theorem row_limit : s.rows < 256 := by
  have hl := c.layers
  rw [rows,stride]
  split
  · omega
  next hh =>
    have hk : (s.f:ℝ)+s.g < 48 := by linarith [s.legal,s.f_lo,c.tight_A (Nat.pos_of_ne_zero hh)]
    have : s.f+s.g < 48 := by exact_mod_cast hk
    omega

end Valid

end Sheet

end FlatGraphs.Strips
end

/-! ## Exact repetitions and final greedy length for arbitrary real targets -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Strip
namespace Rate

variable {m : ℕ} (h : ℕ) (hm : 0 < m) (g : ℝ)

/-- Rounding up to the mesh of length 1/m preserves both integer decisions. -/
def forTarget : Rate m h := ⟨⌈(m:ℝ)*g⌉₊,m,hm,hm⟩

lemma scaled_target :
    m*(forTarget h hm g).γ = (⌈(m:ℝ)*g⌉₊:ℝ) := by
  exact mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)

lemma target_le (j : ℕ) :
    (forTarget h hm g).repeatCount ≤ j ↔ (m:ℝ)*g ≤ j*(base m h:ℝ) := by
  have hb : (0:ℝ) < base m h := by exact_mod_cast (forTarget h hm g).positive
  rw [exact_reps,scaled_target,Nat.ceil_le,div_le_iff₀ hb,← Nat.cast_mul,
    Nat.cast_le,Nat.ceil_le,Nat.cast_mul]

theorem repetitions_real :
    (forTarget h hm g).repeatCount = ⌈g/((base m h:ℝ)/m)⌉₊ := by
  have hb : (0:ℝ) < base m h := by exact_mod_cast (forTarget h hm g).positive
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  have hh (j : ℕ) : (forTarget h hm g).repeatCount ≤ j ↔ ⌈g/((base m h:ℝ)/m)⌉₊ ≤ j := by
    rw [target_le,Nat.ceil_le,div_le_iff₀ (by positivity),← mul_div_assoc,
      le_div_iff₀ hn,mul_comm g]
  exact le_antisymm ((hh _).mpr le_rfl) ((hh _).mp le_rfl)

theorem greedy_real (hg : 0 ≤ g) :
    (forTarget h hm g).last =
      ⌊m*((forTarget h hm g).repeatCount*((base m h:ℝ)/m)-g)⌋₊ := by
  let t := forTarget h hm g
  let z := t.repeatCount * base m h
  have hw : ⌈(m:ℝ)*g⌉₊ ≤ z := by
    rw [Nat.ceil_le]
    unfold z
    rw [Nat.cast_mul]
    exact (target_le h hm g _).mp le_rfl
  have he : t.last = z - ⌈(m:ℝ)*g⌉₊ := by
    change (z*m-m*⌈(m:ℝ)*g⌉₊)/m = _
    rw [mul_comm z,← Nat.mul_sub,Nat.mul_div_cancel_left _ hm]
  have hs : (m:ℝ)*(t.repeatCount*((base m h:ℝ)/m)-g) = z-(m:ℝ)*g := by
    unfold z
    rw [Nat.cast_mul, mul_sub,← mul_div_assoc,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
  rw [he,hs]
  have hlow := Nat.le_ceil ((m:ℝ)*g)
  have hupp := Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)*g by positivity)
  symm
  have hj : (⌈(m:ℝ)*g⌉₊:ℝ) ≤ z := by exact_mod_cast hw
  rw [Nat.floor_eq_iff (by linarith),Nat.cast_sub hw]
  constructor <;> linarith

theorem layers_real (hg : 0 ≤ g) :
    (forTarget h hm g).need ≤ width h * ⌈g/((base m h:ℝ)/m)⌉₊ + 1 ∧
    (forTarget h hm g).repeatCount ≤ ⌈2*g⌉₊ := by
  constructor
  · rw [need,block,repetitions_real,mul_comm (width h)]
    split <;> omega
  rw [target_le]
  have hm' : (m:ℝ) ≤ 2*(base m h:ℝ) := by exact_mod_cast (span_bounds m h).2
  have he := mul_le_mul_of_nonneg_right hm' hg
  have hr := mul_le_mul_of_nonneg_right (Nat.le_ceil (2*g)) (Nat.cast_nonneg (α:=ℝ) (base m h))
  linarith

/-- The normalized error is uniform in the eigenline and in the number of planes. -/
theorem adjust_real (hg : 0 ≤ g) (f : Point h) :
    |(∑ i : Chain.Piece m, (i.len:ℝ)*(forTarget h hm g).benefit i f) / (m*vol h)
      - 2*g*(whole f-1)/vol h| ≤ (5*⌈2*g⌉₊+8)/(m:ℝ) := by
  let t := forTarget h hm g
  let y := ∑ i : Chain.Piece m, (i.len:ℝ)*t.benefit i f
  let u := 2*(whole f-1)
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hv : 0 < vol h := lt_of_lt_of_le zero_lt_one (one h)
  have hp : |m*t.γ - m*g| ≤ 1 := by
    rw [scaled_target,abs_le]
    have hu := Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)*g by positivity)
    have hl := Nat.le_ceil ((m:ℝ)*g)
    constructor <;> linarith
  have ht : (t.repeatCount:ℝ) ≤ ⌈2*g⌉₊ := by exact_mod_cast (layers_real h hm g hg).2
  have hh : |y - m*g*u| ≤ (5*(⌈2*g⌉₊:ℝ)+8)*vol h := by
    rw [show y - m*g*u = y - m*t.γ*u + (m*t.γ - m*g)*u by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hz := mul_le_mul hp (whole_gap f) (abs_nonneg _) (by norm_num)
    have he := mul_le_mul_of_nonneg_right ht hv.le
    have hr : |y - m*t.γ*u| ≤ (5*t.repeatCount+4)*vol h := t.adjust f
    unfold u at *
    linarith
  have hs : y/(m*vol h) - 2*g*(whole f-1)/vol h = (y - m*g*u)/(m*vol h) := by
    unfold u
    field_simp
  rw [hs,abs_div,abs_of_pos (by positivity : 0 < (m:ℝ)*vol h),
    div_le_iff₀ (by positivity),← mul_assoc _ (m:ℝ) (vol h),div_mul_cancel₀ _ hm'.ne']
  exact hh

end Rate
end Strip

end FlatGraphs.Strips
end
