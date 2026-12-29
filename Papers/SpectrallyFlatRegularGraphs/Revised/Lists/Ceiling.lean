import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Tests
import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Center

/-! ## The working plane order supplies both row capacity and the switched center -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

namespace Pass
variable {i} (p : i.Pass)

def sheet : Sheet := ⟨i.m,i.depth,i.w,i.tailLevel,i.t,i.mpos,p.tail_positive⟩

lemma size : p.sheet.S = i.S₀ := by
  unfold Sheet.S Sheet.cap Sheet.L Sheet.D₀ Sheet.u Sheet.rear
  dsimp only [sheet]
  rw [S₀,p.dimensions,pow_add,pow_add,pow_add, mul_comm 2 i.w, mul_comm 2 i.depth,
    pow_mul, pow_mul]
  ring

lemma certified : p.sheet.Valid := by
  have he := p.size
  rw [Sheet.S] at he
  change 256 * 4^i.depth * p.sheet.cap = i.S₀ at he
  refine ⟨?_,by rw [p.size];exact p.half_suffix,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 256*4^i.depth by positivity)
    change _ ≤ _ * i.t
    have hh := p.depth_ok
    rw [← he] at hh
    linarith
  intro ht
  refine Nat.lt_of_mul_lt_mul_left (show (256*4^i.depth)*i.t < (256*4^i.depth)*(48*p.sheet.cap) from ?_)
  have hh := p.strict ht
  rw [← he] at hh
  linarith

lemma D_eq : p.sheet.D₀ = i.U*i.U := by
  change 4^i.w = 2^i.w*2^i.w
  rw [← mul_pow]
  rfl

lemma half_center : i.p₀ ≤ p.sheet.p := by
  rw [Sheet.p,p.size]
  change (i.t:ℝ)/i.S ≤ (i.t:ℝ)/i.S₀
  apply div_le_div_of_nonneg_left (by positivity)
  · exact_mod_cast i.S₀_pos
  exact_mod_cast i.S₀_le

lemma different (e : i.S₀ < i.S) : p.sheet.p * (i.U:ℝ)^2 ≤ 3/16 := by
  have he : 256 * (i.t:ℝ)*4^i.w < 48*i.S₀ := by exact_mod_cast i.trimmed e
  have ht : (0:ℝ) < i.S₀ := by exact_mod_cast i.S₀_pos
  rw [Sheet.p,p.size]
  change (i.t:ℝ) / i.S₀ * (i.U:ℝ)^2 ≤ 3/16
  rw [U,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm i.w,pow_mul]
  field_simp
  norm_num
  linarith
end Pass

end Input

end FlatGraphs.Strips
end

/-! ## A uniform numerical ceiling for the entire shortened array -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

namespace Sheet
variable (s : Sheet)

def T := 2048*s.m+2
def ceiling (e : ℕ) := (s.T:ℝ)*s.t*(1-s.trueP e + 2700/(2:ℝ)^s.w)

namespace Valid
variable {s} (v : s.Valid)
include v
theorem budget (e : ℕ) (ht : e≠0 → s.p*((2:ℝ)^s.w)^2 ≤ 3/16)
    (hm : s.m ≤ 9*2^s.w) (hu : 2^s.w ≤ 9*s.m) (f : s.Alt e) :
    2*s.finalAmp e f none ^ 2 + 8*s.sumSq e f ≤ s.ceiling e := by
  have hh := v.weighted e ht hm f
  have hz := v.root_error e f
  have hp : 0 ≤ 1 - s.trueP e := by linarith [v.half,s.p_order e]
  have hm' : (2:ℝ)^s.w ≤ 9*s.m := by exact_mod_cast hu
  have hw : 614400 ≤ (s.T:ℝ)*(2700/(2:ℝ)^s.w) := by
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),T]
    push_cast
    linarith only [hm']
  have hw' := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α:=ℝ) s.t)
  unfold ceiling
  rw [T] at hw' ⊢
  push_cast at hw' ⊢
  linarith only [hh,hz,hw',mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.t) hp,
    Nat.cast_nonneg (α:=ℝ) s.t]

end Valid

end Sheet

namespace Input

def precede (i : Input) := i.planes-i.spanLevel

lemma exact_span (i : Input) : i.planes = i.precede+i.spanLevel := by
  rw [precede,Nat.sub_add_cancel i.level_le]

namespace Pass
variable {i : Input} (p : i.Pass)

lemma actual_size : p.sheet.size i.precede = i.S := by
  rw [Sheet.size,p.size,i.S_planes,i.exact_span,pow_add]
  rfl

lemma degree : p.sheet.T = i.T := rfl

lemma actual_density : p.sheet.trueP i.precede = i.p₀ := by
  rw [Sheet.trueP,p.actual_size];rfl

lemma change_needed (h : i.precede ≠ 0) :
    p.sheet.p*((2:ℝ)^p.sheet.w)^2 ≤ 3/16 := by
  have hs : i.S₀ < i.S := by
    rw [i.S_planes]
    apply Nat.pow_lt_pow_right (by decide)
    unfold precede at h
    omega
  have := p.different hs
  rw [U,Nat.cast_pow,Nat.cast_ofNat] at this
  exact this

theorem ceiling_bound (f : p.sheet.Alt i.precede) :
    2*p.sheet.finalAmp i.precede f none ^ 2 + 8*p.sheet.sumSq i.precede f ≤
      p.sheet.ceiling i.precede :=
  p.certified.budget _ p.change_needed
    (show i.m ≤ 9*i.U by have := i.m_le;have := i.Upos;omega) (i.m_growth p.mass) f

end Pass
end Input

end FlatGraphs.Strips
end
