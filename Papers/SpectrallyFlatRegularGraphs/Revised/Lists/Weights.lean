import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Selectors

/-! ## Exact integer weights of a layer, and the two small numbers of planes -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Strip

variable {h : ℕ}

open Chain
variable {m : ℕ}

def amount (f : Point h) (r : Piece m → Shape h) :=
  ∑ i : Piece m, (i.len:ℝ) * gain f (r i)

lemma each (m : ℕ) (f : Point h) (s : Shape h) :
    amount f (fun _ : Piece m => s) = m * gain f s := by
  rw [amount,← sum_mul,← Nat.cast_sum,length_sum]

lemma take_some (f : Point h) (s : Shape h) (select : Piece m → Bool)
    {b : ℕ} (hb : ∑ i, (if select i then i.len else 0) = b) :
    amount f (fun i => if select i then s else .free) = b * gain f s := by
  rw [amount,← hb,Nat.cast_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  split <;> simp

lemma by_weight (f : Point h) (s : Shape h) {b : ℕ} (hb : b ≤ m) :
    amount f (fun i : Piece m => if picked b i then s else .free) = b * gain f s :=
  take_some _ _ _ (greedy hb)

lemma basic (m : ℕ) (f : Point h) (s : Shape h) :
    amount f (fun i : Piece m => if i.first then s else .free) =
      ((total m:ℝ) - 1) * gain f s := by
  have hp : 1 ≤ total m := pow_pos (by decide : 0 < (2:ℕ)) _
  have ht := take_some f s (fun i : Piece m => decide i.first)
    (b:=total m-1) (by simpa using basic_sum m)
  simpa [Nat.cast_sub hp] using ht

def width (h : ℕ) := if h ≤ 2 then 3 else 2
def base (m h : ℕ) := if h ≤ 2 then m else total m-1

lemma span_bounds (m h : ℕ) : base m h ≤ m ∧ m ≤ 2*base m h := by
  unfold base
  split
  · omega
  exact basic_span m

lemma exact_one (f : Point 1) :
    gain f .axis + (gain f (.split 0)+gain f (.split 0)) = 2*(whole f-1) := by
  have hh := chain f.2
  rw [sum_range_one] at hh
  rw [axis_gain,split_gain]
  norm_num [vol] at hh ⊢
  linarith

lemma exact_two (f : Point 2) :
    gain f .axis + gain f (.split 1)+gain f (.split 0)/2 = 2*(whole f-1) := by
  have hh := chain f.2
  rw [sum_range_succ,sum_range_one] at hh
  rw [axis_gain,split_gain,split_gain]
  norm_num [vol] at hh ⊢
  linarith

lemma two_error (m : ℕ) (f : Point 2) :
    |(m:ℝ)*gain f .axis + (m:ℝ)*gain f (.split 1) +
      ((m/2:ℕ):ℝ) * gain f (.split 0) - m*(2*(whole f-1))| ≤ 5*vol 2 := by
  rw [← exact_two,show (m:ℝ)*gain f .axis + (m:ℝ)*gain f (.split 1) +
      ((m/2:ℕ):ℝ) * gain f (.split 0) -
      m*(gain f .axis + gain f (.split 1)+gain f (.split 0)/2) =
      (((m/2:ℕ):ℝ) - m/2)*gain f (.split 0) by ring]
  have h1 : 2*((m/2:ℕ):ℝ) ≤ m := by exact_mod_cast (show 2*(m/2) ≤ m by omega)
  have h2 : (m:ℝ) ≤ 2*((m/2:ℕ):ℝ)+1 := by exact_mod_cast (show m ≤ 2*(m/2)+1 by omega)
  have ha : |((m/2:ℕ):ℝ) - m/2| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  rw [abs_mul,split_gain,abs_mul]
  have hs := small f.2 (0:Fin 2).val
  refine (mul_le_mul ha (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
    (by positivity) (by norm_num)).trans ?_
  norm_num [vol]

end Strip

end FlatGraphs.Strips
end

/-! ## Integer implementation of the two rounding steps for a rational target -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Strip

variable {h : ℕ}

/-- Arguments a,b encode γ = a/b, and w is the integer span of a unit.
The final origin layer will have exactly last selected positions. -/
structure Rate (m h : ℕ) where
  a : ℕ
  b : ℕ
  hb : 0 < b
  hm : 0 < m

namespace Rate
variable {m : ℕ} (s : Rate m h)
def γ := (s.a:ℝ)/s.b
def up (x y : ℕ) := (x+y-1)/y
def repeatCount := up (m*s.a) (base m h*s.b)
def last := (s.repeatCount*base m h*s.b - m*s.a)/s.b

lemma up_iff (x y n : ℕ) (hy : 0 < y) : up x y ≤ n ↔ x ≤ n*y := by
  rw [up,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hy,Nat.succ_mul]
  omega

lemma up_tight (x y : ℕ) (hy : 0 < y) :
    x ≤ up x y * y ∧ up x y * y < x+y := by
  constructor
  · exact (up_iff _ _ _ hy).mp le_rfl
  have := Nat.div_mul_le_self (x+y-1) y
  unfold up;omega

include s in
lemma positive : 0 < base m h := by
  have := s.hm
  have := span_bounds m h
  omega

lemma nn : 0 ≤ s.γ := by unfold γ;positivity

lemma quantized :
    m*s.a ≤ s.repeatCount*base m h*s.b ∧
    s.repeatCount*base m h*s.b < m*s.a + base m h*s.b := by
  simpa only [repeatCount,mul_assoc] using
    up_tight (m*s.a) (base m h*s.b) (Nat.mul_pos s.positive s.hb)

theorem last_lt : s.last < base m h := by
  rw [last,Nat.div_lt_iff_lt_mul s.hb]
  have := s.quantized
  omega

theorem last_le : s.last ≤ m := s.last_lt.le.trans (span_bounds m h).1

lemma upper :
    (s.repeatCount:ℝ)*base m h < m*s.γ+base m h := by
  have hb : (0:ℝ) < s.b := by exact_mod_cast s.hb
  have hu : (s.repeatCount:ℝ)*base m h*s.b < m*(s.a:ℝ)+base m h*(s.b:ℝ) := by
    exact_mod_cast s.quantized.2
  rw [γ]
  field_simp
  linarith

theorem exact_reps :
    s.repeatCount = ⌈m*s.γ/(base m h:ℝ)⌉₊ := by
  have hb : (0:ℝ) < s.b := by exact_mod_cast s.hb
  have hw : (0:ℝ) < base m h := by exact_mod_cast s.positive
  apply le_antisymm
  · rw [repeatCount,up_iff _ _ _ (Nat.mul_pos s.positive s.hb)]
    generalize hn : ⌈m*s.γ/(base m h:ℝ)⌉₊ = n
    have he : m*s.γ/(base m h:ℝ) ≤ (n:ℝ) := hn ▸ Nat.le_ceil _
    rw [div_le_iff₀ hw,γ,← mul_div_assoc,div_le_iff₀ hb,mul_assoc] at he
    exact_mod_cast he
  rw [Nat.ceil_le,div_le_iff₀ hw,γ,← mul_div_assoc,div_le_iff₀ hb]
  exact_mod_cast s.quantized.1

theorem residue :
    |(s.repeatCount:ℝ)*base m h - s.last - m*s.γ| ≤ 1 := by
  have he := Nat.div_add_mod (s.repeatCount*base m h*s.b - m*s.a) s.b
  have hm := Nat.mod_lt (s.repeatCount*base m h*s.b - m*s.a) s.hb
  have ht := s.quantized
  have hx : (s.last:ℝ)*s.b+m*s.a ≤ (s.repeatCount:ℝ)*base m h*s.b := by
    exact_mod_cast (show s.last*s.b + m*s.a ≤ s.repeatCount*base m h*s.b by
      unfold last;rw [mul_comm (_ / s.b) s.b];omega)
  have hy : (s.repeatCount:ℝ)*base m h*s.b < (s.last:ℝ)*s.b+m*s.a+s.b := by
    exact_mod_cast (show s.repeatCount*base m h*s.b < s.last*s.b + m*s.a+s.b by
      unfold last;rw [mul_comm (_ / s.b) s.b];omega)
  have hb : (0:ℝ) < s.b := by exact_mod_cast s.hb
  rw [γ,abs_le]
  constructor <;> field_simp <;> linarith

end Rate

end Strip

end FlatGraphs.Strips
end

/-! ## Integer slope table data and exact two-set volume and remainder -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain

structure Sheet where
  m : ℕ
  h : ℕ
  w : ℕ
  b : ℕ
  t : ℕ
  hm : 0 < m
  hb : 0 < b
namespace Sheet
variable (s : Sheet)

def u := 4^s.h
def D₀ := 4^s.w
def rear := 4^s.b
def L := s.D₀*s.D₀*s.rear
def cap := s.u*s.L
def S := 256*s.u*s.cap
def piece := s.u*s.D₀*s.rear
def g := s.t/(2*s.cap)
def a := (s.t-s.g*s.cap)/s.piece
def f := s.a/s.D₀
def v := (s.t-s.g*s.cap)%s.piece

structure Valid : Prop where
  lo : 12*s.cap ≤ s.t
  hi : 2*s.t ≤ s.S
  tight : 0 < s.h → s.t < 48*s.cap

lemma u_pos : 0 < s.u := pow_pos (by decide) _
lemma D_pos : 0 < s.D₀ := pow_pos (by decide) _
lemma rear_pos : 0 < s.rear := pow_pos (by decide) _
lemma L_pos : 0 < s.L := Nat.mul_pos (Nat.mul_pos s.D_pos s.D_pos) s.rear_pos
lemma c_pos : 0 < s.cap := Nat.mul_pos s.u_pos s.L_pos
lemma S_pos : 0 < s.S := Nat.mul_pos (Nat.mul_pos (by decide) s.u_pos) s.c_pos
lemma piece_pos : 0 < s.piece := Nat.mul_pos (Nat.mul_pos s.u_pos s.D_pos) s.rear_pos
lemma cap_eq : s.piece * s.D₀ = s.cap := by unfold cap piece L;ring
lemma small : s.v < s.piece := Nat.mod_lt _ s.piece_pos

lemma amount2 : s.g * (2*s.cap) ≤ s.t := Nat.div_mul_le_self _ _
lemma shorter : s.g*s.cap ≤ s.t := le_trans
  (Nat.mul_le_mul_left s.g (by omega)) s.amount2

lemma account : s.a*s.piece+s.g*s.cap+s.v = s.t := by
  have he := Nat.div_add_mod (s.t-s.g*s.cap) s.piece
  have := s.shorter
  unfold a v
  rw [mul_comm (_/s.piece)]
  omega

lemma divisible : 4 ∣ s.piece := by
  have hp : 4 ∣ s.rear := dvd_pow_self _ (Nat.ne_of_gt s.hb)
  exact dvd_mul_of_dvd_right hp _

lemma mod_four : s.v%4 = s.t%4 := by
  have h₁ : 4 ∣ s.a*s.piece := dvd_mul_of_dvd_right s.divisible _
  have h₂ : 4 ∣ s.g*s.cap := by
    rw [← s.cap_eq]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left s.divisible _) _
  rw [← s.account, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_add h₁ h₂),zero_add,
    Nat.mod_mod]

abbrev α := (s.a:ℝ)/s.D₀
abbrev A := (s.t:ℝ)/s.cap
abbrev p := (s.t:ℝ)/s.S

lemma scale : 256*s.p*s.u = s.A := by
  have hc : 0 < (s.cap:ℝ) := by exact_mod_cast s.c_pos
  have hu : 0 < (s.u:ℝ) := by exact_mod_cast s.u_pos
  unfold p A S
  push_cast
  field_simp

lemma lower_g : (s.g:ℝ) ≤ s.A/2 := by
  have hc : 0 < (s.cap:ℝ) := by exact_mod_cast s.c_pos
  unfold A
  field_simp
  have ha : (s.g:ℝ)*(2*s.cap) ≤ s.t := by exact_mod_cast s.amount2
  linarith

lemma upper_g : s.A/2 < (s.g:ℝ)+1 := by
  have hc : 0 < (s.cap:ℝ) := by exact_mod_cast s.c_pos
  unfold A
  field_simp
  have ha : (s.t:ℝ) < ((s.g:ℝ)+1)*(2*s.cap) := by
    have h := (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide : 0 < 2) s.c_pos)).mp
      (show s.t/(2*s.cap) < s.g+1 from Nat.lt_succ_self _)
    exact_mod_cast h
  linarith

end Sheet

end FlatGraphs.Strips
end

/-! ## Arithmetic of the crossed amplitudes and the complete-layer reserves -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain

namespace Sheet
variable (s : Sheet)

lemma balance :
    s.A = s.α+s.g+s.v/s.cap := by
  have hc : 0 < (s.cap:ℝ) := by exact_mod_cast s.c_pos
  have hd : 0 < (s.D₀:ℝ) := by exact_mod_cast s.D_pos
  have ht : (s.a:ℝ)*s.piece+s.g*s.cap+s.v = s.t := by exact_mod_cast s.account
  have he : (s.piece:ℝ)*s.D₀ = s.cap := by exact_mod_cast s.cap_eq
  rw [A,α]
  field_simp
  linear_combination s.a * he - (s.D₀:ℝ) * ht

lemma legal : s.α+s.g ≤ s.A := by
  rw [s.balance]
  exact le_add_of_nonneg_right (by positivity)

lemma f_lo : (s.f:ℝ) ≤ s.α := by
  rw [α,le_div_iff₀ (show (0:ℝ) < s.D₀ by exact_mod_cast s.D_pos)]
  exact_mod_cast Nat.div_mul_le_self s.a s.D₀

lemma leftover : s.t < (s.f+s.g+1)*s.cap := by
  have he := (Nat.div_lt_iff_lt_mul s.D_pos).mp (show s.a/s.D₀ < s.f+1 from
    Nat.lt_succ_self _)
  have hh : (s.a+1)*s.piece ≤ (s.f+1)*s.cap := by
    rw [← s.cap_eq,mul_comm s.piece]
    exact (Nat.mul_le_mul_right _ he).trans_eq (mul_assoc _ _ _)
  have ht := s.account
  have hu := s.small
  rw [Nat.succ_mul,add_mul] at hh
  rw [add_mul,add_mul]
  omega

lemma leftoverR : s.A < s.f+(s.g:ℝ)+1 := by
  rw [A,div_lt_iff₀ (show (0:ℝ) < s.cap by exact_mod_cast s.c_pos)]
  exact_mod_cast s.leftover

lemma near : s.A/2-1 < s.α ∧ s.α < s.A/2+1 := by
  have := s.legal
  have := s.lower_g
  have := s.upper_g
  have := s.f_lo
  have := s.leftoverR
  constructor <;> linarith

lemma fg : s.g ≤ s.f ∧ s.f ≤ s.g+1 := by
  have h₁ : (s.g:ℝ) < s.f+1 := by linarith [s.leftoverR,s.lower_g]
  have h₂ : (s.f:ℝ) < s.g+2 := by linarith [s.f_lo,s.legal,s.upper_g]
  have e : s.g < s.f+1 := by exact_mod_cast h₁
  have l : s.f < s.g+2 := by exact_mod_cast h₂
  omega

lemma spare : s.A/2-3/2 ≤ (s.f:ℝ)-1 ∧ s.A/2-3/2 ≤ s.g := by
  have h₁ := s.leftoverR
  have : (s.g:ℝ) ≤ s.f := by exact_mod_cast s.fg.1
  constructor <;> linarith [s.upper_g]

namespace Valid
variable {s} (v : s.Valid)
include v

lemma min_A : 12 ≤ s.A := by
  rw [A,le_div_iff₀ (show (0:ℝ)<s.cap by exact_mod_cast s.c_pos)]
  exact_mod_cast v.lo

lemma tight_A (hh : 0 < s.h) : s.A < 48 := by
  rw [A,div_lt_iff₀ (show (0:ℝ)<s.cap by exact_mod_cast s.c_pos)]
  exact_mod_cast v.tight hh

lemma half : s.p ≤ 1/2 := by
  rw [p,div_le_iff₀ (show (0:ℝ)<s.S by exact_mod_cast s.S_pos)]
  have hh : 2*(s.t:ℝ) ≤ s.S := by exact_mod_cast v.hi
  linarith

lemma max_A : s.A ≤ 128 := by
  by_cases h : s.h = 0
  · have he := s.scale
    rw [u,h,pow_zero,Nat.cast_one] at he
    linarith [v.half]
  linarith [v.tight_A (by omega)]

lemma enough : 6 ≤ s.g := by
  have : 5 < (s.g:ℝ) := by linarith [v.min_A,s.upper_g]
  exact_mod_cast this

lemma f6 : 6 ≤ s.f := v.enough.trans s.fg.1

lemma layers : s.f+s.g ≤ 128 := by
  have : (s.f:ℝ)+s.g ≤ 128 := by linarith [s.f_lo,s.legal,v.max_A]
  exact_mod_cast this

end Valid

end Sheet

end FlatGraphs.Strips
end
