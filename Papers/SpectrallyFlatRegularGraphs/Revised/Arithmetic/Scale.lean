import Papers.SpectrallyFlatRegularGraphs.Revised.Arithmetic.Width
import Mathlib.Tactic.NormNum.Prime

/-! ## Integer comparisons for the square ratio -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Uniform

variable {n d N a b : ℕ}

def ceilQuot (a b : ℕ) := (a + b - 1) / b

lemma ceilQuot_le (a : ℕ) (hb : 0 < b) (t : ℕ) :
    ceilQuot a b ≤ t ↔ a ≤ t*b := by
  rw [ceilQuot,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
  omega

lemma ceilQuot_mul (a : ℕ) (hb : 0 < b) : a ≤ ceilQuot a b * b :=
  (ceilQuot_le a hb _).mp le_rfl

lemma ceilQuot_lt (a : ℕ) (hb : 0 < b) : ceilQuot a b * b < a + b := by
  have := Nat.div_mul_le_self (a+b-1) b
  unfold ceilQuot
  omega

lemma ceilQuot_real (a : ℕ) (hb : 0 < b) :
    ceilQuot a b = ⌈(a:ℝ)/b⌉₊ := by
  have h : (0:ℝ) < b := by exact_mod_cast hb
  apply le_antisymm
  · rw [ceilQuot_le a hb]
    exact_mod_cast (div_le_iff₀ h).mp (Nat.le_ceil ((a:ℝ)/b))
  · rw [Nat.ceil_le,div_le_iff₀ h]
    exact_mod_cast ceilQuot_mul a hb

lemma div_real (a : ℕ) (hb : 0 < b) :
    a/b = ⌊(a:ℝ)/b⌋₊ := by
  have h : (0:ℝ) < b := by exact_mod_cast hb
  apply le_antisymm
  · apply Nat.le_floor
    rw [le_div_iff₀ h]
    exact_mod_cast Nat.div_mul_le_self a b
  · rw [Nat.le_div_iff_mul_le hb]
    exact_mod_cast (le_div_iff₀ h).mp (Nat.floor_le (by positivity : 0 ≤ (a:ℝ)/b))

structure Range (n d : ℕ) : Prop where
  lt : d < n
  large : 2 ≤ bits n
  bot : n ≤ 2*d^2
  top : d^2 ≤ n * (bits n)^512

lemma between (h : d < n) (j : ℕ) :
    (1/2 ≤ beta n d ∧ beta n d ≤ (bits n:ℝ)^j) ↔
      n ≤ 2*d^2 ∧ d^2 ≤ n * (bits n)^j := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [beta,le_div_iff₀ hn,div_le_iff₀ hn,mul_comm _ (n:ℝ)]
  constructor
  · intro ⟨hb,ht⟩
    have : (n:ℝ) ≤ 2*d^2 := by linarith
    exact ⟨by exact_mod_cast this, by rw [mul_comm]; exact_mod_cast ht⟩
  · intro ⟨hb,ht⟩
    have : (n:ℝ) ≤ 2*d^2 := by exact_mod_cast hb
    exact ⟨by linarith, by rw [mul_comm]; exact_mod_cast ht⟩

def up (n d : ℕ) : Bool := decide (d^2 < n ∨
  (ceilQuot (d^2) n*n - d^2)^2 ≤ d^2 * (d^2 - d^2/n*n))

def count (n d : ℕ) := if up n d then ceilQuot (d^2) n else d^2/n

namespace Range
variable (s : Range n d)
include s

lemma npos : 0 < n := Nat.zero_lt_of_lt s.lt

lemma dpos : 0 < d := by
  have hb := s.bot
  by_contra! h
  have hz : d = 0 := Nat.eq_zero_of_le_zero h
  simp [hz] at hb
  exact s.npos.ne' hb

lemma limits : 1/2 ≤ beta n d ∧ beta n d ≤ (bits n:ℝ)^512 :=
  (between s.lt _).mpr ⟨s.bot,s.top⟩

lemma rounded : 1 ≤ count n d ∧ count n d ≤ (bits n)^512 ∧
    count n d * n ≤ 2*d^2 := by
  have hn := s.npos
  have ht := s.top
  have hd := s.dpos
  have hc := ceilQuot_mul (d^2) hn
  have hb := s.bot
  rw [count]
  by_cases hu : d^2 < n
  · rw [if_pos (show up n d from decide_eq_true (Or.inl hu))]
    have he : ceilQuot (d^2) n = 1 := by
      have he := (ceilQuot_le (d^2) hn 1).mpr (by omega)
      by_contra h
      rw [show ceilQuot (d^2) n = 0 by omega,zero_mul] at hc
      nlinarith
    rw [he,one_mul]
    exact ⟨le_rfl,one_le_pow₀ (show 1 ≤ bits n from (by have := s.large; omega)),hb⟩
  split
  · have hx := ceilQuot_lt (d^2) hn
    have hd' := (Nat.succ_le_iff.mpr (show 0 < ceilQuot (d^2) n by
      by_contra! h
      rw [show ceilQuot (d^2) n = 0 by omega,zero_mul] at hc
      omega))
    exact ⟨hd',(ceilQuot_le _ hn _).mpr (by rwa [mul_comm]),by omega⟩
  · have := Nat.div_mul_le_self (d^2) n
    exact ⟨(Nat.le_div_iff_mul_le hn).mpr (by omega),
      le_of_mul_le_mul_right (this.trans (by rwa [mul_comm])) hn, by omega⟩
end Range

end FlatGraphs.OrbitPlane
end

/-! ## The fiber length and the target field size -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Uniform Filter Topology

variable {n d k : ℕ}

def base := 65537

theorem base_prime : Nat.Prime base := by unfold base; norm_num

def depth (k : ℕ) := Nat.clog base (16*(k+1))
def fiber (k : ℕ) := base ^ depth k

theorem fiber_bounds (k : ℕ) :
    16*(k+1) ≤ fiber k ∧ fiber k < 16*base*(k+1) := by
  have hb := base_prime.one_lt
  have hp : 1 < 16*(k+1) := by omega
  have hd : 0 < depth k := Nat.clog_pos hb hp
  refine ⟨Nat.le_pow_clog hb _,?_⟩
  have h : base ^ (depth k - 1) < 16*(k+1) := Nat.pow_pred_clog_lt_self hb hp
  calc fiber k
    _ = base ^ (depth k - 1) * base := by rw [← pow_succ,Nat.sub_add_cancel hd]; rfl
    _ < 16*(k+1)*base := Nat.mul_lt_mul_of_pos_right h base_prime.pos
    _ = _ := by ring

def mass (n d : ℕ) := max (d^2) (count n d*n)
def target (n d : ℕ) := (mass n d:ℝ)/d

namespace Range
variable (s : Range n d)
include s

lemma target_eq : target n d = max (d:ℝ) (count n d*(n:ℝ)/d) := by
  have hd : (0:ℝ) < d := by exact_mod_cast s.dpos
  rw [target,mass,Nat.cast_max,Nat.cast_pow,Nat.cast_mul,← max_div_div_right hd.le,
    sq,mul_div_cancel_right₀ _ hd.ne']

lemma target_bounds : (d:ℝ) ≤ target n d ∧ target n d ≤ 2*d := by
  have hd : (0:ℝ) < d := by exact_mod_cast s.dpos
  rw [s.target_eq]
  refine ⟨le_max_left _ _,max_le (by linarith) ?_⟩
  rw [div_le_iff₀ hd,mul_assoc,← sq]
  exact_mod_cast s.rounded.2.2

lemma target_pos : 0 < target n d :=
  lt_of_lt_of_le (by exact_mod_cast s.dpos) s.target_bounds.1

lemma target_sq : count n d*(n:ℝ) ≤ target n d ^ 2 := by
  have hd : (0:ℝ) < d := by exact_mod_cast s.dpos
  have hl := s.target_bounds.1
  have hu : count n d*(n:ℝ)/d ≤ target n d := s.target_eq.symm ▸ le_max_right _ _
  rw [sq]
  exact ((div_le_iff₀ hd).mp hu).trans (mul_le_mul_of_nonneg_left hl s.target_pos.le)

end Range
end FlatGraphs.OrbitPlane
end

/-! ## Rounding up in a tie and the two one-sided losses -/
noncomputable section
namespace FlatGraphs.OrbitPlane

variable {n d : ℕ}

lemma up_iff (hn : 0 < n) :
    up n d ↔ beta n d < 1 ∨
      (⌈beta n d⌉₊ - beta n d : ℝ)^2 ≤ beta n d * (beta n d - ⌊beta n d⌋₊) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hi : beta n d < 1 ↔ d^2 < n := by
    rw [beta,div_lt_iff₀ hp,one_mul]; norm_cast
  have hc := ceilQuot_mul (d^2) hn
  have hl := Nat.div_mul_le_self (d^2) n
  have e₁ : ceilQuot (d^2) n = ⌈beta n d⌉₊ := by
    rw [beta,← Nat.cast_pow]; exact ceilQuot_real (d^2) hn
  have e₂ : d^2/n = ⌊beta n d⌋₊ := by
    rw [beta,← Nat.cast_pow]; exact div_real (d^2) hn
  rw [up,decide_eq_true_eq,hi,← e₁,← e₂]
  apply or_congr_right
  rw [← Nat.cast_le (α := ℝ),Nat.cast_pow,Nat.cast_sub hc,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hl,Nat.cast_pow,Nat.cast_mul,beta]
  field_simp

def above (x : ℝ) := (⌈x⌉₊ - x : ℝ)/x
def below (x : ℝ) := Real.sqrt ((x - ⌊x⌋₊ : ℝ)/x)

def penalty (x : ℝ) := if x < 1 then above x else min (above x) (below x)

lemma compare_sq {x : ℝ} (hx : 0 < x) :
    (⌈x⌉₊ - x : ℝ)^2 ≤ x * (x - ⌊x⌋₊) ↔ above x ≤ below x := by
  have hp : 0 ≤ above x := div_nonneg (sub_nonneg.mpr (Nat.le_ceil x)) hx.le
  have hq := div_nonneg (sub_nonneg.mpr (Nat.floor_le hx.le)) hx.le
  rw [← sq_le_sq₀ hp (show 0 ≤ below x from Real.sqrt_nonneg _),
    below,Real.sq_sqrt hq,above,div_pow]
  field_simp

lemma nonnegative {x : ℝ} (hx : 0 < x) : 0 ≤ penalty x := by
  have hp : 0 ≤ above x := div_nonneg (sub_nonneg.mpr (Nat.le_ceil x)) hx.le
  unfold penalty
  split
  · exact hp
  · exact le_min hp (Real.sqrt_nonneg _)

namespace Range
variable (s : Range n d)
include s

lemma pos : 0 < beta n d := lt_of_lt_of_le (by norm_num) s.limits.1

theorem rounding :
    (up n d ∧ count n d = ⌈beta n d⌉₊ ∧ penalty (beta n d) = above (beta n d)) ∨
    (up n d = false ∧ 1 ≤ beta n d ∧ count n d = ⌊beta n d⌋₊ ∧
      penalty (beta n d) = below (beta n d)) := by
  by_cases hu : up n d
  · left
    refine ⟨hu,?_,?_⟩
    · rw [count,if_pos hu]
      rw [beta,← Nat.cast_pow]; exact ceilQuot_real (d^2) s.npos
    · rw [penalty]
      rw [up_iff s.npos,compare_sq s.pos] at hu
      split
      · rfl
      · exact min_eq_left (hu.resolve_left (by assumption))
  · right
    have hp := hu
    rw [up_iff s.npos,compare_sq s.pos,not_or] at hp
    refine ⟨Bool.eq_false_iff.mpr hu,le_of_not_gt hp.1,?_,?_⟩
    · rw [count,if_neg hu]
      rw [beta,← Nat.cast_pow]; exact div_real (d^2) s.npos
    · rw [penalty,if_neg hp.1,min_eq_right (le_of_not_ge hp.2)]

end Range
end FlatGraphs.OrbitPlane
end
