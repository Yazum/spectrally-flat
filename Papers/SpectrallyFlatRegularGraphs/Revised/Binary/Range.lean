import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Rounding

/-! ## §4.1. Upper branch and the exact scale chosen by an integer comparison -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

def high (n d : ℕ) : Bool := decide (2*d < n ∧ 2 ≤ bits n ∧ n*(bits n)^64 < d^2)

structure Input where
  n : ℕ
  d : ℕ
  smaller : 2*d < n
  logSize : 2 ≤ bits n
  zone : n*(bits n)^64 < d^2

namespace Input
def large : Filter Input := Filter.comap Input.n atTop
abbrev N (i : Input) := bits i.n
def w (i : Input) := Nat.log 2 (i.d^2/i.n) / 8192
def U (i : Input) := 2^i.w
def V (i : Input) := max i.N i.U

variable (i : Input)
lemma dlt : i.d < i.n := by have := i.smaller;omega
lemma npos : 0 < i.n := Nat.zero_lt_of_lt i.dlt
lemma dpos : 0 < i.d := Nat.pos_of_ne_zero fun h => by simpa [h] using i.zone
lemma Npos : 0 < i.N := Nat.zero_lt_of_lt i.logSize
lemma Upos : 0 < i.U := pow_pos (by decide) _
lemma NU : i.N ≤ i.V := le_max_left _ _
lemma UV : i.U ≤ i.V := le_max_right _ _
lemma Vpos : 0 < i.V := i.Npos.trans_le i.NU
lemma checked : high i.n i.d := decide_eq_true ⟨i.smaller,i.logSize,i.zone⟩

lemma ratio_pos : 0 < i.d^2/i.n := by
  apply (Nat.le_div_iff_mul_le i.npos).mpr
  change 1*i.n ≤ i.d^2
  rw [one_mul]
  exact (Nat.le_mul_of_pos_right _ (pow_pos i.Npos _)).trans i.zone.le

lemma scale_lo : i.U^8192*i.n ≤ i.d^2 := by
  rw [U,← pow_mul]
  apply (Nat.le_div_iff_mul_le i.npos).mp
  exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans
    (Nat.pow_log_le_self _ i.ratio_pos.ne')

lemma scale_hi : i.d^2 < (2*i.U)^8192*i.n := by
  apply (Nat.div_lt_iff_lt_mul i.npos).mp
  rw [U,← pow_succ',← pow_mul]
  apply (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).trans_le
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.div_lt_iff_lt_mul (by decide : 0 < 8192)).mp (Nat.lt_succ_self _))

theorem scale_spec (j : ℕ) :
    2^(j*8192)*i.n ≤ i.d^2 ↔ j ≤ i.w := by
  constructor
  · intro h
    by_contra! h'
    refine (not_le_of_gt i.scale_hi) (h.trans' ?_)
    rw [U,← pow_succ',← pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h'))
  · intro h
    apply le_trans _ i.scale_lo
    rw [U,← pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h))

theorem U_le : i.U^8192 ≤ i.n :=
  Nat.le_of_mul_le_mul_right
    (i.scale_lo.trans (by rw [← sq]; exact Nat.pow_le_pow_left i.dlt.le 2)) i.npos

theorem V64 : i.n*i.V^64 ≤ i.d^2 := by
  rcases le_total i.N i.U with h|h
  · rw [V,max_eq_right h,mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right i.Upos (by decide : 64 ≤ 8192))).trans
      i.scale_lo
  rw [V,max_eq_left h]
  exact i.zone.le

theorem large_n : Tendsto Input.n large atTop := tendsto_comap
theorem large_N : Tendsto N large atTop := bits_grow.comp large_n
theorem large_V : Tendsto V large atTop := tendsto_atTop_mono NU large_N

theorem large_U : Tendsto U large atTop := by
  apply tendsto_atTop.2
  intro x
  filter_upwards [large_N.eventually (eventually_ge_atTop ((2*x)^8192))] with j hj
  by_contra! he
  have ha := hj.trans (Nat.le_self_pow (by decide : (64:ℕ) ≠ 0) j.N)
  have hb : (2*j.U)^8192 ≤ j.N^64 :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 he.le) _).trans ha
  have hh := j.scale_hi.trans_le (Nat.mul_le_mul_right j.n hb)
  rw [mul_comm _ j.n] at hh
  exact hh.not_ge j.zone.le

theorem long : ∀ᶠ j in large, j.V^8192 ≤ j.n := by
  filter_upwards [large_N.eventually (fraction_room 1 8192 2 (by decide))] with j h
  rcases le_total j.N j.U with hl|hl
  · rw [V,max_eq_right hl];exact j.U_le
  rw [V,max_eq_left hl]
  rw [one_mul] at h
  exact h.trans (below_bits (show j.N / 2 < j.N from Nat.div_lt_self j.Npos (by decide))).le

end Input

end FlatGraphs.Strips
end
