import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Tests
import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Words

/-! ## §3.4. Two minimal powers for the whole-direction supplement -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology

namespace Stage
variable (i : Stage)

abbrev ell := depth i.k
def b := Nat.clog base i.n
def m := Nat.clog (base^2) (2*base*i.H)
def P := base^i.m
def vol := base^i.b
def Q := base^(i.b-2*i.m)
def R := 200*i.P
def h := (i.H-i.R)*i.vol / ((i.P-1)*i.n)
def t := i.h*(i.P-1)

lemma base_sq : 1 < base^2 := one_lt_pow₀ base_large (by decide)
theorem fit : i.n ≤ i.vol := Nat.le_pow_clog base_large _
theorem b_min {c : ℕ} (hc : i.n ≤ base^c) : i.b ≤ c :=
  Nat.clog_le_of_le_pow hc
theorem vol_lt : i.vol < base*i.n := by
  have ht : 1 < i.n := lt_of_le_of_lt i.toInput.dPos i.valid.lt
  have hu : 0 < i.b := Nat.clog_pos base_large ht
  have he := Nat.pow_pred_clog_lt_self base_large ht
  exact (show i.vol = base * base^(i.b-1) by
    rw [← pow_succ',Nat.sub_add_cancel hu];rfl).trans_lt (Nat.mul_lt_mul_of_pos_left he base_pos)

theorem primary : 1 < 2*base*i.H :=
  lt_of_lt_of_le (by decide : 1 < 2*base) (Nat.le_mul_of_pos_right _ i.Hpos)
theorem m_pos : 0 < i.m := Nat.clog_pos base_sq i.primary
theorem Ppos : 0 < i.P := pow_pos base_pos _
theorem Pbig : base ≤ i.P := Nat.le_self_pow i.m_pos.ne' _
theorem Pgt : 1 < i.P := base_large.trans_le i.Pbig
theorem Qpos : 0 < i.Q := pow_pos base_pos _
theorem vol_pos : 0 < i.vol := pow_pos base_pos _
theorem P_sq : i.P^2 = (base^2)^i.m := by
  rw [P,← pow_mul,← pow_mul,mul_comm]
theorem P_lo : 2*base*i.H ≤ i.P^2 := by rw [i.P_sq]; exact Nat.le_pow_clog base_sq _
theorem m_min {c : ℕ} (hc : 2*base*i.H ≤ (base^c)^2) : i.m ≤ c := by
  rw [← pow_mul,mul_comm c,pow_mul] at hc
  exact Nat.clog_le_of_le_pow hc
theorem P_hi : i.P^2 < 2*base^3*i.H := by
  rw [i.P_sq,← Nat.sub_add_cancel i.m_pos,pow_succ']
  exact (Nat.mul_lt_mul_of_pos_left (Nat.pow_pred_clog_lt_self base_sq i.primary)
    (pow_pos base_pos _)).trans_eq (by ring)

theorem vol_eq (he : 2*i.m ≤ i.b) : i.P^2*i.Q = i.vol := by
  rw [P,Q,← pow_mul,mul_comm i.m,← pow_add,Nat.add_sub_of_le he]; rfl

theorem paid : i.t*i.n ≤ (i.H-i.R)*i.vol := by
  unfold t
  rw [mul_assoc]
  exact Nat.div_mul_le_self _ _

theorem less : (i.H-i.R)*i.vol < i.t*i.n + (i.P-1)*i.n := by
  have hp := Nat.mul_pos (Nat.sub_pos_of_lt i.Pgt) i.toInput.nPos
  have ht := Nat.lt_mul_div_succ ((i.H-i.R)*i.vol) hp
  rw [Nat.mul_succ,mul_comm ((i.P-1)*i.n),← mul_assoc] at ht
  exact ht

theorem t_le : i.t ≤ base*i.H := by
  apply Nat.le_of_mul_le_mul_right _ i.toInput.nPos
  exact i.paid.trans ((Nat.mul_le_mul (Nat.sub_le _ _) i.vol_lt.le).trans_eq (by ac_rfl))

theorem h_le : i.h ≤ i.P := by
  have hu := i.P_lo
  have he : i.P*(i.P-1)+i.P = i.P^2 := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel i.Ppos,sq]
  have ht : i.P ≤ i.P*(i.P-1) := Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt i.Pgt)
  have hq := i.t_le
  unfold t at hq
  apply Nat.le_of_mul_le_mul_right _ (Nat.sub_pos_of_lt i.Pgt)
  rw [mul_assoc] at hu
  omega

end Stage

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## §3.4. Uniform room for the projections and the repair -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology

namespace Stage
variable (i : Stage)

def cP := 2*base^3
def shrink := 3*(i.N^2+1)
def slowQ := cP^2*(9*i.N^64)
def upperV := 2*base*i.shrink^2

theorem below_P : i.r ≤ i.P^2*i.shrink := by
  have ht := (Nat.le_mul_of_pos_left i.H (by decide : 0 < 2*base)).trans i.P_lo
  exact i.r_le.trans (Nat.mul_le_mul_right _ ht)

theorem above_P : i.P^2 ≤ cP*i.H := i.P_hi.le

lemma lower_volume : i.P^4 ≤ i.vol*i.slowQ := by
  have ht := i.above_P.trans (Nat.mul_le_mul_left cP (i.hle.trans i.ok.small))
  calc
    _ = (i.P^2)^2 := by ring
    _ ≤ (cP*i.r)^2 := Nat.pow_le_pow_left ht _
    _ = cP^2*i.r^2 := mul_pow _ _ _
    _ ≤ cP^2*(i.vol*(9*i.N^64)) := Nat.mul_le_mul_left _ (i.r_sq_le.trans
          (Nat.mul_le_mul_right _ i.fit))
    _ = _ := by unfold slowQ;ring

lemma upper_volume : i.vol ≤ i.P^4*i.upperV := by
  calc
    _ ≤ base*(2*i.r^2) := i.vol_lt.le.trans (Nat.mul_le_mul_left _ i.n_le)
    _ ≤ base*(2*(i.P^2*i.shrink)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left i.below_P _))
    _ = _ := by unfold upperV;ring

variable {X : Stage → ℕ}

theorem under_P (h : Slow large r X) : ∀ᶠ j in large, X j < j.P := by
  filter_upwards [((h.pow 2).mul hslow).eliminate large_r 1] with j hj
  rw [pow_one] at hj
  exact (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    (lt_of_mul_lt_mul_right (hj.trans_le j.below_P) (by omega))

theorem under_H (h : Slow large r X) : ∀ᶠ j in large, X j*j.P < j.H := by
  filter_upwards [under_P ((Slow.const large_r cP).mul h)] with j hj
  have hu := Nat.mul_lt_mul_of_pos_right hj j.Ppos
  rw [mul_assoc] at hu
  exact lt_of_mul_lt_mul_left ((hu.trans_le (by rw [sq])).trans_le j.above_P) (Nat.zero_le _)

theorem Qslow : Slow large r slowQ := (Slow.const large_r (cP^2)).mul nslow
theorem Vslow : Slow large r upperV :=
  (Slow.const large_r (2*base)).mul (hslow.pow 2)

theorem under_vol (h : Slow large r X) : ∀ᶠ j in large, X j*j.P^3 < j.vol := by
  filter_upwards [under_P (h.mul Qslow)] with j hj
  have hu := Nat.mul_lt_mul_of_pos_right hj (pow_pos j.Ppos 3)
  rw [mul_right_comm,← pow_succ' j.P 3] at hu
  exact lt_of_mul_lt_mul_right (hu.trans_le j.lower_volume) (Nat.zero_le _)

theorem dimensions :
    ∀ᶠ j in large, 2*j.m+j.ell ≤ j.b ∧ j.b ≤ 5*j.m := by
  filter_upwards [under_vol Dslow,under_P Vslow] with j hl hu
  constructor <;> apply (Nat.pow_le_pow_iff_right base_large).mp
  · rw [pow_add,mul_comm 2 _,pow_mul,mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right j.Ppos (by decide : 2 ≤ 3))).trans hl.le
  · rw [mul_comm 5 _,pow_mul]
    exact j.upper_volume.trans ((Nat.mul_le_mul_left _ hu.le).trans_eq (pow_succ j.P 4).symm)

theorem under_Q (h : Slow large r X) : ∀ᶠ j in large, X j*j.P < j.Q := by
  filter_upwards [under_vol h,dimensions] with j hj hd
  rw [← j.vol_eq ((Nat.le_add_right _ _).trans hd.1),
    show X j*j.P^3 = j.P^2*(X j*j.P) by ring] at hj
  exact lt_of_mul_lt_mul_left hj (Nat.zero_le _)

theorem windows : ∀ᶠ j in large, j.R < j.H ∧ 500 ≤ j.R ∧ 30*j.R ≤ j.n ∧
    60*j.R < j.r ∧ 60*j.R < j.Q := by
  filter_upwards [under_P (Slow.const large_r 3),under_H (Slow.const large_r 12000),
    under_Q (Slow.const large_r 12000)] with j hs hh hq
  have hn := j.hle.trans_lt j.valid.lt
  have hr : j.H ≤ j.r := j.hle.trans j.ok.small
  unfold R
  omega

end Stage

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## The written cap costs a subpower in §3.5, even without an early prime -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology

/-- The *entire* search cap is subpower in the degree. This is useful
for the collision exponents, but is not a polynomial bound in the bits. -/
theorem Input.cap_slow : Slow Input.large Input.d (fun i => ceiling i.n i.d) := by
  intro e
  filter_upwards [Input.large_n.eventually (sublog_room (4*e+1) 2),
    Input.large_n.eventually (width_grow.eventually (eventually_ge_atTop 20))] with i h hw
  let w := width i.n
  have hp : 0 < w := lt_of_lt_of_le (by decide) hw
  have hcap : 2*(capBits i.n*e)+1 < i.N := by
    change 2*(w*(w+20)*e)+1 < i.N
    apply lt_of_le_of_lt _ h
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos (by positivity) 2))
    calc
      _ ≤ 2*(w*(w+w)*e)+w^2 := by
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left _ (Nat.add_le_add_left hw _)))) (one_le_pow₀ hp)
      _ = (4*e+1)*w^2 := by ring
  have hh : 2^(2*(capBits i.n*e)+1) ≤ 2*i.d^2 :=
    (below_bits (n:=i.n) hcap).le.trans i.valid.bot
  rw [pow_succ',mul_comm 2 (capBits i.n*e),pow_mul] at hh
  have ht := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    (Nat.le_of_mul_le_mul_left hh (by decide))
  exact ((cap_fits i.n i.d).power (le_refl e) : Trial.fits (capBits i.n*e)
    (ceiling i.n i.d ^ e)).trans ht

theorem Stage.cap_small : Slow Stage.large Stage.r Stage.p := by
  intro e
  filter_upwards [Stage.large_input.eventually (Input.cap_slow e)] with j h
  exact (Nat.pow_le_pow_left j.hit.right e).trans (h.trans j.ok.small)

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## The ratios of the Cayley, direction and fiber dimensions -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Filter Topology
set_option exponentiation.threshold 1024

namespace Stage

lemma width_zero {f : Stage → ℕ} (hf : Slow large r (fun i => base^(f i))) :
    Tendsto (fun i => (f i:ℝ)/i.m) large (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨t,ht⟩ := exists_nat_gt (1/ε)
  have ht' : 0 < (t:ℝ) := lt_trans (by positivity) ht
  filter_upwards [under_P (hf.pow t)] with i h
  have hm : (0:ℝ) < i.m := by exact_mod_cast i.m_pos
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply lt_trans _ ((div_lt_iff₀' ht').mpr ((div_lt_iff₀ he).mp ht))
  rw [div_lt_div_iff₀ hm ht',one_mul]
  rw [← pow_mul,P,Nat.pow_lt_pow_iff_right base_large] at h
  exact_mod_cast h

lemma small_excess {u v A : Stage → ℕ} (ha : Slow large r A)
    (h : ∀ᶠ i in large, base^(u i) ≤ base^(v i)*A i) :
    Slow large r (fun i => base^(u i-v i)) := by
  apply (ha.sup (Slow.const large_r 1)).mono
  filter_upwards [h] with i hi
  rcases le_total (v i) (u i) with h'|h'
  · apply le_trans _ (le_max_left _ _)
    apply Nat.le_of_mul_le_mul_left _ (pow_pos base_pos (v i))
    rwa [← pow_add,Nat.add_sub_of_le h']
  · rw [Nat.sub_eq_zero_of_le h',pow_zero]
    exact le_max_right _ _

theorem ell_zero : Tendsto (fun i : Stage => (i.ell:ℝ)/i.m) large (𝓝 0) :=
  width_zero Dslow

theorem b_limit : Tendsto (fun i : Stage => (i.b:ℝ)/i.m) large (𝓝 4) := by
  have hu : Slow large r (fun i => base^(i.b-i.m*4)) := by
    apply small_excess Vslow
    exact Eventually.of_forall fun i => by rw [pow_mul];exact i.upper_volume
  have hl : Slow large r (fun i => base^(i.m*4-i.b)) := by
    apply small_excess Qslow
    exact Eventually.of_forall fun i => by rw [pow_mul];exact i.lower_volume
  have ht := (width_zero hu).sub (width_zero hl)
  have hn := (tendsto_const_nhds (x := (4:ℝ))).add ht
  rw [sub_zero,add_zero] at hn
  refine hn.congr fun i => ?_
  have hm : (0:ℝ) < i.m := by exact_mod_cast i.m_pos
  rw [← sub_div]
  have he : ((i.b - i.m*4:ℕ):ℝ) - ↑(i.m*4-i.b) = (i.b:ℝ)-i.m*4 := by
    rcases le_total i.b (i.m*4) with h|h <;>
      simp only [Nat.sub_eq_zero_of_le h,Nat.cast_zero,Nat.cast_sub h,Nat.cast_mul,
        Nat.cast_ofNat] <;> ring
  rw [he]; field_simp; ring

end Stage

end FlatGraphs.OrbitPlane.Cayley
end
