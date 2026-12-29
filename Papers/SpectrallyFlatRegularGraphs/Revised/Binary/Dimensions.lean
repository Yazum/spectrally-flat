import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Range

/-! ## The positive even extrema, quota and minimal number of cyclic differences -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

def B := 256*i.U
def b₀ := 2*Nat.log 64 (i.n/i.B)
def b₁ := 2*max 1 (Nat.clog 4 (ceilQuot (i.n*i.V^12) i.d))
def b := max i.b₀ i.b₁
def Q := 2^i.b
def ell := min i.b (2*Nat.log 16 (i.n/(i.B*i.Q)))
def S := 2^i.ell
def L := i.S^2*i.Q
def m := max 1 (ceilQuot (i.n-2*i.L) (2048*i.L))
def T := 2048*i.m + 2
def M := i.n/i.Q
def R := i.V^3*i.S
def t := (i.d-i.R)/i.M
def quota := i.S*((i.d-i.R)%i.M)/i.M

lemma Bpos : 0 < i.B := Nat.mul_pos (by decide) i.Upos
lemma Qpos : 0 < i.Q := pow_pos (by decide) _
lemma Spos : 0 < i.S := pow_pos (by decide) _
lemma Lpos : 0 < i.L := Nat.mul_pos (pow_pos i.Spos _) i.Qpos
lemma mpos : 0 < i.m := by unfold m; omega
lemma Tpos : 0 < i.T := by unfold T; omega
lemma b₁pos : 2 ≤ i.b₁ := Nat.le_mul_of_pos_right _ (by omega)
lemma bpos : 2 ≤ i.b := i.b₁pos.trans (le_max_right _ _)
lemma ell_le : i.ell ≤ i.b := min_le_left _ _
lemma b₀even : Even i.b₀ := even_two_mul _
lemma b₁even : Even i.b₁ := even_two_mul _
lemma beven : Even i.b := by
  unfold b; rcases le_total i.b₀ i.b₁ with h|h
  · rw [max_eq_right h]; exact i.b₁even
  rw [max_eq_left h]; exact i.b₀even

lemma even : Even i.ell := by
  unfold ell
  rcases le_total i.b (2*Nat.log 16 (i.n/(i.B*i.Q))) with h|h
  · rw [min_eq_left h]; exact i.beven
  rw [min_eq_right h]; exact even_two_mul _

theorem b₀_max {e : ℕ} (he : Even e) (h : i.B*(2^e)^3 ≤ i.n) : e ≤ i.b₀ := by
  obtain ⟨k,rfl⟩ := he
  rw [← two_mul]
  rw [← two_mul,← pow_mul,show 2*k*3 = 6*k by omega,pow_mul, mul_comm] at h
  exact Nat.mul_le_mul_left 2 (Nat.le_log_of_pow_le (by decide)
    ((Nat.le_div_iff_mul_le i.Bpos).mpr h))

theorem b₁_min {e : ℕ} (hp : 0 < e) (he : Even e) (h : i.n*i.V^12 ≤ 2^e*i.d) :
    i.b₁ ≤ e := by
  obtain ⟨k,rfl⟩ := he
  rw [← two_mul,pow_mul] at h
  rw [← two_mul]
  exact Nat.mul_le_mul_left 2 (max_le (by omega)
    (Nat.clog_le_of_le_pow ((ceilQuot_le _ i.dpos _).mpr h)))

theorem b₁_valid : i.n*i.V^12 ≤ 2^i.b₁*i.d := by
  rw [b₁,pow_mul]
  apply (ceilQuot_le _ i.dpos _).mp
  exact (Nat.le_pow_clog (by decide : 1 < 4) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

theorem Qlo : i.n*i.V^12 ≤ i.Q*i.d :=
  i.b₁_valid.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

theorem ell_max {e : ℕ} (he : Even e) (hb : e ≤ i.b) (h : i.B*(2^e)^2*i.Q ≤ i.n) :
    e ≤ i.ell := by
  apply le_min hb
  obtain ⟨k,rfl⟩ := he
  rw [← two_mul,← pow_mul,show 2*k*2 = 4*k by omega,pow_mul,mul_comm i.B,mul_assoc] at h
  rw [← two_mul]
  exact Nat.mul_le_mul_left 2 (Nat.le_log_of_pow_le (by decide)
    ((Nat.le_div_iff_mul_le (Nat.mul_pos i.Bpos i.Qpos)).mpr h))

theorem m_min {x : ℕ} (hp : 0 < x) (h : i.n ≤ (2048*x+2)*i.L) :
    i.m ≤ x := by
  apply max_le hp
  rw [ceilQuot_le _ (Nat.mul_pos (by decide) i.Lpos),Nat.sub_le_iff_le_add]
  rwa [add_mul,mul_comm 2048,mul_assoc] at h

theorem cover : i.n ≤ i.T*i.L := by
  rw [T,add_mul,mul_comm 2048,mul_assoc,← Nat.sub_le_iff_le_add]
  exact (ceilQuot_le _ (Nat.mul_pos (by decide) i.Lpos) _).mp (le_max_right _ _)

end Input

end FlatGraphs.Strips
end

/-! ## Maximality, minimality and the sharp upper endpoint for both label cases -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

lemma b₀_valid (h : i.B ≤ i.n) : i.B*(2^i.b₀)^3 ≤ i.n := by
  rw [b₀,← pow_mul,mul_comm i.B]
  generalize hx : Nat.log 64 (i.n/i.B) = k
  rw [show 2*k*3 = 6*k by omega,pow_mul,← Nat.le_div_iff_mul_le i.Bpos]
  rw [← hx]
  exact Nat.pow_log_le_self 64 (ne_of_gt
    ((Nat.le_div_iff_mul_le i.Bpos).mpr (by change 1*i.B ≤ i.n; rw [one_mul];exact h)))

lemma ell_valid (h : i.B*i.Q ≤ i.n) : i.B*i.L ≤ i.n := by
  rw [L,← mul_assoc,mul_comm i.B,mul_assoc,← Nat.le_div_iff_mul_le (Nat.mul_pos i.Bpos i.Qpos)]
  have hu := Nat.pow_log_le_self 16 (ne_of_gt
    (show 1 ≤ i.n/(i.B*i.Q) from (Nat.le_div_iff_mul_le (Nat.mul_pos i.Bpos i.Qpos)).mpr
      (by rw [one_mul]; exact h)))
  apply le_trans _ hu
  rw [S,← pow_mul,show 16 = 2^4 from rfl,← pow_mul 2 4]
  exact Nat.pow_le_pow_right (by decide) (by change i.ell*2 ≤ 4*Nat.log 16 (i.n/(i.B*i.Q)); unfold ell;omega)

lemma Qhi (h : i.b₀ < i.b) (hp : 2 ≤ i.b₀) : i.Q*i.d < 4*i.n*i.V^12 := by
  obtain ⟨k,hk⟩ := i.beven
  by_contra! hh
  have ht : i.n*i.V^12 ≤ 2^(i.b-2)*i.d := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
    rw [← mul_assoc,← mul_assoc,show 4*2^(i.b-2) = i.Q by
      change 2^2*2^(i.b-2) = 2^i.b
      rw [← pow_add,Nat.add_sub_of_le i.bpos]]
    exact hh
  have he : Even (i.b-2) := ⟨k-1, by omega⟩
  have hz := i.b₁_min (by omega) he ht
  have hb : i.b₁ = i.b := (max_eq_right (show i.b₀ ≤ i.b₁ by unfold b at h;omega)).symm
  omega

lemma main_end (he : i.b = i.b₀) : i.n < 64*i.B*i.Q^3 := by
  by_contra! h
  have hl : i.B*(2^(i.b+2))^3 ≤ i.n := by
    rw [pow_add,mul_pow]
    refine le_trans (le_of_eq ?_) h
    unfold Q;ring
  have := i.b₀_max (i.beven.add (by decide)) hl
  omega

lemma extra_end (he : i.ell < i.b) : i.n < 16*i.B*i.L := by
  obtain ⟨x,hx⟩ := i.beven
  obtain ⟨y,hy⟩ := i.even
  by_contra! h
  have hl : i.B*(2^(i.ell+2))^2*i.Q ≤ i.n := by
    rw [pow_add,mul_pow]
    refine le_trans (le_of_eq ?_) h
    unfold L S;ring
  have := i.ell_max (i.even.add (by decide)) (by omega) hl
  omega

lemma first_eq (hb : i.B ≤ i.n) (he : i.b = i.b₀) : i.ell = i.b := by
  apply le_antisymm i.ell_le
  apply i.ell_max i.beven le_rfl
  rw [Q,mul_assoc,← pow_succ,he]
  exact i.b₀_valid hb

lemma last_lt (hf : i.B*i.Q ≤ i.n) (he : i.b₀ < i.b) : i.ell < i.b := by
  apply lt_of_le_of_ne i.ell_le
  intro hh
  have hu := i.ell_valid hf
  rw [L,S,hh,Q,← pow_succ] at hu
  exact he.not_ge (i.b₀_max i.beven hu)

theorem span : i.n < 64*i.B*i.L := by
  rcases lt_or_eq_of_le i.ell_le with h|h
  · exact (i.extra_end h).trans_le (by gcongr;decide)
  by_contra! ht
  have hp := i.b₀_max (i.beven.add (by decide : Even 2)) (by
    refine le_trans (le_of_eq ?_) ht
    rw [L,S,h,Q,pow_add];ring)
  have := le_max_left i.b₀ i.b₁
  unfold b at hp; omega

end Input

end FlatGraphs.Strips
end

/-! ## Both label branches, without assuming the even extrema are nonempty -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

/-- Sufficient eventual conditions for analysis, not extra tests. -/
structure Long : Prop where
  big : 65536 ≤ i.U
  room : i.V^8192 ≤ i.n

lemma eventually_long : ∀ᶠ j in large, j.Long := by
  filter_upwards [large_U.eventually (eventually_ge_atTop 65536),long] with j hu hn
  exact ⟨hu,hn⟩

variable {i}
namespace Long
variable (g : i.Long)
include g

lemma bigV : 65536 ≤ i.V := g.big.trans i.UV
lemma B2 : 64*i.B ≤ i.V^2 := by
  rw [B,← mul_assoc,sq]
  exact Nat.mul_le_mul (by have := g.bigV; omega) i.UV

lemma space {j : ℕ} (hj : j ≤ 8192) : i.V^j ≤ i.n :=
  (Nat.pow_le_pow_right i.Vpos hj).trans g.room

lemma dspace : i.V^4096 ≤ i.d := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  rw [← pow_mul]
  exact g.room.trans ((Nat.le_mul_of_pos_right _ (pow_pos i.Vpos _)).trans i.V64)

lemma b₀pos : 2 ≤ i.b₀ := by
  apply i.b₀_max (by decide)
  rw [mul_comm]
  exact g.B2.trans (g.space (by decide))

lemma Bn : i.B ≤ i.n :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 64)).trans (g.B2.trans (g.space (by decide)))

lemma ready : i.B*i.Q ≤ i.n := by
  rcases lt_or_eq_of_le (show i.b₀ ≤ i.b from le_max_left _ _) with h|h
  · apply Nat.le_of_mul_le_mul_right _ i.dpos
    calc
      _ = i.B*(i.Q*i.d) := Nat.mul_assoc _ _ _
      _ ≤ i.B*(4*i.n*i.V^12) := Nat.mul_le_mul_left _ (i.Qhi h g.b₀pos).le
      _ = i.n*((4*i.B)*i.V^12) := by ring
      _ ≤ i.n*(i.V^2*i.V^12) := Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right i.B (by decide : 4 ≤ 64)).trans g.B2))
      _ ≤ _ := by
        rw [← pow_add]
        exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right i.Vpos
          (by decide : 2+12 ≤ 4096)).trans g.dspace)
  rw [Q,← h]
  exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _)).trans
    (i.b₀_valid g.Bn)

lemma lower : i.B*i.L ≤ i.n := i.ell_valid g.ready

lemma extra_Q (h : i.ell < i.b) : i.Q*i.d < 4*i.n*i.V^12 := by
  apply i.Qhi _ g.b₀pos
  apply lt_of_le_of_ne (le_max_left _ _)
  exact fun he => h.ne (i.first_eq g.Bn he.symm)

lemma gap (h : i.ell < i.b) : i.d < 64*i.B*i.S^2*i.V^12 := by
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le i.n)
  calc
    _ < 16*i.B*i.L*i.d := Nat.mul_lt_mul_of_pos_right (i.extra_end h) i.dpos
    _ = 16*i.B*i.S^2*(i.Q*i.d) := by unfold L; ring
    _ < 16*i.B*i.S^2*(4*i.n*i.V^12) :=
      Nat.mul_lt_mul_of_pos_left (g.extra_Q h)
        (Nat.mul_pos (Nat.mul_pos (by decide) i.Bpos) (pow_pos i.Spos _))
    _ = _ := by ring

lemma broad (h : i.ell < i.b) : i.d < i.V^14*i.S^2 :=
  (g.gap h).trans_le (by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ g.B2).trans_eq
      (pow_add i.V 2 12).symm))

lemma slots : i.Q ≤ i.S^2 := by
  rcases lt_or_eq_of_le i.ell_le with h|h
  · have hz : i.d*(i.Q*i.d) < i.S^2*(i.V^14*(4*i.n*i.V^12)) := by
      rw [mul_comm (i.S^2)]
      exact (Nat.mul_lt_mul_of_pos_left (g.extra_Q h) i.dpos).trans_le (by
        apply (Nat.mul_le_mul_right _ (g.broad h).le).trans_eq
        ring)
    have ht : i.V^14*(4*i.n*i.V^12) ≤ i.n*i.V^64 := by
      calc
        _ = i.n*(4*i.V^26) := by ring
        _ ≤ i.n*(i.V*i.V^26) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (by have := g.bigV; omega))
        _ ≤ _ := by
          rw [← pow_succ']
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right i.Vpos (by decide))
    rw [show i.d*(i.Q*i.d) = i.Q*i.d^2 by ring] at hz
    exact Nat.le_of_mul_le_mul_right (hz.le.trans
      (Nat.mul_le_mul_left _ (ht.trans i.V64))) (pow_pos i.dpos _)
  rw [S,h]
  exact Nat.le_self_pow (by decide) _

end Long

end Input

end FlatGraphs.Strips
end

/-! ## Dimensions and overshoot, with absolute constants before taking limits -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

theorem m_le : i.m ≤ 8*i.U+1 := by
  apply i.m_min (by omega)
  apply i.span.le.trans
  apply Nat.mul_le_mul_right
  unfold B
  omega

lemma typeBound : i.T ≤ 20000*i.U := by
  have := i.m_le
  have := i.Upos
  unfold T
  omega

lemma m_growth (h : i.B*i.L ≤ i.n) : i.U ≤ 9*i.m := by
  have hv := Nat.le_of_mul_le_mul_right (h.trans i.cover) i.Lpos
  have := i.mpos
  unfold B T at hv; omega

lemma overshoot (hu : 16 ≤ i.U) (h : i.B*i.L ≤ i.n) :
    i.T*i.L < i.n+2048*i.L := by
  have hm : 2 ≤ i.m := by have := i.m_growth h;omega
  by_contra! he
  have hs : i.n ≤ (2048*(i.m-1)+2)*i.L := by
    have hh : i.T = 2048*(i.m-1)+2+2048 := by unfold T;omega
    rw [hh,add_mul] at he
    exact Nat.le_of_add_le_add_right he
  have := i.m_min (by omega) hs
  omega

lemma relative (hu : 16 ≤ i.U) (h : i.B*i.L ≤ i.n) :
    i.T*i.L*i.U < (i.U+8)*i.n := by
  apply (Nat.mul_lt_mul_of_pos_right (i.overshoot hu h) i.Upos).trans_le
  rw [add_mul,add_mul,mul_comm i.n i.U]
  apply Nat.add_le_add_left
  rw [show 2048*i.L*i.U = 8*(i.B*i.L) by unfold B;ring]
  exact Nat.mul_le_mul_left _ h

namespace Long
variable {i} (g : i.Long)
include g

theorem fourth : i.n < i.S^4 := by
  rcases lt_or_eq_of_le i.ell_le with h|h
  · have hl : i.n*i.V^64 < i.S^4*i.V^28 :=
      i.V64.trans_lt ((Nat.pow_lt_pow_left (g.broad h) (by decide : (2:ℕ) ≠ 0)).trans_eq
        (by rw [mul_pow,← pow_mul,← pow_mul,mul_comm]))
    exact lt_of_mul_lt_mul_right
      ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right i.Vpos (by decide : 28 ≤ 64))).trans_lt hl)
      (Nat.zero_le _)
  have ha : i.n < i.V^2*i.S^3 := by
    apply i.span.trans_le
    have he : i.L = i.S^3 := by rw [L,S,h,Q,pow_succ _ 2]
    rw [he];exact Nat.mul_le_mul_right _ g.B2
  have hc : i.V^2 ≤ i.S := by
    by_contra! hx
    apply not_le_of_gt ha
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx.le 3)).trans
      (by rw [← pow_mul,← pow_add];exact g.space (by decide))
  exact ha.trans_le ((Nat.mul_le_mul_right _ hc).trans_eq (pow_succ' _ 3).symm)

theorem cell : i.V^2048 ≤ i.S := by
  apply (Nat.pow_le_pow_iff_left (by decide : (4:ℕ) ≠ 0)).mp
  rw [← pow_mul]
  exact g.room.trans g.fourth.le

lemma scale {j : ℕ} (hj : j ≤ 2048) : i.V^j ≤ i.S :=
  (Nat.pow_le_pow_right i.Vpos hj).trans g.cell

lemma Slarge : i.V ≤ i.S := (Nat.le_self_pow (by decide : (2048:ℕ) ≠ 0) _).trans g.cell

theorem ell_large : i.N ≤ 4*i.ell := by
  apply Nat.clog_le_of_le_pow
  rw [mul_comm,pow_mul]
  exact g.fourth.le

theorem b_le : i.b ≤ 2*i.ell := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [mul_comm 2,pow_mul]
  exact g.slots

theorem T_le : i.T ≤ i.V^2 := by
  rw [sq]
  exact i.typeBound.trans (Nat.mul_le_mul (by have := g.bigV;omega) i.UV)

end Long

end Input

end FlatGraphs.Strips
end
