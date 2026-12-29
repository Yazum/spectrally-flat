import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Dimensions

/-! ## Controlling the floor, the remainder and both sides of the target density -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

lemma Mlo (h : i.B*i.L ≤ i.n) : i.B*i.S^2 ≤ i.M :=
  (Nat.le_div_iff_mul_le i.Qpos).mpr (by rwa [mul_assoc])

lemma Mle : i.M ≤ i.T*i.S^2 :=
  Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self _ _).trans
    (by rw [mul_assoc];exact i.cover)) i.Qpos

lemma rem_lt (h : 0 < i.M) : i.quota < i.S :=
  (Nat.div_lt_iff_lt_mul h).mpr (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ h) i.Spos)

lemma quota_exact (h : 0 < i.M) :
    (i.t*i.S+i.quota)*i.M ≤ (i.d-i.R)*i.S ∧
    (i.d-i.R)*i.S < (i.t*i.S+i.quota)*i.M+i.M := by
  have eq : (i.d-i.R)*i.S = i.t*i.S*i.M+i.S*((i.d-i.R)%i.M) := by
    have ht := congrArg (fun v => i.S*v) (Nat.mod_add_div (i.d-i.R) i.M)
    dsimp at ht
    rw [mul_comm,← ht]
    unfold t
    ring
  rw [eq,add_mul]
  constructor
  · exact Nat.add_le_add_left (Nat.div_mul_le_self _ _) _
  rw [add_assoc]
  apply Nat.add_lt_add_left
  rw [← Nat.succ_mul]
  exact (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self i.quota)

namespace Long
variable {i} (g : i.Long)
include g

theorem Mpos : 0 < i.M :=
  (Nat.mul_pos i.Bpos (pow_pos i.Spos _)).trans_le (i.Mlo g.lower)

theorem reserve : i.R ≤ i.M := by
  apply le_trans _ (i.Mlo g.lower)
  exact (Nat.mul_le_mul_right _ (g.scale (by decide : 3 ≤ 2048))).trans
    (by rw [← sq];exact Nat.le_mul_of_pos_left _ i.Bpos)

omit g in
theorem paid : i.V^12*i.M ≤ i.d := by
  apply Nat.le_of_mul_le_mul_right _ i.Qpos
  rw [mul_assoc,mul_comm i.d]
  exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)).trans
    (by rw [mul_comm];exact i.Qlo)

theorem ready_degree : i.R < i.d := by
  apply g.reserve.trans_lt
  exact (lt_mul_of_one_lt_left g.Mpos
    (one_lt_pow₀ (by have := g.bigV;omega : 1 < i.V) (by decide : (12:ℕ) ≠ 0))).trans_le (paid (i := i))

theorem Qsmall : 2*(i.d*i.Q) ≤ i.S*i.n := by
  rcases lt_or_eq_of_le i.ell_le with h|h
  · rw [mul_comm i.d i.Q]
    apply (Nat.mul_le_mul_left 2 (g.extra_Q h).le).trans
    have hh : 8*i.V^12 ≤ i.S :=
      (Nat.mul_le_mul_right _ (show 8 ≤ i.V by have := g.bigV;omega)).trans
        (by rw [← pow_succ'];exact g.scale (by decide))
    exact (le_of_eq (by ring : 2*(4*i.n*i.V^12) = 8*i.V^12*i.n)).trans
      (Nat.mul_le_mul_right _ hh)
  rw [S,h,← mul_assoc,mul_comm _ i.n]
  exact Nat.mul_le_mul_right _ i.smaller.le

theorem t_upper : i.t*i.n ≤ i.d*i.Q := by
  have hq : i.d*i.Q ≤ i.R*i.n := by
    have hh : i.S ≤ i.R := Nat.le_mul_of_pos_left _ (pow_pos i.Vpos _)
    exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      (g.Qsmall.trans (Nat.mul_le_mul_right _ hh))
  have hb : i.d*i.n ≤ i.d*i.Q*i.M+i.R*i.n := by
    have hv : i.n ≤ (i.M+1)*i.Q :=
      ((Nat.div_lt_iff_lt_mul i.Qpos).mp (Nat.lt_succ_self i.M)).le
    apply (Nat.mul_le_mul_left _ hv).trans
    rw [Nat.succ_mul,mul_add,mul_comm i.M,← mul_assoc]
    exact Nat.add_le_add_left hq _
  apply Nat.le_of_mul_le_mul_right _ g.Mpos
  rw [mul_right_comm]
  apply (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans
  rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
  exact hb

theorem t_lower : i.d*i.Q ≤ (i.t+2)*i.n := by
  have ht : i.d-i.R ≤ (i.t+1)*i.M :=
    ((Nat.div_lt_iff_lt_mul g.Mpos).mp (Nat.lt_succ_self i.t)).le
  have hh : i.d ≤ (i.t+2)*i.M := by
    rw [Nat.succ_mul,← Nat.sub_le_iff_le_add]
    exact (Nat.sub_le_sub_left g.reserve _).trans ht
  exact (Nat.mul_le_mul_right _ hh).trans (by
    rw [mul_assoc];exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))

theorem many : i.V^12 ≤ 2*i.t := by
  have hq : i.V^12 ≤ i.t+2 := Nat.le_of_mul_le_mul_right
    (by rw [mul_comm (i.V^12)];exact i.Qlo.trans (by rw [mul_comm i.Q];exact g.t_lower))
    i.npos
  have := g.bigV.trans (Nat.le_self_pow (by decide : (12:ℕ) ≠ 0) _)
  omega

theorem few : 2*i.t ≤ i.S :=
  Nat.le_of_mul_le_mul_right (by rw [mul_assoc]; exact
    (Nat.mul_le_mul_left 2 g.t_upper).trans g.Qsmall) i.npos

theorem extra_few (h : i.ell < i.b) : i.t < 4*i.V^12 := by
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le i.n)
  apply g.t_upper.trans_lt
  rw [mul_comm i.d,mul_right_comm 4]
  exact g.extra_Q h

end Long

end Input

end FlatGraphs.Strips
end

/-! ## §4.6. Integer versions of the short-interval and full-row tests -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

def rowCheck : Prop := 20*((i.t+i.S)*i.S+i.M) ≤ i.R*i.S
def bandCheck : Prop :=
  20*((60*i.R+2*i.Q)*(i.d*i.Q-i.t*i.n+i.n)+
    2*((i.t+1)*i.n+i.d*i.Q)*i.Q) ≤ i.R*i.Q*i.n

lemma SQ : i.S ≤ i.Q := Nat.pow_le_pow_right (by decide) i.ell_le

namespace Long
variable {i} (g : i.Long)
include g

lemma Rbig : 65536*i.S ≤ i.R :=
  Nat.mul_le_mul_right _ (g.bigV.trans (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _))

lemma span : 30*i.R ≤ i.n := by
  have hl : 30*i.V^3 ≤ i.S :=
    (Nat.mul_le_mul_right _ (show 30 ≤ i.V by have := g.bigV;omega)).trans
      (by rw [← pow_succ']; exact g.scale (by decide))
  rw [R,← mul_assoc]
  have hu : i.S*i.S ≤ i.B*i.S^2 := by rw [← sq];exact Nat.le_mul_of_pos_left _ i.Bpos
  exact (Nat.mul_le_mul_right _ hl).trans (hu.trans ((i.Mlo g.lower).trans (Nat.div_le_self _ _)))

theorem row : i.rowCheck := by
  have hh : 20*(2+i.T) ≤ i.V^3 := by
    have hq := g.T_le
    have hb : 65536 ≤ i.V^2 := g.bigV.trans (Nat.le_self_pow (by decide) _)
    have hx : 65536*i.V^2 ≤ i.V^3 :=
      (Nat.mul_le_mul_right _ g.bigV).trans_eq (pow_succ' _ 2).symm
    omega
  unfold rowCheck
  calc
    _ ≤ 20*((i.S+i.S)*i.S+i.T*i.S^2) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.add_le_add_right (by have := g.few;omega) _)) i.Mle)
    _ = 20*(2+i.T)*i.S^2 := by ring
    _ ≤ i.V^3*i.S^2 := Nat.mul_le_mul_right _ hh
    _ = _ := by rw [R];ring

lemma budget : 20*(180*i.R+6*i.Q+6*i.S*i.Q) ≤ i.R*i.Q := by
  have h₁ : 65536*i.R ≤ i.R*i.Q :=
    (Nat.mul_le_mul_right _ (g.bigV.trans (g.Slarge.trans i.SQ))).trans_eq (mul_comm _ _)
  have h₂ := Nat.mul_le_mul_right i.Q g.Rbig
  have h₃ := Nat.le_mul_of_pos_left i.Q i.Spos
  rw [mul_assoc 65536] at h₂
  rw [mul_assoc 6 i.S]
  omega

theorem band : i.bandCheck := by
  have he : i.d*i.Q-i.t*i.n+i.n ≤ 3*i.n := by
    have h := g.t_lower
    rw [add_mul] at h
    omega
  have hf : (i.t+1)*i.n+i.d*i.Q ≤ 3*i.S*i.n := by
    have ht : i.t+1 ≤ 2*i.S := by have := i.Spos;have := g.few;omega
    have hu := Nat.mul_le_mul_right i.n ht
    rw [mul_assoc 2 i.S] at hu
    have := g.Qsmall
    rw [mul_assoc 3 i.S]
    omega
  unfold bandCheck
  apply le_trans _ (Nat.mul_le_mul_right i.n g.budget)
  exact (Nat.mul_le_mul_left 20 (Nat.add_le_add (Nat.mul_le_mul_left _ he)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hf)))).trans_eq (by ring)

end Long

end Input

end FlatGraphs.Strips
end

/-! ## The common dimension and repair gate uses integer comparisons only -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

structure Pass : Prop where
  first : 2 ≤ i.b₀
  u : 16 ≤ i.U
  depth : i.N ≤ 5*i.ell
  extension : i.b ≤ 2*i.ell
  mass : i.B*i.L ≤ i.n
  manyTypes : i.T ≤ i.V^2
  cells : 0 < i.M
  paid : i.R < i.d
  minR : 500 ≤ i.R
  span : 30*i.R ≤ i.n
  tmin : i.V^12 ≤ 2*i.t
  tmax : i.t*i.n ≤ i.d*i.Q
  half : 2*i.t ≤ i.S
  extra : i.ell < i.b → i.t < 4*i.V^12
  row : i.rowCheck
  band : i.bandCheck

instance : Decidable i.rowCheck := by unfold rowCheck;infer_instance
instance : Decidable i.bandCheck := by unfold bandCheck;infer_instance

def gate : Bool := decide (2 ≤ i.b₀ ∧ 16 ≤ i.U ∧ i.N ≤ 5*i.ell ∧ i.b ≤ 2*i.ell ∧
    i.B*i.L ≤ i.n ∧ i.T ≤ i.V^2 ∧ 0 < i.M ∧ i.R < i.d ∧
    500 ≤ i.R ∧ 30*i.R ≤ i.n ∧ i.V^12 ≤ 2*i.t ∧ i.t*i.n ≤ i.d*i.Q ∧ 2*i.t ≤ i.S ∧
    (i.ell < i.b → i.t < 4*i.V^12) ∧ i.rowCheck ∧ i.bandCheck)

theorem gate_iff : i.gate ↔ i.Pass := by
  rw [gate,decide_eq_true_eq]
  exact ⟨fun ⟨a,b,c,d,e,f,g,h,j,k,l,m,p,q,r,s⟩ => ⟨a,b,c,d,e,f,g,h,j,k,l,m,p,q,r,s⟩,
    fun h => ⟨h.first,h.u,h.depth,h.extension,h.mass,h.manyTypes,h.cells,h.paid,
      h.minR,h.span,h.tmin,h.tmax,h.half,h.extra,h.row,h.band⟩⟩

theorem all_gates {j : Input} (g : j.Long) : j.Pass := by
  have hl := j.Spos
  have hu := g.big
  have hb := g.Rbig
  exact ⟨g.b₀pos,by omega,g.ell_large.trans (by omega),g.b_le,g.lower,g.T_le,
    g.Mpos,g.ready_degree,by omega,g.span,g.many,g.t_upper,g.few,g.extra_few,g.row,g.band⟩

theorem pass_eventually : ∀ᶠ j in large, j.Pass :=
  eventually_long.mono fun _ => all_gates

namespace Pass
variable {i} (p : i.Pass)
include p

lemma ell_pos : 0 < i.ell := by have := i.Npos; have := p.depth; omega
lemma t_pos : 0 < i.t := by have := pow_pos i.Vpos 12;have := p.tmin;omega
lemma S_big : 16 ≤ i.S := by
  have h := (p.u.trans i.UV).trans (Nat.le_self_pow (by decide : (12:ℕ) ≠ 0) _)
  exact (h.trans p.tmin).trans p.half
lemma bi : i.b ≤ i.N := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.le_mul_of_pos_left i.Q (pow_pos i.Spos 2)).trans
    ((Nat.le_mul_of_pos_left i.L i.Bpos).trans (p.mass.trans (bits_power i.n)))
lemma ei : i.ell ≤ i.N := i.ell_le.trans p.bi
lemma quota : i.quota < i.S := i.rem_lt p.cells
lemma near_size : i.n ≤ i.T*i.L ∧ i.T*i.L < i.n+2048*i.L ∧
    i.T*i.L*i.U < (i.U+8)*i.n := ⟨i.cover,i.overshoot p.u p.mass,i.relative p.u p.mass⟩

end Pass

end Input

end FlatGraphs.Strips
end

/-! ## Reconcile the rational tests with the real row and interval errors -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

abbrev p := (i.d:ℝ)/i.n
abbrev pQ := i.p*i.Q
abbrev p₀ := (i.t:ℝ)/i.S
abbrev load := (i.t:ℝ)+i.quota/i.S

lemma nR : 0 < (i.n:ℝ) := by exact_mod_cast i.npos
lemma dR : 0 < (i.d:ℝ) := by exact_mod_cast i.dpos
lemma QR : 0 < (i.Q:ℝ) := by exact_mod_cast i.Qpos
lemma SR : 0 < (i.S:ℝ) := by exact_mod_cast i.Spos
lemma TR : 0 < (i.T:ℝ) := by exact_mod_cast i.Tpos
lemma UR : 0 < (i.U:ℝ) := by exact_mod_cast i.Upos
lemma VR : 0 < (i.V:ℝ) := by exact_mod_cast i.Vpos
lemma p_pos : 0 < i.p := div_pos i.dR i.nR
lemma p_half : i.p ≤ 1/2 := by
  rw [p,div_le_div_iff₀ i.nR (by norm_num),one_mul,mul_comm]
  exact_mod_cast i.smaller.le

lemma exactScale : FlatGraphs.scale i.n i.d ^ 2 = i.d*(1-i.p) := by
  apply mul_left_cancel₀ i.nR.ne'
  rw [scale_sq i.dlt,p]
  have := i.nR
  field_simp

namespace Pass
variable {i} (g : i.Pass)
include g

lemma floor : (i.t:ℝ) ≤ i.pQ := by
  rw [pQ,p,div_mul_eq_mul_div,le_div_iff₀ i.nR]
  exact_mod_cast g.tmax

lemma row_check : (i.t:ℝ)+i.S+i.M/i.S ≤ i.R/20 := by
  rw [← mul_le_mul_iff_left₀ i.SR,add_mul,div_mul_cancel₀ _ i.SR.ne',div_mul_eq_mul_div,
    le_div_iff₀ (by norm_num : (0:ℝ)<20),mul_comm _ 20]
  exact_mod_cast g.row

lemma band_check :
    (60*(i.R:ℝ)/i.Q+2)*(|(i.t:ℝ)-i.pQ|+1)+2*(i.t+1+i.pQ) ≤ i.R/20 := by
  have hn := i.nR
  have hq := i.QR
  have hb := Nat.cast_sub (R := ℝ) g.tmax
  have ht : (20:ℝ)*((60*i.R+2*i.Q)*(((i.d*i.Q-i.t*i.n:ℕ):ℝ)+i.n)+
      2*((i.t+1:ℝ)*i.n+i.d*i.Q)*i.Q) ≤ i.R*i.Q*i.n := by exact_mod_cast g.band
  rw [hb] at ht
  push_cast at ht
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr g.floor),pQ,p]
  field_simp
  linarith only [ht]

lemma load_range :
    0 ≤ (i.d:ℝ)-i.R-i.M*i.load ∧
    (i.d:ℝ)-i.R-i.M*i.load < i.M/i.S := by
  obtain ⟨hl,hu⟩ := i.quota_exact g.cells
  have e : (↑(i.d-i.R):ℝ) = (i.d:ℝ)-i.R := Nat.cast_sub g.paid.le
  have h₁ : ((i.t:ℝ)*i.S+i.quota)*i.M ≤ ((i.d-i.R:ℕ):ℝ)*i.S := by exact_mod_cast hl
  have h₂ : ((i.d-i.R:ℕ):ℝ)*i.S < ((i.t:ℝ)*i.S+i.quota)*i.M+i.M := by exact_mod_cast hu
  rw [e] at h₁ h₂
  rw [← mul_le_mul_iff_left₀ i.SR,zero_mul,lt_div_iff₀ i.SR,load,sub_mul,mul_assoc (i.M:ℝ),
    add_mul,div_mul_cancel₀ _ i.SR.ne']
  constructor <;> linarith only [h₁,h₂]

end Pass

namespace Long
variable {i} (g : i.Long)
include g
lemma floor_error : 0 ≤ i.pQ-i.t ∧ i.pQ-i.t ≤ 2 := by
  refine ⟨sub_nonneg.mpr (all_gates g).floor,?_⟩
  rw [sub_le_iff_le_add,add_comm (2:ℝ),pQ,p,div_mul_eq_mul_div,div_le_iff₀ i.nR]
  exact_mod_cast g.t_lower

end Long

end Input

end FlatGraphs.Strips
end

/-! ## Maximal working suffix and minimal hyperbolic axes from integer arithmetic -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

def planes := i.ell/2
def spanLevel := min i.planes (Nat.log 4 (256*i.t*4^i.w / 12))
def S₀ := 4^i.spanLevel
def depth := Nat.clog 4 (ceilQuot (12*i.S₀) (256*i.t))
def tailLevel := i.spanLevel - (4+2*i.depth+2*i.w)

lemma planes_exact : i.ell = 2*i.planes := by
  obtain ⟨a,ha⟩ := i.even; unfold planes;omega

lemma S_planes : i.S = 4^i.planes := by
  rw [S,i.planes_exact,pow_mul];rfl

lemma level_le : i.spanLevel ≤ i.planes := min_le_left _ _

lemma S₀_le : i.S₀ ≤ i.S := by
  rw [i.S_planes]
  exact Nat.pow_le_pow_right (by decide) i.level_le

lemma S₀_pos : 0 < i.S₀ := pow_pos (by decide) _

lemma level_max {k : ℕ} (hk : k ≤ i.planes) (hc : 12*4^k ≤ 256*i.t*4^i.w) :
    k ≤ i.spanLevel := by
  exact le_min hk (Nat.le_log_of_pow_le (by decide)
    ((Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr (by rwa [mul_comm])))

lemma trimmed (h : i.S₀ < i.S) : 256*i.t*4^i.w < 48*i.S₀ := by
  have h₁ : i.spanLevel < i.planes := by
    by_contra! hf
    exact h.not_ge (by rw [i.S_planes];exact Nat.pow_le_pow_right (by decide) hf)
  by_contra! hc
  have ha := i.level_max (k:=i.spanLevel+1) h₁ (by
    rw [pow_succ]
    unfold S₀ at hc
    linarith)
  omega

variable {i} (p : i.Pass)
namespace Pass
include p

lemma suffix : 12*i.S₀ ≤ 256*i.t*4^i.w := by
  have h₁ : 12 ≤ 256*i.t*4^i.w :=
    (show 12 ≤ 256*i.t by have := p.t_pos;omega).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by decide) _))
  rw [mul_comm 12,← Nat.le_div_iff_mul_le (by decide : 0 < 12)]
  unfold S₀ spanLevel
  exact (Nat.pow_le_pow_right (by decide) (min_le_right _ _)).trans
    (Nat.pow_log_le_self _ (by
      apply Nat.ne_of_gt
      exact (Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr (by simpa using h₁)))

lemma half_suffix : 2*i.t ≤ i.S₀ := by
  rcases i.S₀_le.eq_or_lt with he|ht
  · rw [he];exact p.half
  have hh := i.trimmed ht
  have he : 256*i.t ≤ 256*i.t*4^i.w := Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)
  omega

lemma depth_ok : 12*i.S₀ ≤ 4^i.depth*(256*i.t) :=
  (ceilQuot_le _ (Nat.mul_pos (by decide) p.t_pos) _).mp (Nat.le_pow_clog (by decide) _)

lemma depth_min {k : ℕ} (hk : 12*i.S₀ ≤ 4^k*(256*i.t)) : i.depth ≤ k :=
  Nat.clog_le_of_le_pow ((ceilQuot_le _ (Nat.mul_pos (by decide) p.t_pos) _).mpr hk)

lemma depth_le : i.depth ≤ i.w := p.depth_min (by rw [mul_comm (4^i.w)];exact p.suffix)

lemma strict (hh : 0 < i.depth) : 4^i.depth*(256*i.t) < 48*i.S₀ := by
  by_contra! he
  have := p.depth_min (k:=i.depth-1) (by
    rw [← Nat.sub_add_cancel hh,pow_succ] at he
    linarith)
  omega

lemma abundant : i.U^12 ≤ i.S₀ := (Nat.pow_le_pow_left i.UV _).trans
  (p.tmin.trans p.half_suffix)

lemma room : 4+2*i.depth+2*i.w+1 ≤ i.spanLevel := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (4:ℕ))).mp
  have hw : 4 ≤ i.w := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    exact p.u
  refine le_trans ?_ p.abundant
  rw [show (4:ℕ) = 2^2 by decide,← pow_mul,U,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by have := p.depth_le;omega)

lemma tail_positive : 0 < i.tailLevel := by unfold tailLevel;have := p.room;omega

lemma dimensions : i.spanLevel = 4+2*i.depth+2*i.w+i.tailLevel := by
  unfold tailLevel;have := p.room;omega

end Pass

end Input

end FlatGraphs.Strips
end
