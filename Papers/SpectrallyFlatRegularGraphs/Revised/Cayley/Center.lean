import Papers.SpectrallyFlatRegularGraphs.Revised.Cayley.Counts

/-! ## The actual restriction density and the two costs of centering -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Rect
open scoped Matrix.Norms.L2Operator

namespace Plan
variable (s : Plan)

theorem first_mass :
    |(s.n:ℝ)*(s.k/s.r) - (s.k:ℝ)*s.M₁| ≤ s.k := by
  have hr : 0 < (s.r:ℝ) := by exact_mod_cast s.rpos
  have h₁ : (s.M₁:ℝ) ≤ s.n / (s.r:ℝ) :=
    (le_div_iff₀ hr).mpr (by exact_mod_cast Nat.div_mul_le_self s.n s.r)
  have h₂ : (s.n:ℝ)/s.r < (s.M₁:ℝ)+1 := (div_lt_iff₀ hr).mpr
    (by exact_mod_cast (Nat.div_lt_iff_lt_mul s.rpos).mp (Nat.lt_succ_self s.M₁))
  rw [← mul_div_assoc,mul_comm (s.n:ℝ),mul_div_assoc,← mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (sub_nonneg.mpr h₁)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith)

theorem through : (s.n:ℝ)*(s.t/s.vol) ≤ (s.H:ℝ)-s.R ∧
    (s.H:ℝ)-s.R ≤ (s.n:ℝ)*(s.t/s.vol)+s.P := by
  have hv : (0:ℝ) < s.vol := by exact_mod_cast s.vol_pos
  have hz : ((s.H-s.R:ℕ):ℝ) = (s.H:ℝ)-s.R := Nat.cast_sub s.g.reserve.le
  rw [← hz,← mul_div_assoc]
  constructor
  · rw [div_le_iff₀ hv,mul_comm]
    exact_mod_cast s.paid
  · rw [← sub_le_iff_le_add,le_div_iff₀ hv,sub_mul,sub_le_iff_le_add,mul_comm (s.n:ℝ)]
    exact_mod_cast s.less.le.trans (Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.sub_le _ _) s.fit) _)

theorem second_mass :
    |(s.n:ℝ)*(s.t/s.vol) - (s.H-(s.R:ℝ))| ≤ s.P :=
  abs_le.mpr ⟨by linarith only [s.through.2],
    (sub_nonpos.mpr s.through.1).trans (Nat.cast_nonneg _)⟩

theorem budget : (20:ℝ)*(s.k+3*(s.P:ℝ)+1) ≤ s.R := by exact_mod_cast s.g.budget

theorem both_centers :
    ‖(flat ((s.k:ℝ)/s.r) + flat ((s.t:ℝ)/s.vol) -
      flat ((s.d:ℝ)/s.n) : Matrix (Fin s.n) (Fin s.n) ℝ)‖ ≤ s.R/20+(s.R:ℝ) := by
  have he : (s.H:ℝ) + s.k*s.M₁ = s.d := by exact_mod_cast s.toStage.sum
  have hn : (0:ℝ) < s.n := by exact_mod_cast s.toInput.nPos
  rw [show (flat ((s.k:ℝ)/s.r) + flat ((s.t:ℝ)/s.vol) -
      flat ((s.d:ℝ)/s.n) : Matrix (Fin s.n) (Fin s.n) ℝ) =
      flat ((s.k:ℝ)/s.r+s.t/s.vol-s.d/s.n) by ext; rfl]
  apply (flat_norm _).trans
  rw [Fintype.card_fin]
  conv_lhs => lhs; rw [← abs_of_nonneg hn.le]
  rw [← abs_mul,mul_sub,mul_add,
    mul_div_cancel₀ _ hn.ne']
  obtain ⟨h₁,h₂⟩ := abs_le.mp s.first_mass
  obtain ⟨h₃,h₄⟩ := abs_le.mp s.second_mass
  have hb := s.budget
  apply abs_le.mpr
  constructor <;> linarith only [he,h₁,h₂,h₃,h₄,hb,Nat.cast_nonneg (α := ℝ) s.P,
    Nat.cast_nonneg (α := ℝ) s.R]

end Plan

namespace Scheme
variable (s : Scheme)

theorem restricted_norm :
    ‖realBoard s.start₂ - flat (((s.H:ℝ)-s.R)/s.n)‖ ≤ 6*s.P := by
  have hn : (0:ℝ) < s.n := by exact_mod_cast s.toInput.nPos
  have h : ‖(flat ((s.t:ℝ)/s.vol) - flat (((s.H:ℝ)-s.R)/s.n) :
      Matrix (Fin s.n) (Fin s.n) ℝ)‖ ≤ (s.P:ℝ) := by
    rw [show (flat ((s.t:ℝ)/s.vol) - flat (((s.H:ℝ)-s.R)/s.n) :
        Matrix (Fin s.n) (Fin s.n) ℝ) =
      flat ((s.t:ℝ)/s.vol-((s.H:ℝ)-s.R)/s.n) by ext; rfl]
    apply (flat_norm _).trans
    rw [Fintype.card_fin]
    conv_lhs => lhs; rw [← abs_of_nonneg hn.le]
    rw [← abs_mul,mul_sub,mul_div_cancel₀ _ hn.ne']
    exact s.toPlan.second_mass
  apply (norm_sub_le_norm_sub_add_norm_sub _ (flat ((s.t:ℝ)/s.vol)) _).trans
  linarith only [s.board_norm,h]

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## One-unit row loss under switches and the original and modified three-P bounds -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Rect Reflection Finset

namespace Scheme
variable (s : Scheme)

lemma shift_prefix (i : Fin s.n) :
    edges s.fresh i (i.val+1) 0 (s.M*s.Q) = edges s.old i (i.val+1) 0 (s.M*s.Q) := by
  have he := row_aligned s.layer s.watcher s.fit_slots i (s.M*s.highQ)
    (by rw [mul_assoc,s.packQ];exact Nat.div_mul_le_self _ _) false
  rw [mul_assoc,s.packQ] at he
  simpa only [identityPart,Bool.false_eq_true,if_false,add_zero] using he

lemma tail (z : Bool) (i : Fin s.n) :
    edges (s.top z) i (i.val+1) (s.M*s.Q) s.n ≤ 1 :=
  (row_mono _ i le_rfl ((Nat.div_lt_iff_lt_mul s.Qpos).mp
    (Nat.lt_succ_self s.M)).le).trans (s.top_bound z i s.M)

theorem switch_degree (i : Fin s.n) :
    |(↑(∑ j, s.fresh i j):ℝ) - ↑(∑ j, s.old i j)| ≤ 1 := by
  have hp : s.M*s.Q ≤ s.n := Nat.div_mul_le_self _ _
  rw [← Rect.full (n := s.n),← row_sum,← row_sum,
    right_split s.fresh (Nat.zero_le _) hp,right_split s.old (Nat.zero_le _) hp,s.shift_prefix]
  have h₁ : edges s.fresh i (i.val+1) (s.M*s.Q) s.n ≤ 1 := s.tail true i
  have h₂ : edges s.old i (i.val+1) (s.M*s.Q) s.n ≤ 1 := s.tail false i
  rw [Nat.cast_add,Nat.cast_add,add_sub_add_left_eq_sub,abs_sub_le_iff]
  constructor
  · exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast h₁)
  · exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast h₂)

lemma distance_one :
    |(s.blocks:ℝ) - ((s.P:ℝ)-1)*s.n/s.vol| ≤ 1 := by
  have hv : (0:ℝ) < s.vol := by exact_mod_cast s.vol_pos
  have he : s.vol = s.P * (s.Q*s.P) := by rw [← s.volume_eq,sq]; ring
  have hb : s.blocks = s.n / (s.Q*s.P) := Nat.div_div_eq_div_mul _ _ _
  have hx : s.blocks*s.vol ≤ s.P*s.n := by
    rw [he,mul_left_comm,hb]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  have hy : s.P*s.n ≤ (s.blocks+1)*s.vol := by
    rw [he,mul_left_comm,hb]
    exact Nat.mul_le_mul_left _ ((Nat.div_lt_iff_lt_mul (Nat.mul_pos s.Qpos s.Ppos)).mp
      (Nat.lt_succ_self _)).le
  have hv' : (s.n:ℝ) ≤ s.vol := by exact_mod_cast s.fit
  have hl : (s.blocks:ℝ)*s.vol ≤ (s.P:ℝ)*s.n := by exact_mod_cast hx
  have hu : (s.P:ℝ)*s.n ≤ ((s.blocks:ℝ)+1)*s.vol := by exact_mod_cast hy
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_comm,le_div_iff₀ hv]
    linarith only [hl,hv']
  · rw [sub_le_iff_le_add,div_le_iff₀ hv]
    linarith only [hu,Nat.cast_nonneg (α := ℝ) s.n]

lemma expected :
    |(s.blocks:ℝ)*s.h - (s.H-(s.R:ℝ))| ≤ (s.h:ℝ)+s.P := by
  have he : (s.t:ℝ) = (s.h:ℝ)*(s.P-1) := by
    rw [Stage.t,Nat.cast_mul,Nat.cast_sub s.Pgt.le,Nat.cast_one]
  apply (abs_sub_le _ ((s.n:ℝ)*(s.t/s.vol)) _).trans
  apply add_le_add _ s.toPlan.second_mass
  rw [he,show (s.n:ℝ)*((s.h:ℝ)*(s.P-1)/s.vol) =
    ((s.P:ℝ)-1)*s.n/s.vol*s.h by ring,← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) s.h)]
  exact mul_le_of_le_one_left (Nat.cast_nonneg _) s.distance_one

theorem degree_error (z : Bool) (i : Fin s.n) :
    |(↑(∑ j, s.top z i j):ℝ) - (s.H-(s.R:ℝ))| ≤ 3*s.P := by
  obtain ⟨h₁,h₂⟩ := s.complete_degree z i
  have hl : (s.blocks:ℝ)*s.h ≤ ↑(∑ j, s.top z i j)+(s.h:ℝ) := by exact_mod_cast h₁
  have hu : (↑(∑ j, s.top z i j):ℝ) ≤ (s.blocks:ℝ)*s.h+s.h := by exact_mod_cast h₂
  have hm : (s.h:ℝ) ≤ s.P := by exact_mod_cast s.h_le
  obtain ⟨ha,hb⟩ := abs_le.mp s.expected
  exact abs_le.mpr ⟨by linarith only [ha,hl,hm],by linarith only [hb,hu,hm]⟩

theorem original_degree (i : Fin s.n) :
    |(↑(∑ j, s.start₂ i j):ℝ) - (s.H-(s.R:ℝ))| ≤ 3*s.P := by
  rw [← s.original_eq]
  exact s.degree_error false i

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## The actual superposition meets the three-cell repair tests -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Rect Reflection Finset

namespace Scheme
variable (s : Scheme)

theorem supplement_degree (i : Fin s.n) :
    |(↑(∑ j, s.fresh i j):ℝ) - (s.H-(s.R:ℝ))| ≤ 3*s.P+1 := by
  have hd : |(↑(∑ j, s.old i j):ℝ) - (s.H-(s.R:ℝ))| ≤ 3*s.P := s.degree_error false i
  apply (abs_sub_le _ (↑(∑ j, s.old i j):ℝ) _).trans
  rw [add_comm]
  exact add_le_add hd (s.switch_degree i)

lemma narrow : CellBound s.fresh s.Q 1 := s.top_bound true

theorem near : Near s.mix s.d s.R (60*s.R) 0 := by
  refine ⟨s.mix_binary,?_,?_⟩
  · intro i
    have h₁ := s.toStage.first_degree s.gWords i
    have he : (s.H:ℝ)+s.k*s.M₁ = s.d := by exact_mod_cast s.toStage.sum
    have hu : (↑(∑ j, s.raw₁ i j):ℝ) ≤ (s.k:ℝ)*s.M₁+s.k := by exact_mod_cast h₁.2
    have hl : (s.k:ℝ)*s.M₁ ≤ ↑(∑ j, s.raw₁ i j) := by exact_mod_cast h₁.1
    have hd := abs_le.mp (s.supplement_degree i)
    have hb := s.toPlan.budget
    simp only [mix,Matrix.add_apply,sum_add_distrib,Nat.cast_add]
    apply abs_le.mpr
    constructor <;> linarith only [he,hu,hl,hd.1,hd.2,hb,Nat.cast_nonneg (α := ℝ) s.k]
  · intro i a b _ _ hab
    have h₁ := s.toStage.first_short s.gWords i (hab.trans_lt s.g.rwide)
    have h₂ := s.narrow.short s.g.Qwide i hab
    rw [zero_mul,sub_zero,abs_of_nonneg (Nat.cast_nonneg _),le_div_iff₀ (by norm_num : (0:ℝ)<20)]
    simp only [mix,raw₁,edges,Matrix.add_apply,sum_add_distrib]
    unfold edges at h₁ h₂
    have h := s.g.band
    norm_cast
    omega

theorem validRepair (he : Even (s.n*s.d)) : Triangle.Valid s.mix s.d s.R 0 :=
  ⟨s.g.big,s.g.span,he,le_rfl,by norm_num,s.near⟩

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end
