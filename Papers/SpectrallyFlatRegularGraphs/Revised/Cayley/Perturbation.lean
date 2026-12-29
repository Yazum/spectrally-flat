import Papers.SpectrallyFlatRegularGraphs.Revised.Cayley.Collisions
import Papers.SpectrallyFlatRegularGraphs.Revised.Cayley.Center
import Papers.SpectrallyFlatRegularGraphs.Revised.Repair.Theorem

/-! ## The 5/12 cubic contribution from live switches -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Rect Reflection Filter Topology

open scoped Matrix.Norms.L2Operator
set_option exponentiation.threshold 1024

namespace Scheme
variable (s : Scheme)

def oldMix := s.raw₁ + s.old
def change := ‖realBoard s.mix - realBoard s.oldMix‖

theorem rho_pos : 0 ≤ s.ρ := by unfold ρ; positivity

theorem projected_rate : s.ρ*s.r ≤ (s.qSlack:ℝ) := by
  have hp : (0:ℝ) < s.fibers := by exact_mod_cast s.group_pos
  rw [ρ,div_mul_eq_mul_div,div_le_iff₀ hp]
  have hu : s.t*s.r ≤ s.qSlack*s.fibers := by
    calc
      _ ≤ (base*s.r)*s.r :=
        Nat.mul_le_mul_right _ (s.t_le.trans (Nat.mul_le_mul_left _ (s.hle.trans s.ok.small)))
      _ = base*s.r^2 := by rw [sq,mul_assoc]
      _ ≤ base*(s.vol*(9*s.N^64)) :=
        Nat.mul_le_mul_left _ (s.r_sq_le.trans (Nat.mul_le_mul_right _ s.fit))
      _ = _ := by rw [← s.group_eq,qSlack];ring
  exact_mod_cast hu

theorem signed :
    s.change ≤ 20*s.P ∨ s.change^3 ≤ 16*s.ρ*s.D^2*s.squareCount := by
  have hh := perturbation s.layer s.watcher s.fit_slots (s.toStage.clips _ _)
    s.rho_pos (A := 2*‖s.layer.incidence - flat s.ρ‖) le_rfl
  try dsimp only at hh
  rw [show front s.watcher s.fit_slots = s.raw₁ from s.toStage.front_eq _ _] at hh
  rcases hh with hh|hh
  · left
    change s.change ≤ _ at hh
    linarith only [hh,s.incidence_cost]
  · right
    unfold squareCount
    push_cast
    exact hh

theorem powered {w : ℝ} (hn : 0 ≤ w) (h : w^3 ≤ 16*s.ρ*s.D^2*s.squareCount) :
    w^12 ≤ (s.budget5:ℝ)*s.r^5 := by
  have hr : (0:ℝ) < s.r := by exact_mod_cast s.rpos
  have hb : (s.squareCount:ℝ)^4 ≤ (s.budget9:ℝ)*s.r^9 := by exact_mod_cast s.power9
  have hc : w^3 * s.r ≤ 16*(s.qSlack:ℝ)*s.D^2*s.squareCount := by
    apply (mul_le_mul_of_nonneg_right h hr.le).trans
    rw [show 16*s.ρ*s.D^2*s.squareCount*s.r =
      16*(s.ρ*s.r)*s.D^2*s.squareCount by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left s.projected_rate (by norm_num : (0:ℝ) ≤ 16))
      (sq_nonneg _)) (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ (pow_pos hr 4)
  calc
    _ = (w^3*s.r)^4 := by rw [mul_pow,← pow_mul]
    _ ≤ _ := by
      apply (pow_le_pow_left₀ (by positivity) hc 4).trans
      rw [mul_pow]
      apply (mul_le_mul_of_nonneg_left hb (Even.pow_nonneg (by decide : Even 4) _)).trans_eq
      unfold budget5
      push_cast
      ring

theorem cubic :
    s.change ≤ 20*s.P ∨ s.change^12 ≤ (s.budget5:ℝ)*s.r^5 :=
  s.signed.imp_right (s.powered (norm_nonneg _))

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Uniform absorption of the cubic contribution without testing any norm -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Filter Topology

open scoped Matrix.Norms.L2Operator
namespace Scheme
variable (s : Scheme)

theorem growth5 {w ε : ℝ} (hw : 0 ≤ w)
    (hc : w ≤ 20*s.P ∨ w^12 ≤ (s.budget5:ℝ)*s.r^5)
    (hs : (s.budget5:ℝ) ≤ (s.r:ℝ)^ε) :
    w ≤ 20*s.P ∨ w ≤ (s.r:ℝ)^(((5:ℝ)+ε)/12) := by
  rcases hc with h|h
  · exact .inl h
  right
  have hr : (0:ℝ) < s.r := by exact_mod_cast s.rpos
  apply (pow_le_pow_iff_left₀ hw
    (by positivity) (by decide : (12:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast hr.le,show ((5:ℝ)+ε)/12*(↑(12:ℕ)) = ε+5 by norm_num;ring,
    Real.rpow_add hr,show (s.r:ℝ)^(5:ℝ) = (s.r:ℝ)^5 by norm_cast]
  exact h.trans (mul_le_mul_of_nonneg_right hs (by positivity))

theorem absorb_power {w : ℝ} (hw : 0 ≤ w)
    (hc : w ≤ 20*s.P ∨ w^12 ≤ (s.budget5:ℝ)*s.r^5) (h : s.absorbs) :
    w ≤ 20*s.P+s.P := by
  rcases hc with hh|hh
  · exact hh.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have ha : w ≤ (s.P:ℝ) := by
    apply (pow_le_pow_iff_left₀ hw
      (Nat.cast_nonneg _) (by decide : (12:ℕ) ≠ 0)).mp
    exact hh.trans (by unfold absorbs at h; exact_mod_cast h)
  have := s.Ppos
  exact ha.trans (le_add_of_nonneg_left (by positivity))

theorem rate5 {ε : ℝ} (hs : (s.budget5:ℝ) ≤ (s.r:ℝ)^ε) :
    s.change ≤ 20*s.P ∨ s.change ≤ (s.r:ℝ)^(((5:ℝ)+ε)/12) :=
  s.growth5 (by unfold change; exact norm_nonneg _) s.cubic hs

theorem change_cost (h : s.absorbs) :
    s.change ≤ 20*s.P+s.P :=
  s.absorb_power (by unfold change; exact norm_nonneg _) s.cubic h

def large : Filter Scheme := comap (fun j : Scheme => j.toStage) Stage.large
theorem rates {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in large, (∑ x, (j.overlaps x:ℝ)^2 ≤ (j.r:ℝ)^(((9:ℝ)+ε)/4)) ∧
      (j.change ≤ 20*(j.P:ℝ) ∨ j.change ≤ (j.r:ℝ)^(((5:ℝ)+ε)/12)) ∧
      j.change ≤ 20*(j.P:ℝ)+j.P := by
  have ht : Tendsto (fun j : Scheme => j.toStage) large Stage.large := tendsto_comap
  filter_upwards [ht.eventually (slow9.small he),ht.eventually (slow5.small he),
    ht.eventually eventually_absorbs] with j h₁ h₂ h₃
  exact ⟨j.rate9 h₁,j.rate5 h₂,j.change_cost h₃⟩

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Signed and absolute estimates on the actual n positions -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Rect Reflection Filter Topology

open scoped Matrix.Norms.L2Operator

namespace Scheme
variable (s : Scheme)

def absBoard := (realBoard s.mix - realBoard s.oldMix).map abs
def absoluteChange := ‖s.absBoard‖

theorem signed_le : s.change ≤ s.absoluteChange :=
  dominates (fun _ _ => le_rfl)

theorem compressed_abs : s.absBoard =
    (s.layer.absolute s.watcher).submatrix (slots s.fit_slots) (slots s.fit_slots) := by
  have h := signed_matrix s.layer s.watcher s.fit_slots (s.toStage.clips _ _)
  rw [show front s.watcher s.fit_slots = s.raw₁ from s.toStage.front_eq s.gWords _] at h
  exact congrArg (fun A => Matrix.map A abs) h

/-- The same statistic on actual vertices as in (3.9), with the factor 4D². -/
theorem abs_rows :
    sqsum (Reflection.mass (s.layer.absolute s.watcher)) ≤ 4*(s.D:ℝ)^2*s.squareCount := by
  have h := s.layer.row_second_moment s.watcher
  rw [witness_eq s.layer s.watcher s.fit_slots (s.toStage.clips _ _)] at h
  unfold squareCount
  push_cast
  exact h

theorem abs_cubic :
    s.absoluteChange ≤ 20*s.P ∨ s.absoluteChange^12 ≤ (s.budget5:ℝ)*s.r^5 := by
  have hc : s.absoluteChange ≤ ‖s.layer.absolute s.watcher‖ := by
    rw [absoluteChange,s.compressed_abs]
    exact norm_compress _ _
  have hr := s.rho_pos
  rcases s.layer.absolute_dichotomy s.watcher hr (A := 2*‖s.layer.incidence - flat s.ρ‖)
    le_rfl with h | h
  · left
    linarith only [hc,h,s.incidence_cost]
  · right
    apply s.powered (norm_nonneg _)
    apply (pow_le_pow_left₀ (norm_nonneg _) hc 3).trans
    apply h.trans
    apply (mul_le_mul_of_nonneg_left s.abs_rows (show 0 ≤ 4*s.ρ by positivity)).trans_eq
    ring

theorem absolute_rates {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in large, j.change ≤ j.absoluteChange ∧
      (j.absoluteChange ≤ 20*(j.P:ℝ) ∨
        j.absoluteChange ≤ (j.r:ℝ)^(((5:ℝ)+ε)/12)) ∧
      j.absoluteChange ≤ 20*(j.P:ℝ)+j.P := by
  have ht : Tendsto (fun j : Scheme => j.toStage) large Stage.large := tendsto_comap
  filter_upwards [ht.eventually (slow5.small he),ht.eventually eventually_absorbs]
    with j h₁ h₂
  exact ⟨j.signed_le, j.growth5 (norm_nonneg _) j.abs_cubic h₁,
    j.absorb_power (norm_nonneg _) j.abs_cubic h₂⟩

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Exact support of the absolute perturbation and its witness statistic on ordinary vertices -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Rect Reflection Stage

namespace Scheme
variable (s : Scheme)

theorem overlaps_eq (x : Fin s.n) :
    s.overlaps x = ∑ y, s.raw₁ x y * s.old x y := by
  unfold overlaps overlap
  rw [show front s.watcher s.fit_slots = s.raw₁ from s.toStage.front_eq s.gWords _]

theorem abs_entry (x y : Fin s.n) :
    s.absBoard x y = |(s.fresh x y:ℝ) - (s.old x y:ℝ)| := by
  simp only [absBoard,mix,oldMix,Matrix.map_apply,Matrix.sub_apply,realBoard_apply,
    Matrix.add_apply,Nat.cast_add,add_sub_add_left_eq_sub]

abbrev atSlot := slots s.fit_slots

lemma missing {u : Site (Fin s.fibers) s.D} (h : u ∉ Set.range s.atSlot) :
    s.watcher.live u.1 u.2 = false := by
  simpa only [atSlot,live_range s.watcher s.fit_slots (s.toStage.clips _ _),
    Bool.not_eq_true] using h

theorem row_eq (x : Fin s.n) :
    Reflection.mass s.absBoard x =
      Reflection.mass (s.layer.absolute s.watcher) (s.atSlot x) := by
  rw [s.compressed_abs]
  apply Fintype.sum_of_injective _ s.atSlot.injective
  · intro u hu
    simp [Layer.absolute,Layer.delta,Layer.actual,Layer.realEdge,s.missing hu]
  exact fun _ => rfl

lemma fiber_total (a : Fin s.fibers) :
    (∑ y, if (s.atSlot y).1 = a then (s.overlaps y:ℝ) else 0) =
      ∑ i, s.layer.witnesses s.watcher (a,i) := by
  refine Eq.trans (b := ∑ u : Site (Fin s.fibers) s.D,
    if u.1 = a then s.layer.witnesses s.watcher u else 0) ?_ ?_
  · apply Fintype.sum_of_injective _ s.atSlot.injective
    · intro u hu
      simp [Layer.witnesses,Layer.conflict,First.seen,s.missing hu]
    intro y
    rw [overlaps,overlap_eq _ _ _ (s.toStage.clips _ _)]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp

/-- Charge all witnesses on the actual part of x's fiber. -/
theorem row_control (x : Fin s.n) :
    Reflection.mass s.absBoard x ≤
      2*∑ y, if (s.atSlot y).1 = (s.atSlot x).1 then (s.overlaps y:ℝ) else 0 := by
  rw [s.row_eq,s.fiber_total]
  exact s.layer.row_witness s.watcher _ _

theorem actual_moment :
    (∑ x, (Reflection.mass s.absBoard x)^2) ≤
      4*(s.D:ℝ)^2 * ∑ x, (s.overlaps x:ℝ)^2 := by
  have h := s.abs_rows
  unfold squareCount at h
  push_cast at h
  apply le_trans _ h
  apply le_of_eq
  apply Fintype.sum_of_injective _ s.atSlot.injective
  · intro u hu
    simp [Reflection.mass,Layer.absolute,Layer.delta,Layer.actual,Layer.realEdge,s.missing hu]
  intro i
  rw [s.row_eq]

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## The repaired output with its actual counts, sorted access and small-range spectral bound -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Rect Reflection
open scoped Matrix.Norms.L2Operator

def factor := (13000:ℝ)*Real.sqrt (2*base^3)
theorem factor_pos : 0 < factor := by
  have : (0:ℝ) < base := by exact_mod_cast base_pos
  unfold factor
  positivity

namespace Scheme
variable (s : Scheme)

def output (he : Even (s.n*s.d)) : Sorted s.n s.d := (s.validRepair he).repair s.read_eq

theorem local_queries (he : Even (s.n*s.d)) :
    ExactQueries (s.output he) ∧
    Triangle.run (s.validRepair he).wide s.d (Triangle.rationalLevel s.R 0 1) s.readMix =
      (s.output he).count ∧
    ∀ x (j : Fin s.d),
      (traceRow (Triangle.run (s.validRepair he).wide s.d (Triangle.rationalLevel s.R 0 1)
        s.readMix) x j).1 = ((s.output he).oracle.get x j).val :=
  ⟨(s.validRepair he).exact s.read_eq |>.1,
    (s.validRepair he).rational_access (by decide) (by simp) s.read_eq⟩

theorem old_cost :
    ‖realBoard s.oldMix - flat ((s.d:ℝ)/s.n)‖ ≤
    Real.sqrt s.r + 5*s.P + (s.R/20+(s.R:ℝ)) := by
  have he : realBoard s.oldMix - flat ((s.d:ℝ)/s.n) =
      (realBoard s.raw₁ - flat ((s.k:ℝ)/s.r)) +
      (realBoard s.start₂ - flat ((s.t:ℝ)/s.vol)) +
      (flat ((s.k:ℝ)/s.r)+flat ((s.t:ℝ)/s.vol)-flat ((s.d:ℝ)/s.n)) := by
    rw [← s.original_eq]
    ext x y
    simp only [oldMix,realBoard_apply,Matrix.sub_apply,Matrix.add_apply,Nat.cast_add]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add _ s.toPlan.both_centers
  exact (norm_add_le _ _).trans (add_le_add (s.first_center s.gWords) s.board_norm)

theorem repaired_bound (he : Even (s.n*s.d)) (ha : s.absorbs) :
    radius (s.output he).oracle.graph s.d ≤ Real.sqrt s.r + (13000:ℝ)*s.P := by
  have h₁ : ‖(s.output he).oracle.graph.adjMatrix ℝ - realBoard s.mix‖ ≤ 60*(s.R:ℝ)+2 :=
    ((s.validRepair he).exact s.read_eq).2
  rw [radius,centered,Fintype.card_fin]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (realBoard s.mix) _).trans
  apply (add_le_add h₁ (norm_sub_le_norm_sub_add_norm_sub _ (realBoard s.oldMix) _)).trans
  have h₃ := s.old_cost
  have h₂ := s.change_cost ha
  have hr : (s.R:ℝ) = 200*s.P := by rw [R];push_cast;rfl
  have hp : (1:ℝ) ≤ s.P := by exact_mod_cast s.Ppos
  unfold change at h₂
  linarith only [h₂,h₃,hr,hp]

/-- No extra success test is added to the output. The separate growth
argument proves that the bound eventually applies to every accepted scheme. -/
theorem six (he : Even (s.n*s.d)) (ha : s.absorbs) :
    radius (s.output he).oracle.graph s.d ≤ Real.sqrt s.r + factor*Real.sqrt s.H := by
  apply (s.repaired_bound he ha).trans
  have h : (s.P:ℝ) ≤ Real.sqrt (2*base^3) * Real.sqrt s.H := by
    rw [← Real.sqrt_mul (by positivity)]
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by exact_mod_cast s.P_hi.le)
  rw [factor,mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left h (by positivity)) _

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end
