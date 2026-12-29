import Papers.SpectrallyFlatRegularGraphs.Appendix.Factors
import Papers.SpectrallyFlatRegularGraphs.Appendix.Plateau
import Papers.SpectrallyFlatRegularGraphs.Appendix.Bipartite

/-! # Deleting a uniform fixed number of matching colors -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

open scoped Matrix.Norms.L2Operator
namespace Factors
variable {I D : Type} [Fintype D] [DecidableEq I] {r : ℕ}

lemma retained_count [DecidableEq D] (r : ℕ) (c : D) :
    ∑ U ∈ univ.powersetCard r, (if c ∈ U then (1:ℝ) else 0) =
      ((univ : Finset D).powersetCard r).card * ((r:ℝ) / Fintype.card D) := by
  let Ω := (univ : Finset D).powersetCard r
  let indicator (i : D) (U : Finset D) := if i ∈ U then (1:ℝ) else 0
  have hinv (i : D) : ∑ U ∈ Ω, indicator c U = ∑ U ∈ Ω, indicator i U := by
    let e := Equiv.swap c i
    refine sum_equiv e.finsetCongr (fun U => by simp [Ω,mem_powersetCard]) ?_
    intro U _
    have he : i ∈ e.finsetCongr U ↔ c ∈ U := by
      have hh : e c ∈ e.finsetCongr U ↔ c ∈ U := by
        rw [Equiv.finsetCongr_apply]
        exact mem_map' _
      simpa only [e,Equiv.swap_apply_left] using hh
    simp only [indicator,he]
  have hfix (U : Finset D) (hu : U ∈ Ω) : ∑ i, indicator i U = (r:ℝ) := by
    have hh := (mem_powersetCard.mp hu).2
    simp [indicator,hh]
  have he : (Fintype.card D:ℝ) * (∑ U ∈ Ω, indicator c U) = Ω.card * (r:ℝ) := by
    calc
      _ = ∑ i : D, ∑ U ∈ Ω, indicator c U := by simp
      _ = ∑ i : D, ∑ U ∈ Ω, indicator i U := sum_congr rfl (fun i _ => hinv i)
      _ = _ := by rw [sum_comm,sum_congr rfl hfix,sum_const,nsmul_eq_mul]
  haveI : Nonempty D := ⟨c⟩
  change ∑ U ∈ Ω, indicator c U = _
  rw [← mul_div_assoc,eq_div_iff (by positivity),mul_comm]
  exact he

variable (F : Factors I D)

theorem retained_mean (r : ℕ) :
    ∑ U ∈ (univ : Finset D).powersetCard r, F.keep U =
      (((univ : Finset D).powersetCard r).card:ℝ) •
        (((r:ℝ)/Fintype.card D) • F.matrix) := by
  classical
  let Ω := (univ : Finset D).powersetCard r
  have he (U : Finset D) : F.keep U =
      ∑ c : D, (if c ∈ U then (1:ℝ) else 0) • F.layer c := by
    simp [keep,ite_smul]
  simp only [he]
  rw [sum_comm]
  simp only [matrix,keep,Finset.smul_sum,← Finset.sum_smul,retained_count,mul_smul]

variable [Fintype I]

/-- Jensen's inequality for the actual uniform law on all r-subsets of
the matching colors. Both traces are unnormalized. -/
theorem retained_average (hr : r ≤ Fintype.card D) :
    let Ω := (univ : Finset D).powersetCard r
    shiftMass (F.full.herm.smul (show IsSelfAdjoint ((r:ℝ)/Fintype.card D) from rfl)) ≤
      (∑ U ∈ Ω, shiftMass (F.adj U).herm) / Ω.card := by
  intro Ω
  have ht : Ω.Nonempty := powersetCard_nonempty.mpr (by rwa [card_univ])
  let p : ℝ := (r:ℝ)/Fintype.card D
  let W := (1:Matrix I I ℝ)+p • F.matrix
  let g (U : Finset D) := 1 + F.keep U
  have hw : ∑ U ∈ Ω, g U = (Ω.card:ℝ) • W := by
    simp only [g,W,p,Ω,sum_add_distrib,sum_const,retained_mean,smul_add,Nat.cast_smul_eq_nsmul]
  obtain ⟨K,hK,he⟩ := energy_witness
    (isHermitian_one.add (F.full.herm.smul (show IsSelfAdjoint p from rfl)))
  have hl : (Ω.card:ℝ)*(K*W).trace ≤ ∑ U ∈ Ω, shiftMass (F.adj U).herm := by
    have h : ∑ U ∈ Ω, (K*g U).trace ≤ ∑ U ∈ Ω, shiftMass (F.adj U).herm :=
      sum_le_sum fun U _ => pairing_le (isHermitian_one.add (F.adj U).herm) hK
    rwa [← Matrix.trace_sum,← Finset.mul_sum,hw,Matrix.mul_smul,Matrix.trace_smul,
      smul_eq_mul] at h
  have hn : 0 < (Ω.card:ℝ) := by exact_mod_cast card_pos.mpr ht
  exact he.symm.le.trans ((le_div_iff₀ hn).mpr (by rw [mul_comm]; exact hl))

/-- A single outcome reaching the lower bound at the mean matrix. -/
theorem convexity (hr : r ≤ Fintype.card D) :
    ∃ U : Finset D, U.card = r ∧
      shiftMass (F.full.herm.smul (show IsSelfAdjoint ((r:ℝ)/Fintype.card D) from rfl)) ≤
        shiftMass (F.adj U).herm := by
  let Ω := (univ : Finset D).powersetCard r
  have ht : Ω.Nonempty := powersetCard_nonempty.mpr (by rwa [card_univ])
  have hn : 0 < (Ω.card:ℝ) := by exact_mod_cast card_pos.mpr ht
  obtain ⟨U,hU,hmax⟩ := exists_max_image Ω (fun V => shiftMass (F.adj V).herm) ht
  refine ⟨U,(mem_powersetCard.mp hU).2,le_trans (F.retained_average hr) ?_⟩
  apply (div_le_iff₀ hn).mpr
  have hb := sum_le_sum hmax
  rwa [sum_const,nsmul_eq_mul,mul_comm (Ω.card:ℝ)] at hb

end Factors

end FlatGraphs.Appendix
