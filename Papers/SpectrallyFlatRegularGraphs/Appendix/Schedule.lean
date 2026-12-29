import Papers.SpectrallyFlatRegularGraphs.Appendix.Retain
import Papers.SpectrallyFlatRegularGraphs.Appendix.ActualMargin
import Papers.SpectrallyFlatRegularGraphs.Appendix.RaiseModes

/-! # Scheduling all three degree adjustments in (A.4) -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq I] [Nonempty I]
  {F : Factors I D} {q s r : ℕ} {a : ℝ}

/-- The normalized inequalities for the negative residual. The last mean is
the average of Φ over all retained sets of r matching colors. -/
theorem Factors.retained_estimate (hr : r ≤ Fintype.card D)
    (hs : Paired F.matrix) (he : Plateau F.full.herm q a) :
    let c := (r:ℝ)/Fintype.card D
    let Ω := (univ : Finset D).powersetCard r
    let mid := shiftMass (F.full.herm.smul (show IsSelfAdjoint c from rfl)) / Fintype.card I
    (1-1/q)*(c*a)+1/q ≤ mid ∧
      mid ≤ (∑ U ∈ Ω, shiftMass (F.adj U).herm / Fintype.card I) / Ω.card := by
  intro c Ω mid
  have hc : 0 ≤ c := by unfold c; positivity
  constructor
  · unfold mid
    rw [le_div_iff₀ (by positivity),mul_comm,hs.dilation F.full.herm c]
    have hx := he.floor (x:=1) (y:=c*a) (fun z => max 1 |c*z|) (fun z => le_max_left _ _)
      (by intro z hz; dsimp only; rw [abs_mul,abs_of_nonneg hc,hz]; exact le_max_right _ _)
    rwa [mul_one] at hx
  · rw [← sum_div,div_right_comm]
    exact div_le_div_of_nonneg_right (F.retained_average hr) (Nat.cast_nonneg _)

lemma retain_degree (hr : r ≤ Fintype.card D)
    (hs : Paired F.matrix) (he : Plateau F.full.herm q a) :
    Achieves r ((1-1/q)*((r:ℝ)/Fintype.card D*a) + 1/q) := by
  obtain ⟨U,hu,hb⟩ := F.convexity hr
  have hm : Adjacency (F.keep U) r := hu ▸ F.adj U
  apply achieved hm
  have hv := (Factors.retained_estimate hr hs he).1
  rw [mul_comm]
  exact ((le_div_iff₀ (by positivity : 0<(Fintype.card I:ℝ))).mp hv).trans hb

lemma unchanged_degree (hs : Paired F.matrix) (he : Plateau F.full.herm q a) :
    Achieves (Fintype.card D) ((1-1/q)*a + 1/q) := by
  apply achieved F.full
  rw [hs.shift F.full.herm]
  have hx := he.floor (x:=1) (y:=a) (fun z => max 1 |z|) (fun z => le_max_left _ _)
    (by intro z hz; dsimp only; rw [hz]; exact le_max_right _ _)
  rwa [mul_one] at hx

theorem schedule_all (h : Rounding r q s) (hd : Fintype.card D = s*q) (hs : Paired F.matrix)
    (he : Plateau F.full.herm q (Real.sqrt ((s:ℝ)*q))) :
    Achieves r (schedule q (Real.sqrt ((s:ℝ)*q)) (r-s*(q:ℝ))) := by
  let x := Real.sqrt ((s:ℝ)*q)
  have hx : 0 < x := h.inputs.1
  have h₂ : x^2 = s*(q:ℝ) := Real.sq_sqrt (by positivity)
  have hd' : (Fintype.card D:ℝ) = s*(q:ℝ) := by exact_mod_cast hd
  rcases lt_trichotomy r (Fintype.card D) with hl|hl|hl
  · have hv : (r:ℝ) < Fintype.card D := by exact_mod_cast hl
    have hh : (r:ℝ)-s*q < 0 := by linarith
    have hu : (r:ℝ)/Fintype.card D*x = x+1*((r:ℝ)-s*q)/x := by
      rw [hd',← h₂]; field_simp; ring
    have ht := retain_degree hl.le hs he
    unfold schedule gamma
    rw [if_pos hh]
    rw [hu] at ht
    exact ht
  · subst r
    rw [hd',sub_self,schedule,mul_zero,zero_div,add_zero]
    exact unchanged_degree hs he
  let u := r-Fintype.card D
  have hu : 0 < u := Nat.sub_pos_of_lt hl
  have hu' : (u:ℝ) = r-(s:ℝ)*q := by unfold u; rw [Nat.cast_sub hl.le,hd']
  have hh : 8*(u:ℝ) ≤ 5*q := by
    have h₀ : 8*(r:ℝ) ≤ 8*((s:ℝ)*q)+5*q := by exact_mod_cast h.plus
    linarith
  have ht : (u:ℝ) ≤ 2*x := Raise.gain_range hx hh h.inputs.2.2.1
  have hf := Raise.raised F.full hu hx ht he
  rw [hu',Nat.add_sub_of_le hl.le] at hf
  exact hf

theorem to_brick (h : Rounding r q s)
    (ht : Achieves r (schedule q (Real.sqrt ((s:ℝ)*q)) (r-s*(q:ℝ)))) : Brick r := by
  obtain ⟨v,hv,G,hg⟩ := ht
  obtain ⟨_,_,_,_,hl,hu⟩ := Endpoint.actual h
  exact ⟨v,hv,G,le_trans (by linarith only [hl,hu]) hg⟩

end FlatGraphs.Appendix
