import Papers.SpectrallyFlatRegularGraphs.Appendix.FrequencySizes

/-! # The exact order, degree and singular-value fraction of the unsigned cube -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Cube
open Fourier

/-- Both sides have the stated order. The square biadjacency matrix is
given together with simple regularity of the full adjacency matrix. -/
theorem unsigned {q s b : ℕ} (hq : q=2^b) (hs : 1≤s) (hu : 2*s≤q) :
    ∃ (J : Type) (_f : Fintype J) (_d : DecidableEq J) (B : Matrix J J ℝ),
      Fintype.card J = 2^(s-1)*q^2 ∧ Adjacency (bip B) (s*q) ∧
      (Fintype.card J:ℝ)*(1-1/q) ≤
        ∑ j, if sigma B j = Real.sqrt ((s:ℝ)*q) then (1:ℝ) else 0 := by
  classical
  subst q
  have hb : b ≠ 0 := by intro he; rw [he,pow_zero] at hu; omega
  let E := GaloisField 2 b
  letI : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E=2^b := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 b hb
  obtain ⟨L,hL,hl,c,hc⟩ := short hu
  obtain ⟨l,he⟩ := short_field (E:=E) c (by
    rw [show Module.finrank Bit E = b from GaloisField.finrank 2 hb]
    exact hl)
  obtain ⟨B,e,hB,hsize,hfrac⟩ := lift_singular hc he (⟨0,hs⟩ : Fin s)
  refine ⟨Top (Fin s) E,inferInstance,inferInstance,B,?_,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [hsize,Fintype.card_fin,hcard,← mul_assoc,← pow_succ',Nat.sub_add_cancel hs]
  · have hg := (lift l).full.relabel e hB
    rwa [Fintype.card_prod,Fintype.card_fin,hcard] at hg
  rwa [Fintype.card_fin,hcard] at hfrac

end Cube

end FlatGraphs.Appendix
