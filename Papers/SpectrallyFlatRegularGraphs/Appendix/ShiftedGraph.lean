import Papers.SpectrallyFlatRegularGraphs.Appendix.Designed
import Papers.SpectrallyFlatRegularGraphs.Appendix.Schedule

/-! # The dyadic seed and all finite degrees in (A.3) and (A.4) -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Cube
open Fourier Strips.Quad
variable {E I L : Type} [Field E] [Algebra Bit E] [Fintype I] [DecidableEq I]
  [Fintype E] [DecidableEq E] [Fintype L]

theorem lift_plateau {c : Vertex I → Label L} (hc : Valid c) {l : Vertex I → E}
    (hl : ∀ x i, tr (l x*l (flip x i)) = form (c x) (c (flip x i))) :
    Plateau (lift l).full.herm (Fintype.card E)
      (Real.sqrt ((Fintype.card I:ℝ)*Fintype.card E)) := by
  let a := Real.sqrt ((Fintype.card I:ℝ)*Fintype.card E)
  unfold Plateau
  rw [lift_spectrum,← add_sum_erase _ _ (mem_univ (0:E))]
  apply le_add_of_nonneg_of_le (sum_nonneg fun i _ => by
    unfold hit; split <;> simp)
  have hm (k : E) (hk : k ∈ univ.erase 0) :
      ∑ j, hit a ((mode_herm l k).eigenvalues j) = (Fintype.card (Base I E):ℝ) := by
    have he (j : Base I E) : |(mode_herm l k).eigenvalues j| = a :=
      mode_flat hc hl (mem_erase.mp hk).1 j
    simp [hit,he]
  rw [sum_congr rfl hm,sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,
    Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  have he : Fintype.card (Cover I E) = Fintype.card (Base I E) * Fintype.card E :=
    Fintype.card_prod _ _
  rw [he,Nat.cast_mul]
  exact le_of_eq (by field_simp)

variable {q s r b : ℕ}

theorem seed (hb : 0 < b) (hs : 2*s ≤ 2^b) :
    ∃ (I D : Type) (_i : Fintype I) (_j : Fintype D) (_k : DecidableEq I)
      (_n : Nonempty I) (F : Factors I D),
      Fintype.card D = s*2^b ∧ Paired F.matrix ∧
      Plateau F.full.herm (2^b) (Real.sqrt ((s:ℝ)*(2^b:ℕ))) := by
  classical
  let E := GaloisField 2 b
  letI : Fintype E := Fintype.ofFinite E
  have hsize : Fintype.card E = 2^b := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 b hb.ne'
  obtain ⟨L,fl,hl,c,hc⟩ := short hs
  obtain ⟨l,he⟩ := short_field (E:=E) c (by
    rw [show Module.finrank Bit E = b from GaloisField.finrank 2 hb.ne']
    exact hl)
  refine ⟨Cover (Fin s) E,Fin s × E,inferInstance,inferInstance,inferInstance,
    inferInstance,lift l,?_,lift_paired l,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin,hsize]
  have hp := lift_plateau hc he
  rw [Fintype.card_fin,hsize] at hp
  exact hp

end Cube

/-- (A.4) with the actual dyadic bracket and rounded multiple. -/
theorem degree_shift {r : ℕ} (hr : 4 ≤ r) :
    ∃ b s : ℕ, 2 ≤ b ∧ (2^b)^2 ≤ 8*r ∧ 2*r < (2^b)^2 ∧ Rounding r (2^b) s ∧
      Achieves r (schedule (2^b:ℕ) (Real.sqrt ((s:ℝ)*((2^b:ℕ):ℝ))) (r-(s:ℝ)*(2^b:ℕ))) := by
  obtain ⟨b,s,hb,hlo,hhi,h⟩ := round_degree hr
  obtain ⟨I,D,fi,fd,di,ni,F,hd,hs,hp⟩ := Cube.seed (by omega : 0 < b) h.upper
  exact ⟨b,s,hb,hlo,hhi,h,schedule_all h hd hs hp⟩

/-- (A.3) for every nonnegative integer r, including r=0. -/
theorem shifted_graph (r : ℕ) : Brick r := by
  by_cases h : r ≤ 3
  · exact small_brick h
  obtain ⟨b,s,_,_,_,h,hg⟩ := degree_shift (show 4 ≤ r by omega)
  exact to_brick h hg

end FlatGraphs.Appendix
