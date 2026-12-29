import Papers.SpectrallyFlatRegularGraphs.Appendix.CubeSides

/-! # Sizes and singular values of the individual frequency blocks in Appendix A.3 -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Cube
open Fourier Strips.Quad
variable {E I L : Type} [Field E] [Algebra Bit E] [Fintype I] [DecidableEq I]
  [Fintype E] [DecidableEq E] [Fintype L]

def onRow (x : Base I E) := EvenSide x.1

instance : DecidablePred (onRow (I:=I) (E:=E)) := fun x =>
  inferInstanceAs (Decidable (EvenSide x.1))

abbrev Row (I E : Type) [Fintype I] := {x : Base I E // onRow x}

/-- Restrict a frequency to the two sides of the cube. Each block has
2^(s−1) q rows and columns. The same row and column order is used for all a. -/
theorem blocks {c : Vertex I → Label L} (hc : Valid c) {l : Vertex I → E}
    (hl : ∀ x i, tr (l x*l (flip x i)) = form (c x) (c (flip x i))) (i : I) :
    Fintype.card (Row I E) = 2^(Fintype.card I-1)*Fintype.card E ∧
    ∃ e : Row I E ⊕ Row I E ≃ Base I E, ∀ a : E,
    ∃ B : Matrix (Row I E) (Row I E) ℝ,
      (∀ x y, bip B x y = mode l a (e x) (e y)) ∧
      (a ≠ 0 → ∀ j, sigma B j = Real.sqrt ((Fintype.card I:ℝ)*Fintype.card E)) := by
  let u := fun x : Base I E => (flip x.1 i,x.2)
  have hu : Function.Involutive u := fun x => Prod.ext (flip_flip x.1 i) rfl
  have hp : ∀ x, onRow (u x) ↔ ¬onRow x := fun x => swap_side x.1 i
  let e := Sides.order u hu hp
  constructor
  · have hv : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    rw [two_mul,← Fintype.card_sum,Fintype.card_congr e,← mul_assoc,← pow_succ',
      Nat.sub_add_cancel hv]
    simp [Base,Vertex,Bit,ZMod.card]
  refine ⟨e,fun a => ?_⟩
  have hx : Sides.Cross (mode l a) onRow := by
    intro x y h
    have he : (edges I).matrix x.1 y.1 ≠ 0 := left_ne_zero_of_mul h
    obtain ⟨j,_,hj⟩ := ((edges I).support univ x.1 y.1).mp he
    change EvenSide y.1 ↔ ¬ EvenSide x.1
    rw [← hj]
    exact swap_side _ _
  have hs : (mode l a)ᵀ = mode l a := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using (mode_herm l a).eq
  obtain ⟨B,hB⟩ := Sides.cut _ hs hx u hu hp
  refine ⟨B,hB,fun ha j => ?_⟩
  let r := Real.sqrt ((Fintype.card I:ℝ)*Fintype.card E)
  have ht := spectrum_relabel (bip_herm B) (mode_herm l a) e hB (fun z => (|z|-r)^2)
  rw [bip_spectrum B (fun z => (|z|-r)^2)] at ht
  have hn (k : Row I E) : 0 ≤ sigma B k := Real.sqrt_nonneg _
  have hv (k : Base I E) : |(mode_herm l a).eigenvalues k|=r := mode_flat hc hl ha _
  simp only [abs_neg,abs_of_nonneg (hn _),hv,sub_self,zero_pow (by decide : 2≠0),sum_const_zero] at ht
  have h := single_le_sum (f:=fun k => (sigma B k-r)^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

end Cube

end FlatGraphs.Appendix
