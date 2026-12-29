import Papers.SpectrallyFlatRegularGraphs.Appendix.ShiftedGraph
import Papers.SpectrallyFlatRegularGraphs.Appendix.Sides

/-! # The row-side versions of the cube identities -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Cube
open Fourier Strips.Quad
variable {E I L : Type} [Field E] [Algebra Bit E] [Fintype I] [DecidableEq I]
  [Fintype E] [DecidableEq E] [Fintype L]

def EvenSide (x : Vertex I) := parity x = 0

instance : DecidablePred (EvenSide (I:=I)) := fun x => inferInstanceAs (Decidable (parity x=0))

lemma swap_side (x : Vertex I) (i : I) : EvenSide (flip x i) ↔ ¬EvenSide x := by
  unfold EvenSide
  rw [parity_flip]
  rcases binary (parity x) with he|he
  · simp [he]
  simp [he,twice]

/-- The signed biadjacency has exactly s orthogonal units of squared row length. -/
theorem signed_rows {c : Vertex I → Label L} (hc : Valid c) (i : I) :
    ∃ W : Matrix {x : Vertex I // EvenSide x} {x : Vertex I // EvenSide x} ℝ,
      (∃ e : {x : Vertex I // EvenSide x} ⊕ {x : Vertex I // EvenSide x} ≃ Vertex I,
        ∀ a b, bip W a b = signed c (e a) (e b)) ∧
      W*Wᵀ = (Fintype.card I:ℝ) • (1:Matrix _ _ ℝ) := by
  have hx : Sides.Cross (signed c) EvenSide := by
    intro x y h
    have he : (edges I).matrix x y ≠ 0 := left_ne_zero_of_mul h
    obtain ⟨j,_,rfl⟩ := ((edges I).support univ x y).mp he
    exact swap_side x j
  obtain ⟨W,hw⟩ := Sides.cut _ (signed_symm c) hx (fun x => flip x i)
    (fun x => flip_flip x i) (fun x => swap_side x i)
  exact ⟨W,⟨_,hw⟩,Sides.signed_left _ hw (signed_square hc)⟩

def topSide (p : Cover I E) := EvenSide p.1.1

instance : DecidablePred (topSide (I:=I) (E:=E)) := fun p =>
  inferInstanceAs (Decidable (EvenSide p.1.1))

abbrev Top (I E : Type) [Fintype I] := {p : Cover I E // topSide p}

theorem lift_singular {c : Vertex I → Label L} (hc : Valid c) {l : Vertex I → E}
    (hl : ∀ x i, tr (l x*l (flip x i)) = form (c x) (c (flip x i))) (i : I) :
    ∃ B : Matrix (Top I E) (Top I E) ℝ, ∃ e : Top I E ⊕ Top I E ≃ Cover I E,
      (∀ x y, bip B x y = (lift l).matrix (e x) (e y)) ∧
      2*Fintype.card (Top I E) = 2^Fintype.card I * (Fintype.card E)^2 ∧
      (Fintype.card (Top I E):ℝ)*(1-1/Fintype.card E) ≤
        ∑ j, if sigma B j = Real.sqrt ((Fintype.card I:ℝ)*Fintype.card E) then (1:ℝ) else 0 := by
  have hx : Sides.Cross (lift l).matrix topSide := by
    intro x y h
    obtain ⟨j,_,rfl⟩ := ((lift l).support univ x y).mp h
    exact swap_side x.1.1 j.1
  have hs : (lift l).matrixᵀ = (lift l).matrix := by
    ext j k; exact (lift l).full.symm k j
  let u (p : Cover I E) := (lift l).step p (i,0)
  have hu : Function.Involutive u := fun p => (lift l).back p (i,0)
  have hp : ∀ p : Cover I E, topSide (u p) ↔ ¬topSide p := fun p => swap_side p.1.1 i
  obtain ⟨B,hB⟩ := Sides.cut _ hs hx u hu hp
  let e := Sides.order u hu hp
  refine ⟨B,e,hB,?_,Sides.singular_fraction e hB (lift_plateau hc hl)⟩
  rw [two_mul,← Fintype.card_sum,Fintype.card_congr e]
  simp [Cover,Base,Vertex,Bit,ZMod.card,pow_two,mul_assoc]

end Cube

end FlatGraphs.Appendix
