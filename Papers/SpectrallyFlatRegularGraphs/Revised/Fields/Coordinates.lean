import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Digits

/-! ## Prime-field coordinates for both the character bound and the query -/
noncomputable section
namespace FlatGraphs.Digit
open Finset Rect

variable {p a : ℕ} [Fact p.Prime] {E : Type*} [Field E] [Algebra (ZMod p) E]

abbrev Basis (p a : ℕ) (E : Type*) [Fact p.Prime] [Field E] [Algebra (ZMod p) E] :=
  E ≃ₗ[ZMod p] Word p a

variable (e : Basis p a E)

def listEquiv : Fin (p^a) ≃ E := (decode p a).trans e.symm.toEquiv

theorem normal (x : Fin (p^a)) : e (listEquiv e x) = decode p a x :=
  e.apply_symm_apply _

include e in
theorem card_eq [Fintype E] : Fintype.card E = p^a :=
  (Fintype.card_congr (listEquiv e).symm).trans (Fintype.card_fin _)

def elt (i : ℕ) : E := listEquiv e (within (show 0 < p^a from pow_pos (NeZero.pos _) _) i)

end FlatGraphs.Digit
end
