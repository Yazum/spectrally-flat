import Papers.SpectrallyFlatRegularGraphs.Appendix.Adjacency
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Arbitrarily large fields with the prescribed scalar subgroup -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Mathon
variable {F : Type} [Field F]

variable {p k : ℕ}

lemma roots_card [Fintype F] [NeZero k] (h : k ∣ Fintype.card F - 1) :
    Fintype.card (rootsOfUnity k F) = k := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=Fˣ)
  rw [Nat.card_eq_fintype_card] at hg
  have hg' : orderOf g ≠ 0 := hg.trans_ne (Fintype.card_pos (α:=Fˣ)).ne'
  have hd : k ∣ orderOf g := by rwa [hg,Fintype.card_units]
  have he := IsPrimitiveRoot.orderOf (g^(orderOf g/k))
  rw [orderOf_pow_orderOf_div hg' hd] at he
  exact he.card_rootsOfUnity'

theorem characteristic (hk : 0<k) :
    ∃ p : ℕ, p.Prime ∧ p.Coprime k ∧ (p=2 ∨ Even k ∧ Odd p) := by
  by_cases he : Even k
  · obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (k+2)
    exact ⟨p,hq,hq.coprime_iff_not_dvd.mpr (fun hh =>
      (by have := Nat.le_of_dvd hk hh; omega)),.inr ⟨he,hq.odd_of_ne_two (by omega)⟩⟩
  exact ⟨2,Nat.prime_two,Nat.coprime_two_left.mpr (Nat.not_even_iff_odd.mp he),.inl rfl⟩

theorem in_field [Fact p.Prime] (hp : p.Coprime k) (ha : p=2 ∨ Even k ∧ Odd p)
    (hk : 0<k) {t : ℕ} (ht : 0<t) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (K : Subgroup Fˣ) (_ : Fintype K),
      Fintype.card F = p^(k.totient*t) ∧ Fintype.card K = k ∧ (-1:Fˣ) ∈ K := by
  letI : NeZero k := ⟨hk.ne'⟩
  let E := GaloisField p (k.totient*t)
  letI : Fintype E := Fintype.ofFinite E
  have hq : Fintype.card E = p^(k.totient*t) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card _ _ (Nat.mul_pos (Nat.totient_pos.mpr hk) ht).ne'
  have hc : Fintype.card E ≡ 1 [MOD k] := by
    rw [hq,pow_mul]
    simpa using (Nat.ModEq.pow_totient hp).pow t
  have hd : k ∣ Fintype.card E - 1 :=
    (Nat.modEq_iff_dvd' (show 1 ≤ Fintype.card E from Fintype.card_pos)).mp hc.symm
  refine ⟨E,inferInstance,inferInstance,rootsOfUnity k E,inferInstance,hq,roots_card hd,?_⟩
  rw [mem_rootsOfUnity]
  rcases ha with rfl|⟨he,_⟩
  · have hz : (-1 : Eˣ) = 1 := Units.ext (by simp [CharTwo.neg_eq])
    rw [hz,one_pow]
  exact he.neg_one_pow

end Mathon

end FlatGraphs.Appendix
