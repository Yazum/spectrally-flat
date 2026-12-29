import Papers.SpectrallyFlatRegularGraphs.Appendix.MathonFields
import Papers.SpectrallyFlatRegularGraphs.Appendix.CoverRadius

/-! # The exact parameters of the determinant graph -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Mathon

variable {k q n p : ℕ}

/-- The labelled ordinary graph is a determinant cover, up to relabelling. -/
def Presents (k : ℕ) (G : Regular n q) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F) (K : Subgroup Fˣ) (_ : Fintype K),
    Fintype.card F = q ∧ Fintype.card K = k ∧ (-1:Fˣ) ∈ K ∧
    ∃ e : Fin n ≃ Vertex K, ∀ i j, G.graph.adjMatrix ℝ i j = cover K (e i) (e j)

theorem from_field {F : Type} [Field F] [Fintype F] (K : Subgroup Fˣ) [Fintype K]
    (hq : Fintype.card F = q) (hk : Fintype.card K = k)
    (hs : (-1:Fˣ) ∈ K) (ht : k+1<q) :
    ∃ n : ℕ, ∃ G : Regular n q, q<n ∧ n*k+1=q^2 ∧ Presents k G ∧
      radius G.graph q = Real.sqrt q := by
  classical
  letI : Fintype (Fˣ ⧸ K) := Fintype.ofFinite _
  subst q k
  have hm : 1 < Fintype.card (Fˣ ⧸ K) := by
    by_contra! hw
    have hi := Nat.mul_le_mul_right (Fintype.card K) hw
    rw [counts,one_mul] at hi
    omega
  have hn : 0 < Fintype.card (Vertex K) := Fintype.card_pos
  obtain ⟨G,e,he⟩ := (graph hs).graph (n:=Fintype.card (Vertex K)) rfl
  refine ⟨_,G,regular_lt G hn,?_,⟨F,inferInstance,inferInstance,K,inferInstance,
    rfl,rfl,hs,e,he⟩,exact_radius hs hm G e he⟩
  rw [order]
  have hv : 0 < Fintype.card F := Fintype.card_pos
  exact Nat.sub_add_cancel (show 1 ≤ Fintype.card F ^ 2 from Nat.pow_pos hv)

def power (p k i : ℕ) := p^(k.totient*(i+k+2))

lemma power_grows (hp : p.Prime) (hk : 0 < k) (i : ℕ) : i+k+2 < power p k i := by
  have h₁ : 1 ≤ k.totient := Nat.totient_pos.mpr hk
  have h₂ := Nat.mul_le_mul_right (i+k+2) h₁
  rw [one_mul] at h₂
  exact Nat.lt_two_pow_self.trans_le ((Nat.pow_le_pow_left hp.two_le _).trans
    (Nat.pow_le_pow_right hp.pos h₂))

theorem realize (hk : 0<k) (hp : p.Prime) (hc : p.Coprime k)
    (ha : p=2 ∨ Even k ∧ Odd p) (i : ℕ) :
    ∃ n : ℕ, ∃ G : Regular n (power p k i), power p k i < n ∧ n*k+1 = power p k i ^ 2 ∧
      Presents k G ∧ radius G.graph (power p k i) = Real.sqrt (power p k i) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨F,hF,fi,K,hK,hq,hk',hs⟩ := in_field hc ha hk (by omega : 0 < i+k+2)
  exact from_field K hq hk' hs (show k+1<power p k i by have := power_grows hp hk i; omega)
end Mathon

end FlatGraphs.Appendix
