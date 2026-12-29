import Papers.SpectrallyFlatRegularGraphs.Appendix.CubeGram
import Papers.SpectrallyFlatRegularGraphs.Appendix.Bipartite
import Papers.SpectrallyFlatRegularGraphs.Appendix.Plateau

/-! # Choosing the two parity classes as the rows and the columns -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Sides
open Fourier

variable {I : Type} {p : I → Prop} [DecidablePred p]

def opposite (u : I → I) (hu : Function.Involutive u) (hp : ∀ i, p (u i) ↔ ¬p i) :
    {x // p x} ≃ {x // ¬p x} where
  toFun i := ⟨u i,fun h => (hp _).mp h i.2⟩
  invFun j := ⟨u j,(hp _).mpr j.2⟩
  left_inv i := Subtype.ext (hu i)
  right_inv j := Subtype.ext (hu j)

def order (u : I → I) (hu : Function.Involutive u) (hp : ∀ i, p (u i) ↔ ¬p i) :
    {x // p x} ⊕ {x // p x} ≃ I :=
  ((Equiv.refl _).sumCongr (opposite u hu hp)).trans (Equiv.sumCompl p)

def Cross (A : Matrix I I ℝ) (p : I → Prop) :=
  ∀ i j, A i j ≠ 0 → (p j ↔ ¬p i)

theorem cut (A : Matrix I I ℝ) (hs : Aᵀ = A) (h : Cross A p)
    (u : I → I) (hu : Function.Involutive u) (hp : ∀ i, p (u i) ↔ ¬p i) :
    ∃ B : Matrix {x // p x} {x // p x} ℝ,
      ∀ i j, bip B i j = A (order u hu hp i) (order u hu hp j) := by
  let B : Matrix {x // p x} {x // p x} ℝ := of fun i j => A i (u j)
  refine ⟨B,?_⟩
  rintro (i|i) (j|j)
  · change 0 = A i j
    by_contra he
    exact (h i j (Ne.symm he)).mp j.2 i.2
  · rfl
  · exact congrFun (congrFun hs (u i)) j
  · change 0 = A (u i) (u j)
    by_contra he
    exact (hp _).mp ((h _ _ (Ne.symm he)).mpr (fun e => (hp _).mp e i.2)) j.2

variable {J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {A : Matrix I I ℝ} {B : Matrix J J ℝ}

/-- Restriction of the square identity to the row side. -/
lemma signed_left (e : J ⊕ J ≃ I) (he : ∀ i j, bip B i j = A (e i) (e j))
    {s : ℝ} (hs : A*A=s • (1:Matrix I I ℝ)) :
    B*Bᵀ = s • (1:Matrix J J ℝ) := by
  have hh : bip B = reindexAlgEquiv ℝ ℝ e.symm A := by ext i j; exact he i j
  have hz : bip B * bip B = s • (1:Matrix (J ⊕ J) (J ⊕ J) ℝ) := by
    rw [hh,← map_mul,hs,map_smul,map_one]
  ext i j
  have hf := congrFun (congrFun hz (Sum.inl i)) (Sum.inl j)
  simpa [bip,fromBlocks_multiply,Matrix.one_apply] using hf

/-- The fraction in the lifted adjacency list is also the fraction in the
singular-value list of the square biadjacency block. -/
lemma singular_fraction (e : J ⊕ J ≃ I) (he : ∀ i j, bip B i j = A (e i) (e j))
    {h : A.IsHermitian} {q : ℕ} {a : ℝ} (hs : Plateau h q a) :
    (Fintype.card J:ℝ)*(1-1/q) ≤ ∑ j, if sigma B j = a then (1:ℝ) else 0 := by
  have hv := spectrum_relabel (bip_herm B) h e he (hit a)
  rw [bip_spectrum] at hv
  have hp (i) : 0 ≤ sigma B i := Real.sqrt_nonneg _
  simp only [hit,abs_neg,abs_of_nonneg (hp _)] at hv
  unfold Plateau hit at hs
  rw [← Fintype.card_congr e,Fintype.card_sum,Nat.cast_add] at hs
  linarith

end Sides

end FlatGraphs.Appendix
