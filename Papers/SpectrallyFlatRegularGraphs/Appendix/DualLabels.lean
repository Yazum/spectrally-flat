import Papers.SpectrallyFlatRegularGraphs.Appendix.Cube
import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Translation
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Padding the labels in trace-dual bases -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Cube
open Fourier Module
open Strips.Quad
variable {E I L K : Type} [Field E] [Algebra Bit E] [Fintype E]
  [Fintype L] [Fintype K] [DecidableEq K]

def encode (b : Basis K Bit E) (e : (L ⊕ L) ↪ K) (f : L ⊕ L → Bit) :=
  ∑ i, f i • b (e i)

lemma dual (b : Basis K Bit E) (e : (L ⊕ L) ↪ K) (x y : L ⊕ L → Bit) :
    tr (encode b e x * encode b.traceDual e y) = ∑ i, x i * y i := by
  classical
  unfold encode tr
  rw [sum_mul,map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,map_sum]
  have hs (j : L ⊕ L) :
      Algebra.trace Bit E (x i • b (e i) * y j • b.traceDual (e j)) =
        x i * (y j * (if e i = e j then (1:Bit) else 0)) := by
    rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      b.trace_mul_traceDual]
  rw [sum_eq_single i]
  · rw [hs,if_pos rfl,mul_one]
  · intro j _ he; rw [hs,if_neg (e.injective.ne (Ne.symm he)),mul_zero,mul_zero]
  simp

def put (x : Label L) : L ⊕ L → Bit := Sum.elim (fun i => (x i).1) (fun i => (x i).2)
def swapBits (x : Label L) : L ⊕ L → Bit := Sum.elim (fun i => (x i).2) (fun i => (x i).1)

lemma trace_form (b : Basis K Bit E) (e : (L ⊕ L) ↪ K) (x y : Label L) :
    tr (encode b e (put x) * encode b.traceDual e (swapBits y)) = form x y := by
  simp only [dual,Fintype.sum_sum_type,put,swapBits,Sum.elim_inl,Sum.elim_inr,form,area,
    sum_add_distrib]

variable [Fintype I] [DecidableEq I]

def fieldLabel (b : Basis K Bit E) (e : (L ⊕ L) ↪ K) (c : Vertex I → Label L)
    (x : Vertex I) : E :=
  if parity x = 0 then encode b e (put (c x)) else encode b.traceDual e (swapBits (c x))

lemma trace_edge (b : Basis K Bit E) (e : (L ⊕ L) ↪ K) (c : Vertex I → Label L)
    (x : Vertex I) (i : I) :
    tr (fieldLabel b e c x * fieldLabel b e c (flip x i)) = form (c x) (c (flip x i)) := by
  rw [fieldLabel,fieldLabel,parity_flip]
  rcases binary (parity x) with h|h
  · simp only [h,if_true,zero_add,if_neg one_ne_zero,trace_form]
  rw [h,twice,if_neg one_ne_zero,if_pos rfl,mul_comm,trace_form,skew]

theorem short_field (c : Vertex I → Label L) (h : 2*Fintype.card L ≤ finrank Bit E) :
    ∃ l : Vertex I → E, ∀ x i, tr (l x * l (flip x i)) = form (c x) (c (flip x i)) := by
  classical
  let b := Module.finBasis Bit E
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (L ⊕ L) ≤ Fintype.card (Fin (finrank Bit E)) by
      rw [Fintype.card_sum,← two_mul,Fintype.card_fin]; exact h)
  exact ⟨fieldLabel b e c,trace_edge b e c⟩

end Cube

end FlatGraphs.Appendix
