import Papers.SpectrallyFlatRegularGraphs.Appendix.CubeStep

/-! # Iterating the four-block recursion and restricting to a face -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Cube
open Fourier
variable {I J L : Type} [Fintype J] [DecidableEq I] [DecidableEq J] [Fintype L]

def face (e : J ↪ I) (z : Vertex I) (x : Vertex J) : Vertex I :=
  fun i => z i + ∑ j, if e j = i then x j else 0

lemma face_flip (e : J ↪ I) (z : Vertex I) (x : Vertex J) (j : J) :
    face e z (flip x j) = flip (face e z x) (e j) := by
  funext i
  have he (k : J) :
      (if e k=i then flip x j k else 0) =
        (if e k=i then x k else 0) + (if k=j then (if i=e j then (1:Bit) else 0) else 0) := by
    by_cases h : k=j
    · subst k
      by_cases t : i=e j <;> simp [flip,t,Ne.symm]
    simp [flip,h]
  rw [face]
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
  simp only [face,flip,add_assoc]

lemma Valid.restrict {c : Vertex I → Label L} (hc : Valid c) (e : J ↪ I) (z : Vertex I) :
    Valid (fun x => c (face e z x)) := by
  intro x i j h
  simp only [face_flip]
  exact hc _ _ _ (e.injective.ne h)

def Family (s t : ℕ) :=
  ∃ (I L : Type) (_f : Fintype I) (_g : Fintype L) (_d : DecidableEq I),
    Fintype.card I = s ∧ Fintype.card L = t ∧ ∃ c : Vertex I → Label L, Valid c

lemma full (t : ℕ) : Family (4^t) t := by
  induction t with
  | zero =>
    refine ⟨Unit,Empty,inferInstance,inferInstance,inferInstance,by simp,by simp,0,?_⟩
    exact fun _ _ _ h => (h (Subsingleton.elim _ _)).elim
  | succ t ih =>
    obtain ⟨I,L,fi,fl,di,hi,hl,c,hc⟩ := ih
    refine ⟨Plane × I,Option L,inferInstance,inferInstance,inferInstance,?_,?_,step c,valid_step hc⟩
    · rw [Fintype.card_prod,hi,pow_succ',show Fintype.card Plane=4 by
        simp [Plane,Bit,ZMod.card]]
    rw [Fintype.card_option,hl]

theorem short {s b : ℕ} (hs : 2*s ≤ 2^b) :
    ∃ (L : Type) (_g : Fintype L), 2*Fintype.card L ≤ b ∧
      ∃ c : Vertex (Fin s) → Label L, Valid c := by
  have ht : b ≤ 1+2*(b/2) := by omega
  have hv : s ≤ 4^(b/2) := by
    have hu := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ht
    rw [pow_add,pow_one,pow_mul] at hu
    exact Nat.le_of_mul_le_mul_left (hs.trans hu) (by decide : 0 < (2:ℕ))
  obtain ⟨I,L,fi,fl,di,hi,hl,c,hc⟩ := full (b/2)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin s) ≤ Fintype.card I by rwa [Fintype.card_fin,hi])
  exact ⟨L,fl,by omega,_,hc.restrict e 0⟩

end Cube

end FlatGraphs.Appendix
