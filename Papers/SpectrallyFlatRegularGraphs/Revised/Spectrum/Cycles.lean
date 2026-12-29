import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Center
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! ## Graph homomorphisms and marked closed walks -/
noncomputable section
namespace FlatGraphs
open SimpleGraph Fin.NatCast

variable {V : Type*} {G : SimpleGraph V}

private lemma trace_word (f : ℕ → V) (k : ℕ) (h : ∀ i < k, G.Adj (f i) (f (i+1))) :
    ∃ p : G.Walk (f 0) (f k), p.length = k ∧ ∀ i ≤ k, p.getVert i = f i := by
  induction k generalizing f with
  | zero =>
    refine ⟨.nil,rfl,?_⟩
    intro i hi
    simp [show i = 0 by omega]
  | succ k ih =>
    obtain ⟨p,hp,he⟩ := ih (fun i => f (i+1)) (fun i hi => h _ (Nat.succ_lt_succ hi))
    refine ⟨.cons (h 0 (by omega)) p,by simp [hp],?_⟩
    intro i hi
    cases i with
    | zero => simp
    | succ i => exact he i (Nat.le_of_succ_le_succ hi)

abbrev Closed (G : SimpleGraph V) (k : ℕ) := Σ v, {p : G.Walk v v | p.length = k}

variable {k : ℕ}

lemma step_closed (p : Closed G (k+2)) (i : Fin (k+2)) :
    G.Adj (p.2.val.getVert i) (p.2.val.getVert (i+1 : Fin (k+2)).val) := by
  have hs := p.2.val.adj_getVert_succ (i := i.val) (p.2.property.symm ▸ i.isLt)
  rw [Fin.val_add_one]
  split
  · next hi =>
    have he : i.val+1 = p.2.val.length := by rw [hi,Fin.val_last,p.2.property]
    rw [he,Walk.getVert_length] at hs
    rwa [Walk.getVert_zero]
  · exact hs

def readCycle (p : Closed G (k+2)) : cycleGraph (k+2) →g G where
  toFun i := p.2.val.getVert i
  map_rel' := by
    intro i j hij
    rcases cycleGraph_adj.mp hij with h|h
    · rw [sub_eq_iff_eq_add'.mp h]; exact (step_closed p j).symm
    · rw [sub_eq_iff_eq_add'.mp h]; exact step_closed p i

theorem cycle_bijection :
    Function.Bijective (readCycle (G := G) (k := k)) := by
  constructor
  · rintro ⟨v,p,hp⟩ ⟨w,q,hq⟩ he
    have h (i : Fin (k+2)) : p.getVert i = q.getVert i :=
      congrArg (fun f : cycleGraph (k+2) →g G => f i) he
    have hv : v = w := by simpa using h 0
    subst w
    have heq : p = q := by
      apply Walk.ext_getVert_le_length (hp.trans hq.symm)
      intro i hi
      rcases (hi.trans hp.le).eq_or_lt with ht | ht
      · rw [ht.trans hp.symm,Walk.getVert_length,hp,← hq,Walk.getVert_length]
      exact h ⟨i,ht⟩
    subst q
    rfl
  · intro f
    let a := fun i : ℕ => f (i : Fin (k+2))
    have h (i : ℕ) (_ : i < k+2) : G.Adj (a i) (a (i+1)) := by
      apply f.map_adj
      exact cycleGraph_adj.mpr (Or.inr (by simp))
    have hs := trace_word a _ h
    have ha : a (k+2) = a 0 := by unfold a; rw [Fin.natCast_self,Nat.cast_zero]
    rw [ha] at hs
    obtain ⟨p,hp,he⟩ := hs
    refine ⟨⟨a 0,p,hp⟩,?_⟩
    apply RelHom.ext
    intro i
    change p.getVert i = f i
    rw [he i i.isLt.le]
    exact congrArg f (Fin.cast_val_eq_self i)

theorem cycleHom_eq_card [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (hk : 2 ≤ k) :
    cycleHom G k = Nat.card (cycleGraph k →g G) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [← Nat.card_congr (Equiv.ofBijective (readCycle (G := G) (k := j)) cycle_bijection),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  rfl

end FlatGraphs
end
