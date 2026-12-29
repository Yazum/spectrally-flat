import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Elimination
import Papers.SpectrallyFlatRegularGraphs.Revised.Intervals.Recursion

/-! ## Replacing the first remaining ordinary direction and a hyperbolic pair -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module

namespace Ordered
variable {X : Type*} [AddCommGroup X] [Module Bit X]

structure Ortho (B : Form X) (a : List X) : Prop where
  unit : ∀ v ∈ a, B v v = 1
  across : a.Pairwise fun v w => B v w = 0

def Clear (B : Form X) (a l : List X) := ∀ v ∈ a, ∀ w ∈ hull l, B v w = 0

variable {B : Form X} {a l : List X} {p : X × X} {u : X}

lemma Ortho.join {b : List X} (ha : Ortho B a) (hb : Ortho B b)
    (hc : ∀ x ∈ a, ∀ y ∈ b, B x y = 0) : Ortho B (a++b) := by
  refine ⟨fun v hv => (List.mem_append.mp hv).elim (ha.unit v) (hb.unit v),
    List.pairwise_append.mpr ⟨ha.across,hb.across,hc⟩⟩

def three (u : X) (p : X × X) := [u+p.1,u+p.2,u+p.1+p.2]

lemma triple (hs : B.IsSymm) (hu : B u u = 1) (hp : Plane B p)
    (hx : B u p.1 = 0) (hy : B u p.2 = 0) : Ortho B (three u p) := by
  have ha := (hs.eq p.1 u).trans hx
  have hb := (hs.eq p.2 u).trans hy
  have hd := (hs.eq p.2 p.1).trans hp.xy
  constructor
  · intro v hv
    simp only [three,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl <;>
      simp only [map_add,add_apply,hu,hx,hy,ha,hb,hp.xx,hp.yy,hp.xy,hd] <;> decide
  simp [three]
  simp only [hu,hx,hy,ha,hb,hp.xx,hp.yy,hp.xy,hd]
  decide

lemma next_triple (hs : B.IsSymm) (h : Ortho B (u::a)) (hc : Clear B (u::a) l)
    (hp : Plane B p) (hx : p.1 ∈ hull l) (hy : p.2 ∈ hull l) :
    Ortho B (a++three u p) ∧ Clear B (a++three u p) (perp B p l) := by
  obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h.across
  have ht : Ortho B a := ⟨fun v hv => h.unit v (List.mem_cons_of_mem u hv),hb⟩
  have hu := hc u (List.mem_cons_self ..)
  constructor
  · apply ht.join (triple hs (h.unit u (List.mem_cons_self ..)) hp (hu _ hx) (hu _ hy))
    intro x he y hy'
    have h' := hc x (List.mem_cons_of_mem u he)
    simp only [three,List.mem_cons,List.not_mem_nil,or_false] at hy'
    rcases hy' with rfl|rfl|rfl <;>
      simp only [map_add,hs.eq x u,ha _ he,h' _ hx,h' _ hy,add_zero]
  intro x he y hw
  obtain ⟨hm,hf,hg⟩ := (mem_perp _).mp hw
  rcases List.mem_append.mp he with hm'|he
  · exact hc x (List.mem_cons_of_mem u hm') y hm
  simp only [three,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl <;> simp only [map_add,add_apply,hu _ hm,hf,hg,add_zero]

end Ordered

end FlatGraphs.Strips
end

/-! ## The first admissible pair and the alternating tail of the computation -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module

namespace Ordered
variable {X : Type*} [AddCommGroup X] [Module Bit X]

variable (B : Form X)

def first (l : List X) := (l.product l).find? fun p => decide (B p.1 p.2 = 1)
def pairs : ℕ → List X → List (X × X)
  | 0, _ => []
  | n+1, l => match first B l with
    | none => []
    | some p => p :: pairs n (perp B p l)

variable {B} {l : List X} {p : X × X}

lemma fetch (h : first B l = some p) (ha : Alternating B l) :
    Plane B p ∧ p.1 ∈ hull l ∧ p.2 ∈ hull l := by
  obtain ⟨hu,hv⟩ := List.mem_product.mp (List.mem_of_find?_eq_some h)
  have he := List.find?_some h
  exact ⟨⟨ha _ (gen hu),of_decide_eq_true he,ha _ (gen hv)⟩,gen hu,gen hv⟩

variable [FiniteDimensional Bit X]

lemma exhausted (h : first B l = none) (hs : Strong B l) (ht : Tight l) : l.length = 0 := by
  have hz : hull l ≤ ⊥ := by
    apply included
    intro x hx
    have e : hull l ≤ LinearMap.ker (B x) := by
      apply included
      intro y hy
      by_contra hm
      exact List.find?_eq_none.mp h (x,y) (List.mem_product.mpr ⟨hx,hy⟩)
        (decide_eq_true (bit (show B x y ≠ 0 from hm)))
    exact show x = 0 from hs x (gen hx) fun _ hy => e hy
  exact Nat.eq_zero_of_le_zero (ht.trans_eq (Submodule.finrank_eq_zero.mpr (le_bot_iff.mp hz)))

theorem paired (hs : B.IsSymm) {n : ℕ} (hn : l.length ≤ n) (ha : Alternating B l)
    (hl : Strong B l) (ht : Tight l) :
    Chain B (pairs B n l) l ∧ 2*(pairs B n l).length = l.length := by
  induction n generalizing l with
  | zero => exact ⟨trivial,(Nat.eq_zero_of_le_zero hn).symm⟩
  | succ n ih =>
    rw [pairs]
    cases h : first B l with
    | none => exact ⟨trivial,(exhausted h hl ht).symm⟩
    | some p =>
      obtain ⟨hp,hx,hy⟩ := fetch h ha
      have hc : Chain B [p] l := ⟨hp,hx,hy,trivial⟩
      have he := hc.size hs
      simp only [ends,List.length_cons,List.length_nil] at he
      obtain ⟨hq,hb⟩ := ih (l:=perp B p l) (by omega)
        (fun x h => ha x ((mem_perp _).mp h).1) (hc.strong hs hl) (hc.tight hs ht)
      refine ⟨⟨hp,hx,hy,hq⟩,?_⟩
      simp only [List.length_cons]
      omega

end Ordered

end FlatGraphs.Strips
end

/-! ## Successive norm-one choices and ordered conversion of all remaining planes -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module

namespace Ordered
variable {X : Type*} [AddCommGroup X] [Module Bit X]

def convertAll : List X → List (X × X) → List X
  | a, [] => a
  | [], _::_ => []
  | u::a, p::q => convertAll (a ++ three u p) q

variable {B : Form X} {a l : List X}

lemma converted (hs : B.IsSymm) (h : Ortho B a) (hc : Clear B a l)
    (hn : a ≠ []) {q : List (X × X)} (hq : Chain B q l) :
    Ortho B (convertAll a q) ∧ (convertAll a q).length = a.length + 2*q.length := by
  induction q generalizing a l with
  | nil => simpa [convertAll] using h
  | cons p q ih =>
    cases a with
    | nil => contradiction
    | cons u a =>
      obtain ⟨hp,hx,hy,hr⟩ := hq
      obtain ⟨ht,hv⟩ := next_triple hs h hc hp hx hy
      obtain ⟨h',he⟩ := ih ht hv (by simp [three]) hr
      rw [convertAll,he]
      exact ⟨h',by simp only [List.length_append,List.length_cons,three,List.length_nil]; omega⟩

def advance (B : Form X) : ℕ → List X → List X → List X
  | 0, a, _ => a
  | n+1, a, l =>
    match l.find? (fun v => decide (B v v = 1)) with
    | none => convertAll a (pairs B (n+1) l)
    | some u => advance B n (a++[u]) (cut (B u) l)

lemma unit_step (h : Ortho B a) (hc : Clear B a l) {u : X} (hu : u ∈ hull l)
    (he : B u u = 1) : Ortho B (a++[u]) ∧ Clear B (a++[u]) (cut (B u) l) := by
  constructor
  · exact h.join ⟨by simpa using he,by simp⟩ (by simpa using fun x hx => hc x hx u hu)
  intro x hx y hy
  have hm := (cut_mem _).mp hy
  rcases List.mem_append.mp hx with h'|h'
  · exact hc _ h' y hm.1
  rw [List.mem_singleton.mp h']
  exact hm.2

variable [FiniteDimensional Bit X]

theorem advanced (hs : B.IsSymm) {n : ℕ} (hn : l.length ≤ n) (hl : Strong B l) (ht : Tight l)
    (h : Ortho B a) (hc : Clear B a l) (hu : a ≠ [] ∨ ¬ Alternating B l) :
    Ortho B (advance B n a l) ∧ (advance B n a l).length = a.length + l.length := by
  induction n generalizing l a with
  | zero => exact ⟨h,by rw [advance,Nat.eq_zero_of_le_zero hn,add_zero]⟩
  | succ n ih =>
    rw [advance]
    cases hp : l.find? (fun v => decide (B v v = 1)) with
    | none =>
      have ha : Alternating B l := all_zero (fun x hx => by
        by_contra h'
        exact List.find?_eq_none.mp hp x hx (decide_eq_true (bit h'))) hs
      obtain ⟨hq,he⟩ := paired hs hn ha hl ht
      exact (converted hs h hc (hu.resolve_right (not_not.mpr ha)) hq).imp_right
        fun hh => hh.trans (congrArg (a.length + ·) he)
    | some u =>
      have hy := List.find?_some hp
      have he : B u u = 1 := of_decide_eq_true hy
      have hm := gen (List.mem_of_find?_eq_some hp)
      obtain ⟨hu,hv⟩ := unit_step h hc hm he
      have hk := active (B u) hm he
      obtain ⟨ho,he'⟩ := ih (by omega : (cut (B u) l).length ≤ n)
        (hl.cut hs hm he) (ht.step (B u) hm he) hu hv (Or.inl (by simp))
      exact ⟨ho,he'.trans (by simp only [List.length_append,List.length_singleton];omega)⟩

end Ordered

end FlatGraphs.Strips
end

/-! ## Read the prescribed ordered axes after ordered elimination -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module

namespace Ordered
variable {X : Type*} [AddCommGroup X] [Module Bit X]

def vectors (B : Form X) (l : List X) := advance B l.length [] l

variable {B : Form X} {l : List X}

lemma Ortho.gram (h : Ortho B l) (hs : B.IsSymm) (i j : ℕ) (hi : i < l.length)
    (hj : j < l.length) :
    B (l[i]?.getD 0) (l[j]?.getD 0) = if i = j then 1 else 0 := by
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
  dsimp
  split
  · subst j;exact h.unit _ (List.getElem_mem hi)
  next hn =>
    rcases lt_or_gt_of_ne hn with ha|ha
    · exact List.pairwise_iff_getElem.mp h.across i j hi hj ha
    rw [hs.eq]
    exact List.pairwise_iff_getElem.mp h.across j i hj hi ha

variable [FiniteDimensional Bit X]

theorem vectors_ok (hs : B.IsSymm) (hl : Strong B l) (ht : Tight l) (hn : ¬ Alternating B l) :
    Ortho B (vectors B l) ∧ (vectors B l).length = l.length := by
  simpa only [List.length_nil,zero_add] using advanced hs le_rfl hl ht
    (a:=[]) ⟨by simp,by simp⟩ (by simp [Clear]) (Or.inr hn)

def frame (hs : B.IsSymm) (hl : Strong B l) (ht : Tight l) (hn : ¬ Alternating B l)
    {r k : ℕ} (h : r+k+4 ≤ l.length) : Weyl.Frame B r k where
  sym := hs
  v i := (vectors B l)[i]?.getD 0
  basis i j hi hj := by
    obtain ⟨ho,he⟩ := vectors_ok hs hl ht hn
    exact ho.gram hs i j (he.symm ▸ hi.trans_le h) (he.symm ▸ hj.trans_le h)

end Ordered

end FlatGraphs.Strips
end
