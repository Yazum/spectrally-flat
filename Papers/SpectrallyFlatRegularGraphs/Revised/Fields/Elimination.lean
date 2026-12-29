import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Translation

/-! ## Free-column order for binary linear constraints -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module

namespace Ordered
variable {X : Type*} [AddCommGroup X] [Module Bit X]

abbrev hull (l : List X) := Submodule.span Bit {x | x ∈ l}

lemma gen {x : X} {l : List X} (h : x ∈ l) : x ∈ hull l := Submodule.subset_span h

lemma included {l : List X} {P : Submodule Bit X} (h : ∀ x ∈ l, x ∈ P) :
    hull l ≤ P := Submodule.span_le.mpr fun {x} hx => h x hx

lemma tail (x : X) (l : List X) : hull l ≤ hull (x::l) :=
  included fun _ hy => gen (List.mem_cons_of_mem x hy)

lemma front (x : X) (l : List X) : x ∈ hull (x::l) := gen (List.mem_cons_self ..)

lemma bit {b : Bit} (h : b ≠ 0) : b = 1 := by revert h;exact (by decide : ∀ u : Bit, u ≠ 0 → u=1) b

variable (g : X →ₗ[Bit] Bit)
def pivot : List X → X
  | [] => 0
  | v::l => if g v=0 then pivot l else v

def adjust (v : X) : X →ₗ[Bit] X := LinearMap.id + g.smulRight v

lemma apply_adjust (v x : X) : adjust g v x = x + (g x) • v := rfl

/-- One pivot, all other free columns in the original order. Successive
equations use the basis of the preceding nullspace. -/
def cut : List X → List X
  | [] => []
  | v::l => if g v=0 then v :: cut l else l.map (adjust g v)

lemma pivot_mem {l : List X} {x : X} (hx : x ∈ l) :
    adjust g (pivot g l) x ∈ hull (cut g l) := by
  induction l with
  | nil => simp at hx
  | cons v l ih =>
    rw [pivot,cut]
    by_cases hv : g v=0
    · rw [if_pos hv,if_pos hv]
      rcases List.mem_cons.mp hx with rfl|h
      · rw [apply_adjust,hv,zero_smul,add_zero];exact front _ _
      exact tail _ _ (ih h)
    rw [if_neg hv,if_neg hv]
    rcases List.mem_cons.mp hx with rfl|h
    · rw [apply_adjust,bit hv,one_smul,Twisted.twice];exact Submodule.zero_mem _
    exact gen (List.mem_map_of_mem h)

lemma constraints (l : List X) :
    hull (cut g l) = hull l ⊓ LinearMap.ker g := by
  apply le_antisymm
  · induction l with
    | nil => exact included fun _ hx => by simp [cut] at hx
    | cons v l ih =>
      rw [cut]
      split
      · next hv =>
        apply included
        intro x hx
        rcases List.mem_cons.mp hx with rfl|h
        · exact ⟨front _ _,hv⟩
        have hc := ih (gen h)
        exact ⟨tail v l hc.1,hc.2⟩
      next hv =>
        apply included
        intro x hx
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
        rw [apply_adjust]
        exact ⟨Submodule.add_mem _ (tail v l (gen hy)) (Submodule.smul_mem _ _ (front _ _)),
          by change g (y + _ • _) = 0; rw [map_add,map_smul,bit hv,smul_eq_mul,mul_one,Twisted.twice]⟩
  intro x hx
  have h : hull l ≤ (hull (cut g l)).comap (adjust g (pivot g l)) :=
    included fun _ hy => pivot_mem g hy
  have hy := h hx.1
  rw [Submodule.mem_comap,apply_adjust,LinearMap.mem_ker.mp hx.2,zero_smul,add_zero] at hy
  exact hy

theorem cut_mem {l : List X} {x : X} :
    x ∈ hull (cut g l) ↔ x ∈ hull l ∧ g x = 0 := by rw [constraints];rfl

end Ordered

end FlatGraphs.Strips
end

/-! ## Orthogonal removal of a unit vector or a hyperbolic plane -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module

namespace Ordered
variable {X : Type*} [AddCommGroup X] [Module Bit X]

abbrev Form (Y : Type*) [AddCommGroup Y] [Module Bit Y] := LinearMap.BilinForm Bit Y
variable (B : Form X)

def Strong (l : List X) := ∀ x ∈ hull l, (∀ y ∈ hull l, B x y = 0) → x = 0

def Alternating (l : List X) := ∀ x ∈ hull l, B x x = 0

structure Plane (p : X × X) : Prop where
  xx : B p.1 p.1 = 0
  xy : B p.1 p.2 = 1
  yy : B p.2 p.2 = 0

def perp (p : X × X) (l : List X) := cut (B p.2) (cut (B p.1) l)

lemma mem_perp {p : X × X} {l : List X} {x : X} :
    x ∈ hull (perp B p l) ↔ x ∈ hull l ∧ B p.1 x = 0 ∧ B p.2 x = 0 := by
  rw [perp,cut_mem,cut_mem,and_assoc]

variable {B} {l : List X} {p : X × X}

lemma Strong.cut (h : Strong B l) (hs : B.IsSymm) {u : X}
    (hu : u ∈ hull l) (hn : B u u = 1) : Strong B (Ordered.cut (B u) l) := by
  intro x hx hz
  obtain ⟨hm,hy⟩ := (cut_mem _).mp hx
  apply h x hm
  intro y ht
  have ha : y + B u y • u ∈ hull (Ordered.cut (B u) l) := by
    rw [cut_mem]
    exact ⟨Submodule.add_mem _ ht (Submodule.smul_mem _ _ hu),by
      rw [map_add,map_smul,hn,smul_eq_mul,mul_one,Twisted.twice]⟩
  have hh := hz _ ha
  rwa [map_add,map_smul,hs.eq x u,hy,smul_zero,add_zero] at hh

lemma Strong.plane (h : Strong B l) (hs : B.IsSymm) (hp : Plane B p)
    (hu : p.1 ∈ hull l) (hv : p.2 ∈ hull l) : Strong B (perp B p l) := by
  intro x hx hz
  obtain ⟨hm,hy,ht⟩ := (mem_perp _).mp hx
  apply h x hm
  intro y hw
  have ha : y + B p.1 y • p.2 + B p.2 y • p.1 ∈ hull (perp B p l) := by
    rw [mem_perp]
    refine ⟨Submodule.add_mem _ (Submodule.add_mem _ hw (Submodule.smul_mem _ _ hv))
      (Submodule.smul_mem _ _ hu),?_,?_⟩
    · simp only [map_add,map_smul,hp.xx,hp.xy,smul_eq_mul,mul_one,mul_zero,Twisted.twice]
    simp only [map_add,map_smul,hp.yy,hs.eq p.2 p.1,hp.xy,
      smul_eq_mul,mul_one,mul_zero,add_zero,Twisted.twice]
  have hh := hz _ ha
  rwa [map_add,map_add,map_smul,map_smul,hs.eq x p.1,hs.eq x p.2,ht,hy,
    smul_zero,smul_zero,add_zero,add_zero] at hh

lemma all_zero (h : ∀ x ∈ l, B x x = 0) (hs : B.IsSymm) : Alternating B l := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => simp
  | add x y _ _ ih jh =>
    simp only [map_add,add_apply,ih,jh,hs.eq y x,zero_add,add_zero,Twisted.twice]
  | smul a x _ ih => simp [ih]

end Ordered

end FlatGraphs.Strips
end

/-! ## Length and rank at each perpendicular-space step -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module

namespace Ordered
variable {X : Type*} [AddCommGroup X] [Module Bit X]

variable (g : X →ₗ[Bit] Bit)

lemma shrink (l : List X) : (cut g l).length ≤ l.length := by
  induction l with
  | nil => simp [cut]
  | cons v l ih => rw [cut];split <;> simp only [List.length_cons,List.length_map] <;> omega

lemma active {l : List X} {x : X} (hx : x ∈ hull l) (h : g x = 1) :
    (cut g l).length + 1 = l.length := by
  have h' : ∃ v ∈ l, g v ≠ 0 := by
    by_contra! he
    exact zero_ne_one ((LinearMap.mem_ker.mp ((included (P:=LinearMap.ker g) he) hx)).symm.trans h)
  clear hx h x
  induction l with
  | nil => simp at h'
  | cons v l ih =>
    rw [cut,List.length_cons]
    split
    · next hv =>
      obtain ⟨w,hw,hn⟩ := h'
      rcases List.mem_cons.mp hw with rfl|hw
      · exact (hn hv).elim
      rw [List.length_cons,ih ⟨w,hw,hn⟩]
    rw [List.length_map]

variable [FiniteDimensional Bit X]
def Tight (l : List X) := l.length ≤ finrank Bit (hull l)

omit [FiniteDimensional Bit X] in
lemma bound (l : List X) : finrank Bit (hull l) ≤ l.length := by
  classical
  have he : {x | x ∈ l} = (l.toFinset : Set X) := by ext;simp
  rw [hull,he]
  exact (finrank_span_le_card (R:=Bit) (l.toFinset : Set X)).trans (by simpa using l.toFinset_card_le)

lemma rank_one (l : List X) : finrank Bit (hull l) ≤ finrank Bit (hull (cut g l)) + 1 := by
  rw [constraints]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (hull l) (LinearMap.ker g)
  have a := LinearMap.finrank_range_add_finrank_ker g
  have b := Submodule.finrank_le (LinearMap.range g)
  rw [Module.finrank_self] at b
  have c := Submodule.finrank_le (hull l ⊔ LinearMap.ker g)
  omega

lemma Tight.step {l : List X} (hl : Tight l) {x : X} (hx : x ∈ hull l) (h : g x = 1) :
    Tight (cut g l) := by
  unfold Tight at hl ⊢
  have := rank_one g l
  have := active g hx h
  omega

end Ordered

end FlatGraphs.Strips
end

/-! ## An ordered chain of perpendicular binary pairs -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module

namespace Ordered
variable {X : Type*} [AddCommGroup X] [Module Bit X]

variable (B : Form X)

def ends : List (X × X) → List X → List X
  | [], l => l
  | p::q, l => ends q (perp B p l)

def Chain : List (X × X) → List X → Prop
  | [], _ => True
  | p::q, l => Plane B p ∧ p.1 ∈ hull l ∧ p.2 ∈ hull l ∧ Chain q (perp B p l)

variable {B} {q : List (X × X)} {l l' : List X}

lemma Chain.change (h : Chain B q l) (hle : hull l ≤ hull l') : Chain B q l' := by
  induction q generalizing l l' with
  | nil => trivial
  | cons p q ih =>
    obtain ⟨hp,ha,hb,hq⟩ := h
    refine ⟨hp,hle ha,hle hb,ih hq ?_⟩
    intro x hx
    rw [mem_perp] at hx ⊢
    exact ⟨hle hx.1,hx.2⟩

lemma Chain.strong (h : Chain B q l) (hs : B.IsSymm) (hl : Strong B l) :
    Strong B (ends B q l) := by
  induction q generalizing l with
  | nil => exact hl
  | cons p q ih =>
    obtain ⟨hp,ha,hb,hq⟩ := h
    exact ih hq (hl.plane hs hp ha hb)

lemma Chain.size (h : Chain B q l) (hs : B.IsSymm) :
    (ends B q l).length + 2*q.length = l.length := by
  induction q generalizing l with
  | nil => simp [ends]
  | cons p q ih =>
    obtain ⟨hp,ha,hb,hq⟩ := h
    have h₁ := active (B p.1) hb hp.xy
    have h₂ := active (B p.2) ((cut_mem (B p.1)).mpr ⟨ha,hp.xx⟩) ((hs.eq _ _).trans hp.xy)
    have h₃ := ih hq
    rw [ends,List.length_cons,h₁.symm,h₂.symm]
    unfold perp at h₃ ⊢
    rw [← h₃]
    omega

variable [FiniteDimensional Bit X]

lemma Chain.tight (h : Chain B q l) (hs : B.IsSymm) (hl : Tight l) :
    Tight (ends B q l) := by
  induction q generalizing l with
  | nil => exact hl
  | cons p q ih =>
    obtain ⟨hp,ha,hb,hq⟩ := h
    exact ih hq ((hl.step (B p.1) hb hp.xy).step (B p.2) ((cut_mem _).mpr ⟨ha,hp.xx⟩)
      ((hs.eq _ _).trans hp.xy))

end Ordered

end FlatGraphs.Strips
end

/-! ## Removing the first constant direction from the trace kernel -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module

namespace Ordered
variable {X : Type*} [AddCommGroup X] [Module Bit X]

lemma hull_cons (x : X) (l : List X) : hull (x::l) = hull [x] ⊔ hull l := by
  apply le_antisymm
  · apply included
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hx
    · exact Submodule.mem_sup_left (front _ _)
    exact Submodule.mem_sup_right (gen hx)
  refine sup_le (included fun v hv => ?_) (tail _ _)
  rw [List.mem_singleton.mp hv]
  exact front _ _

variable [FiniteDimensional Bit X] {x : X} {l : List X}

lemma Tight.tail (ht : Tight (x::l)) : Tight l := by
  unfold Tight at ht ⊢
  rw [List.length_cons,hull_cons] at ht
  have h := Submodule.finrank_sup_add_finrank_inf_eq (hull [x]) (hull l)
  have he := bound [x]
  rw [List.length_singleton] at he
  omega

omit [FiniteDimensional Bit X]

lemma Tight.avoid (ht : Tight (x::l)) : x ∉ hull l := by
  intro hx
  have he : hull (x::l) = hull l := by
    refine le_antisymm (included fun v hv => ?_) (Ordered.tail _ _)
    rcases List.mem_cons.mp hv with rfl|h
    · exact hx
    exact gen h
  unfold Tight at ht
  rw [List.length_cons,he] at ht
  exact (Nat.lt_irrefl _) (ht.trans (bound l))

lemma Tight.single (ht : Tight [x]) : x ≠ 0 := fun h =>
  ht.avoid (by rw [h];exact Submodule.zero_mem _)

lemma Tight.first_occurs (ht : Tight (x::l)) : x ≠ 0 := fun h =>
  ht.avoid (by rw [h];exact Submodule.zero_mem _)

end Ordered

end FlatGraphs.Strips
end

/-! ## Removing the radical from the ordered trace hyperplane -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module Quad

namespace Ordered
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E]

omit [Fintype E] in
lemma diagonal (x : E) (he : ∀ y : E, tr (y^2) = tr y) :
    dot E x x = dot E 1 x := by rw [dot_at,dot_at,one_mul,← sq,he]

lemma alternative (x : E) : dot E x x = dot E 1 x := diagonal x tr_sq

lemma ordinary : ∃ u : E, dot E 1 u = 1 := detects one_ne_zero

lemma trace_closed {l : List E} (ht : Tight ((1:E)::l))
    (hh : ∀ x, x ∈ hull ((1:E)::l) ↔ dot E 1 x = 0) :
    Alternating (dot E) l ∧ Strong (dot E) l := by
  constructor
  · exact fun x hx => (alternative x).trans ((hh _).mp (tail 1 l hx))
  intro x hx hz
  have hz' : ∀ y, dot E 1 y = 0 → dot E x y = 0 := by
    have h : hull ((1:E)::l) ≤ LinearMap.ker (dot E x) := by
      apply included
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact (dot_sym.eq _ _).trans ((hh _).mp (tail 1 l hx))
      exact hz _ (gen hy)
    exact fun y hy => h ((hh y).mpr hy)
  obtain ⟨u,hu⟩ := ordinary (E:=E)
  have he : x + dot E x u • (1:E) = 0 := by
    apply dot_nd.1
    intro y
    have ha := hz' (y + dot E 1 y • u) (by
      rw [map_add,map_smul,hu,smul_eq_mul,mul_one,Twisted.twice])
    rw [map_add,map_smul,smul_eq_mul,mul_comm] at ha
    rwa [map_add,add_apply,map_smul,smul_apply,smul_eq_mul]
  by_cases hv : dot E x u = 0
  · rwa [hv,zero_smul,add_zero] at he
  rw [bit hv,one_smul] at he
  exact (ht.avoid ((add_right_cancel (he.trans (Twisted.twice _).symm) : x = 1) ▸ hx)).elim

end Ordered

end FlatGraphs.Strips
end
