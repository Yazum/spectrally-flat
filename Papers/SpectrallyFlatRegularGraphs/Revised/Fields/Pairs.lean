import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Elimination
import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Amplitudes

/-! ## Product rule for consecutive blocks of the computed alternating basis -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module

namespace Ordered
variable {X : Type*} [AddCommGroup X] [Module Bit X]

variable {Y Z : Type*} [AddCommGroup Y] [Module Bit Y] [AddCommGroup Z] [Module Bit Z]
  {B : Form X} {q r : List (X × X)} {l : List X}

lemma ends_add (B : Form X) (l : List X) (q r : List (X × X)) :
    ends B (q++r) l = ends B r (ends B q l) := by
  induction q generalizing l with
  | nil => rfl
  | cons p q ih => rw [List.cons_append,ends,ends,ih]

lemma split (h : Chain B (q++r) l) : Chain B q l ∧ Chain B r (ends B q l) := by
  induction q generalizing l with
  | nil => exact ⟨trivial,h⟩
  | cons p q ih =>
    obtain ⟨hp,hx,hy,ht⟩ := h
    obtain ⟨ha,hb⟩ := ih ht
    exact ⟨⟨hp,hx,hy,ha⟩,hb⟩

lemma falls (B : Form X) (q : List (X × X)) (l : List X) :
    hull (ends B q l) ≤ hull l := by
  induction q generalizing l with
  | nil => exact le_rfl
  | cons p q ih => exact (ih _).trans fun _ hx => ((mem_perp _).mp hx).1

structure Block (B : Form X) (l : List X) (q : List (X × X)) (f : Y →ₗ[Bit] X)
    (μ : Y → Y → Bit) : Prop where
  inside : ∀ x, f x ∈ hull l
  form : ∀ x y, B (f x) (f y) = μ x y
  against : ∀ x y, y ∈ hull (ends B q l) → B (f x) y = 0
  faithful : ∀ x, (∀ y, μ x y = 0) → x = 0

lemma Block.join {f : Y →ₗ[Bit] X} {g : Z →ₗ[Bit] X} {μ : Y → Y → Bit} {ν : Z → Z → Bit}
    (h : Block B l q f μ) (k : Block B (ends B q l) r g ν) (hs : B.IsSymm) :
    Block B l (q++r) (f.coprod g) (fun x y => μ x.1 y.1+ν x.2 y.2) where
  inside x := Submodule.add_mem _ (h.inside _) (falls B q l (k.inside x.2))
  form x y := by
    rw [coprod_apply,coprod_apply,map_add B,add_apply,map_add,map_add,
      h.against _ _ (k.inside _),hs.eq (g _) (f _),h.against _ _ (k.inside _),
      zero_add,add_zero,h.form,k.form]
  against x y hy := by
    rw [ends_add] at hy
    rw [coprod_apply,map_add,add_apply,h.against _ _ (falls _ _ _ hy),k.against _ _ hy,add_zero]
  faithful x hx := by
    refine Prod.ext (h.faithful _ fun y => ?_) (k.faithful _ fun y => ?_)
    · have ha := hx (y,0)
      simpa only [← k.form,map_zero,add_zero] using ha
    have ha := hx (0,y)
    simpa only [← h.form,map_zero,zero_add] using ha

end Ordered

end FlatGraphs.Strips
end

/-! ## A linear synthesis map built from the list of alternating planes -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module Strip

namespace Ordered
variable {X : Type*} [AddCommGroup X] [Module Bit X]

variable {Y Z : Type*} [AddCommGroup Y] [Module Bit Y] [AddCommGroup Z] [Module Bit Z]

structure Format (X Y : Type*) [AddCommGroup X] [Module Bit X] [AddCommGroup Y] [Module Bit Y] where
  width : ℕ
  beta : Y → Y → Bit
  emit : List (X × X) → Y →ₗ[Bit] X
  law : ∀ {B : Form X} {l q}, B.IsSymm → Chain B q l → q.length = width →
    Block B l q (emit q) beta

def Format.join (a : Format X Y) (d : Format X Z) : Format X (Y × Z) where
  width := a.width + d.width
  beta x y := a.beta x.1 y.1 + d.beta x.2 y.2
  emit q := (a.emit (q.take a.width)).coprod (d.emit (q.drop a.width))
  law {B l q} hs h hl := by
    obtain ⟨ha,hb⟩ := split (q:=q.take a.width) (r:=q.drop a.width) (B:=B) (l:=l)
      (by simpa using h)
    have hc := (a.law hs ha (by rw [List.length_take,hl];omega)).join
      (d.law hs hb (by rw [List.length_drop,hl];omega)) hs
    rw [List.take_append_drop] at hc
    exact hc

def Format.pull (a : Format X Y) (e : Z ≃ₗ[Bit] Y) : Format X Z where
  width := a.width
  beta x y := a.beta (e x) (e y)
  emit q := (a.emit q).comp e.toLinearMap
  law {_ _ _} hs h hl :=
    let u := a.law hs h hl
    ⟨fun x => u.inside (e x), fun x y => u.form (e x) (e y),
     fun x => u.against (e x),fun x hx => e.injective ((u.faithful (e x)
       (fun y => by obtain ⟨z,rfl⟩ := e.surjective y;exact hx z)).trans (map_zero e).symm)⟩

def letter (p : X × X) : Point 1 →ₗ[Bit] X where
  toFun x := x.1 0 • p.1 + x.2 0 • p.2
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul]; abel
  map_smul' c x := by simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,
    smul_add,smul_assoc,RingHom.id_apply]

lemma component (x y : Point 1) :
    pair x y = x.1 0 * y.2 0 + x.2 0 * y.1 0 := by
  simp [pair,Strip.inner]

lemma unit_zero (x : Point 1) (h : ∀ y, pair x y = 0) : x = 0 := by
  have ha := h (0,fun _ => 1)
  have hb := h (fun _ => 1,0)
  simp only [component,Pi.zero_apply,mul_one,mul_zero,zero_add,add_zero] at ha hb
  apply Prod.ext <;> funext i <;> rw [Subsingleton.elim i 0]
  · exact ha
  exact hb

end Ordered

end FlatGraphs.Strips
end

/-! ## The two free columns of the final nullspace in the original basis -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module Strip

namespace Ordered
variable {X : Type*} [AddCommGroup X] [Module Bit X]

def lastTwo (l : List X) : EndPair →ₗ[Bit] X := letter (l.headD 0,l.tail.headD 0)

variable {B : Form X} {l : List X}

lemma lastTwo_range (hl : l.length = 2) : (lastTwo l).range = hull l := by
  match l with
  | [u,v] =>
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact Submodule.add_mem _ (Submodule.smul_mem _ (x.1 0) (front u [v]))
        (Submodule.smul_mem _ (x.2 0) (tail u _ (front v [])))
    apply included
    intro x hx
    rcases List.mem_cons.mp hx with rfl|he
    · exact ⟨(fun _ => 1,0),by
        change (1:Bit) • x + (0:Bit) • v = x;rw [one_smul,zero_smul,add_zero]⟩
    rw [List.mem_singleton.mp he]
    exact ⟨(0,fun _ => 1),by
      change (0:Bit) • u + (1:Bit) • v = v;rw [zero_smul,one_smul,zero_add]⟩
  | [] | [_] | _::_::_::_ => simp at hl

variable [FiniteDimensional Bit X]

lemma lastTwo_faithful (hl : l.length = 2) (ht : Tight l) :
    Function.Injective (lastTwo l) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  match l with
  | [u,v] =>
    intro x hx
    change x.1 0 • u + x.2 0 • v = 0 at hx
    have h₁ : x.1 0 = 0 := by
      by_contra h
      rw [bit h,one_smul] at hx
      apply ht.avoid
      rw [add_right_cancel (hx.trans (Twisted.twice _).symm)]
      exact Submodule.smul_mem _ _ (front v [])
    rw [h₁,zero_smul,zero_add] at hx
    have h₂ := (smul_eq_zero.mp hx).resolve_right ht.tail.single
    apply Prod.ext <;> funext i <;> rw [Subsingleton.elim i 0]
    · exact h₁
    exact h₂
  | [] | [_] | _::_::_::_ => simp at hl

def terminal (hs : B.IsSymm) (hl : l.length = 2) (ht : Tight l) (hn : Strong B l) :
    Terminal where
  B := B.comp (lastTwo l) (lastTwo l)
  sym := ⟨fun _ _ => hs.eq _ _⟩
  nd := by
    have h : ∀ x, (∀ y, B (lastTwo l x) (lastTwo l y) = 0) → x = 0 := by
      intro x hx
      apply lastTwo_faithful hl ht
      rw [map_zero]
      apply hn _ ((lastTwo_range hl) ▸ (LinearMap.mem_range_self _ _))
      intro y hy
      rw [← lastTwo_range hl] at hy
      obtain ⟨z,rfl⟩ := hy
      exact hx z
    exact ⟨h,fun x hx => h x fun y => (hs.eq _ _).trans (hx y)⟩

end Ordered

end FlatGraphs.Strips
end

/-! ## Attach the terminal plane in the actual two free columns -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module

namespace Ordered
variable {X : Type*} [AddCommGroup X] [Module Bit X]

variable {B : Form X} {l t : List X} {q : List (X × X)}
variable {Y : Type*} [AddCommGroup Y] [Module Bit Y] {μ : Y → Y → Bit} {f : Y →ₗ[Bit] X}

lemma last_inside (ht : t.length = 2) (x : EndPair) : lastTwo t x ∈ hull t := by
  rw [← lastTwo_range ht]
  exact LinearMap.mem_range_self _ _

lemma Block.complete {x y : Y × EndPair} (h : Block B l q f μ) (hs : B.IsSymm)
    (he : t = ends B q l) (ht : t.length = 2) :
    B (f.coprod (lastTwo t) x) (f.coprod (lastTwo t) y) =
    μ x.1 y.1 + B (lastTwo t x.2) (lastTwo t y.2) := by
  have hh (z : EndPair) : lastTwo t z ∈ hull (ends B q l) := by rw [← he];exact last_inside ht z
  rw [coprod_apply,coprod_apply,map_add B,add_apply,map_add,map_add,h.against _ _ (hh _),
    hs.eq (lastTwo t _) (f _),h.against _ _ (hh _),zero_add,add_zero,h.form]

lemma Block.inj [FiniteDimensional Bit X] (h : Block B l q f μ) (hs : B.IsSymm) (he : t = ends B q l)
    (ht : t.length = 2) (hm : Tight t) : Function.Injective (f.coprod (lastTwo t)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨x,z⟩ hx
  have hz : x = 0 := by
    apply h.faithful
    intro y
    have h' := h.complete (x:=(x,z)) (y:=(y,0)) hs he ht
    rw [hx] at h'
    simpa using h'.symm
  subst x
  have hv : lastTwo t z = 0 := by
    simpa only [coprod_apply,map_zero,zero_add] using hx
  exact Prod.ext rfl (lastTwo_faithful ht hm (hv.trans (map_zero _).symm))

end Ordered

end FlatGraphs.Strips
end

/-! ## Reading the alternating list in consecutive axis order -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module Strip

namespace Ordered
variable {X : Type*} [AddCommGroup X] [Module Bit X]

variable (X)
def initial : Format X (Point 1) where
  width := 1
  beta := pair
  emit q := letter (q.headD 0)
  law {B l q} hs h hl := by
    obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨hp,hx,hy,_⟩ := h
    refine ⟨fun x => Submodule.add_mem _ (Submodule.smul_mem _ (x.1 0) hx)
      (Submodule.smul_mem _ (x.2 0) hy),?_,?_,unit_zero⟩
    · intro x y
      change B (x.1 0 • p.1 + x.2 0 • p.2) (y.1 0 • p.1 + y.2 0 • p.2) = _
      simp only [component,map_add,map_smul,add_apply,smul_apply,hp.xx,hp.xy,hp.yy,
        hs.eq p.2 p.1,smul_eq_mul,mul_zero,mul_one,zero_add,add_zero]
      ring
    intro x y he
    obtain ⟨_,ha,hb⟩ := (mem_perp B (l:=l) (p:=p)).mp he
    change B (x.1 0 • p.1 + x.2 0 • p.2) y = 0
    rw [map_add,add_apply,map_smul,map_smul,smul_apply,smul_apply,ha,hb,smul_zero,smul_zero,add_zero]

def vacant : Format X (Point 0) where
  width := 0
  beta := pair
  emit _ := 0
  law := by
    intro B l q _ _ _
    exact ⟨by simp,by simp [pair,Strip.inner],by simp,fun x _ => Subsingleton.elim x 0⟩

def serial : (h : ℕ) → Format X (Point h)
  | 0 => vacant X
  | h+1 => ((initial X).join (serial h)).pull (uncons h)

lemma serial_width (h : ℕ) : (serial X h).width = h := by
  induction h with
  | zero => rfl
  | succ h ih => change 1+(serial X h).width = _;omega

lemma serial_form (h : ℕ) (x y : Point h) : (serial X h).beta x y = pair x y := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change pair ((uncons h) x).1 ((uncons h) y).1 +
      (serial X h).beta ((uncons h) x).2 ((uncons h) y).2 = _
    rw [component,ih]
    simp only [pair,Strip.inner,Fin.sum_univ_succ]
    change x.1 0*y.2 0+x.2 0*y.1 0 +
        ((∑ i : Fin h, x.1 i.succ * y.2 i.succ) + ∑ i : Fin h, x.2 i.succ * y.1 i.succ) = _
    abel

end Ordered

end FlatGraphs.Strips
end

/-! ## Ordered concatenation gives the actual alternating pairing used by the strip table -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module

namespace Ordered
variable {X : Type*} [AddCommGroup X] [Module Bit X]

set_option synthInstance.maxSize 8192
variable (X) (s : Sheet) (e : ℕ)

def layout : Format X (s.Alt e) :=
  (serial X e).join ((serial X 4).join ((serial X s.h).join ((serial X s.h).join
    ((serial X (2*s.w)).join (serial X (s.b-1))))))

lemma plane_count : (layout X s e).width = s.depth e := by
  change (serial X e).width + ((serial X 4).width + ((serial X s.h).width +
    ((serial X s.h).width + ((serial X (2*s.w)).width + (serial X (s.b-1)).width)))) = _
  simp only [serial_width,Sheet.depth,Sheet.colDepth]

lemma beta_eq (x y : s.Alt e) : (layout X s e).beta x y = (s.untwisted e).beta x y := by
  simp only [layout,Format.join,serial_form,Sheet.untwisted,Resolution.tensor,Resolution.block]

variable {X}
lemma packed {B : Form X} {l q} (hs : B.IsSymm) (h : Chain B q l)
    (he : q.length = s.depth e) :
    Block B l q ((layout X s e).emit q) (s.untwisted e).beta := by
  have hu := (layout X s e).law hs h (he.trans (plane_count X s e).symm)
  rwa [show (s.untwisted e).beta = (layout X s e).beta by
    funext x y; exact (beta_eq _ _ _ _ _).symm]

end Ordered

end FlatGraphs.Strips
end
