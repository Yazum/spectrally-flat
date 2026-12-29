import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Words

/-! # Bit flips and the alternating pairing of successive pairs of bits -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Cube
open Fourier

abbrev Plane := Bit × Bit

lemma twice (u : Bit) : u+u=0 := (show ∀ v : Bit, v+v=0 by decide) u

lemma twice_plane (z : Plane) : z+z=0 := by ext <;> simp [twice]

def rot (z : Plane) : Plane := (z.2,z.1+z.2)

def area (u v : Plane) : Bit := u.1*v.2 + u.2*v.1

lemma rot_add (u v : Plane) : rot (u+v) = rot u + rot v := by
  ext <;> simp [rot]
  abel

lemma area_symm (u v : Plane) : area u v = area v u := by unfold area; ring

lemma area_self (u : Plane) : area u u = 0 := by
  unfold area; rw [mul_comm,twice]

lemma rot_area (u : Plane) (hu : u ≠ 0) : area u (rot u) = 1 :=
  (show ∀ v : Plane, v ≠ 0 → area v (rot v) = 1 by decide) u hu

lemma right_add (u v w : Plane) : area u (v+w) = area u v + area u w := by
  simp [area]; ring

lemma left_add (u v w : Plane) : area (u+v) w = area u w + area v w := by
  simp [area]; ring

variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L]

abbrev Vertex (I : Type) := I → Bit
abbrev Label (L : Type) := L → Plane

def flip (x : Vertex I) (i : I) : Vertex I := fun j => x j + if j=i then 1 else 0

def parity (x : Vertex I) := ∑ i, x i

omit [Fintype I] in
@[simp] lemma flip_flip (x : Vertex I) (i : I) : flip (flip x i) i = x := by
  ext j
  simp only [flip,add_assoc,twice,add_zero]

omit [Fintype I] in
lemma flip_comm (x : Vertex I) (i j : I) : flip (flip x i) j = flip (flip x j) i := by
  ext k; unfold flip; abel

omit [Fintype I] in
lemma flip_inj (x : Vertex I) : Function.Injective (flip x) := by
  intro i j e
  by_contra he
  have h := congrFun e i
  simp [flip,he] at h

omit [Fintype I] in
lemma flip_ne (x : Vertex I) (i : I) : flip x i ≠ x := by
  intro e
  have h := congrFun e i
  simp [flip] at h

lemma parity_flip (x : Vertex I) (i : I) : parity (flip x i) = parity x + 1 := by
  simp [parity,flip,sum_add_distrib]

def form (x y : Label L) := ∑ k, area (x k) (y k)

lemma skew (x y : Label L) : form x y = form y x := sum_congr rfl fun _ _ => area_symm _ _

lemma alternating (x : Label L) : form x x = 0 := by simp [form,area_self]

lemma expand (a b c d : Label L) :
    form (a+c) (b+d) = form a b + form b c + (form a d + form d c) := by
  rw [skew b,skew d]
  simp only [form,Pi.add_apply,right_add,left_add,sum_add_distrib]

/-- The condition is local to every two-dimensional face. -/
def Valid (c : Vertex I → Label L) :=
  ∀ (x : Vertex I) (i j : I), i ≠ j →
    form (c x + c (flip (flip x i) j)) (c (flip x i) + c (flip x j)) = 1

omit [Fintype I] in
lemma Valid.cancel {c : Vertex I → Label L} (hc : Valid c) (x : Vertex I) (i j : I)
    (h : i ≠ j) :
    sign (form (c x) (c (flip x i))) * sign (form (c (flip x i)) (c (flip (flip x i) j))) +
    sign (form (c x) (c (flip x j))) * sign (form (c (flip x j)) (c (flip (flip x j) i))) = 0 := by
  have he := hc x i j h
  rw [expand] at he
  rw [flip_comm x j,← sign_add,← sign_add]
  have hsum {u v : Bit} (hu : u+v=1) : sign u + sign v = 0 := by
    have hv : u=1+v := by rw [← hu,add_assoc,twice,add_zero]
    rw [hv,sign_add,sign_one]; ring
  exact hsum he

end Cube

end FlatGraphs.Appendix
