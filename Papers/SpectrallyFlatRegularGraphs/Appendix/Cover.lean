import Papers.SpectrallyFlatRegularGraphs.Appendix.Directions

/-! # One perfect matching between each pair of distinct directions -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Mathon
variable {F : Type} [Field F]

variable {K : Subgroup Fˣ}
open scoped Classical

def inside (K : Subgroup Fˣ) (a : F) := ∃ z : K, ((z:Fˣ):F) = a
def Adjacent (x y : Vertex K) := inside K (alt (point x) (point y))
def cover (K : Subgroup Fˣ) : Matrix (Vertex K) (Vertex K) ℝ :=
  Matrix.of fun x y => if Adjacent x y then 1 else 0

lemma inside_unit (u : Fˣ) : inside K (u:F) ↔ QuotientGroup.mk' K u = 1 := by
  rw [show QuotientGroup.mk' K u = (QuotientGroup.mk u : Fˣ ⧸ K) by rfl,QuotientGroup.eq_one_iff]
  constructor
  · rintro ⟨z,hz⟩
    exact Units.ext hz ▸ z.property
  exact fun h => ⟨⟨u,h⟩,rfl⟩

lemma mul_inside (a : K) (v : F) : inside K (((a:Fˣ):F)*v) ↔ inside K v := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨a⁻¹*z,?_⟩
    change ((↑(a:Fˣ)⁻¹ : F) * ((z:Fˣ):F)) = _
    rw [hz]
    simp
  rintro ⟨z,rfl⟩
  exact ⟨a*z,rfl⟩

theorem orbit_invariant (x y : Vertex K) (a b : K) :
    inside K (alt (item (x,a)) (item (y,b))) ↔ Adjacent x y := by
  rw [item_eq,item_eq,alt_scale,mul_assoc,mul_inside,mul_inside]
  rfl

lemma sym (hs : (-1:Fˣ) ∈ K) (x y : Vertex K) : cover K x y = cover K y x := by
  have ha : Adjacent x y ↔ Adjacent y x := by
    unfold Adjacent
    rw [alt_flip]
    simpa using (mul_inside (⟨-1,hs⟩ : K) (alt (point y) (point x)))
  simp [cover,ha]

lemma same (x y : Vertex K) (h : x.1 = y.1) : cover K x y = 0 := by
  have ha : ¬ Adjacent x y := by
    rintro ⟨z,hz⟩
    exact (z:Fˣ).ne_zero (hz.trans ((point_det x y).mpr h))
  simp [cover,ha]

lemma criterion (i j : Option F) (a b : Fˣ ⧸ K) (h : i ≠ j) :
    Adjacent (K:=K) (i,a) (j,b) ↔
      (a*b) * QuotientGroup.mk' K (Units.mk0 (alt (base i) (base j))
        (mt (alt_lines i j).mp h)) = 1 := by
  let r := Units.mk0 (alt (base i) (base j)) (mt (alt_lines i j).mp h)
  have ha : QuotientGroup.mk' K a.out = a := out a
  have hb : QuotientGroup.mk' K b.out = b := out b
  unfold Adjacent
  simp only [point,radial,alt_scale]
  change inside K ((↑(a.out*b.out*r : Fˣ)):F) ↔ _
  rw [inside_unit,map_mul,map_mul,ha,hb]

theorem opposite_match (x : Vertex K) (j : Option F) (h : x.1 ≠ j) :
    ∃ a : Fˣ ⧸ K, ∀ b : Fˣ ⧸ K, cover K x (j,b) = if b=a then 1 else 0 := by
  obtain ⟨i,u⟩ := x
  let r := Units.mk0 (alt (base i) (base j)) (mt (alt_lines i j).mp h)
  let z := QuotientGroup.mk' K r
  refine ⟨(u*z)⁻¹,fun b => ?_⟩
  have ha : Adjacent (K:=K) (i,u) (j,b) ↔ b=(u*z)⁻¹ := by
    rw [criterion i j _ _ h]
    have he : u*b*z = b*(u*z) := by rw [mul_comm u b,mul_assoc b u z]
    exact (iff_of_eq (congrArg (fun v => v = 1) he)).trans
      (eq_inv_iff_mul_eq_one (a:=b) (b:=u*z)).symm
  simp only [cover,of_apply,ha]

variable [Fintype F] [Fintype (Fˣ ⧸ K)]

omit [Fintype F] in
lemma fiber_sum (x : Vertex K) (j : Option F) :
    ∑ b : Fˣ ⧸ K, cover K x (j,b) = if j = x.1 then 0 else 1 := by
  by_cases h : x.1 = j
  · simp [same x (j,_) h,h]
  obtain ⟨a,ha⟩ := opposite_match x j h
  simp only [ha,if_neg (Ne.symm h)]
  exact Fintype.sum_ite_eq' a (fun _ => (1:ℝ))

theorem graph (hs : (-1:Fˣ) ∈ K) : Adjacency (cover K) (Fintype.card F) where
  herm := by ext i j; simp only [conjTranspose_apply,star_trivial,sym hs j i]
  bit i j := by simp only [cover,of_apply]; split <;> simp
  loop i := same i i rfl
  rows i := by
    rw [Fintype.sum_prod_type]
    simp only [fiber_sum]
    rw [← add_sum_erase _ _ (mem_univ i.1),if_pos rfl,zero_add,
      sum_ite_of_false (fun _ hx => (mem_erase.mp hx).1),sum_const,
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_option,Nat.add_sub_cancel,
      nsmul_eq_mul,mul_one]

end Mathon

end FlatGraphs.Appendix
