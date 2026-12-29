import Papers.SpectrallyFlatRegularGraphs.Appendix.Adjacency
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Mathon’s cover in determinant coordinates, following Neumaier and Godsil -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Mathon
variable {F : Type} [Field F]

/-- One chart for the affine slopes, with the remaining direction at infinity. -/
def base : Option F → F × F
  | none => (1,0)
  | some a => (a,1)

def alt (x y : F × F) := x.1*y.2 - x.2*y.1

lemma alt_flip (x y : F × F) : alt x y = -alt y x := by unfold alt; ring

lemma alt_scale (x y : F × F) (a b : F) :
    alt (a • x) (b • y) = a*b*alt x y := by
  simp only [alt,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring

lemma alt_lines (i j : Option F) : alt (base i) (base j) = 0 ↔ i=j := by
  cases i <;> cases j <;> simp [alt,base,sub_eq_zero]

lemma base_neq (i : Option F) : base i ≠ 0 := by
  cases i <;> simp [base,Prod.mk_eq_zero]

def radial (p : Option F × Fˣ) := (p.2:F) • base p.1

lemma radial_inj : Function.Injective (radial (F:=F)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  have hij : i=j := by
    apply (alt_lines i j).mp
    change (a:F) • base i = (b:F) • base j at h
    have hz : alt ((a:F) • base i) ((b:F) • base j) = 0 := by rw [h]; unfold alt; ring
    rw [alt_scale] at hz
    exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero a.ne_zero b.ne_zero)
  subst j
  have he : (a:F) • base i = (b:F) • base i := h
  have hab := smul_left_injective F (base_neq i) he
  exact Prod.ext rfl (Units.ext hab)

lemma radial_surj {v : F × F} (hv : v ≠ 0) : ∃ p, radial p = v := by
  obtain ⟨a,b⟩ := v
  by_cases h : b=0
  · subst b
    have ha : a ≠ 0 := by intro hh; subst a; exact hv rfl
    exact ⟨(none,Units.mk0 a ha),by simp [radial,base,Prod.smul_mk]⟩
  exact ⟨(some (a/b),Units.mk0 b h),by simp [radial,base,Prod.smul_mk,mul_div_cancel₀ _ h]⟩

/-- A pair of independent determinants gives coordinates on the plane. -/
def detPair (x y : F × F) (h : alt x y ≠ 0) : (F × F) ≃ F × F where
  toFun z := (alt x z,alt y z)
  invFun t := ((y.1*t.1-x.1*t.2)/alt x y,(y.2*t.1-x.2*t.2)/alt x y)
  left_inv z := by
    apply Prod.ext <;> simp only [alt] <;> unfold alt at h <;> apply (div_eq_iff h).mpr <;> ring
  right_inv z := by
    apply Prod.ext <;> simp only [alt] <;> unfold alt at h <;>
      rw [← mul_div_assoc,← mul_div_assoc,← sub_div,div_eq_iff h] <;> ring

variable {K : Subgroup Fˣ}

abbrev Vertex (K : Subgroup Fˣ) := Option F × (Fˣ ⧸ K)

lemma out (a : Fˣ ⧸ K) : (QuotientGroup.mk a.out : Fˣ ⧸ K) = a := Quotient.out_eq' _

def point (x : Vertex K) : F × F := radial (x.1,x.2.out)

def item (v : Vertex K × K) : F × F := radial (v.1.1, v.1.2.out * (v.2:Fˣ))

lemma item_eq (x : Vertex K) (a : K) : item (x,a) = ((a:Fˣ):F) • point x := by
  simp [item,radial,point,smul_smul,mul_comm]

lemma coset (x : Vertex K) (a : K) :
    (QuotientGroup.mk (x.2.out * (a:Fˣ)) : Fˣ ⧸ K) = x.2 := by
  rw [QuotientGroup.mk_mul,out,(QuotientGroup.eq_one_iff _).mpr a.2]
  exact mul_one (x.2 : Fˣ ⧸ K)

theorem item_inj : Function.Injective (item (K:=K)) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ he
  have hh := radial_inj he
  have ht : x.2.out * (a:Fˣ) = y.2.out * (b:Fˣ) := congrArg Prod.snd hh
  have hxy := congrArg Prod.fst hh
  have hx : x = y := Prod.ext hxy
    ((coset x a).symm.trans ((congrArg (QuotientGroup.mk' K) ht).trans (coset y b)))
  subst y
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel ht))

theorem item_surj (K : Subgroup Fˣ) {v : F × F} (hv : v ≠ 0) :
    ∃ p : Vertex K × K, item p = v := by
  obtain ⟨⟨i,a⟩,rfl⟩ := radial_surj hv
  let s := (QuotientGroup.mk a : Fˣ ⧸ K)
  have ha : s.out⁻¹ * a ∈ K := QuotientGroup.eq.mp (out s)
  exact ⟨((i,s),⟨_,ha⟩),by simp [item]⟩

lemma point_det (x y : Vertex K) : alt (point x) (point y) = 0 ↔ x.1=y.1 := by
  simp only [point,radial,alt_scale,mul_eq_zero,alt_lines,
    x.2.out.ne_zero,y.2.out.ne_zero,false_or]

end Mathon

end FlatGraphs.Appendix
