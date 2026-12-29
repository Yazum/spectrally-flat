import Papers.SpectrallyFlatRegularGraphs.Appendix.Directions

/-! # Parallel classes in the affine-plane example -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Net
open Mathon
variable {F : Type} [Field F] [DecidableEq F]

def form (i : Option F) (x : F × F) := alt (base i) x
def parallel (i : Option F) : Matrix (F × F) (F × F) ℝ :=
  Matrix.of fun x y => if form i x = form i y then 1 else 0

def other : Option F → Option F
  | none => some 0
  | some _ => none

omit [DecidableEq F] in
lemma other_ne (i : Option F) : i ≠ other i := by cases i <;> simp [other]

omit [DecidableEq F] in
def chart (i j : Option F) (h : i ≠ j) : (F × F) ≃ (F × F) :=
  detPair (base i) (base j) (mt (alt_lines i j).mp h)

omit [DecidableEq F] in
theorem direction {x y : F × F} (h : x ≠ y) :
    ∃ i : Option F, ∀ j, form j x = form j y ↔ j=i := by
  obtain ⟨⟨i,a⟩,ha⟩ := radial_surj (sub_ne_zero.mpr h)
  refine ⟨i,fun j => ?_⟩
  have ht : form j x - form j y = alt (base j) (x-y) := by
    simp only [form,alt,Prod.fst_sub,Prod.snd_sub]; ring
  rw [← sub_eq_zero,ht,← ha]
  have he : alt (base j) (radial (i,a)) = (a:F) * alt (base j) (base i) := by
    simpa only [one_smul,one_mul] using alt_scale (base j) (base i) 1 (a:F)
  rw [he,mul_eq_zero,alt_lines,or_iff_right a.ne_zero]

variable [Fintype F]

omit [DecidableEq F] in
lemma lines (i : Option F) (f : F → ℝ) : ∑ y, f (form i y) = Fintype.card F * ∑ a, f a := by
  have he := (chart i (other i) (other_ne i)).sum_comp (fun z => f z.1)
  apply he.trans
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]

lemma rows (i : Option F) (x : F × F) : ∑ y, parallel i x y = Fintype.card F := by
  unfold parallel
  simp only [of_apply]
  rw [lines i (fun a => if form i x = a then 1 else 0)]
  simp

lemma single_action (i : Option F) (x : F × F) (f : F → ℝ) :
    (parallel i *ᵥ (fun z => f (form i z))) x = Fintype.card F * f (form i x) := by
  have he := (chart i (other i) (other_ne i)).sum_comp
    (fun z => (if form i x = z.1 then (1:ℝ) else 0)*f z.1)
  apply he.trans
  rw [Fintype.sum_prod_type]
  simp [ite_mul]

lemma cross_action (i j : Option F) (h : i≠j) (x : F × F) (f : F → ℝ) :
    (parallel i *ᵥ (fun z => f (form j z))) x = ∑ a, f a := by
  have he := (chart i j h).sum_comp
    (fun z => (if form i x = z.1 then (1:ℝ) else 0)*f z.2)
  apply he.trans
  rw [Fintype.sum_prod_type,sum_comm]
  simp [ite_mul]

theorem product (i j : Option F) :
    parallel i * parallel j = if i=j then (Fintype.card F:ℝ) • parallel i else flat 1 := by
  ext x y
  split
  next h =>
    subst j
    exact single_action i x (fun a => if a = form i y then 1 else 0)
  next h =>
    exact (cross_action i j h x (fun a => if a = form j y then 1 else 0)).trans
      (Fintype.sum_ite_eq' (form j y) (fun _ => (1:ℝ)))

end Net

end FlatGraphs.Appendix
