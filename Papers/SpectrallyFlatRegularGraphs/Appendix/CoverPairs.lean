import Papers.SpectrallyFlatRegularGraphs.Appendix.Cover

/-! # Counting the common neighbors in two different fibers -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Mathon
variable {F : Type} [Field F]

open scoped Classical
variable {K : Subgroup Fˣ}

def coordinates : Option (Vertex K × K) → F × F
  | none => 0
  | some u => item u

lemma coordinates_bijective (K : Subgroup Fˣ) :
    Function.Bijective (coordinates (K:=K)) := by
  have hn (p : Vertex K × K) : item p ≠ 0 := by
    unfold item radial
    exact smul_ne_zero (Units.ne_zero _) (base_neq _)
  constructor
  · rintro (_|x) (_|y) he
    · rfl
    · exact ((hn y) he.symm).elim
    · exact ((hn x) he).elim
    exact congrArg some (item_inj he)
  intro v
  by_cases hv : v=0
  · exact ⟨none,hv.symm⟩
  obtain ⟨p,hp⟩ := item_surj K hv
  exact ⟨some p,hp⟩

def gate (K : Subgroup Fˣ) (a : F) : ℝ := if inside K a then 1 else 0

lemma gate_zero (K : Subgroup Fˣ) : gate K 0 = 0 := by
  apply if_neg
  rintro ⟨a,ha⟩
  exact Units.ne_zero _ ha

lemma gate_item (x y : Vertex K) (a : K) : gate K (alt (point x) (item (y,a))) = cover K x y := by
  have hp : item (x,1) = point x := by simp [item_eq]
  have ht := orbit_invariant x y 1 a
  rw [hp] at ht
  simp [gate,cover,ht]

variable [Fintype F] [Fintype K] [Fintype (Fˣ ⧸ K)]

omit [Fintype (Fˣ ⧸ K)] in
lemma gate_sum : ∑ a : F, gate K a = Fintype.card K := by
  let f : K → {a : F // inside K a} := fun z => ⟨((z:Fˣ):F),z,rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y e
      exact Subtype.ext (Units.ext (congrArg Subtype.val e))
    rintro ⟨_,z,rfl⟩
    exact ⟨z,rfl⟩
  have h := Fintype.card_congr (Equiv.ofBijective f hf)
  rw [Fintype.card_subtype (inside K)] at h
  unfold gate
  rw [sum_boole,h]

theorem off_fiber (x y : Vertex K) (hxy : x.1 ≠ y.1) :
    ∑ z, cover K x z * cover K y z = Fintype.card K := by
  let g := fun z : F × F => gate K z.1 * gate K z.2
  let e := (Equiv.ofBijective _ (coordinates_bijective K)).trans
    (detPair (point x) (point y) (mt (point_det x y).mp hxy))
  have h₀ : g (e none) = 0 := by
    change gate K (alt (point x) 0) * gate K (alt (point y) 0) = 0
    simp [alt,gate_zero]
  have h₁ (z : Vertex K) (a : K) : g (e (some (z,a))) = cover K x z * cover K y z := by
    change gate K (alt (point x) (item (z,a))) * gate K (alt (point y) (item (z,a))) = _
    rw [gate_item,gate_item]
  have h₂ := e.sum_comp g
  rw [Fintype.sum_option,h₀,zero_add,Fintype.sum_prod_type,Fintype.sum_prod_type g] at h₂
  simp only [h₁,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h₂
  have hj : ∑ u : F, ∑ v : F, g (u,v) = (Fintype.card K:ℝ)*Fintype.card K := by
    simp only [g,← mul_sum,gate_sum,← sum_mul]
  exact mul_left_cancel₀ (by positivity : (Fintype.card K:ℝ) ≠ 0) (h₂.trans hj)

omit [Fintype K] [Fintype F] [Fintype (Fˣ ⧸ K)] in
lemma on_fiber (hs : (-1:Fˣ) ∈ K) (x y z : Vertex K) (h : x.1=y.1) (hn : x ≠ y) :
    cover K x z * cover K y z = 0 := by
  obtain ⟨i,u⟩ := x
  obtain ⟨j,v⟩ := y
  change i=j at h
  subst j
  rw [sym hs _ z,sym hs _ z]
  by_cases hi : z.1=i
  · rw [same _ _ hi,zero_mul]
  obtain ⟨a,ha⟩ := opposite_match z i hi
  rw [ha,ha]
  by_cases hu : u=a
  · subst u
    rw [if_neg (show v ≠ a from fun hh => hn (hh ▸ rfl)),mul_zero]
  rw [if_neg hu,zero_mul]

theorem cover_square (hs : (-1:Fˣ) ∈ K) (x y : Vertex K) :
    (cover K ^ 2) x y = (if x=y then (Fintype.card F:ℝ) else 0) +
      (if x.1=y.1 then 0 else (Fintype.card K:ℝ)) := by
  rw [sq,mul_apply]
  by_cases h : x.1=y.1
  · rw [if_pos h,add_zero]
    by_cases he : x=y
    · subst y
      rw [if_pos rfl,← (graph hs).rows x]
      apply sum_congr rfl
      intro z _
      rw [sym hs z x]
      rcases (graph hs).bit x z with hz|hz <;> simp [hz]
    rw [if_neg he]
    exact sum_eq_zero fun z _ => by rw [sym hs z y]; exact on_fiber hs x y z h he
  rw [if_neg (show x ≠ y from fun e => h (congrArg Prod.fst e)),if_neg h,zero_add,
    ← off_fiber x y h]
  exact sum_congr rfl fun z _ => by rw [sym hs z y]

end Mathon

end FlatGraphs.Appendix
