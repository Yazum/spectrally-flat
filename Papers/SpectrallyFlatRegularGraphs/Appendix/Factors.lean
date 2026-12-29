import Papers.SpectrallyFlatRegularGraphs.Appendix.Adjacency

/-! # Regular subgraphs formed by retaining perfect matchings -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

/-- A one-factorization with an explicit inverse on each color. -/
structure Factors (I D : Type) where
  step : I → D → I
  inj : ∀ x, Function.Injective (step x)
  simple : ∀ x t, step x t ≠ x
  back : ∀ x t, step (step x t) t = x

namespace Factors
variable {I D : Type} [DecidableEq I] (F : Factors I D)

def layer (d : D) : Matrix I I ℝ := of fun i j => if F.step i d = j then 1 else 0

def keep (U : Finset D) : Matrix I I ℝ := ∑ d ∈ U, F.layer d

lemma keep_entry (U : Finset D) (i j : I) :
    F.keep U i j = ∑ t ∈ U, if F.step i t = j then 1 else 0 := by
  simp [keep,layer,Matrix.sum_apply]

lemma layer_symm (d : D) (i j : I) : F.layer d i j = F.layer d j i := by
  have he : F.step i d = j ↔ F.step j d = i := by
    constructor <;> rintro rfl <;> exact F.back _ _
  simp [layer,he]

lemma support (U : Finset D) (i j : I) : F.keep U i j ≠ 0 ↔ ∃ d ∈ U, F.step i d = j := by
  classical
  rw [keep_entry]
  by_cases h : ∃ d ∈ U, F.step i d = j
  · obtain ⟨d,hd,rfl⟩ := h
    simp [F.inj i |>.eq_iff,hd]
  have he (d : D) (hd : d ∈ U) : F.step i d ≠ j := fun e => h ⟨d,hd,e⟩
  simp only [h,iff_false,ne_eq,not_not]
  exact sum_eq_zero fun d hd => if_neg (he d hd)

lemma keep_bit (U : Finset D) (i j : I) : F.keep U i j = 0 ∨ F.keep U i j = 1 := by
  classical
  by_cases h : F.keep U i j = 0
  · exact Or.inl h
  obtain ⟨d,hd,rfl⟩ := (F.support U i j).mp h
  right
  rw [keep_entry]
  simp [(F.inj i).eq_iff,hd]

variable [Fintype I]

lemma row_action (U : Finset D) (i : I) (g : I → ℝ) :
    ∑ j, F.keep U i j * g j = ∑ t ∈ U, g (F.step i t) := by
  simp only [keep_entry,sum_mul]
  rw [sum_comm]
  simp [ite_mul]

lemma adj (U : Finset D) : Adjacency (F.keep U) U.card where
  herm := by
    ext i j
    simp only [conjTranspose_apply,star_trivial,keep,Matrix.sum_apply]
    exact sum_congr rfl fun d _ => F.layer_symm d j i
  bit := F.keep_bit U
  loop i := by rw [keep_entry]; simp [F.simple]
  rows i := by simpa using F.row_action U i (fun _ => 1)

variable [Fintype D]

def matrix := F.keep univ

lemma full : Adjacency F.matrix (Fintype.card D) := by
  simpa only [card_univ] using F.adj univ

lemma action (i : I) (g : I → ℝ) :
    ∑ j, F.matrix i j * g j = ∑ t, g (F.step i t) := F.row_action univ i g

end Factors

end FlatGraphs.Appendix
