import Papers.SpectrallyFlatRegularGraphs.Appendix.Cube

/-! # Four equal blocks and the last two label bits -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Cube
open Fourier
variable {I L : Type} [Fintype I] [DecidableEq I] [Fintype L]

abbrev Big (I : Type) := Vertex (Plane × I)

def row (x : Big I) (u : Plane) : Vertex I := fun i => x (u,i)

omit [Fintype I] in
lemma row_same (x : Big I) (u : Plane) (i : I) :
    row (flip x (u,i)) u = flip (row x u) i := by
  ext j; simp [row,flip]

omit [Fintype I] in
lemma row_other (x : Big I) {u w : Plane} (h : w ≠ u) (i : I) :
    row (flip x (u,i)) w = row x w := by ext j; simp [row,flip,h]

def count (x : Big I) : Plane := ∑ p, x p • p.1

lemma count_flip (x : Big I) (u : Plane) (i : I) : count (flip x (u,i)) = count x + u := by
  simp [count,flip,add_smul,sum_add_distrib,ite_smul]

def turn (b : Bit) (z : Plane) : Plane := if b=0 then z else rot z

lemma turn_add (b : Bit) (z w : Plane) :
    turn b z + turn b w = turn b (z+w) := by
  unfold turn; split <;> simp [rot_add]

lemma turn_zero (b : Bit) : turn b 0 = 0 := by simp [turn,rot]

def last (x : Big I) := turn (parity x) (count x)

lemma last_diag (x : Big I) (u w : Plane) (i j : I) :
    last x + last (flip (flip x (u,i)) (w,j)) = turn (parity x) (u+w) ∧
    last (flip x (u,i)) + last (flip x (w,j)) = turn (parity x+1) (u+w) := by
  have h : parity x + 1 + 1 = parity x := by rw [add_assoc,twice,add_zero]
  simp only [last,count_flip,parity_flip,h,turn_add]
  have h₁ : count x + (count x+u+w) = u+w := by
    rw [← add_assoc,← add_assoc,twice_plane,zero_add]
  have h₂ : count x+u+(count x+w) = u+w := by
    rw [add_add_add_comm,twice_plane,zero_add]
  rw [h₁,h₂]; exact ⟨rfl,rfl⟩

lemma last_diff (x : Big I) {u w : Plane} (hu : u ≠ w) (i j : I) :
    area (last x + last (flip (flip x (u,i)) (w,j))) (last (flip x (u,i)) + last (flip x (w,j))) = 1 := by
  rw [(last_diag x u w i j).1,(last_diag x u w i j).2]
  have h : u+w ≠ 0 := fun e => hu (add_right_cancel (e.trans (twice_plane w).symm))
  rcases binary (parity x) with he|he
  · simp [he,turn,rot_area _ h]
  rw [he,twice,area_symm]
  simp [turn,rot_area _ h]

def stem (c : Vertex I → Label L) (x : Big I) : Label L := ∑ w, c (row x w)

omit [Fintype I] [DecidableEq I] [Fintype L] in
lemma same_block (c : Vertex I → Label L) (x y : Big I) (u : Plane)
    (he : ∀ w, w ≠ u → row x w = row y w) :
    stem c x + stem c y = c (row x u) + c (row y u) := by
  rw [stem,stem,← sum_add_distrib,sum_eq_single u]
  · intro w _ hw
    rw [he _ hw]; funext l; exact twice_plane _
  simp

omit [Fintype I] [Fintype L] in
lemma distinct_blocks (c : Vertex I → Label L) (x : Big I) {u w : Plane} (hu : u ≠ w) (i j : I) :
    stem c x + stem c (flip (flip x (u,i)) (w,j)) =
      stem c (flip x (u,i)) + stem c (flip x (w,j)) := by
  rw [stem,stem,stem,stem,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  by_cases h : v = w
  · subst v; rw [row_same,row_same,row_other _ hu.symm]
  rw [row_other _ h,row_other _ h,add_comm]

def step (c : Vertex I → Label L) (x : Big I) : Label (Option L)
  | none => last x
  | some j => stem c x j

theorem valid_step {c : Vertex I → Label L} (hc : Valid c) : Valid (step c) := by
  rintro x ⟨u,i⟩ ⟨w,j⟩ he
  let y := flip x (u,i)
  let z := flip x (w,j)
  let v := flip y (w,j)
  rw [form,Fintype.sum_option]
  change area (last x + last v) (last y + last z) +
    form (stem c x + stem c v) (stem c y + stem c z) = 1
  by_cases hw : u=w
  · subst w
    have hij : i ≠ j := fun h => he (by rw [h])
    unfold v z y
    rw [(last_diag x u u i j).1,twice_plane,turn_zero]
    rw [same_block c _ _ u (fun t ht => by rw [row_other _ ht,row_other _ ht]),
      same_block c (flip x (u,i)) _ u (fun t ht => by rw [row_other _ ht,row_other _ ht])]
    rw [row_same,row_same,row_same,hc _ _ _ hij]
    simp [area]
  have h₁ : area (last x + last v) (last y + last z) = 1 := last_diff x hw i j
  have h₂ : stem c x + stem c v = stem c y + stem c z := distinct_blocks c x hw i j
  rw [h₁,h₂,alternating,add_zero]

end Cube

end FlatGraphs.Appendix
