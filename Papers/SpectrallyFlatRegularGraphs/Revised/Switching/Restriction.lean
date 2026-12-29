import Papers.SpectrallyFlatRegularGraphs.Revised.Operators.Cubic
import Papers.SpectrallyFlatRegularGraphs.Revised.Repair.External

/-! ## Actual positions in increasing fiber order. Clip after the switch -/
noncomputable section
namespace FlatGraphs.Reflection
open Rect Finset
open scoped Matrix.Norms.L2Operator

variable {n m D k : ℕ}

def slots (hn : n ≤ m*D) : Fin n ↪ Site (Fin m) D where
  toFun i := finProdFinEquiv.symm (i.castLE hn)
  inj' _ _ h := Fin.ext (congrArg (fun x : Fin (m*D) => x.val) (finProdFinEquiv.symm.injective h))

def Retains (H : First (Fin m) D k) (n : ℕ) :=
  ∀ a i, H.live a i ↔ i.val + D*a.val < n

theorem retained {H : First (Fin m) D k} (hl : Retains H n) (hn : n ≤ m*D) (x : Fin n) :
    H.live (slots hn x).1 (slots hn x).2 := by
  apply (hl _ _).mpr
  have he : finProdFinEquiv (slots hn x) = x.castLE hn :=
    finProdFinEquiv.apply_symm_apply _
  change (finProdFinEquiv (slots hn x)).val < n
  rw [he]
  exact x.isLt

variable (M : Layer (Fin m) D) (H : First (Fin m) D k) (hn : n ≤ m*D)

def clipped : Board n := (tiled M.panel).submatrix (Fin.castLE hn) (Fin.castLE hn)

def front : Board n := Matrix.of fun u v =>
  if H.seen (slots hn u).1 (slots hn v).1 (slots hn u).2 (slots hn v).2 then 1 else 0

theorem clipped_entry (hl : Retains H n) (u v : Fin n) :
    clipped M hn u v =
      if M.realEdge H (slots hn u).1 (slots hn v).1 (slots hn u).2 (slots hn v).2
      then 1 else 0 := by
  simp only [Layer.realEdge,retained hl hn u,retained hl hn v,Bool.true_and]
  rfl

theorem actual_matrix (hl : Retains H n) :
    realBoard (clipped M hn) = (M.actual H).submatrix (slots hn) (slots hn) := by
  ext u v
  rw [realBoard_apply,clipped_entry M H hn hl]
  simp [Layer.actual,indicator]

theorem clipped_symm (hl : Retains H n) : (clipped M hn).IsSymm := by
  ext u v
  rw [Matrix.transpose_apply,clipped_entry M H hn hl,clipped_entry M H hn hl,M.real_swap]

theorem front_binary : Binary (front H hn) := by
  constructor
  · ext u v
    rw [Matrix.transpose_apply,front,Matrix.of_apply,Matrix.of_apply,H.seen_swap]
  · intro u v
    rw [front,Matrix.of_apply]
    split <;> decide

variable [NeZero D]

theorem disjoint (hl : Retains H n) (hg : H.Good) (u v : Fin n) :
    front H hn u v + clipped (M.switched H) hn u v ≤ 1 := by
  rw [front,Matrix.of_apply,clipped_entry _ H hn hl]
  split
  · next h => simp [M.no_repeat H hg h]
  · split <;> decide

theorem combined (hl : Retains H n) (hg : H.Good) :
    Binary (front H hn + clipped (M.switched H) hn) := by
  refine ⟨?_,disjoint M H hn hl hg⟩
  rw [Matrix.IsSymm,Matrix.transpose_add,(front_binary H hn).symm.eq,
    (clipped_symm (M.switched H) H hn hl).eq]

/-- The actual *signed* board difference is the indicated compression. -/
theorem signed_matrix (hl : Retains H n) :
    realBoard (front H hn + clipped (M.switched H) hn) -
      realBoard (front H hn + clipped M hn) = (M.delta H).submatrix (slots hn) (slots hn) := by
  have h (N : Layer (Fin m) D) :
      realBoard (front H hn + clipped N hn) =
      realBoard (front H hn) + (N.actual H).submatrix (slots hn) (slots hn) := by
    rw [← actual_matrix N H hn hl]
    ext u v
    simp only [realBoard_apply,Matrix.add_apply,Nat.cast_add]
  rw [h,h,add_sub_add_left_eq_sub]
  rfl

theorem signed_cost {ρ A : ℝ} (hl : Retains H n) (hr : 0 ≤ ρ)
    (hp : 2*‖M.incidence - flat ρ‖ ≤ A) :
    let change := realBoard (front H hn + clipped (M.switched H) hn) -
      realBoard (front H hn + clipped M hn)
    ‖change‖ ≤ 2*A ∨ ‖change‖^3 ≤ 16*ρ*D^2*sqsum (M.witnesses H) := by
  dsimp only
  rw [signed_matrix M H hn hl]
  exact M.compressed H _ hr hp

end FlatGraphs.Reflection
end

/-! ## Discarding dummy positions in the collision statistic -/
noncomputable section
namespace FlatGraphs.Reflection
open Rect Finset
open scoped Matrix.Norms.L2Operator

variable {m n D k : ℕ} (M : Layer (Fin m) D) (H : First (Fin m) D k) (hn : n ≤ m*D)

lemma live_range (hl : Retains H n) (x : Site (Fin m) D) :
    x ∈ Set.range (slots hn) ↔ H.live x.1 x.2 := by
  constructor
  · rintro ⟨i,rfl⟩; exact retained hl hn i
  intro h
  have he : (finProdFinEquiv x).val < n := (hl x.1 x.2).mp h
  refine ⟨⟨_,he⟩,?_⟩
  exact finProdFinEquiv.symm_apply_apply x

/-- Exactly the number of actual common neighbors incident with this
vertex before replacement, counting each old repeated edge once here. -/
def overlap (i : Fin n) := ∑ j, front H hn i j * clipped M hn i j

theorem overlap_eq (hl : Retains H n) (i : Fin n) :
    (overlap M H hn i:ℝ) = M.witnesses H (slots hn i) := by
  rw [overlap,Layer.witnesses,Nat.cast_sum]
  apply Fintype.sum_of_injective _ (slots hn).injective
  · intro y hy
    have h : H.live y.1 y.2 = false := by
      simpa [live_range H hn hl y] using hy
    simp [Layer.conflict,First.seen,h]
  · intro j
    rw [front,Matrix.of_apply,clipped_entry M H hn hl]
    simp only [indicator,M.conflict_iff]
    split_ifs <;> norm_num <;> tauto

theorem witness_eq (hl : Retains H n) :
    sqsum (M.witnesses H) = ∑ i : Fin n, (overlap M H hn i:ℝ)^2 := by
  symm
  apply Fintype.sum_of_injective _ (slots hn).injective
  · intro y hy
    have h : H.live y.1 y.2 = false := by
      simpa [live_range H hn hl y] using hy
    simp [Layer.witnesses,Layer.conflict,First.seen,h]
  · intro i; rw [overlap_eq M H hn hl]

variable [NeZero D]

/-- The perturbation estimate on actual vertices, after removing all dummy positions. -/
theorem perturbation {ρ A : ℝ} (hl : Retains H n) (hr : 0 ≤ ρ)
    (hp : 2*‖M.incidence - flat ρ‖ ≤ A) :
    let change := realBoard (front H hn + clipped (M.switched H) hn) -
      realBoard (front H hn + clipped M hn)
    ‖change‖ ≤ 2*A ∨ ‖change‖^3 ≤ 16*ρ*D^2*∑ i : Fin n, (overlap M H hn i:ℝ)^2 := by
  rw [← witness_eq M H hn hl]
  exact signed_cost M H hn hl hr hp

end FlatGraphs.Reflection
end
