import Papers.SpectrallyFlatRegularGraphs.Revised.Operators.Perron

/-! ## Compression to the Euclidean lengths of the Perron blocks -/
noncomputable section
namespace FlatGraphs.Reflection
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I]

def size (x : I → ℝ) := Real.sqrt (sqsum x)

lemma size_nonneg (x : I → ℝ) : 0 ≤ size x := Real.sqrt_nonneg _

lemma size_sq (x : I → ℝ) : size x ^ 2 = sqsum x := Real.sq_sqrt (sqsum_nonneg _)

lemma size_le_sum (x : I → ℝ) (hn : ∀ i, 0 ≤ x i) :
    size x ≤ ∑ i, x i := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨sum_nonneg fun i _ => hn i,?_⟩
  rw [sq,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hn j) (mem_univ i)) (hn i)

theorem scalar (x y : I → ℝ) : (∑ i, x i * y i) ≤ size x * size y := by
  apply le_of_sq_le_sq _ (mul_nonneg (size_nonneg _) (size_nonneg _))
  rw [mul_pow,size_sq,size_sq]
  exact sum_mul_sq_le_sq_mul_sq univ x y

def form (A : Matrix I I ℝ) (x y : I → ℝ) := ∑ i, x i * (A *ᵥ y) i

theorem bilinear [DecidableEq I] (A : Matrix I I ℝ) (x y : I → ℝ) :
    form A x y ≤ ‖A‖ * size x * size y := by
  apply (scalar x (A *ᵥ y)).trans
  rw [mul_comm ‖A‖,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (size_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (size_nonneg _))
  rw [size_sq,mul_pow,size_sq]
  exact sqsum_mulVec A y

lemma constant_form (ρ : ℝ) (x : I → ℝ) :
    form (flat ρ) x x = ρ*(∑ i, x i)^2 := by
  unfold form mulVec dotProduct
  simp only [flat_apply,← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem projected [DecidableEq I] {A ρ : ℝ} {P : Matrix I I ℝ} (x : I → ℝ)
    (hs : sqsum x = 1) (hp : 2*‖P - flat ρ‖ ≤ A) :
    2*form P x x ≤ A + 2*ρ*(∑ i, x i)^2 := by
  have he : form (P - flat ρ) x x = form P x x - form (flat ρ) x x := by
    simp only [form,Matrix.sub_mulVec,Pi.sub_apply,mul_sub,sum_sub_distrib]
  have h := bilinear (P - flat ρ) x x
  rw [he,constant_form,mul_assoc,← sq,size_sq,hs,mul_one] at h
  linarith

variable {F J : Type*} [Fintype F] [Fintype J]

def sectionAt (v : F × J → ℝ) (a : F) (i : J) := v (a,i)

def lengths (v : F × J → ℝ) (a : F) := size (sectionAt v a)

theorem lengths_sq (v : F × J → ℝ) : sqsum (lengths v) = sqsum v := by
  simp only [sqsum,lengths,size_sq]
  rw [Fintype.sum_prod_type]
  rfl

theorem lengths_sum (v : F × J → ℝ) (hv : ∀ x, 0 ≤ v x) :
    ∑ a, lengths v a ≤ ∑ x, v x := by
  rw [Fintype.sum_prod_type]
  exact sum_le_sum fun a _ => size_le_sum (sectionAt v a) (fun _ => hv _)

theorem block_form (C : Matrix (F × J) (F × J) ℝ) (v : F × J → ℝ) :
    form C v v = ∑ a, ∑ b, form (block C a b) (sectionAt v a) (sectionAt v b) := by
  rw [form,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  simp only [form]
  rw [sum_comm (s := (univ : Finset F))]
  apply sum_congr rfl
  intro i _
  rw [mulVec,dotProduct,Fintype.sum_prod_type,Finset.mul_sum]
  rfl

theorem comparison [DecidableEq J] {C : Matrix (F × J) (F × J) ℝ}
    (P : Matrix F F ℝ) (hb : ∀ a b, ‖block C a b‖ ≤ 2*P a b) (v : F × J → ℝ) :
    form C v v ≤ 2 * form P (lengths v) (lengths v) := by
  rw [block_form,form,Finset.mul_sum]
  apply sum_le_sum
  intro a _
  rw [mulVec,dotProduct,Finset.mul_sum,Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  refine (bilinear _ _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hb a b)
    (size_nonneg _)) (size_nonneg _)).trans_eq ?_
  unfold lengths
  ring

end FlatGraphs.Reflection
end

/-! ## Perron aggregation and the cubic bound without an irreducibility assumption -/
noncomputable section
namespace FlatGraphs.Reflection
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] {C : Matrix I I ℝ}

lemma perron_value {v : I → ℝ} (hu : sqsum v = 1) (he : C *ᵥ v = ‖C‖ • v) :
    form C v v = ‖C‖ := by
  rw [form,he]
  conv_rhs => rw [← mul_one ‖C‖,← hu,sqsum,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul]; ring

lemma perron_mass {v : I → ℝ} (hs : C.IsHermitian) (he : C *ᵥ v = ‖C‖ • v) :
    ‖C‖ * ∑ i, v i = ∑ i, mass C i * v i := by
  have hm (i j : I) : C i j = C j i := by
    simpa only [conjTranspose_apply,star_trivial] using
      congrFun (congrFun hs.eq j) i
  calc
    _ = ∑ i, (C *ᵥ v) i := by simp only [he,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
    _ = _ := by
      simp only [mulVec,dotProduct,mass,Finset.sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hm j i]

variable {F J : Type*} [Fintype F] [Fintype J] [DecidableEq F] [DecidableEq J]
  {P : Matrix F F ℝ} {X : Matrix (F × J) (F × J) ℝ} {A ρ : ℝ}

/-- The first estimate uses the norm of each block and the centered
incidence matrix. The second one uses the true row masses of X. -/
theorem perron_bounds [Nonempty (F × J)] (hs : X.IsHermitian) (hn : ∀ i j, 0 ≤ X i j)
    (hb : ∀ a b, ‖block X a b‖ ≤ 2*P a b) (hp : 2*‖P - flat ρ‖ ≤ A) :
    ∃ v : F × J → ℝ, (∀ i, 0 ≤ v i) ∧ sqsum v = 1 ∧ X *ᵥ v = ‖X‖ • v ∧
      sqsum (lengths v) = 1 ∧
      ‖X‖ ≤ A + 2*ρ*(∑ a, lengths v a)^2 ∧
      ‖X‖*(∑ a, lengths v a) ≤ ‖X‖*(∑ i, v i) ∧
      ‖X‖*(∑ i, v i) ≤ Real.sqrt (sqsum (mass X)) := by
  obtain ⟨v,hv,hu,he⟩ := perron hs hn
  have hl := (lengths_sq v).trans hu
  refine ⟨v,hv,hu,he,hl,?_,mul_le_mul_of_nonneg_left (lengths_sum v hv) (norm_nonneg _),?_⟩
  · exact (perron_value hu he).ge.trans ((comparison P hb v).trans (projected _ hl hp))
  · rw [perron_mass hs he]
    simpa only [size,hu,Real.sqrt_one,mul_one] using scalar (mass X) v

theorem cubic {c s t : ℝ} (hr : 0 ≤ ρ) (hs : 0 ≤ s) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (h₁ : c ≤ A + 2*ρ*s^2) (h₂ : c*s ≤ Real.sqrt t) :
    c ≤ 2*A ∨ c^3 ≤ 4*ρ*t := by
  by_cases h : c ≤ 2*A
  · exact Or.inl h
  right
  have ha : c ≤ 4*ρ*s^2 := by linarith
  have hb := pow_le_pow_left₀ (mul_nonneg hc hs) h₂ 2
  rw [Real.sq_sqrt ht] at hb
  calc
    _ = c*c^2 := by ring
    _ ≤ 4*ρ*s^2*c^2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
    _ = 4*ρ*(c*s)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

theorem block_dichotomy (hs : X.IsHermitian) (hn : ∀ i j, 0 ≤ X i j)
    (hb : ∀ a b, ‖block X a b‖ ≤ 2*P a b) (hp : 2*‖P - flat ρ‖ ≤ A) (hr : 0 ≤ ρ) :
    ‖X‖ ≤ 2*A ∨ ‖X‖^3 ≤ 4*ρ*sqsum (mass X) := by
  cases isEmpty_or_nonempty (F × J) with
  | inl h =>
    have hz : X = 0 := by ext i; exact isEmptyElim i
    have ha : 0 ≤ A := le_trans (by positivity) hp
    left
    rw [hz,norm_zero]
    positivity
  | inr h =>
    obtain ⟨v,_,_,_,_,h₁,h₂,h₃⟩ := perron_bounds hs hn hb hp
    exact cubic hr (sum_nonneg fun _ _ => size_nonneg _) (norm_nonneg _) (sqsum_nonneg _)
      h₁ (h₂.trans h₃)

end FlatGraphs.Reflection
end

/-! ## The signed switch estimate, projected incidence and witness second moment -/
noncomputable section
namespace FlatGraphs.Reflection
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {F : Type*} {D k : ℕ} [NeZero D] [Fintype F] [DecidableEq F]
  {A ρ : ℝ} (M : Layer F D) (H : First F D k)

namespace Layer

theorem absolute_dichotomy (hr : 0 ≤ ρ) (hp : 2*‖M.incidence - flat ρ‖ ≤ A) :
    ‖M.absolute H‖ ≤ 2*A ∨ ‖M.absolute H‖^3 ≤ 4*ρ*sqsum (mass (M.absolute H)) :=
  block_dichotomy (M.hermitian H) (M.positive H) (M.block_bound H) hp hr

theorem signed_dichotomy (hr : 0 ≤ ρ) (hp : 2*‖M.incidence - flat ρ‖ ≤ A) :
    ‖M.delta H‖ ≤ 2*A ∨ ‖M.delta H‖^3 ≤ 16*ρ*D^2*sqsum (M.witnesses H) := by
  rcases M.absolute_dichotomy H hr hp with h | h
  · exact Or.inl ((M.signed H).trans h)
  · right
    apply (pow_le_pow_left₀ (norm_nonneg _) (M.signed H) 3).trans
    apply h.trans
    apply (mul_le_mul_of_nonneg_left (M.row_second_moment H)
      (show 0 ≤ 4*ρ by positivity)).trans_eq
    ring

/-- Any further compression, in particular a restriction to the actual
vertices in ordinary vertex order, inherits the bound. -/
theorem compressed {J : Type*} [Fintype J] [DecidableEq J] (e : J ↪ Site F D)
    (hr : 0 ≤ ρ) (hp : 2*‖M.incidence - flat ρ‖ ≤ A) :
    ‖(M.delta H).submatrix e e‖ ≤ 2*A ∨
      ‖(M.delta H).submatrix e e‖^3 ≤ 16*ρ*D^2*sqsum (M.witnesses H) := by
  have he : ‖(M.delta H).submatrix e e‖ ≤ ‖M.delta H‖ := by
    cases isEmpty_or_nonempty J with
    | inl h =>
      have hz : (M.delta H).submatrix e e = 0 := by ext x; exact isEmptyElim x
      rw [hz,norm_zero]; exact norm_nonneg _
    | inr h => exact norm_compress _ _
  rcases M.signed_dichotomy H hr hp with h|h
  · exact Or.inl (he.trans h)
  exact Or.inr ((pow_le_pow_left₀ (norm_nonneg _) he _).trans h)

end Layer

end FlatGraphs.Reflection
end
