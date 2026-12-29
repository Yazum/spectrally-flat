import Papers.SpectrallyFlatRegularGraphs.Appendix.Rms

/-! # Uniform codegrees, scalar action on the complement, and equality -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace RMS
variable {n d : ℕ}

def scalar (G : Regular n d) :=
  ∃ a : ℝ, ∀ x : Fin n → ℝ, (∑ i, x i) = 0 → G.graph.adjMatrix ℝ ^ 2 *ᵥ x = a • x

def common (G : Regular n d) := ∃ k : ℕ, ∀ i j : Fin n, i ≠ j → codeg G.graph i j = k

lemma scalar_common (G : Regular n d) (hn : 1<n) (h : scalar G) : common G := by
  obtain ⟨a,ha⟩ := h
  have hu (i j : Fin n) (hne : i≠j) : (codeg G.graph i j:ℝ) = d-a := by
    let x : Fin n → ℝ := fun k => (if i=k then 1 else 0) - (if j=k then 1 else 0)
    have hx : ∑ k, x k = 0 := by simp [x,sum_sub_distrib]
    have hv := congrFun (ha x hx) i
    simp only [mulVec,dotProduct,x,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,
      Pi.smul_apply,smul_eq_mul,ite_true,if_neg hne.symm] at hv
    rw [Fintype.sum_ite_eq,Fintype.sum_ite_eq,codeg_entry,codeg_entry,codeg_self G.regular] at hv
    linarith
  obtain ⟨i,j,hij⟩ := (Fintype.one_lt_card_iff_nontrivial.mp
    (show 1<Fintype.card (Fin n) by simpa using hn)).exists_pair_ne
  exact ⟨codeg G.graph i j,fun p q hpq => Nat.cast_injective (R:=ℝ)
    ((hu p q hpq).trans (hu i j hij).symm)⟩

lemma precise_mean (G : Regular n d) (hn : 1<n) (h : common G) :
    ∀ i j : Fin n, i ≠ j → (codeg G.graph i j:ℝ) = offMean n d := by
  obtain ⟨k,hk⟩ := h
  intro i j hij
  have hs := codeg_mean G.regular (by simpa using hn) i
  rw [sum_congr rfl (fun u hu => congrArg (Nat.cast (R:=ℝ)) (hk i u (mem_erase.mp hu).1.symm)),
    sum_const,nsmul_eq_mul,Fintype.card_fin] at hs
  rw [hk i j hij]
  have ht : 0 < (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]; omega
  exact mul_left_cancel₀ (by positivity : ((univ.erase i).card:ℝ)≠0) hs

lemma common_exact (G : Regular n d) (hn : 1<n) (h : common G) :
    radius G.graph d = value n d := by
  letI : NeZero n := ⟨by omega⟩
  let μ := offMean n d
  have hx : G.graph.adjMatrix ℝ ^ 2 = ((d:ℝ)-μ) • (1 : Matrix (Fin n) (Fin n) ℝ) + flat μ := by
    ext i j
    rw [codeg_entry,Matrix.add_apply,Matrix.smul_apply,flat_apply,smul_eq_mul]
    by_cases e : i=j
    · subst j; rw [codeg_self G.regular,Matrix.one_apply_eq,mul_one,sub_add_cancel]
    rw [Matrix.one_apply_ne e,mul_zero,zero_add,precise_mean G hn h i j e]
  have hμ : (d:ℝ)-μ = value n d ^ 2 := by
    have hp : (0:ℝ)<n-1 := sub_pos.mpr (by exact_mod_cast hn)
    apply mul_left_cancel₀ hp.ne'
    rw [squares hn (regular_lt G (by omega))]
    dsimp [μ,offMean]
    field_simp
    ring
  apply le_antisymm _ (lower G hn)
  apply (radius_le_iff G.regular (nn n d)).mpr
  intro a v hv hz he
  have hs : flat μ *ᵥ v = 0 := by ext i; simp [mulVec,dotProduct,← mul_sum,hz]
  have hl : G.graph.adjMatrix ℝ ^ 2 *ᵥ v = (a^2) • v := by
    rw [sq,← mulVec_mulVec,he,mulVec_smul,he,smul_smul,sq]
  rw [hx,add_mulVec,smul_mulVec,one_mulVec,hs,add_zero,hμ] at hl
  have hw := smul_left_injective ℝ hv hl
  exact (sq_le_sq₀ (abs_nonneg _) (nn _ _)).mp (by rw [sq_abs,hw])

theorem equality (G : Regular n d) (hn : 1<n) :
    (radius G.graph d = value n d ↔ uniform G) ∧
    (radius G.graph d = value n d ↔ scalar G) ∧
    (radius G.graph d = value n d ↔ common G) ∧
    (radius G.graph d = value n d ↔
      graphEnergy G.graph = d + Real.sqrt (((n:ℝ)-1)*d*(n-d))) := by
  letI : NeZero n := ⟨by omega⟩
  have hs : radius G.graph d = value n d → scalar G := by
    intro he
    exact ⟨_,(Revised.Modes.scalar_square G.regular (by simpa using hn)
      (by rw [Fintype.card_fin,he,squares hn (regular_lt G (by omega))])).2.2⟩
  exact ⟨⟨uniform_of_exact G hn,exact_of_uniform G hn⟩,
    ⟨hs,common_exact G hn ∘ scalar_common G hn⟩,
    ⟨scalar_common G hn ∘ hs,common_exact G hn⟩,(energy_iff G hn).symm⟩

end RMS

end FlatGraphs.Appendix
