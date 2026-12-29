import Papers.SpectrallyFlatRegularGraphs.Appendix.UnionSpec
import Papers.SpectrallyFlatRegularGraphs.Appendix.Complement
import Papers.SpectrallyFlatRegularGraphs.Appendix.Minimum

/-! # Exact regular maxima and the block operations used in Appendix A -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

variable {n m d r : ℕ}

/-- The maximum over all graphs, without a restriction to the algorithm in Theorem 1. -/
def M (n d : ℕ) : ℝ := sSup (Set.range fun G : Regular n d => graphEnergy G.graph)

theorem attained (hd : d < n) (he : Even (n*d)) :
    ∃ G : Regular n d, M n d = graphEnergy G.graph := by
  obtain ⟨G,hG⟩ := Regular.minimum hd he (fun F => -graphEnergy F.graph)
  have hg : IsGreatest (Set.range fun J : Regular n d => graphEnergy J.graph)
      (graphEnergy G.graph) := by
    refine ⟨⟨G,rfl⟩,?_⟩
    rintro _ ⟨J,rfl⟩
    exact neg_le_neg_iff.mp (hG J)
  exact ⟨G,hg.csSup_eq⟩

lemma le_max (G : Regular n d) : graphEnergy G.graph ≤ M n d :=
  le_csSup (Set.finite_range (fun J : Regular n d => graphEnergy J.graph)).bddAbove ⟨G,rfl⟩

lemma max_nonneg (hd : d < n) (he : Even (n*d)) : 0 ≤ M n d := by
  obtain ⟨G,hg⟩ := attained hd he
  rw [hg]
  unfold graphEnergy energy
  exact sum_nonneg fun _ _ => abs_nonneg _

lemma max_upper (hd : d < n) (he : Even (n*d)) :
    M n d ≤ d + Real.sqrt (((n:ℝ)-1)*d*(n-d)) := by
  obtain ⟨F,hf⟩ := attained hd he
  letI : NeZero n := ⟨by omega⟩
  rw [hf,Revised.Modes.energy_eq,Regular.moment]
  apply add_le_add le_rfl
  obtain ⟨i,hi⟩ := eig_zero F.regular
  simp only [Real.rpow_one]
  rw [← add_sum_erase _ _ (mem_univ i),hi,abs_zero,zero_add]
  apply Real.le_sqrt_of_sq_le
  have h := sum_mul_sq_le_sq_mul_sq (univ.erase i)
    (fun _ => (1:ℝ)) (fun j => |eig F.graph d j|)
  simp only [one_mul,one_pow,sum_const,card_erase_of_mem (mem_univ _),card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,sq_abs,Nat.cast_sub (NeZero.pos n),Nat.cast_one] at h
  rw [sum_erase_eq_sub (f:=fun j => eig F.graph d j ^ 2) (mem_univ i),hi,square_sum F.regular,
    Fintype.card_fin] at h
  exact h.trans_eq (by ring)

lemma max_coarse (hd : d < n) (he : Even (n*d)) : M n d ≤ n*scale n d+n := by
  obtain ⟨G,hg⟩ := attained hd he
  rw [hg]; exact G.energy_le hd

lemma complement_valid (hd : d < n) (he : Even (n*d)) : Even (n*(n-1-d)) :=
  regular_even (opposite (Oracle.fallback hd he).asRegular)

lemma complement_lower (hd : d < n) (he : Even (n*d)) :
    M n (n-1-d) - (2*(n:ℝ)-2) ≤ M n d := by
  obtain ⟨G,hg⟩ := attained (show n-1-d < n by omega) (complement_valid hd he)
  have hu := le_max (opposite G)
  change graphEnergy G.graphᶜ ≤ M n (n-1-(n-1-d)) at hu
  rw [show n-1-(n-1-d) = d by omega] at hu
  rw [hg]
  exact le_trans (by linarith [(abs_le.mp (complement_cost (by omega) G.graph)).1] :
    graphEnergy G.graph - (2*(n:ℝ)-2) ≤ graphEnergy G.graphᶜ) hu

theorem max_blocks {a b ℓ : ℕ} (hn : d < n) (he : Even (n*d)) (hm : d < m)
    (he' : Even (m*d)) (h : a*n+b*m = ℓ) :
    a * M n d + b * M m d ≤ M ℓ d := by
  obtain ⟨F,hf⟩ := attained hn he
  obtain ⟨G,hg⟩ := attained hm he'
  obtain ⟨H,hh⟩ := two_sizes F G h
  rw [hf,hg]
  exact (hh (abs ·)).symm.le.trans (le_max H)

lemma spec_shift (G : Regular n r) : spec G (fun x => |1+x|) = shiftedEnergy G :=
  (shiftMass_eq (adjHermitian G.graph)).symm

def Phi (G : Regular n r) := shiftedEnergy G / n

def Brick (r : ℕ) := ∃ v : ℕ, 0 < v ∧ ∃ G : Regular v r, Real.sqrt ((r:ℝ)+1)-1 ≤ Phi G

end FlatGraphs.Appendix
