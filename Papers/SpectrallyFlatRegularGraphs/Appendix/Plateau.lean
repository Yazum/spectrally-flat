import Papers.SpectrallyFlatRegularGraphs.Appendix.CopyTail
import Papers.SpectrallyFlatRegularGraphs.Appendix.RoundLoss

/-! # Counting flat modes with multiplicity and converting their contribution to Φ -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
  {a x y : ℝ} {q r d : ℕ}

def hit (a z : ℝ) : ℝ := if |z| = a then 1 else 0

/-- A lower bound on the number of absolute eigenvalues exactly a.
The index set retains multiplicities. -/
def Plateau (h : A.IsHermitian) (q : ℕ) (a : ℝ) :=
  (Fintype.card I:ℝ)*(1-1/q) ≤ ∑ i, hit a (h.eigenvalues i)

lemma Plateau.floor {h : A.IsHermitian} (hp : Plateau h q a)
    (g : ℝ → ℝ) (h₀ : ∀ z, x ≤ g z) (h₁ : ∀ z, |z| = a → y ≤ g z) :
    (Fintype.card I:ℝ)*((1-1/q)*y+(1/q)*x) ≤ ∑ i, g (h.eigenvalues i) := by
  have hi : 0 ≤ 1-1/(q:ℝ) := by
    rcases q.eq_zero_or_pos with hq|hq
    · simp [hq]
    exact sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ)<q)).mpr (by exact_mod_cast hq))
  rcases le_total x y with hx|hx
  · have hg (z : ℝ) : x + hit a z*(y-x) ≤ g z := by
      unfold hit
      split
      · next e => linarith [h₁ z e]
      simpa using h₀ z
    have ht := sum_le_sum (s:=univ) (fun i _ => hg (h.eigenvalues i))
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul] at ht
    unfold Plateau at hp
    linarith only [ht,mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hx)]
  have hb := sum_le_sum (s:=univ) (fun i _ => h₀ (h.eigenvalues i))
  rw [sum_const,card_univ,nsmul_eq_mul] at hb
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hx hi])
    (Nat.cast_nonneg _)) hb

/-- A useful version of (A.4) before using the final numerical inequality. -/
def Achieves (r : ℕ) (z : ℝ) :=
  ∃ n : ℕ, 0 < n ∧ ∃ G : Regular n r, z ≤ Phi G

theorem achieved [Nonempty I] (h : Adjacency A d)
    (he : (Fintype.card I:ℝ)*x ≤ shiftMass h.herm) : Achieves d x := by
  obtain ⟨G,e,hg⟩ := h.graph rfl
  have hh := spectrum_relabel (adjHermitian G.graph) h.herm e hg (fun z => |1+z|)
  rw [← shiftMass_eq,← shiftMass_eq] at hh
  refine ⟨_,Fintype.card_pos,G,?_⟩
  rw [Phi,shiftedEnergy,hh,le_div_iff₀ (by positivity),mul_comm]
  exact he

end FlatGraphs.Appendix
