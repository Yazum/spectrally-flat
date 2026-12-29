import Papers.SpectrallyFlatRegularGraphs.Appendix.Equality
import Papers.SpectrallyFlatRegularGraphs.Appendix.RmsScale

/-! # Consequences of the classical parameters quoted in the introduction -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace RMS
variable {n d : ℕ}

/-- The quoted spectrum only needs to be an inclusion, with both signs allowed. -/
def spectrumIn (G : Regular n d) (a b : ℝ) :=
  ∀ (t : ℝ) (v : Fin n → ℝ), v ≠ 0 → (∑ i, v i) = 0 →
    G.graph.adjMatrix ℝ *ᵥ v = t • v → t = a ∨ t = b

lemma bound_pair (G : Regular n d) (hn : 1<n) {a b c : ℝ} (he : spectrumIn G a b)
    (ha : |a| ≤ c) (hb : |b| ≤ c) : radius G.graph d ≤ c := by
  letI : NeZero n := ⟨by omega⟩
  apply (radius_le_iff G.regular ((abs_nonneg _).trans ha)).mpr
  intro t v hv hz hh
  rcases he t v hv hz hh with rfl|rfl
  · exact ha
  exact hb

theorem symplectic {q m : ℕ} (hq : 1<q) (hm : 2≤m)
    (G : Regular n d) (hn : n*(q-1) = q^(2*m)-1) (hd : d = q^(2*m-1))
    (he : spectrumIn G ((q:ℝ)^(m-1)) (-((q:ℝ)^(m-1)))) :
    radius G.graph d = value n d ∧ value n d = (q:ℝ)^(m-1) := by
  have ht : d = q*(q^(m-1))^2 := by
    rw [hd,← pow_mul,← pow_succ']
    congr 1; omega
  have hp : q^(2*m) = q*d := by rw [hd,← pow_succ']; congr 1; omega
  have hf : n*(q-1)+1 = q*d := by rw [hn,← hp,Nat.sub_add_cancel (show 0<q^(2*m) by positivity)]
  have hn' : 1<n := by
    by_contra! hh
    have hu := Nat.mul_le_mul_right (q-1) hh
    have hd' : q ≤ d := by rw [ht]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have he' := Nat.mul_le_mul_left q hd'
    have hl : q < q * q := by nlinarith
    omega
  have he' : (n:ℝ)-1 = (q:ℝ)*(n-d) := by
    have hu := congrArg (Nat.cast : ℕ → ℝ) hf
    push_cast [Nat.cast_sub (show 1≤q by omega)] at hu
    linarith
  have hg : value n d = (q:ℝ)^(m-1) := by
    have hv : 0 < (n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hn')
    apply (sq_eq_sq₀ (nn n d) (by positivity)).mp
    apply mul_left_cancel₀ hv.ne'
    rw [squares hn' (regular_lt G (by omega)),he',ht]
    push_cast
    ring
  refine ⟨le_antisymm ?_ (lower G hn'),hg⟩
  rw [hg]
  apply bound_pair G hn' he <;> simp [abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)^(m-1))]

theorem ahrens_szekeres {q : ℕ} (hq : 1<q)
    (G : Regular (q^2*(q+2)) (q*(q+1)))
    (h : ∀ i j, i ≠ j → codeg G.graph i j = q) :
    radius G.graph (q*(q+1)) = value (q^2*(q+2)) (q*(q+1)) :=
  common_exact G (by nlinarith [show 0<q^2 by positivity]) ⟨q,h⟩

theorem haemers_xiang {m : ℕ} (hm : 1≤m)
    (G : Regular (4*m^4) (2*m^4+m^2))
    (h : ∀ i j, i ≠ j → codeg G.graph i j = m^4+m^2) :
    radius G.graph (2*m^4+m^2) = value (4*m^4) (2*m^4+m^2) :=
  common_exact G (by have : 0<m^4 := by positivity
                     omega) ⟨_,h⟩

end RMS

end FlatGraphs.Appendix
