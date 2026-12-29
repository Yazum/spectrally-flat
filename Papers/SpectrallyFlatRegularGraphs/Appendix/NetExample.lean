import Papers.SpectrallyFlatRegularGraphs.Appendix.NetModes
import Papers.SpectrallyFlatRegularGraphs.Appendix.NetLimit

/-! # The ratios for the actual affine-plane graphs -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Net
open Filter Topology

def FromPlane {q t : ℕ} (G : Regular (q^2) (t*(q-1))) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (s : Finset (Option F)),
    Fintype.card F = q ∧ s.card = t ∧ ∃ e : Fin (q^2) ≃ F × F,
    ∀ i j, G.graph.adjMatrix ℝ i j = net s (e i) (e j)

theorem at_size {q t : ℕ} {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (s : Finset (Option F)) (hq : Fintype.card F = q) (ht : s.card = t)
    (hp : 1<t) (hu : t<q) :
    ∃ G : Regular (q^2) (t*(q-1)), FromPlane (q:=q) (t:=t) G ∧
      radius G.graph (t*(q-1)) = peak q t ∧
      (2*t=q → RMS.ratio G = 1) := by
  subst q t
  obtain ⟨G,⟨e,he⟩,hr⟩ := net_radius s (by omega) hu
  refine ⟨G,⟨F,inferInstance,inferInstance,inferInstance,s,rfl,rfl,e,he⟩,hr,fun h => ?_⟩
  have hj := RMS.pos (degree_lt hu) (Nat.mul_pos (by omega) (by omega))
  rw [RMS.ratio,hr]
  exact div_eq_of_eq_mul hj.ne' (by rw [one_mul];exact half (by omega) h)

theorem plane_sequence {Q T : ℕ → ℕ} {p : ℝ}
    (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    (s : ∀ i, Finset (Option (F i)))
    (hq : ∀ i, Fintype.card (F i) = Q i) (ht : ∀ i, (s i).card = T i)
    (ha : ∀ i, 1<T i) (hb : ∀ i, T i<Q i) (hQ : Tendsto Q atTop atTop)
    (hd : Tendsto (fun i => (T i:ℝ)/Q i) atTop (𝓝 p)) (hp : 0<p) (hu : p<1) :
    ∃ G : ∀ i, Regular (Q i^2) (T i*(Q i-1)),
      (∀ i, FromPlane (q:=Q i) (t:=T i) (G i)) ∧
      Tendsto (fun i => RMS.ratio (G i)) atTop (𝓝 (max (1-p) p / Real.sqrt (p*(1-p)))) := by
  choose G he hr _ using fun i => at_size (s i) (hq i) (ht i) (ha i) (hb i)
  refine ⟨G,he,?_⟩
  simp only [RMS.ratio,hr]
  exact slope_limit hQ (Eventually.of_forall hb) hd hp hu

end Net

end FlatGraphs.Appendix
