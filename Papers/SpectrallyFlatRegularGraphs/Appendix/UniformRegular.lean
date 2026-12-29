import Papers.SpectrallyFlatRegularGraphs.Appendix.RmsScale

/-! # Complementation on labelled regular graphs and on both spectral edges -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace RandomReg
open RMS
open scoped Matrix.Norms.L2Operator
variable {n d k : ℕ}

/-- One outcome for every labelled graph, including disconnected ones. -/
def probability (P : Regular n d → Prop) : ℝ :=
  (Nat.card {G // P G} : ℝ) / Nat.card (Regular n d)

lemma probability_nn (P : Regular n d → Prop) : 0 ≤ probability P := by
  unfold probability
  positivity

theorem preserve (e : Regular n d ≃ Regular n k) {P : Regular n d → Prop}
    {Q : Regular n k → Prop} (h : ∀ G, P G → Q (e G)) : probability P ≤ probability Q := by
  have h₁ := Nat.card_le_card_of_injective
    (fun G : {G // P G} => (⟨e G.val,h G.val G.property⟩ : {H // Q H}))
    (fun _ _ he => Subtype.ext (e.injective (congrArg Subtype.val he)))
  rw [probability,probability,Nat.card_congr e]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h₁) (Nat.cast_nonneg _)

def flip (e : k = n-1-d) (G : Regular n d) : Regular n k :=
  ⟨G.graphᶜ,by simpa only [e,Fintype.card_fin] using G.regular.compl⟩

def flipEquiv (h : d<n) (e : k=n-1-d) : Regular n d ≃ Regular n k where
  toFun := flip e
  invFun := flip (show d=n-1-k by omega)
  left_inv G := Regular.graph_injective (compl_compl G.graph)
  right_inv G := Regular.graph_injective (compl_compl G.graph)

theorem symmetric_probability (h : d<n) (e : k=n-1-d) (Q : Regular n k → Prop) :
    probability (fun G => Q (flip e G)) = probability Q := by
  unfold probability
  rw [Nat.card_congr (flipEquiv h e),Nat.card_congr
    ((flipEquiv h e).subtypeEquiv (p:=fun G => Q (flip e G)) (q:=Q) fun _ => Iff.rfl)]

theorem shifted (G : Regular n d) {v : Fin n → ℝ} {a : ℝ} (hv : (∑ i, v i)=0)
    (he : G.graph.adjMatrix ℝ *ᵥ v = a • v) (e : k=n-1-d) :
    (flip e G).graph.adjMatrix ℝ *ᵥ v = (-1-a) • v := by
  have hm : flat 1 *ᵥ v = 0 := by ext i; simp [mulVec,dotProduct,hv]
  have hs : -(flip e G).graph.adjMatrix ℝ = 1 + G.graph.adjMatrix ℝ - flat 1 :=
    adj_compl G.graph
  conv_lhs => lhs; rw [← neg_neg ((flip e G).graph.adjMatrix ℝ),hs]
  rw [neg_mulVec,sub_mulVec,add_mulVec,one_mulVec,he,hm,sub_zero,sub_smul,neg_smul,one_smul]
  abel

lemma bound (hn : 0<n) (G : Regular n d) (e : k=n-1-d) :
    radius G.graph d ≤ radius (flip e G).graph k + 1 := by
  letI : NeZero n := ⟨hn.ne'⟩
  apply (radius_le_iff G.regular (add_nonneg (norm_nonneg _) zero_le_one)).mpr
  intro a v hv hz he
  have hs := (radius_le_iff (flip e G).regular (norm_nonneg _)).mp
    le_rfl _ v hv hz (shifted G hz he e)
  rw [abs_le] at hs ⊢
  constructor <;> linarith

theorem flip_error (G : Regular n d) (h : d<n) (e : k=n-1-d) :
    |radius G.graph d - radius (flipEquiv h e G).graph k| ≤ 1 := by
  have hl : radius G.graph d ≤ radius (flipEquiv h e G).graph k + 1 := bound (by omega) G e
  have hu : radius (flipEquiv h e G).graph k ≤
      radius ((flipEquiv h e).symm (flipEquiv h e G)).graph d + 1 :=
    bound (by omega) (flipEquiv h e G) (show d=n-1-k by omega)
  rw [Equiv.symm_apply_apply] at hu
  rw [abs_le]; constructor <;> linarith

end RandomReg

end FlatGraphs.Appendix
