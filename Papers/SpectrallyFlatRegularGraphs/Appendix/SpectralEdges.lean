import Papers.SpectrallyFlatRegularGraphs.Appendix.ScaleGap
import Papers.SpectrallyFlatRegularGraphs.Appendix.UniformRegular

/-! # Transferring the two quoted edge estimates to a uniform graph sample -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace RandomReg
open RMS
open scoped Matrix.Norms.L2Operator
variable {n d k : ℕ} {δ ε : ℝ}

def concentrated (δ : ℝ) (G : Regular n d) :=
  |radius G.graph d - 2*scale n d| ≤ δ*scale n d

def affordable (δ : ℝ) (G : Regular n d) :=
  |radius G.graph d - 2*scale n d| ≤ δ*scale n d + 1

def eigen (G : Regular n d) (a : ℝ) :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧ (∑ i, v i) = 0 ∧ G.graph.adjMatrix ℝ *ᵥ v = a • v

/-- A two-sided enclosure after adding the shift d/n to the spectral edges. -/
def edges (δ : ℝ) (G : Regular n d) : Prop :=
  ∃ a b, eigen G a ∧ eigen G b ∧ (∀ x, eigen G x → b ≤ x ∧ x ≤ a) ∧
    |a+density n d-2*scale n d| ≤ δ*scale n d ∧
    |b+density n d+2*scale n d| ≤ δ*scale n d

def fail (n d : ℕ) (δ : ℝ) :=
  probability fun G : Regular n d => ¬ affordable δ G

def deviation (n d : ℕ) (ε : ℝ) :=
  probability fun G : Regular n d => ε < |ratio G-2|

theorem edge_bound (h : d<n) (hd : 0<δ) (G : Regular n d) (hG : edges δ G) :
    affordable δ G := by
  letI : NeZero n := ⟨by omega⟩
  obtain ⟨a,b,ha,_,hf,h₁,h₂⟩ := hG
  have hs : 0 ≤ scale n d := Real.sqrt_nonneg _
  have hm : 0 ≤ density n d := by unfold density; positivity
  have hu : density n d ≤ 1 :=
    (div_le_one (show (0:ℝ)<n by exact_mod_cast (show 0<n by omega))).mpr (by exact_mod_cast h.le)
  rw [abs_le] at h₁ h₂
  have ht : radius G.graph d ≤ 2*scale n d + δ*scale n d + 1 := by
    apply (radius_le_iff G.regular (by positivity)).mpr
    intro x v hv hz he
    have hx := hf x ⟨v,hv,hz,he⟩
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨v,hv,hz,he⟩ := ha
  have hc : |a| ≤ radius G.graph d := (radius_le_iff G.regular (norm_nonneg _)).mp le_rfl a v hv hz he
  rw [affordable,abs_le]
  constructor <;> linarith [le_abs_self a]

lemma one_side (h : d<n) (hn : 1<n) (hp : 0<δ) (hl : δ≤1) (ht : 2*δ ≤ ε)
    (hr : 16 ≤ ε * value n d)
    (G : Regular n d) (H : Regular n (small n d))
    (hb : |radius G.graph d - radius H.graph (small n d)| ≤ 1)
    (ha : affordable δ H) : |ratio G-2| ≤ ε := by
  have hd : d ≠ 0 := by intro he; norm_num [he,value] at hr
  have hv := pos h (Nat.pos_of_ne_zero hd)
  have hu := compare hn h
  unfold affordable at ha
  rw [abs_le] at hu hb ha
  have ht' := mul_le_mul_of_nonneg_right ht hv.le
  have hl' := mul_le_mul_of_nonneg_left hu.1 hp.le
  rw [ratio,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hv]; linarith
  rw [sub_le_iff_le_add,div_le_iff₀ hv]; linarith

theorem reduce (h : d<n) (hn : 1<n) (hp : 0<δ) (hl : δ≤1) (ht : 2*δ ≤ ε)
    (hr : 16 ≤ ε * value n d) : deviation n d ε ≤ fail n (small n d) δ := by
  obtain ⟨e,he⟩ : ∃ e : Regular n d ≃ Regular n (small n d),
      ∀ G, |radius G.graph d - radius (e G).graph (small n d)| ≤ 1 := by
    suffices ∀ k, k=d ∨ k=n-1-d → ∃ e : Regular n d ≃ Regular n k,
        ∀ G, |radius G.graph d - radius (e G).graph k| ≤ 1 from
      this _ (min_choice _ _)
    rintro k (rfl|hk)
    · exact ⟨Equiv.refl _,fun G => by change |radius G.graph k-radius G.graph k| ≤ 1; simp⟩
    exact ⟨flipEquiv h hk,fun G => flip_error G h hk⟩
  exact preserve e fun G hf ha => hf.not_ge (one_side h hn hp hl ht hr G (e G) (he G) ha)

end RandomReg

end FlatGraphs.Appendix
