import Papers.SpectrallyFlatRegularGraphs.Appendix.SparseEnergy

/-! # The copy-and-tail argument for the prescribed-degree examples -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Blocks
open Filter Topology
variable {n d v : ℕ}

def yieldRoot (G : Regular n d) := graphEnergy G.graph / (n*Real.sqrt d)

/-- The witness has the whole block spectrum, including the tail circulant.
No assumption on how the input block is constructed enters this operation. -/
def Repeated (F : Regular v d) (G : Regular n d) (m : ℕ) :=
  ∃ (h : d < m) (he : Even (m*d)),
    let k := (n-d-1)/v
    k*v + m = n ∧ m ≤ d+v ∧ ∀ f : ℝ → ℝ,
      spec G f = k*spec F f + spec (Oracle.fallback h he).asRegular f

lemma fill (F : Regular v d) (hv : 0<v) (h : Valid n d) :
    ∃ (G : Regular n d) (m : ℕ), Repeated F G m := by
  obtain ⟨k,m,rfl,heq,hm,hu,he⟩ := split_tail h.1 h.2 hv (regular_even F)
  obtain ⟨F',hF⟩ := copies F ((n-d-1)/v)
  obtain ⟨G,hG⟩ := union_spec F' (Oracle.fallback hm he).asRegular heq
  exact ⟨G,m,hm,he,heq,hu,fun f => by rw [hG,hF]⟩

lemma carry {F : Regular v d} {G : Regular n d} {m : ℕ} (h : Repeated F G m)
    (hn : 0<n) (hv : 0<v) (hd : 0<d) :
    m ≤ d+v ∧ (1-(m:ℝ)/n) * yieldRoot F ≤ yieldRoot G := by
  obtain ⟨hm,he,ht,hu,hs⟩ := h
  let k := (n-d-1)/v
  have ha : (k:ℝ)*v+m = n := by exact_mod_cast ht
  have hh : (1-(m:ℝ)/n) * yieldRoot F = k*graphEnergy F.graph / (n*Real.sqrt d) := by
    rw [show 1-(m:ℝ)/n = (k:ℝ)*v/n by field_simp; linarith]
    unfold yieldRoot
    field_simp
  refine ⟨hu,?_⟩
  rw [hh,yieldRoot]
  apply div_le_div_of_nonneg_right _ (by positivity)
  change k*spec F (abs ·) ≤ spec G (abs ·)
  rw [hs]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

variable {N D V : ℕ → ℕ}

lemma small_ratio (hd : Tendsto D atTop atTop)
    (hs : Tendsto (fun i => (D i:ℝ)/Real.sqrt (N i)) atTop (𝓝 0)) :
    Tendsto (fun i => density (N i) (D i)) atTop (𝓝 0) ∧
    Tendsto (fun i => beta (N i) (D i)) atTop (𝓝 0) := by
  have h := hs.pow 2
  rw [zero_pow (by decide : (2:ℕ)≠0)] at h
  have hb : Tendsto (fun i => beta (N i) (D i)) atTop (𝓝 0) := by
    apply h.congr'
    filter_upwards with i
    rw [div_pow,Real.sq_sqrt (by positivity)]; rfl
  refine ⟨?_,hb⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
  · filter_upwards with i; unfold density; positivity
  filter_upwards [hd.eventually (eventually_ge_atTop 1)] with i hi
  exact div_le_div_of_nonneg_right (by exact_mod_cast (show D i ≤ D i ^ 2 by nlinarith))
    (Nat.cast_nonneg _)

theorem transfer (h : ∀ i, Valid (N i) (D i)) (hd : Tendsto D atTop atTop)
    (hs : Tendsto (fun i => (D i:ℝ)/Real.sqrt (N i)) atTop (𝓝 0))
    (hv : ∀ i, 0<V i) (ht : Tendsto (fun i => (V i:ℝ)/N i) atTop (𝓝 0))
    (F : ∀ i, Regular (V i) (D i)) (hf : Tendsto (fun i => yieldRoot (F i)) atTop (𝓝 1)) :
    ∃ (G : ∀ i, Regular (N i) (D i)) (m : ℕ → ℕ),
      (∀ i, Repeated (F i) (G i) (m i)) ∧
      Tendsto (fun i => (m i:ℝ)/N i) atTop (𝓝 0) ∧
      Tendsto (fun i => yieldRoot (G i)) atTop (𝓝 1) := by
  choose G m hw using fun i => fill (F i) (hv i) (h i)
  have hb := (small_ratio hd hs).1
  have ha := hd.eventually (eventually_gt_atTop 0)
  have he := hb.add ht
  rw [add_zero] at he
  have hm : Tendsto (fun i => (m i:ℝ)/N i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    · filter_upwards with i; positivity
    filter_upwards [ha] with i hi
    have hj := (carry (hw i) (hi.trans (h i).1) (hv i) hi).1
    change _ ≤ (D i:ℝ)/N i + (V i:ℝ)/N i
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hj) (Nat.cast_nonneg _)
  refine ⟨G,m,hw,hm,?_⟩
  have hl := ((tendsto_const_nhds (x:=(1:ℝ))).sub hm).mul hf
  have hu := (tendsto_const_nhds (x:=(1:ℝ)) |>.sub hb).sqrt.add (Budget.inv_sqrt.comp hd)
  rw [sub_zero,one_mul] at hl
  rw [sub_zero,Real.sqrt_one,add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [ha] with i hi
    exact (carry (hw i) (hi.trans (h i).1) (hv i) hi).2
  filter_upwards [ha] with i hi
  exact (div_le_div_of_nonneg_right (le_max (G i)) (by positivity)).trans (perRoot_le (h i) hi)
end Blocks

end FlatGraphs.Appendix
