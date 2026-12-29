import Papers.SpectrallyFlatRegularGraphs.Appendix.Budget
import Papers.SpectrallyFlatRegularGraphs.Appendix.Balance
import Papers.SpectrallyFlatRegularGraphs.Appendix.CopyTail

/-! # Normalizations and exact transfer to the complement -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

open Filter Topology Budget
variable {n d : ℕ} {N D : ℕ → ℕ} {c : ℝ}

def Valid (n d : ℕ) : Prop := d < n ∧ Even (n*d)

def normalized (n d : ℕ) := M n d / size n
def perRoot (n d : ℕ) := M n d / (n*Real.sqrt d)
def relative (n d : ℕ) := M n d / benchmark n d

lemma Valid.comp (h : Valid n d) : Valid n (n-1-d) :=
  ⟨by have := h.1; omega,complement_valid h.1 h.2⟩

lemma Valid.band (h : Valid n d) : 0 ≤ density n d ∧ density n d < 1 := by
  have hn := Nat.zero_lt_of_lt h.1
  exact ⟨by unfold density; positivity,
    (div_lt_one (by positivity : (0:ℝ)<n)).mpr (by exact_mod_cast h.1)⟩

lemma benchmark_eq (h : d < n) : benchmark n d = (n:ℝ)*scale n d := by
  have ht := scale_sq h
  have hs : 0 ≤ scale n d := Real.sqrt_nonneg _
  have he : (n:ℝ)*d*(n-d) = (n*scale n d)^2 := by
    linarith only [congrArg (fun z : ℝ => (n:ℝ)*z) ht]
  rw [benchmark,he,Real.sqrt_sq (by positivity)]

lemma benchmark_root (h : d < n) :
    benchmark n d = n*Real.sqrt d*Real.sqrt (1-density n d) := by
  have hn := Nat.zero_lt_of_lt h
  rw [benchmark_eq h,scale,show (n:ℝ) * density n d = d from mul_div_cancel₀ _ (by positivity : (n:ℝ)≠0),
    Real.sqrt_mul (Nat.cast_nonneg _),mul_assoc]

lemma normalized_le (h : Valid n d) : normalized n d ≤ curve (density n d)+1/Real.sqrt n := by
  have hn := Nat.zero_lt_of_lt h.1
  have hp := size_pos hn
  have hu := max_coarse h.1 h.2
  rw [mass_scale] at hu
  rw [normalized,div_le_iff₀ hp,add_mul]
  rw [show 1/Real.sqrt n * size n = n by unfold size; field_simp]
  linarith

lemma relative_dense (h : Valid n d) :
    relative n d = normalized n d / curve (density n d) := by
  rw [relative,benchmark_eq h.1,mass_scale,normalized,div_div]

lemma relative_sparse (h : Valid n d) :
    relative n d = perRoot n d / Real.sqrt (1-density n d) := by
  rw [relative,benchmark_root h.1,perRoot,div_div]

lemma perRoot_sparse (h : Valid n d) (hd : 0 < d) :
    perRoot n d = normalized n d / Real.sqrt (density n d) := by
  have hn := Nat.zero_lt_of_lt h.1
  rw [perRoot,normalized,size,density,Real.sqrt_div (by positivity)]
  field_simp

lemma perRoot_le (h : Valid n d) (hd : 0 < d) :
    perRoot n d ≤ Real.sqrt (1-density n d) + 1/Real.sqrt d := by
  have hn := Nat.zero_lt_of_lt h.1
  have hu := max_coarse h.1 h.2
  rw [← benchmark_eq h.1,benchmark_root h.1] at hu
  rw [perRoot,div_le_iff₀ (by positivity),add_mul]
  rw [show 1/Real.sqrt d * ((n:ℝ)*Real.sqrt d) = n by field_simp]
  linarith

lemma normalized_compl (h : Valid n d) :
    normalized n (n-1-d) - 2/Real.sqrt n ≤ normalized n d := by
  have hn := Nat.zero_lt_of_lt h.1
  have hh : 2/Real.sqrt n = (2*n)/size n := by unfold size;field_simp
  rw [hh,normalized,normalized,← sub_div]
  apply div_le_div_of_nonneg_right _ (size_pos hn).le
  linarith only [complement_lower h.1 h.2]

lemma comp_density (hn : Tendsto N atTop atTop)
    (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hd : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 c)) :
    Tendsto (fun i => density (N i) (N i-1-D i)) atTop (𝓝 (1-c)) := by
  have hu : Tendsto (fun i => 1/(N i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have ht := ((tendsto_const_nhds (x:=(1:ℝ))).sub hu).sub hd
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [h] with i hi
  have he := hi.1
  have hn' : 1 ≤ N i := by omega
  unfold density
  rw [Nat.cast_sub (show D i ≤ N i-1 by omega),Nat.cast_sub hn',Nat.cast_one]
  field_simp

lemma curve_limit (hd : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 c)) :
    Tendsto (fun i => curve (density (N i) (D i))) atTop (𝓝 (curve c)) :=
  (hd.mul (tendsto_const_nhds.sub hd)).sqrt

end FlatGraphs.Appendix
