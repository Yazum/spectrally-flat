import Papers.SpectrallyFlatRegularGraphs.Revised.Consequences

/-! ## The application after Corollary 3 with an upper bound on the number of edges -/
noncomputable section
namespace FlatGraphs.Revised
open Finset Filter Topology

variable {c ε : ℝ} {n d : ℕ}

/-- Choose the largest admissible degree at most c n. Two consecutive
admissible degrees have gap at most two, even when n is odd. -/
theorem largest_under (hc : 0 < c) (hu : c ≤ 1/2) (hn : 0 < n) :
    ∃ d : ℕ, d < n ∧ Even (n*d) ∧ (d:ℝ) ≤ c*n ∧ c*n < (d:ℝ)+2 ∧
      ∀ j : ℕ, j < n → Even (n*j) → (j:ℝ) ≤ c*n → j ≤ d := by
  let s := (range n).filter (fun j => Even (n*j) ∧ (j:ℝ) ≤ c*n)
  have h₀ : 0 ∈ s := mem_filter.mpr
    ⟨mem_range.mpr hn,by simp,by simp [mul_nonneg hc.le (Nat.cast_nonneg n)]⟩
  obtain ⟨d,hd,hmax⟩ := exists_max_image s id ⟨0,h₀⟩
  obtain ⟨hr,he,hl⟩ := mem_filter.mp hd
  refine ⟨d,mem_range.mp hr,he,hl,?_,fun j hj hk ht =>
    hmax j (mem_filter.mpr ⟨mem_range.mpr hj,hk,ht⟩)⟩
  by_contra! h
  have hcn : c*n < (n:ℝ) := mul_lt_of_lt_one_left (by positivity) (by linarith)
  have hi : d+2 < n := by exact_mod_cast h.trans_lt hcn
  have hz : d+2 ≤ d := hmax (d+2) (mem_filter.mpr
    ⟨mem_range.mpr hi,by rw [mul_add]; exact he.add (even_two.mul_left _),by simpa using h⟩)
  omega

lemma budget_scale (hn : 0 < n) (hc : 0 < c) (hu : c ≤ 1/2) (ha : 0 < ε) (hb : ε ≤ 1/2)
    (hd : density n d ≤ c) (hl : (1-ε)*c ≤ density n d) :
    (1-ε)*(n:ℝ)^((3:ℝ)/2)*Real.sqrt (c*(1-c)) ≤ n*scale n d := by
  have hp : 0 ≤ 1-ε := by linarith
  have hq : 0 ≤ 1-c := by linarith
  have hx : (1-ε)^2*c ≤ density n d :=
    le_trans (mul_le_mul_of_nonneg_right (by nlinarith : (1-ε)^2 ≤ 1-ε) hc.le) hl
  have hz := Real.sqrt_le_sqrt (mul_le_mul hx (sub_le_sub_left hd 1) hq
    ((mul_nonneg hp hc.le).trans hl))
  rw [mul_assoc,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp] at hz
  have hr : (n:ℝ)^((3:ℝ)/2) = n*Real.sqrt n := by
    rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num,Real.rpow_add (by positivity),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hr,scale_factor]
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left hz (show 0 ≤ (n:ℝ)*Real.sqrt n by positivity)

/-- The regular-energy consequence in the paragraph immediately following
Corollary 3. The bound holds on the same graph before any nonregular edits. -/
theorem energy_under_budget (hc : 0 < c) (hu : c ≤ 1/2) (heps : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ (d : ℕ) (hd : d < n) (he : Even (n*d)),
      (d:ℝ) ≤ c*n ∧ (∀ j : ℕ, j < n → Even (n*j) → (j:ℝ) ≤ c*n → j ≤ d) ∧
      ∀ f, ((regular f hd he).graph.edgeFinset.card:ℝ) ≤ c*n^2/2 ∧
        (1-ε)*(n:ℝ)^((3:ℝ)/2)*Real.sqrt (c*(1-c)) ≤ graphEnergy (regular f hd he).graph := by
  let a := min (ε/2) (1/2)
  have ha : 0 < a := lt_min (half_pos heps) (by norm_num)
  have hb : a ≤ 1/2 := min_le_right _ _
  obtain ⟨K,_,hK⟩ := (corollary3 (half_pos hc)).regularEnergy
  have ht := (goes.comp tendsto_natCast_atTop_atTop).const_mul K
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds ha),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2/(a*c)))] with n hn hl hw
  obtain ⟨d,hd,he,hi,hj,hmax⟩ := largest_under hc hu hn
  have hp : (0:ℝ) < n := by positivity
  have hd' : density n d ≤ c := (div_le_iff₀ hp).mpr hi
  have hx : (1-a)*c ≤ density n d := by
    have h : 2 ≤ a*c*n := (div_le_iff₀' (mul_pos ha hc)).mp hw
    apply (le_div_iff₀ hp).mpr
    linarith only [h,hj]
  have hband : compact (c/2) n d := ⟨by nlinarith,by linarith⟩
  have hs := Window.positive hd (compact_pos (half_pos hc) hband)
  refine ⟨d,hd,he,hi,hmax,fun f => ⟨?_,?_⟩⟩
  · have hsum := (regular f hd he).graph.sum_degrees_eq_twice_card_edges
    simp only [(regular f hd he).regular _,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hsum
    have hcast : (n:ℝ)*d = 2*(regular f hd he).graph.edgeFinset.card := by exact_mod_cast hsum
    linarith only [hcast,mul_le_mul_of_nonneg_left hi hp.le]
  · have hr := (abs_le.mp ((hK n d hd he hband).1 f)).1
    have hq : 1-a ≤ (regular f hd he).energyRatio := by
      change K*decay n < a at hl
      linarith only [hl,hr]
    have hv : 1-ε ≤ (1-a)*(1-a) := by nlinarith [show a ≤ ε/2 from min_le_left _ _]
    apply le_trans _ ((le_div_iff₀ (by positivity : 0 < (n:ℝ)*scale n d)).mp hq)
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (budget_scale hn hc hu ha hb hd' hx) (show 0 ≤ 1-a by linarith))
    rw [← mul_assoc,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hv (by positivity))
      (Real.sqrt_nonneg _)

end FlatGraphs.Revised
end
