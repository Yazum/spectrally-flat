import Papers.SpectrallyFlatRegularGraphs.Appendix.SparseEnergy

/-! # Complementation when the missing degree also diverges -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

open Filter Topology Budget
variable {n d : ℕ} {N D : ℕ → ℕ}

lemma bench_pos (h : d<n) (hd : 0 < d) : 0 < benchmark n d := by
  have := Nat.zero_lt_of_lt h
  have he : (d:ℝ) < n := by exact_mod_cast h
  exact Real.sqrt_pos.mpr (by have := sub_pos.mpr he; positivity)

lemma principal_bound (h : d<n) (hd : 0 < d) :
    (d:ℝ)/benchmark n d ≤ 1/Real.sqrt (n-d:ℕ) := by
  have ha : (d:ℝ) < n := by exact_mod_cast h
  have hx : 0 < n-d := Nat.sub_pos_of_lt h
  rw [div_le_div_iff₀ (bench_pos h hd) (by positivity),one_mul]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (by positivity),Nat.cast_sub h.le]
  rw [sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha.le (Nat.cast_nonneg _))
    (sub_nonneg.mpr ha.le)

lemma relative_upper (h : Valid n d) (hd : 0 < d) :
    relative n d ≤ 1+1/Real.sqrt (n-d:ℕ) := by
  have hl : (d:ℝ) < n := by exact_mod_cast h.1
  have hi : M n d ≤ (d:ℝ)+benchmark n d := by
    apply le_trans (max_upper h.1 h.2)
    exact add_le_add le_rfl (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (sub_nonneg.mpr hl.le)))
  have ht := div_le_div_of_nonneg_right hi (bench_pos h.1 hd).le
  rw [add_div,div_self (bench_pos h.1 hd).ne',add_comm] at ht
  exact ht.trans (add_le_add le_rfl (principal_bound h.1 hd))

lemma high_transfer (h : Valid n d) (hd : 0 < d) (hr : 0 < n-1-d) :
    let r := n-1-d
    (perRoot n r - 2/Real.sqrt r) / Real.sqrt (1+1/(r:ℝ)) ≤ relative n d := by
  intro r
  have hn := Nat.zero_lt_of_lt h.1
  have hr' : 0 < r := hr
  have he : Real.sqrt r * Real.sqrt (1+1/(r:ℝ)) = Real.sqrt ((r:ℝ)+1) := by
    rw [← Real.sqrt_mul (by positivity),mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
  have ha := complement_lower h.1 h.2
  have hb := benchmark_upper h.1
  have hh : perRoot n r - 2/Real.sqrt r = (M n r - 2*n)/(n*Real.sqrt r) := by
    rw [perRoot,sub_div]
    congr 1
    field_simp
  rw [hh,div_div,mul_assoc,he]
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity))
    (div_le_div_of_nonneg_left (max_nonneg h.1 h.2) (bench_pos h.1 hd) hb)
  unfold r
  linarith

lemma spare (ht : Tendsto (fun i => N i - D i) atTop atTop) :
    Tendsto (fun i => N i - 1 - D i) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [ht.eventually (eventually_ge_atTop (k+1))] with i hi
  omega

theorem near_top (h5 : Conjecture5) (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hd : Tendsto D atTop atTop) (ht : Tendsto (fun i => N i-D i) atTop atTop)
    (hp : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 1)) :
    Tendsto (fun i => relative (N i) (D i)) atTop (𝓝 1) := by
  have hn := tendsto_atTop_mono' _ (h.mono fun _ hi => hi.1.le) hd
  have he := comp_density hn h hp
  rw [sub_self] at he
  have hr := spare ht
  have hl := sparse_root h5 (h.mono fun _ hi => hi.comp) hr he
  have hw : Tendsto (fun i => 2/Real.sqrt (N i-1-D i:ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hr))
  have hj : Tendsto (fun i => 1/((N i-1-D i:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hr)
  have hu := (inv_sqrt.comp ht).const_add 1
  have hg := (hj.const_add 1).sqrt
  rw [add_zero] at hu
  rw [add_zero,Real.sqrt_one] at hg
  have hb := (hl.sub hw).div hg one_ne_zero
  rw [sub_zero,div_one] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hb hu
  · filter_upwards [h,hd.eventually (eventually_gt_atTop 0),
      hr.eventually (eventually_gt_atTop 0)] with i hi hi' hi''
    exact high_transfer hi hi' hi''
  filter_upwards [h,hd.eventually (eventually_gt_atTop 0)] with i hi hi'
  exact relative_upper hi hi'

end FlatGraphs.Appendix
