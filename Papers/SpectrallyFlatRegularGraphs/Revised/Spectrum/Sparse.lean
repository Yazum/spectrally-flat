import Papers.SpectrallyFlatRegularGraphs.Revised.Arithmetic.Scale

/-! ## The integer condition for arbitrary mixtures of scales -/
noncomputable section
namespace FlatGraphs
open Filter Topology

lemma psi_continuous : Continuous psi := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro x y
  simpa [Real.dist_eq] using psi_lipschitz x y

theorem psi_vanishes_iff {x : ℝ} (hx : 0 < x) :
    psi x = 0 ↔ ∃ k : ℕ, 0 < k ∧ x = k := by
  rw [psi, mul_eq_zero, or_iff_left (sub_pos.mpr (Int.fract_lt_one x)).ne',
    Int.fract_eq_zero_iff]
  constructor
  · rintro ⟨z, rfl⟩
    have hz : 0 < z := by exact_mod_cast hx
    exact ⟨z.toNat, by omega, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hz.le]⟩
  · rintro ⟨k, _, rfl⟩
    exact ⟨k, by simp⟩

lemma penalty_at_infinity {x : ℕ → ℝ} (h : Tendsto x atTop atTop) :
    Tendsto (fun t => psi (x t) / x t) atTop (𝓝 0) := by
  have hh : Tendsto (fun t => 1 / x t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [h.eventually (eventually_ge_atTop 0)] with t ht
    exact div_nonneg (psi_nonneg _) ht
  · filter_upwards [h.eventually (eventually_ge_atTop 0)] with t ht
    exact div_le_div_of_nonneg_right
      ((psi_le_left _).trans (by linarith [Int.lt_floor_add_one (x t)])) ht

lemma penalty_limit {x : ℕ → ℝ} {a : ℝ} (h : Tendsto x atTop (𝓝 a))
    (hp : ∀ᶠ t in atTop, 0 < x t)
    (hz : Tendsto (fun t => psi (x t) / x t) atTop (𝓝 0)) :
    ∃ k : ℕ, 0 < k ∧ a = k := by
  have ha : 0 ≤ a := le_of_tendsto_of_tendsto tendsto_const_nhds h (hp.mono fun _ ht => ht.le)
  rcases ha.eq_or_lt with e | ha
  · subst a
    have e : (fun t => psi (x t) / x t) =ᶠ[atTop] (fun t => 1 - x t) := by
      filter_upwards [h.eventually (gt_mem_nhds zero_lt_one), hp] with t ht ht'
      have he : ⌊x t⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨ht'.le, ht⟩
      simp [psi, Int.fract, he, ht'.ne']
    have hn := tendsto_nhds_unique (hz.congr' e) ((tendsto_const_nhds (x := (1 : ℝ))).sub h)
    norm_num at hn
  · have he := tendsto_nhds_unique (hz.mul h) ((psi_continuous.tendsto a).comp h |>.congr'
      (show (psi ∘ x) =ᶠ[atTop] (fun t => psi (x t) / x t * x t) from
        hp.mono fun t ht => (div_mul_cancel₀ _ ht.ne').symm))
    exact (psi_vanishes_iff ha).mp (by simpa using he.symm)

theorem integer_criterion {x : ℕ → ℝ} (hp : ∀ᶠ t in atTop, 0 < x t) :
    Tendsto (fun t => psi (x t) / x t) atTop (𝓝 0) ↔
    ∀ (s : ℕ → ℕ), Tendsto s atTop atTop → ∀ a : ℝ, Tendsto (x ∘ s) atTop (𝓝 a) →
      ∃ k : ℕ, 0 < k ∧ a = k := by
  constructor
  · intro hz s hs a ha
    exact penalty_limit ha (hs.eventually hp) (hz.comp hs)
  · intro hc
    apply tendsto_of_subseq_tendsto
    intro s hs
    by_cases hu : Tendsto (x ∘ s) atTop atTop
    · exact ⟨id, penalty_at_infinity hu⟩
    simp only [tendsto_atTop] at hu
    push Not at hu
    obtain ⟨b, hb⟩ := hu
    have hf : ∃ᶠ i in atTop, (x ∘ s) i ∈ Set.Icc 0 b := by
      apply (hb.and_eventually (hs.eventually hp)).mono
      rintro i ⟨hi, hi'⟩
      exact ⟨hi'.le, hi.le⟩
    obtain ⟨a, _, m, hm, ha⟩ := isCompact_Icc.tendsto_subseq' hf
    obtain ⟨k, hk, rfl⟩ := hc (s ∘ m) (hs.comp hm.tendsto_atTop) a ha
    have hkp : 0 < (k : ℝ) := by positivity
    have he := (psi_vanishes_iff hkp).mpr ⟨k, hk, rfl⟩
    refine ⟨m, ?_⟩
    have hl := ((psi_continuous.tendsto _).comp ha).div ha hkp.ne'
    rw [he, zero_div] at hl
    exact hl

theorem sparse_integer_iff {n d : ℕ → ℕ} (hs : Sparse n d) :
    IntegerCondition n d ↔
      ∀ (s : ℕ → ℕ), Tendsto s atTop atTop → ∀ a : ℝ,
        Tendsto (fun t => beta (n (s t)) (d (s t))) atTop (𝓝 a) →
        ∃ k : ℕ, 0 < k ∧ a = k := by
  apply integer_criterion (x := fun i => beta (n i) (d i))
  filter_upwards [hs.order.eventually (eventually_gt_atTop 0),
    hs.degree.eventually (eventually_gt_atTop 0)] with t hn hd
  unfold beta
  positivity

theorem sparse_subsequence {n d : ℕ → ℕ} (hs : Sparse n d) (hc : IntegerCondition n d)
    (s : ℕ → ℕ) (hs' : Tendsto s atTop atTop) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      let x := fun i => beta (n (s (m i))) (d (s (m i)))
      Tendsto x atTop atTop ∨ ∃ k : ℕ, 0 < k ∧ Tendsto x atTop (𝓝 (k : ℝ)) := by
  let x := fun i => beta (n (s i)) (d (s i))
  by_cases hu : Tendsto x atTop atTop
  · exact ⟨id, strictMono_id, Or.inl hu⟩
  simp only [tendsto_atTop] at hu
  push Not at hu
  obtain ⟨b, hb⟩ := hu
  have hf : ∃ᶠ i in atTop, x i ∈ Set.Icc 0 b :=
    hb.mono fun i hi => ⟨by unfold x beta; positivity, hi.le⟩
  obtain ⟨a, _, m, hm, ha⟩ := isCompact_Icc.tendsto_subseq' hf
  obtain ⟨k, hk, rfl⟩ := (sparse_integer_iff hs).mp hc (s ∘ m)
    (hs'.comp hm.tendsto_atTop) a ha
  exact ⟨m, hm, Or.inr ⟨k, hk, ha⟩⟩

end FlatGraphs
end

/-! ## Uniform statements on mixed sparse sequences -/
noncomputable section
namespace FlatGraphs
open Filter Topology

def quotientScale (n d : ℕ) : ℝ := (n:ℝ)/d

variable {n d : ℕ → ℕ}

lemma Sparse.quotient (h : Sparse n d) :
    Tendsto (fun i => quotientScale (n i) (d i)) atTop atTop := by
  have hp : Tendsto (fun i => (d i:ℝ)/n i) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨h.density,?_⟩
    filter_upwards [h.degree.eventually (eventually_gt_atTop 0)] with i hd
    have hn := hd.trans (h.valid i).1
    exact show 0 < (d i:ℝ)/n i by positivity
  simpa [Function.comp_def,quotientScale] using tendsto_inv_nhdsGT_zero.comp hp

lemma Sparse.subseq (h : Sparse n d) {s : ℕ → ℕ} (hs : Tendsto s atTop atTop) :
    Sparse (n ∘ s) (d ∘ s) :=
  ⟨fun i => h.valid (s i),h.order.comp hs,h.degree.comp hs,h.density.comp hs⟩

end FlatGraphs
end

/-! ## Converting the two normalizations on sparse sequences -/
noncomputable section
namespace FlatGraphs
open Filter Topology

lemma scale_degree {n d : ℕ} (hn : 0 < n) :
    scale n d = Real.sqrt d * Real.sqrt (1-density n d) := by
  rw [scale,show (n:ℝ)*density n d = d by unfold density; field_simp,Real.sqrt_mul
    (Nat.cast_nonneg _)]

variable {n d : ℕ → ℕ}

lemma Sparse.room (hs : Sparse n d) (C : ℕ) :
    ∀ᶠ i in atTop, C * (d i+1) < n i := by
  filter_upwards [hs.degree.eventually (eventually_gt_atTop 0),
    hs.quotient.eventually (eventually_gt_atTop (2*(C:ℝ)))] with i hd hy
  have hl := (lt_div_iff₀ (show 0 < (d i:ℝ) by positivity)).mp hy
  have hl' : 2*C*d i < n i := by exact_mod_cast hl
  exact lt_of_le_of_lt (by nlinarith : C*(d i+1) ≤ 2*C*d i) hl'

lemma Sparse.scale_ratio (hs : Sparse n d) :
    Tendsto (fun i => scale (n i) (d i) / Real.sqrt (d i)) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := (1:ℝ))).sub hs.density).sqrt
  rw [sub_zero,Real.sqrt_one] at h
  apply h.congr'
  filter_upwards [hs.degree.eventually (eventually_gt_atTop 0)] with i hd
  rw [scale_degree (hd.trans (hs.valid i).1),mul_div_cancel_left₀ _
    (by positivity : Real.sqrt (d i) ≠ 0)]
  rfl

theorem Sparse.squeeze (hs : Sparse n d) (G : ∀ i, Regular (n i) (d i))
    {u : ℕ → ℝ} (hu : Tendsto (fun i => u i / Real.sqrt (d i)) atTop (𝓝 1))
    (h : ∀ᶠ i in atTop, radius (G i).graph (d i) ≤ u i) :
    Tendsto (fun i => (G i).normRatio) atTop (𝓝 1) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hs.scale_ratio hu
    (Eventually.of_forall fun i => div_le_div_of_nonneg_right ((G i).lower (hs.valid i).1)
      (Real.sqrt_nonneg _))
    (h.mono fun i hi => div_le_div_of_nonneg_right hi (Real.sqrt_nonneg _))

end FlatGraphs
end

/-! ## Control the one-sided error even for mixtures of integer clusters and escape -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Uniform Filter Topology

variable {x : ℝ}

lemma penalty_le_above (x : ℝ) : penalty x ≤ above x := by
  unfold penalty
  split
  · exact le_rfl
  exact min_le_left _ _

lemma penalty_le_below (hx : 1/2 ≤ x) : penalty x ≤ below x := by
  have hp : 0 < x := by linarith
  rw [penalty]
  split
  · next h =>
    have he : ⌈x⌉₊ = 1 := le_antisymm (Nat.ceil_le.mpr (by simpa using h.le))
      (Nat.ceil_pos.mpr hp)
    rw [above,below,he,Nat.floor_eq_zero.mpr h,Nat.cast_one,Nat.cast_zero,
      sub_zero,div_self hp.ne',Real.sqrt_one,div_le_iff₀ hp]
    linarith
  exact min_le_right _ _

lemma penalty_cube (hx : 1/2 ≤ x) :
    penalty x ^ 3 ≤ 2*(psi x / x) := by
  have hp : 0 < x := by linarith
  have he : x - ⌊x⌋₊ = Int.fract x := by
    rw [Int.fract,←Int.natCast_floor_eq_floor hp.le,Int.cast_natCast]
  have hq : penalty x ^ 2 ≤ Int.fract x / x := by
    apply (pow_le_pow_left₀ (nonnegative hp) (penalty_le_below hx) 2).trans
    rw [below,he,Real.sq_sqrt (div_nonneg (Int.fract_nonneg x) hp.le)]
  have hc : (⌈x⌉₊:ℝ) ≤ ⌊x⌋₊ + (1:ℝ) := by exact_mod_cast Nat.ceil_le_floor_add_one x
  have hu : penalty x ≤ (1 - Int.fract x) / x :=
    (penalty_le_above x).trans (div_le_div_of_nonneg_right (by linarith) hp.le)
  have hz := nonnegative hp
  rw [pow_succ]
  calc
    _ ≤ (Int.fract x / x)*((1-Int.fract x)/x) :=
      mul_le_mul hq hu hz (div_nonneg (Int.fract_nonneg x) hp.le)
    _ = (psi x / x)*(1/x) := by rw [psi]; ring
    _ ≤ (psi x / x)*2 := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hp).mpr (by linarith)) (div_nonneg (psi_nonneg x) hp.le)
    _ = _ := mul_comm _ _

theorem penalty_zero {u : ℕ → ℝ} (h : ∀ᶠ j in atTop, 1/2 ≤ u j)
    (hc : Tendsto (fun j => psi (u j) / u j) atTop (𝓝 0)) :
    Tendsto (fun j => penalty (u j)) atTop (𝓝 0) := by
  have hl := hc.const_mul 2
  rw [mul_zero] at hl
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [h,hl.eventually (gt_mem_nhds (pow_pos he 3))] with j hj hu
  have hp := nonnegative (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hj)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hp]
  exact lt_of_not_ge fun hh => ((penalty_cube hj).trans_lt hu).not_ge
    (pow_le_pow_left₀ he.le hh 3)

end FlatGraphs.OrbitPlane
end
