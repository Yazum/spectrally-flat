import Papers.SpectrallyFlatRegularGraphs.Appendix.PartSize
import Papers.SpectrallyFlatRegularGraphs.Appendix.Interior

/-! # The energy of the two-size union, uniformly over all blocks -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Parts
open Filter Topology Budget
variable {N D X : ℕ → ℕ} {c : ℝ}

def total (c : ℝ) (n d : ℕ) :=
  let b := blocks c n d
  (low n d b:ℝ)*M (small n d b) d + (high n d b:ℝ)*M (large n d b) d

def share (c : ℝ) (n d : ℕ) := total c n d / ((n:ℝ)*Real.sqrt d)

lemma between {n d : ℕ} (hd : 0 < d) (h : Valid n d) (hb : 0 < blocks c n d)
    (hs : d < small n d (blocks c n d)) :
    let b := blocks c n d
    let a := perRoot (small n d b) d
    let z := perRoot (large n d b) d
    min a z ≤ share c n d ∧ share c n d ≤ max a z := by
  intro b a z
  have hn := Nat.zero_lt_of_lt h.1
  have hl : d < large n d b := hs.trans_le (Nat.le_add_right _ _)
  let x := (small n d b:ℝ)*Real.sqrt d
  let y := (large n d b:ℝ)*Real.sqrt d
  let A := (low n d b:ℝ)*x
  let Z := (high n d b:ℝ)*y
  have hp : 0 < x := by unfold x; unfold b; have := hd.trans hs; positivity
  have hq : 0 < y := by unfold y; have := hd.trans hl; positivity
  have ha : 0 ≤ A := by unfold A; positivity
  have hz : 0 ≤ Z := by unfold Z; positivity
  have hw : A+Z = n*Real.sqrt d := by
    dsimp [A,Z,x,y]
    rw [← mul_assoc,← mul_assoc,← add_mul]
    congr 1
    exact_mod_cast fill h.2 hb
  have ht : total c n d = A*a + Z*z := by
    change (low n d b:ℝ)*M (small n d b) d + (high n d b:ℝ)*M (large n d b) d =
      (low n d b:ℝ)*x*(M (small n d b) d/x) + (high n d b:ℝ)*y*(M (large n d b) d/y)
    rw [mul_assoc, mul_div_cancel₀ _ hp.ne',mul_assoc,mul_div_cancel₀ _ hq.ne']
  rw [share,ht,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),← hw,
    mul_comm (min _ _),mul_comm (max _ _),add_mul,add_mul]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hz),
    add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hz)⟩

theorem uniform_parts (h5 : Conjecture5) (hc : 0 < c) (hu : c ≤ 1/2)
    (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hd : Tendsto D atTop atTop) (hp : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 0))
    (hx : ∀ i, X i = small (N i) (D i) (B c N D i) ∨ X i = large (N i) (D i) (B c N D i)) :
    Tendsto (fun i => perRoot (X i) (D i)) atTop (𝓝 (Real.sqrt (1-c))) := by
  have hv := (dense_parts hc hu h hd hp hx).mono (fun _ hi => hi.1)
  exact fixed_root h5 hc (by linarith) (tendsto_atTop_mono' _
    (hv.mono fun _ hi => hi.1.le) hd) hv (density_limit hc h hd hp hx)

/-- One limit for the energy of the prescribed union. Each of the two possible
orders works even if its multiplicity is zero along a subsequence. -/
theorem union_limit (h5 : Conjecture5) (hc : 0 < c) (hu : c ≤ 1/2)
    (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hd : Tendsto D atTop atTop) (hp : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 0)) :
    Tendsto (fun i => share c (N i) (D i)) atTop (𝓝 (Real.sqrt (1-c))) := by
  let x := fun i => small (N i) (D i) (B c N D i)
  let y := fun i => large (N i) (D i) (B c N D i)
  have ht := uniform_parts (X:=x) h5 hc hu h hd hp (fun _ => .inl rfl)
  have ht' := uniform_parts (X:=y) h5 hc hu h hd hp (fun _ => .inr rfl)
  have hl := ht.min ht'
  have hu' := ht.max ht'
  rw [min_self] at hl
  rw [max_self] at hu'
  have hs := dense_parts (X:=x) hc hu h hd hp (fun _ => .inl rfl)
  have hb := (many hc h hd hp).eventually (eventually_gt_atTop 0)
  have he := ((hd.eventually (eventually_gt_atTop 0)).and h).and (hb.and hs)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu'
    (he.mono fun _ hi => (between hi.1.1 hi.1.2 hi.2.1 hi.2.2.1.1).1)
    (he.mono fun _ hi => (between hi.1.1 hi.1.2 hi.2.1 hi.2.2.1.1).2)

theorem witness (hc : 0 < c) (hu : c ≤ 1/2)
    (h : ∀ᶠ i in atTop, Valid (N i) (D i))
    (hd : Tendsto D atTop atTop) (hp : Tendsto (fun i => density (N i) (D i)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∃ H : Regular (N i) (D i), graphEnergy H.graph = total c (N i) (D i) ∧
      (B c N D i:ℝ) - 1 ≤ ∑ j, atDegree (D i) (eig H.graph (D i) j) ∧
      radius H.graph (D i) = D i ∧ (B c N D i-1)*D i ≤ N i := by
  let x := fun i => small (N i) (D i) (B c N D i)
  have hs := dense_parts (X:=x) hc hu h hd hp (fun _ => .inl rfl)
  filter_upwards [h,hs,(many hc h hd hp).eventually (eventually_ge_atTop 2),
    hd.eventually (eventually_gt_atTop 0)] with i hi hi' hb hd'
  exact block_witness hi.2 hb hd' hi'.1.1

end Parts

end FlatGraphs.Appendix
