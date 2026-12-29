import Papers.SpectrallyFlatRegularGraphs.Appendix.RmsScale
import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Modes

/-! # The actual number of nonconstant eigenvalues outside the RMS band -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace RMS
open Filter Topology Revised.Modes
variable {n d : ℕ} {ε : ℝ}

def missed (G : Regular n d) (ε : ℝ) : ℝ :=
  (∑ i, flag (value n d) ε (actual G i)) - flag (value n d) ε d

lemma deficit {s t r x : ℝ} (hs : 0<s) (he : 0<ε) (h : 1≤t)
    (ht : t ≤ 1+ε) (hr : r = t*s) (hx : |x| ≤ r) :
    min ε 1 * s^2 * flag s ε x ≤ r^2 - |x|^2 := by
  rw [flag]
  split
  next hw =>
    rw [mul_one]
    have hl := hw.resolve_right (not_lt.mpr (hx.trans (hr.le.trans
      (mul_le_mul_of_nonneg_right ht hs.le))))
    have hy : 0<1-ε := pos_of_mul_pos_left ((abs_nonneg _).trans_lt hl) hs.le
    have hh := pow_le_pow_left₀ (abs_nonneg _) hl.le 2
    have hi : s ≤ r := by rw [hr]; exact le_mul_of_one_le_left hs.le h
    rw [mul_pow] at hh
    have hj : min ε 1 + (1-ε)^2 ≤ 1 := by nlinarith [min_le_left ε 1]
    linarith only [hh,mul_le_mul_of_nonneg_right hj (sq_nonneg s),pow_le_pow_left₀ hs.le hi 2]
  rw [mul_zero]; exact sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) hx 2)

lemma missed_bound (G : Regular n d) (hd : d<n) (hp : 0<d) (he : 0<ε)
    (hu : ratio G ≤ 1+ε) :
    0 ≤ missed G ε/n ∧ missed G ε/n ≤ (ratio G ^ 2 - 1) / min ε 1 := by
  letI : NeZero n := ⟨by omega⟩
  have hn : 1 < n := by omega
  have hs := pos hd hp
  have hl : 1 ≤ ratio G := (one_le_div hs).mpr (lower G hn)
  have hr : radius G.graph d = ratio G * value n d := (div_mul_cancel₀ _ hs.ne').symm
  obtain ⟨i,hi⟩ := eig_zero G.regular
  have ht : missed G ε = ∑ j ∈ univ.erase i, flag (value n d) ε (eig G.graph d j) := by
    rw [missed,sum_erase_eq_sub (mem_univ i),hi]
    linarith only [remove_one G (flag (value n d) ε)]
  have ha := sum_le_sum (s:=univ.erase i) fun j _ => deficit hs he hl hu hr (eig_bound G.graph d j)
  rw [← mul_sum,← ht,sum_sub_distrib,(sums G hn hi).1,sum_const,card_erase_of_mem (mem_univ i),
    card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub hn.le,Nat.cast_one,hr,mul_pow] at ha
  constructor
  · rw [ht]
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact sum_nonneg fun _ _ => by unfold flag; split <;> simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
  linarith only [ha,mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hl (n:=2))) (sq_nonneg (value n d))]

theorem concentration {N D : ℕ → ℕ} (G : ∀ i, Regular (N i) (D i))
    (hn : Tendsto N atTop atTop) (hd : ∀ᶠ i in atTop, 0 < D i)
    (h : Tendsto (fun i => ratio (G i)) atTop (𝓝 1)) (he : 0 < ε) :
    Tendsto (fun i => missed (G i) ε/N i) atTop (𝓝 0) := by
  have hu := ((h.pow 2).sub_const 1).div_const (min ε 1)
  rw [one_pow,sub_self,zero_div] at hu
  have hl := (hn.eventually (eventually_gt_atTop 0)).and
    (hd.and (h.eventually_lt_const (show 1<1+ε by linarith)))
  have hw := hl.mono fun i hi => missed_bound (G i) (regular_lt (G i) hi.1) hi.2.1 he hi.2.2.le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (hw.mono fun _ hi => hi.1) (hw.mono fun _ hi => hi.2)

end RMS

end FlatGraphs.Appendix
