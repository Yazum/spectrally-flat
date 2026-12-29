import Papers.SpectrallyFlatRegularGraphs.Appendix.Maximum

/-! # Balanced blocks with degree parity and both possible sizes -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Parts

def unitSize (d : ℕ) : ℕ := if Even d then 1 else 2

def small (n d b : ℕ) := (n / unitSize d / b) * unitSize d
def large (n d b : ℕ) := small n d b + unitSize d
def high (n d b : ℕ) := (n / unitSize d) % b
def low (n d b : ℕ) := b - high n d b

variable {n d b : ℕ}

lemma unit_range (d : ℕ) : 1 ≤ unitSize d ∧ unitSize d ≤ 2 := by
  unfold unitSize; split <;> decide

lemma unit_dvd (he : Even (n*d)) : unitSize d ∣ n := by
  unfold unitSize
  split
  · exact one_dvd _
  next hh => exact ((Nat.even_mul.mp he).resolve_right hh).two_dvd

lemma parity (n d b : ℕ) : Even (small n d b * d) ∧ Even (large n d b * d) := by
  have hp : Even (unitSize d * d) := by
    unfold unitSize
    split
    next h => simpa using h
    exact Nat.even_mul.mpr (Or.inl (by decide))
  have h : Even (small n d b * d) := by
    rw [small,mul_assoc]; exact hp.mul_left _
  exact ⟨h,by rw [large,add_mul]; exact h.add hp⟩

lemma count (n d : ℕ) (hb : 0 < b) : low n d b + high n d b = b := by
  have hh : high n d b < b := Nat.mod_lt _ hb
  exact Nat.sub_add_cancel hh.le

theorem fill (he : Even (n*d)) (hb : 0 < b) :
    low n d b * small n d b + high n d b * large n d b = n := by
  rw [large,mul_add,← add_assoc,← add_mul,count n d hb,small,← mul_assoc,← add_mul,
    high,add_comm (b*_),Nat.mod_add_div,Nat.div_mul_cancel (unit_dvd he)]

theorem close (he : Even (n*d)) (hb : 0 < b) {x : ℕ}
    (hx : x = small n d b ∨ x = large n d b) :
    b*x ≤ n+2*b ∧ n ≤ b*x+2*b := by
  have hf := fill he hb
  have hc := count n d hb
  have heq : b*small n d b + high n d b * unitSize d = n := by
    rw [large,mul_add,← add_assoc,← add_mul,hc] at hf
    exact hf
  have hu := Nat.mul_le_mul (show high n d b ≤ b by omega) (unit_range d).2
  have hv := Nat.mul_le_mul_left b (unit_range d).2
  rw [mul_comm b 2] at hu hv
  rcases hx with rfl|rfl
  · omega
  rw [large,mul_add]; omega

/-- The extra constant modes have extremal radius but bounded total cost. -/
theorem block_witness (he : Even (n*d)) (hb : 2 ≤ b) (hd : 0 < d)
    (hs : d < small n d b) :
    ∃ H : Regular n d,
      graphEnergy H.graph = low n d b * M (small n d b) d + high n d b * M (large n d b) d ∧
      (b:ℝ)-1 ≤ ∑ i, atDegree d (eig H.graph d i) ∧ radius H.graph d = d ∧
      (b-1)*d ≤ n := by
  have hb' : 0 < b := by omega
  have hl : d < large n d b := hs.trans_le (Nat.le_add_right _ _)
  obtain ⟨F,hF⟩ := attained hs (parity n d b).1
  obtain ⟨G,hG⟩ := attained hl (parity n d b).2
  obtain ⟨H,hH⟩ := two_sizes F G (fill he hb')
  have hc := count n d hb'
  have hm : (b:ℝ) ≤ spec H (atDegree d) := by
    rw [hH]
    have ht : (low n d b : ℝ) + high n d b = b := by exact_mod_cast hc
    linarith only [ht,mul_le_mul_of_nonneg_left (main_copy F (by omega))
      (Nat.cast_nonneg (α:=ℝ) (low n d b)),mul_le_mul_of_nonneg_left (main_copy G (by omega))
      (Nat.cast_nonneg (α:=ℝ) (high n d b))]
  have hn : b*d ≤ n := by
    have u := Nat.mul_le_mul_left (low n d b) hs.le
    have v := Nat.mul_le_mul_left (high n d b) hl.le
    rw [← hc,add_mul]
    exact (Nat.add_le_add u v).trans_eq (fill he hb')
  obtain ⟨ha,hr⟩ := extra_copies H ((Nat.mul_pos hb' hd).trans_le hn) hd hb hm
  refine ⟨H,?_,ha,hr,(Nat.mul_le_mul_right d (Nat.sub_le _ _)).trans hn⟩
  rw [hF,hG]
  exact hH (abs ·)

end Parts

end FlatGraphs.Appendix
