import Papers.SpectrallyFlatRegularGraphs.Revised.Energy.Traces

/-! # Dyadic degree selection and the asymmetric rounding interval in (A.4) -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

/-- q²/8 ≤ r < q²/2, with q a power of two. -/
lemma bracket {r : ℕ} (hr : 4 ≤ r) :
    ∃ b : ℕ, 2 ≤ b ∧ (2^b)^2 ≤ 8*r ∧ 2*r < (2^b)^2 := by
  have h : ∃ i : ℕ, 2*r < (2^i)^2 := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (2*r) (by decide : 1 < (2:ℕ))
    exact ⟨i,hi.trans_le (Nat.le_self_pow (by decide) _)⟩
  let b := Nat.find h
  have hh : 2*r < (2^b)^2 := Nat.find_spec h
  have hb : 2 ≤ b := by
    by_contra! he
    have hl : (2^b:ℕ) ≤ 2^1 := Nat.pow_le_pow_right (by decide) (show b ≤ 1 by omega)
    have hw := Nat.pow_le_pow_left hl 2
    norm_num at hw
    omega
  have hu := not_lt.mp (Nat.find_min h (show b-1 < b by omega))
  have he : (2:ℕ)^b = 2^(b-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  exact ⟨b,hb,by rw [he]; nlinarith,hh⟩

structure Rounding (r q s : ℕ) : Prop where
  size : q = 4 ∨ 8 ≤ q
  lower : q ≤ 8*s
  upper : 2*s ≤ q
  start : 0 < s
  minus : 8*(s*q) < 8*r+3*q
  plus : 8*r ≤ 8*(s*q)+5*q

theorem round_degree {r : ℕ} (hr : 4 ≤ r) : ∃ b s : ℕ, 2 ≤ b ∧ (2^b)^2 ≤ 8*r ∧ 2*r < (2^b)^2 ∧
      Rounding r (2^b) s := by
  obtain ⟨b,hb,hlo,hhi⟩ := bracket hr
  let q := 2^b
  have hq : q = 4 ∨ (8 ≤ q ∧ 8 ∣ q) := by
    rcases hb.eq_or_lt with h|h
    · left; simp [q,← h]
    right
    exact ⟨Nat.pow_le_pow_right (n:=2) (by decide) (show 3 ≤ b from h),
      pow_dvd_pow 2 (show 3 ≤ b from h)⟩
  have hq0 : 4 ≤ q := by omega
  let m := 8*r + 3*q - 1
  let s := m/(8*q)
  have ha := Nat.div_mul_le_self m (8*q)
  have hc := Nat.mod_add_div m (8*q)
  have ht := Nat.mod_lt m (show 0 < 8*q by omega)
  change s*(8*q) ≤ m at ha
  change _ + 8*q*s = m at hc
  have hm : 8*(s*q) < 8*r + 3*q := by
    rw [show 8*(s*q) = s*(8*q) by ring]
    exact ha.trans_lt (by unfold m; omega)
  have hp : 8*r ≤ 8*(s*q)+5*q := by
    have hl : 8*r+3*q ≤ m+1 := by unfold m; omega
    nlinarith
  have hu : 2*s ≤ q := by
    by_contra! he
    change 2*r < q^2 at hhi
    nlinarith [Nat.mul_le_mul_right q he]
  have hl : q ≤ 8*s := by
    change q^2 ≤ 8*r at hlo
    rcases hq with h|⟨_,u,hu'⟩
    · rw [h] at hp ⊢; omega
    by_contra! he
    have hv : s < u := by omega
    nlinarith [Nat.mul_le_mul_right q (show 8*s+8 ≤ q by omega)]
  exact ⟨b,s,hb,hlo,hhi,⟨by omega,hl,hu,by omega,hm,hp⟩⟩

/-- Convex endpoint check, with rational enclosing endpoints for the radicals. -/
lemma endpoint_bound {q x : ℝ} (hq : 4 ≤ q) (hx : 2 ≤ x^2) (hy : x^2 ≤ 8)
    (hx0 : 0 < x) (hc : 8 ≤ q ∨ x ≤ 2) :
    1/x + 3*x/16 + (5*x/8 - 1)/q ≤ 1 := by
  have h₁ : 7/5 ≤ x := by nlinarith
  have h₂ : x ≤ 17/6 := by nlinarith
  have hq0 : 0 < q := by linarith
  by_cases e : x ≤ 8/5
  · have he : (5*x/8-1)/q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hq0.le
    have hh : 1/x + 3*x/16 ≤ 1 := by
      field_simp
      nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr e)]
    linarith
  have hh : 0 ≤ 5*x/8-1 := by linarith
  rcases hc with h|h
  · apply le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left hh (by norm_num) h))
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge e)) (sub_nonneg.mpr h₂)]
  apply le_trans (add_le_add le_rfl (div_le_div_of_nonneg_left hh (by norm_num) hq))
  field_simp
  nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge e)) (sub_nonneg.mpr h)]

end FlatGraphs.Appendix
