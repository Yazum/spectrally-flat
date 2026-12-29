import Papers.SpectrallyFlatRegularGraphs.Revised.Intervals.Lengths

/-! ## An integer arithmetic implementation of the two-prefix rule, including ties -/
noncomputable section
namespace FlatGraphs.Strips
open Finset

namespace Chain

namespace Carry
def residue (a D k : ℕ) := (k*a)%D
def step (a D k δ : ℕ) := (a+δ*residue a D k)/D
def hit (x u : ℕ) : ℕ := if x < u then 1 else 0
def val (a D k δ x : ℕ) : ℤ :=
  (step a D k δ : ℤ) + hit x (residue a D (δ*k+1)) - δ*hit x (residue a D k)
def err (a D k x : ℕ) : ℝ := (hit x (residue a D k) : ℝ) - (residue a D k:ℝ)/D

variable (a D k δ x : ℕ)

lemma cut_eq : residue a D (δ*k+1) = (a+δ*residue a D k)%D := by
  rw [residue,add_mul,one_mul,mul_assoc,add_comm]
  rw [residue,Nat.add_mod,Nat.add_mod a (δ * (k*a%D)), Nat.mul_mod_mod]

lemma advance : step a D k δ*D+residue a D (δ*k+1) = a+δ*residue a D k := by
  rw [cut_eq,step,mul_comm,Nat.div_add_mod]

lemma step_bounds (hd : 0 < D) : a/D ≤ step a D k δ ∧ step a D k δ ≤ a/D+δ := by
  refine ⟨Nat.div_le_div_right (Nat.le_add_right _ _),?_⟩
  have h : residue a D k < D := Nat.mod_lt _ hd
  apply Nat.le_of_lt_succ
  rw [step,Nat.div_lt_iff_lt_mul hd,Nat.succ_eq_add_one,add_right_comm _ δ 1,add_mul]
  exact Nat.add_lt_add_of_lt_of_le ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _))
    (Nat.mul_le_mul_left _ h.le)

lemma val_bounds (hd : 0 < D) (hδ : δ = 1 ∨ δ = 2) :
    (↑(a/D):ℤ)-1 ≤ val a D k δ x ∧ val a D k δ x ≤ (↑(a/D):ℤ)+2 := by
  have hz := step_bounds a D k δ hd
  have hu := advance a D k δ
  have hw := Nat.div_mul_le_self a D
  have ht := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (a/D))
  rw [Nat.succ_mul] at ht
  unfold val hit
  rcases hδ with rfl | rfl
  · split_ifs <;> omega
  · have lo (h : step a D k 2 = a/D) : residue a D k ≤ residue a D (2*k+1) := by
      rw [h] at hu
      omega
    have hi (h : step a D k 2 = a/D+2) : residue a D (2*k+1) ≤ residue a D k := by
      rw [h,add_mul] at hu
      have : residue a D k < D := Nat.mod_lt _ hd
      omega
    split_ifs <;> omega

lemma real_val (hd : 0 < D) :
    (val a D k δ x:ℝ) = (a:ℝ)/D + err a D (δ*k+1) x - δ*err a D k x := by
  have hp : (D:ℝ) ≠ 0 := by positivity
  have hh : (step a D k δ:ℝ)*D+residue a D (δ*k+1) = a+(δ:ℝ)*residue a D k :=
    by exact_mod_cast advance a D k δ
  unfold val err
  push_cast
  field_simp
  linarith only [hh]

lemma initial : err a D 0 x = 0 := by simp [err,hit,residue]

lemma bounded (hd : 0 < D) : |err a D k x| ≤ 1 := by
  have hf : (residue a D k:ℝ)/D ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast (Nat.mod_lt _ hd).le)
  have ht : 0 ≤ (residue a D k:ℝ)/D := by positivity
  unfold err hit
  split <;> simp only [Nat.cast_zero,Nat.cast_one] <;> exact abs_le.mpr ⟨by linarith,by linarith⟩

end Carry

end Chain

end FlatGraphs.Strips
end

/-! ## Exactly the prescribed number of points at every index -/
noncomputable section
namespace FlatGraphs.Strips
open Finset

namespace Chain

namespace Carry
variable (a D k δ : ℕ)

lemma err_sum (hd : 0 < D) : ∑ x ∈ range D, err a D k x = 0 := by
  have ht : (range D).filter (fun x => x < residue a D k) = range (residue a D k) := by
    ext x
    have h : residue a D k < D := Nat.mod_lt _ hd
    simp only [mem_filter,mem_range]
    omega
  unfold err hit
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_sub_distrib,← sum_filter,ht,sum_const,
    card_range,nsmul_eq_mul,mul_one,mul_div_cancel₀ _ (by positivity : (D:ℝ) ≠ 0),sub_self]

lemma val_sum (hd : 0 < D) : ∑ x ∈ range D, val a D k δ x = (a:ℤ) := by
  have hh : ∑ x ∈ range D, (val a D k δ x:ℝ) = (a:ℝ) := by
    simp_rw [real_val a D k δ _ hd]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,err_sum _ _ _ hd,err_sum _ _ _ hd,
      sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity : (D:ℝ) ≠ 0)]
    ring
  exact_mod_cast hh

def prev (m e c : ℕ) := if c = 0 then done m (e+1) else 2*done m (e+1)+1
def ratio (c : ℕ) := if c = 0 then 2 else 1
def atCopy (m e c x : ℕ) := val a D (prev m e c) (ratio c) x
def value {m : ℕ} (i : Piece m) (x : ℕ) := atCopy a D m i.bit i.copy x
def slots {m : ℕ} (i : Piece m) (x : ℕ) := (value a D i x).toNat

variable {m : ℕ} (i : Piece m) (x : ℕ)

lemma step_eq : ratio i.copy*prev m i.bit i.copy+1 = i.k := by
  have := i.once
  unfold ratio prev Piece.k
  split <;> omega

lemma first_value (e : ℕ) (h : e+1 = height m) :
    atCopy a D m e 0 x = val a D 0 1 x := by
  simp [atCopy,prev,h,done_top,val,step,residue,hit]

lemma bounds (hd : 0 < D) :
    (↑(a/D):ℤ)-1 ≤ value a D i x ∧ value a D i x ≤ (↑(a/D):ℤ)+2 :=
  val_bounds _ _ _ _ _ hd (by unfold ratio;split <;> omega)

lemma slots_eq (hd : 0 < D) (hf : 1 ≤ a/D) :
    (slots a D i x:ℤ) = value a D i x := by
  have := (bounds a D i x hd).1
  exact Int.toNat_of_nonneg (by omega)

theorem table_size (hd : 0 < D) (hf : 1 ≤ a/D) : ∑ x ∈ range D, slots a D i x = a := by
  apply (Int.ofNat_inj).mp
  rw [Nat.cast_sum]
  simp_rw [slots_eq _ _ _ _ hd hf]
  exact val_sum _ _ _ _ hd

theorem count_bounds (hd : 0 < D) (hf : 1 ≤ a/D) :
    a/D-1 ≤ slots a D i x ∧ slots a D i x ≤ a/D+2 := by
  have := slots_eq a D i x hd hf
  have := bounds a D i x hd
  omega

end Carry

end Chain

end FlatGraphs.Strips
end

/-! ## The weighted sum telescopes over the very same copies as the cyclic intervals -/
noncomputable section
namespace FlatGraphs.Strips
open Finset

namespace Chain

namespace Carry
variable (a D m x : ℕ)

def gap (e c : ℕ) := (2:ℝ)^e*((atCopy a D m e c x:ℝ) - (a:ℝ)/D)
def residual (e : ℕ) := (2:ℝ)^e*err a D (done m e) x

lemma tier (hd : 0 < D) {e : ℕ} (he : e < height m) :
    ∑ c ∈ range (repetitions m e), gap a D m x e c =
      residual a D m x e - residual a D m x (e+1) := by
  rw [residual,recurrence m he,residual,pow_succ]
  rcases rep m e with h|h
  · rw [h,sum_range_one,gap,atCopy]
    simp only [prev,ratio,if_true]
    rw [real_val _ _ _ _ _ hd]
    norm_num
    ring
  · rw [h,sum_range_succ,sum_range_one,gap,gap,atCopy,atCopy]
    simp only [prev,ratio,if_true,one_ne_zero,if_false]
    rw [real_val _ _ _ _ _ hd,real_val _ _ _ _ _ hd]
    rw [show (2:ℕ)*done m (e+1)+2 = 2*done m (e+1)+1+1 from rfl]
    push_cast
    rw [one_mul]
    ring

lemma total_gap (hd : 0 < D) :
    ∑ i : Piece m, gap a D m x i.bit i.copy = err a D m x := by
  rw [gather _ (gap a D m x) (fun _ => rfl)]
  have h := sum_congr (s₁ := range (height m)) rfl
    (fun e he => tier a D m x hd (mem_range.mp he))
  rw [h,sum_range_sub',residual,residual,done_zero,done_top,initial,pow_zero,one_mul,mul_zero,
    sub_zero]

theorem balance (hd : 0 < D) (hf : 1 ≤ a/D) :
    ∑ i : Piece m, (i.len:ℝ)*slots a D i x = m*((a:ℝ)/D)+err a D m x := by
  have hg := total_gap a D m x hd
  have hh (i : Piece m) : gap a D m x i.bit i.copy =
      (i.len:ℝ)*slots a D i x - i.len*((a:ℝ)/D) := by
    have hv : (slots a D i x:ℝ) = (value a D i x:ℝ) := by
      exact_mod_cast slots_eq a D i x hd hf
    rw [hv,gap,Piece.len,value]
    push_cast
    ring
  simp_rw [hh] at hg
  rw [sum_sub_distrib,← sum_mul,← Nat.cast_sum,length_sum] at hg
  exact (sub_eq_iff_eq_add.mp hg).trans (add_comm _ _)

end Carry

end Chain

end FlatGraphs.Strips
end

/-! ## The two-prefix identity for arbitrary signed integer parts -/
noncomputable section
namespace FlatGraphs.Strips
open Finset

namespace Chain.Carry

variable {m : ℕ} (f : ℤ) (a D : ℕ) (i : Piece m) (x : ℕ)

/-- The formula in the text, including a negative integral part. -/
def signed := f + value a D i x

def delta := if prev m i.bit i.copy = 0 then 1 else ratio i.copy

lemma fraction (k : ℕ) (hd : 0 < D) :
    err a D k x = (if (x:ℝ) < D * Int.fract (k*((a:ℝ)/D)) then (1:ℝ) else 0)
      - Int.fract (k*((a:ℝ)/D)) := by
  rw [← mul_div_assoc,← Nat.cast_mul,Int.fract_div_natCast_eq_div_natCast_mod,
    mul_div_cancel₀ _ (by positivity : (D:ℝ) ≠ 0)]
  simp only [err,residue,hit,Nat.cast_lt,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]

lemma recurrence_signed :
    delta i * prev m i.bit i.copy + 1 = i.k := by
  rw [← step_eq i]
  unfold delta
  split
  next h => simp [h]
  rfl

theorem signed_formula (hd : 0 < D) :
    (signed f a D i x : ℝ) = f+(a:ℝ)/D + err a D i.k x -
      delta i*err a D (prev m i.bit i.copy) x := by
  rw [signed,value,atCopy,Int.cast_add,real_val _ _ _ _ _ hd,step_eq]
  unfold delta
  split
  next h => rw [h,initial];ring
  ring

theorem four_values (ha : a < D) :
    signed f a D i x = f-1 ∨ signed f a D i x = f ∨
    signed f a D i x = f+1 ∨ signed f a D i x = f+2 := by
  have hb := bounds a D i x (Nat.zero_lt_of_lt ha)
  rw [Nat.div_eq_of_lt ha] at hb
  unfold signed
  omega

theorem signed_mean (hd : 0 < D) :
    (∑ y ∈ range D, (signed f a D i y : ℝ))/D = f+(a:ℝ)/D := by
  simp_rw [signed_formula f a D i _ hd]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,err_sum _ _ _ hd,err_sum _ _ _ hd,
    sum_const,card_range,nsmul_eq_mul,mul_zero,add_zero,sub_zero,
    mul_div_cancel_left₀ _ (by positivity : (D:ℝ) ≠ 0)]

theorem signed_total (m : ℕ) (hd : 0 < D) :
    ∑ j : Piece m, (j.len:ℝ)*signed f a D j x =
      m*(f+(a:ℝ)/D) + err a D m x := by
  have hg := total_gap a D m x hd
  have hh (j : Piece m) : gap a D m x j.bit j.copy =
      (j.len:ℝ)*signed f a D j x - j.len*(f+(a:ℝ)/D) := by
    rw [gap,Piece.len,signed,value]
    push_cast
    ring
  simp_rw [hh] at hg
  rw [sum_sub_distrib,← sum_mul,← Nat.cast_sum,length_sum] at hg
  exact (sub_eq_iff_eq_add.mp hg).trans (add_comm _ _)

end Chain.Carry

end FlatGraphs.Strips
end
