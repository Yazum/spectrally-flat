import Papers.SpectrallyFlatRegularGraphs.Revised.Repair.Spans
import Papers.SpectrallyFlatRegularGraphs.Revised.Repair.Runs

/-! ## The three different denominators in the cell budgets -/
noncomputable section
namespace FlatGraphs.Triangle
open Finset Rect

abbrev Cell := Fin 3

def level (ρ : ℝ) (h R : ℕ) := (ρ*h+R)/3

def internal (D : ℝ) := 2*⌊D/2⌋₊

lemma internal_spec {D : ℝ} (hd : 0 ≤ D) :
    Even (internal D) ∧ (internal D:ℝ) ≤ D ∧ D < (internal D:ℝ)+2 := by
  refine ⟨even_two_mul _,?_⟩
  unfold internal
  push_cast
  have hl := Nat.floor_le (div_nonneg hd (by norm_num : (0:ℝ) ≤ 2))
  have hu := Nat.lt_floor_add_one (D/2)
  constructor <;> linarith

structure Budget (Q : Cell → ℕ) (R U : ℕ) (D : ℝ) : Prop where
  big : 500 ≤ R
  large : ∀ i, 10*R ≤ Q i
  gap : ∀ i j, Q i ≤ Q j + 1
  low : (R:ℝ)/3 ≤ D
  high : ∀ i, D ≤ 54/100*(Q i:ℝ)
  even : Even U
  close : (U:ℝ) ≤ D ∧ D < (U:ℝ)+2

variable {h R U : ℕ} {ρ D : ℝ}

theorem budget (hr : 500 ≤ R) (hh : 30*R ≤ h) (hp : 0 ≤ ρ) (hq : ρ ≤ 1/2)
    (ht : 3 ≤ h) :
    Budget (cells ht).size R (internal (level ρ h R)) (level ρ h R) := by
  have hr' : (500:ℝ) ≤ R := by exact_mod_cast hr
  have hl : (R:ℝ)/3 ≤ level ρ h R := by
    unfold level
    linarith [mul_nonneg hp (Nat.cast_nonneg h : (0:ℝ) ≤ _)]
  obtain ⟨a,b⟩ := internal_spec (D := level ρ h R) (by linarith)
  refine ⟨hr,?_,?_,hl,?_,a,b⟩
  · intro i; rw [cell_size]; omega
  · intro i j; rw [cell_size,cell_size]; split_ifs <;> omega
  · intro i
    rw [cell_size]
    have hx : (10:ℝ)*R ≤ ↑(h/3) := by exact_mod_cast (show 10*R ≤ h/3 by omega)
    have hy : (h:ℝ) ≤ 3*↑(h/3)+2 := by exact_mod_cast (show h ≤ 3*(h/3)+2 by omega)
    have hz := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg h : (0:ℝ) ≤ _)
    unfold level
    rw [Nat.cast_add]
    linarith [show (0:ℝ) ≤ ↑(if i.val < h%3 then (1:ℕ) else 0) by positivity]

structure Data (Q : Cell → ℕ) (R U : ℕ) (D : ℝ)
    (u : ∀ i, Fin (Q i) → ℕ) (s : Cell → ℕ → ℕ) : Prop extends Budget Q R U D where
  parity : Even (∑ i, ∑ j, u i j)
  error : ∀ i j, |(u i j:ℝ) - 3*D| ≤ (R:ℝ)/10+2
  sums : ∀ i t, t ≤ Q i → s i t = ∑ j ∈ slice (Q i) 0 t, u i j

variable {Q : Cell → ℕ} {u : ∀ i, Fin (Q i) → ℕ} {s : Cell → ℕ → ℕ}

/-- The residual counts after the internal circulants. -/
def residual (Q : Cell → ℕ) (U : ℕ) (s : Cell → ℕ → ℕ) (i : Cell) :=
  s i (Q i) - Q i * U

namespace Data
variable (p : Data Q R U D u s)
include p

lemma large' (i : Cell) : 10*(R:ℝ) ≤ Q i := by exact_mod_cast p.large i
lemma big' : (500:ℝ) ≤ R := by exact_mod_cast p.big
lemma pos (i : Cell) : 0 < Q i := by have := p.large i; have := p.big; omega
lemma internal_lt (i : Cell) : U < Q i := by
  exact_mod_cast (show (U:ℝ) < Q i by
    linarith [p.large' i,p.big',p.close.1,p.high i])

lemma cover (i : Cell) (y : Fin (Q i)) : U ≤ u i y := by
  exact_mod_cast (show (U:ℝ) ≤ u i y by
    linarith [p.low,p.big',p.close.1,(abs_le.mp (p.error i y)).1])

lemma total (i : Cell) : residual Q U s i + Q i * U = ∑ y, u i y := by
  rw [residual,p.sums i _ le_rfl,full,Nat.sub_add_cancel]
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    (sum_le_sum (s := univ) fun y _ => p.cover i y)

lemma residual_same (i : Cell) :
    |(residual Q U s i:ℝ) - Q i * (2*D)| ≤ Q i * ((R:ℝ)/10+4) := by
  have ht : (residual Q U s i:ℝ) + Q i * (U:ℝ) = ∑ y, (u i y:ℝ) := by
    exact_mod_cast p.total i
  have hs : |∑ y, ((u i y:ℝ) - U - 2*D)| ≤ ∑ _y : Fin (Q i), ((R:ℝ)/10+4) := by
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro y _
    obtain ⟨a,b⟩ := abs_le.mp (p.error i y)
    apply abs_le.mpr
    constructor <;> linarith [p.close.1,p.close.2]
  simpa only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← ht,
    add_sub_cancel_right] using hs

theorem residual_estimate (i j : Cell) :
    |(residual Q U s i:ℝ) / Q j - 2*D| ≤ (R:ℝ)/10+6 := by
  have hj : (0:ℝ) < Q j := by exact_mod_cast p.pos j
  have gap : |(Q i:ℝ) - Q j| ≤ 1 := by
    have a : (Q i:ℝ) ≤ Q j + 1 := by exact_mod_cast p.gap i j
    have b : (Q j:ℝ) ≤ Q i + 1 := by exact_mod_cast p.gap j i
    apply abs_le.mpr; constructor <;> linarith
  have hh := mul_le_mul_of_nonneg_right gap (show 0 ≤ 2*D by linarith [p.low,p.big'])
  have hc := mul_le_mul_of_nonneg_right (show (Q i:ℝ) ≤ Q j + 1 by
    exact_mod_cast p.gap i j) (show 0 ≤ (R:ℝ)/10+4 by positivity)
  rw [div_sub' hj.ne',abs_div,abs_of_pos hj,div_le_iff₀ hj]
  calc
    _ = |((residual Q U s i:ℝ) - Q i * (2*D)) + ((Q i:ℝ)-Q j)*(2*D)| := by
      congr 1; ring
    _ ≤ _ := by
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*D by linarith [p.low,p.big'])]
      linarith [p.residual_same i,p.large' j,p.high j,p.big']

end Data

end FlatGraphs.Triangle
end

/-! ## Integer solution of the three edge-total equations -/
noncomputable section
namespace FlatGraphs.Triangle
open Finset Rect

variable {Q : Cell → ℕ} {R U : ℕ} {D : ℝ} {u : ∀ i, Fin (Q i) → ℕ} {s : Cell → ℕ → ℕ}

def edgeTotal (Q : Cell → ℕ) (U : ℕ) (s : Cell → ℕ → ℕ) (i : Cell) :=
  (residual Q U s i + residual Q U s (i+1) - residual Q U s (i-1))/2

theorem three (f : Cell → ℕ) (i : Cell) :
    ∑ j, f j = f i + f (i+1) + f (i-1) := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [Fin.reduceFinMk,show (-1:Cell) = 2 by decide] <;> omega

theorem rotate (i : Cell) : i-1-1 = i+1 := by revert i; decide

namespace Data
variable (p : Data Q R U D u s)
include p

lemma parity_residual : Even (∑ i, residual Q U s i) := by
  have ht := p.parity
  simp_rw [← p.total] at ht
  rw [sum_add_distrib,← sum_mul] at ht
  have hu := p.even.mul_left (∑ i, Q i)
  rw [Nat.even_iff] at *
  omega

theorem triangle (i : Cell) :
    residual Q U s (i-1) < residual Q U s i + residual Q U s (i+1) := by
  have hq : (0:ℝ) < Q i := by exact_mod_cast p.pos i
  have hv : (residual Q U s (i-1):ℝ)/Q i <
      (residual Q U s i + (residual Q U s (i+1):ℝ))/Q i := by
    rw [add_div]
    linarith [(abs_le.mp (p.residual_estimate (i-1) i)).2,
      (abs_le.mp (p.residual_estimate i i)).1,
      (abs_le.mp (p.residual_estimate (i+1) i)).1,p.low,p.big']
  exact_mod_cast (div_lt_div_iff_of_pos_right hq).mp hv

lemma double (i : Cell) :
    2*edgeTotal Q U s i + residual Q U s (i-1) =
      residual Q U s i + residual Q U s (i+1) := by
  have he := p.parity_residual
  rw [three _ i,Nat.even_iff] at he
  have := p.triangle i
  unfold edgeTotal
  omega

theorem balance (i : Cell) :
    edgeTotal Q U s (i-1) + edgeTotal Q U s i = residual Q U s i := by
  have a := p.double (i-1)
  rw [rotate,sub_add_cancel] at a
  have b := p.double i
  omega

theorem budget_estimate (i : Cell) :
    |(edgeTotal Q U s (i-1):ℝ) / Q i - D| ≤ 15/100*(R:ℝ)+9 := by
  have ht := p.double (i-1)
  rw [rotate,sub_add_cancel] at ht
  have he : 2*((edgeTotal Q U s (i-1):ℝ) / Q i) +
      (residual Q U s (i+1):ℝ) / Q i =
      (residual Q U s (i-1):ℝ) / Q i + (residual Q U s i:ℝ) / Q i := by
    rw [← mul_div_assoc,← add_div,← add_div]
    congr 1
    exact_mod_cast ht
  obtain ⟨ha,hb⟩ := abs_le.mp (p.residual_estimate i i)
  obtain ⟨hc,hd⟩ := abs_le.mp (p.residual_estimate (i-1) i)
  obtain ⟨he',hf⟩ := abs_le.mp (p.residual_estimate (i+1) i)
  apply abs_le.mpr; constructor <;> linarith

end Data

end FlatGraphs.Triangle
end

/-! ## Per-vertex debits and the outgoing prefix oracle -/
noncomputable section
namespace FlatGraphs.Triangle
open Finset Rect Prefix

variable {Q : Cell → ℕ} {R U : ℕ} {D : ℝ} {u : ∀ i, Fin (Q i) → ℕ} {s : Cell → ℕ → ℕ}

lemma rounded {q : ℕ} (hq : 0 < q) (T : ℕ) (y : Fin q) :
    |(load q T y:ℝ) - (T:ℝ) / q| < 1 := by
  have hx : (0:ℝ) < q := by exact_mod_cast hq
  have hl : (↑(T/q):ℝ) ≤ (T:ℝ)/q := (le_div_iff₀ hx).mpr (by
    exact_mod_cast Nat.div_mul_le_self T q)
  have hu : (T:ℝ)/q < ↑(T/q)+1 := (div_lt_iff₀ hx).mpr (by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self (T/q)))
  have he : T % q ≠ 0 → (↑(T/q):ℝ) < (T:ℝ)/q := by
    intro hm
    apply (lt_div_iff₀ hx).mpr
    have := Nat.mod_add_div T q
    exact_mod_cast (show (T/q)*q < T by rw [mul_comm]; omega)
  unfold load
  split
  · next hm =>
    push_cast
    have := he (by omega)
    apply abs_lt.mpr
    constructor <;> linarith
  · simp only [add_zero]
    apply abs_lt.mpr
    constructor <;> linarith

def debit (Q : Cell → ℕ) (U : ℕ) (s : Cell → ℕ → ℕ) (i : Cell) (y : Fin (Q i)) :=
  load (Q i) (edgeTotal Q U s (i-1)) y

def send (U : ℕ) (s : Cell → ℕ → ℕ) (u : ∀ i, Fin (Q i) → ℕ) (i : Cell) (y : Fin (Q i)) :=
  u i y - U - debit Q U s i y

def sent (Q : Cell → ℕ) (U : ℕ) (s : Cell → ℕ → ℕ) (i : Cell) (x : ℕ) :=
  let t := min x (Q i)
  s i t - (t*U + loadSum (Q i) (edgeTotal Q U s (i-1)) t)

namespace Data
variable (p : Data Q R U D u s)
include p

theorem send_estimate (i : Cell) (y : Fin (Q i)) :
    send U s u i y + U + debit Q U s i y = u i y ∧
    |(send U s u i y:ℝ) - D| ≤ (R:ℝ)/4+14 ∧
    0 < send U s u i y ∧ send U s u i y < Q (i+1) := by
  have hb : |(debit Q U s i y:ℝ) - D| ≤ 15/100*(R:ℝ)+10 := by
    obtain ⟨a,b⟩ := abs_lt.mp (rounded (p.pos i) (edgeTotal Q U s (i-1)) y)
    obtain ⟨c,d⟩ := abs_le.mp (p.budget_estimate i)
    unfold debit
    apply abs_le.mpr; constructor <;> linarith
  have he : |(u i y:ℝ) - U - debit Q U s i y - D| ≤ (R:ℝ)/4 + 14 := by
    obtain ⟨a,b⟩ := abs_le.mp (p.error i y)
    obtain ⟨c,d⟩ := abs_le.mp hb
    apply abs_le.mpr; constructor <;> linarith [p.close.1,p.close.2]
  have hl : (U:ℝ) + debit Q U s i y < u i y := by
    linarith [(abs_le.mp he).1,p.low,p.big']
  have hu : (u i y:ℝ) < Q (i+1)+(U:ℝ)+debit Q U s i y := by
    linarith [(abs_le.mp he).2,p.high (i+1),p.large' (i+1),p.big']
  have hl' : U + debit Q U s i y < u i y := by exact_mod_cast hl
  have hu' : u i y < Q (i+1)+U+debit Q U s i y := by exact_mod_cast hu
  unfold send
  refine ⟨by omega,?_,by omega,by omega⟩
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  exact he

lemma sent_eq (i : Cell) {t : ℕ} (ht : t ≤ Q i) :
    sent Q U s i t = ∑ j ∈ slice (Q i) 0 t, send U s u i j := by
  have he := sum_congr (s₁ := slice (Q i) 0 t) rfl fun j _ => (p.send_estimate i j).1
  simp only [sum_add_distrib,sum_const,smul_eq_mul,slice_card ht,Nat.sub_zero,
    debit,load_sum _ ht] at he
  dsimp only [sent]
  rw [min_eq_left ht,p.sums _ _ ht,← he,add_assoc,Nat.add_sub_cancel]

theorem sent_total (i : Cell) :
    sent Q U s i (Q i) = edgeTotal Q U s i := by
  have ht := p.total i
  have hh := p.balance i
  have ha : loadSum (Q i) (edgeTotal Q U s (i-1)) (Q i) = edgeTotal Q U s (i-1) := by
    rw [← load_sum _ le_rfl,full,load_total _ (p.pos i)]
  dsimp only [sent]
  rw [min_self,p.sums i _ le_rfl,full,ha]
  omega

lemma sent_step (i : Cell) (j : Fin (Q i)) :
    sent Q U s i (j.val+1) = sent Q U s i j + send U s u i j := by
  rw [p.sent_eq i j.isLt,p.sent_eq i j.isLt.le,sum_split _ (Nat.zero_le j.val)
    (Nat.le_succ j.val),single,sum_singleton]

lemma sent_mono (i : Cell) : Monotone (sent Q U s i) := by
  apply monotone_nat_of_le_succ
  intro t
  by_cases ht : t < Q i
  · rw [p.sent_step i ⟨t,ht⟩]
    exact Nat.le_add_right _ _
  simp only [sent,min_eq_right (by omega : Q i ≤ t),min_eq_right (by omega : Q i ≤ t+1),
    le_refl]

def rows (i : Cell) : Rows (Q i) (Q (i+1)) where
  f := sent Q U s i
  start := by rw [p.sent_eq _ (Nat.zero_le _),empty le_rfl,sum_empty]
  mono := p.sent_mono i
  width j hj := by
    rw [p.sent_step i ⟨j,hj⟩]
    exact Nat.add_le_add_left (p.send_estimate _ ⟨j,hj⟩).2.2.2.le _
  pos := p.pos _

lemma count (i : Cell) (j : Fin (Q i)) :
    (p.rows i).count j = send U s u i j := by
  simp only [Rows.count,rows,p.sent_step,Nat.add_sub_cancel_left]

end Data

end FlatGraphs.Triangle
end
