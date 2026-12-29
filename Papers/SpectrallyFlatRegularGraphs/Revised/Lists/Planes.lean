import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Words
import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Signs

/-! ## Exact prefix split at a complete block, for signed scalar sums -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Tape
variable {X Y : Type*} [AddCommGroup X] [Module Bit X] [AddCommGroup Y] [Module Bit Y]
    [Fintype X] [Fintype Y]

def pfx (v : Tape X) (f : X → ℝ) (n : ℕ) :=
  ∑ x, if v.no x < n then f x else 0

lemma pfx_nil (v : Tape X) (f : X → ℝ) : v.pfx f 0 = 0 := by simp [pfx]

lemma pfx_pull (e : X ≃ₗ[Bit] Y) (w : Tape Y) (f : Y → ℝ) (n : ℕ) :
    (pull e w).pfx (fun x => f (e x)) n = w.pfx f n :=
  Fintype.sum_equiv e.toEquiv _ _ (fun _ => rfl)

lemma digit_cut (a r b l n : ℕ) (hb : b < n) (hl : l < n) :
    a*n+b < r*n+l ↔ a < r ∨ a=r ∧ b<l := by
  rcases lt_trichotomy a r with h|h|h
  · have := Nat.mul_le_mul_right n (show a+1 ≤ r from h)
    rw [Nat.succ_mul] at this;omega
  · rw [h];simp
  have := Nat.mul_le_mul_right n (show r+1 ≤ a from h)
  rw [Nat.succ_mul] at this;omega

lemma single (v : Tape X) (f : X → ℝ) {r : ℕ} (hr : r < 2^v.width) :
    ∑ x, (if v.no x = r then f x else 0) = f (v.read r) := by
  classical
  have ht (x : X) : v.no x = r ↔ x = v.read r :=
    ⟨fun hx => v.injective (hx.trans (v.no_read hr).symm),
      fun hx => hx.symm ▸ v.no_read hr⟩
  simp only [ht,sum_ite_eq',mem_univ,if_true]

lemma cut (v : Tape X) (w : Tape Y) (f : X → ℝ) (g : Y → ℝ)
    {r l : ℕ} (hr : r < 2^v.width) (hl : l < 2^w.width) :
    (v.join w).pfx (fun z => f z.1*g z.2) (r*2^w.width+l) =
      v.pfx f r * (∑ y, g y) + f (v.read r) * w.pfx g l := by
  rw [show f (v.read r) = ∑ x, if v.no x = r then f x else 0 from (v.single _ hr).symm]
  rw [pfx,pfx,pfx,Fintype.sum_prod_type,sum_mul_sum,sum_mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [no_join,digit_cut _ _ _ _ _ (w.number y) hl]
  rcases lt_trichotomy (v.no x) r with h|h|h
  · simp [h,h.ne]
  · simp [h]
  · simp [h.ne',h.not_gt]

structure Bounded (v : Tape X) (f : X → ℝ) (h : ℕ) : Prop where
  digits : v.width = 2*h
  modulus : ∀ x, |f x| = 1
  total : |∑ x, f x| = (2:ℝ)^h
  bound : ∀ k ≤ h, ∀ n < 4^k, |v.pfx f n| ≤ 3*((2:ℝ)^k-1)

lemma Bounded.length {v : Tape X} {f : X → ℝ} {h : ℕ} (a : v.Bounded f h) :
    2^v.width = 4^h := by rw [a.digits,pow_mul];rfl

end Tape

end FlatGraphs.Strips
end

/-! ## A sharp inductive bound on plane prefixes, stable under concatenation -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Tape
variable {X Y : Type*} [AddCommGroup X] [Module Bit X] [AddCommGroup Y] [Module Bit Y]
    [Fintype X] [Fintype Y]

namespace Bounded
variable {v : Tape X} {w : Tape Y} {f : X → ℝ} {g : Y → ℝ} {h k : ℕ}

theorem pull (e : X ≃ₗ[Bit] Y) (b : w.Bounded g k) :
    (Tape.pull e w).Bounded (fun x => g (e x)) k := by
  refine ⟨b.digits,fun _ => b.modulus _,?_,fun i hi t ht => ?_⟩
  · rw [show (∑ x, g (e x)) = ∑ y, g y from e.toEquiv.sum_comp g,b.total]
  · rw [pfx_pull];exact b.bound i hi t ht

theorem prod (a : v.Bounded f h) (b : w.Bounded g k) :
    (v.join w).Bounded (fun p => f p.1*g p.2) (h+k) := by
  refine ⟨by rw [Tape.join];dsimp;rw [a.digits,b.digits];omega,
    fun p => by rw [abs_mul,a.modulus,b.modulus,mul_one],?_,?_⟩
  · simp only [Fintype.sum_prod_type, ← Finset.mul_sum,← Finset.sum_mul,
      abs_mul,a.total,b.total,pow_add]
  intro i hi t ht
  by_cases hl : i ≤ k
  · have hp : t < 2^w.width := by
      rw [b.length];exact lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) hl)
    have hx := cut v w f g (r:=0) (by positivity) hp
    rw [zero_mul,zero_add,pfx_nil,zero_mul,zero_add] at hx
    rw [hx,abs_mul,a.modulus,one_mul]
    exact b.bound _ hl _ ht
  have hj : t < 4^(i-k) * 4^k := by rw [← pow_add,Nat.sub_add_cancel (by omega)];exact ht
  have hn : t / 4^k < 4^(i-k) := (Nat.div_lt_iff_lt_mul (by positivity)).mpr hj
  have hm := Nat.mod_lt t (by positivity : 0 < (4:ℕ)^k)
  have hx := cut v w f g (r:=t/4^k) (l:=t%4^k)
    (by rw [a.length];exact hn.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    (by rwa [b.length])
  rw [b.length,Nat.div_add_mod'] at hx
  rw [hx]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,b.total,a.modulus,one_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (a.bound _ (by omega) _ hn) (by positivity)) (b.bound _ le_rfl _ hm)).trans_eq ?_
  have hp : (2:ℝ)^(i-k)*2^k = 2^i := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  linarith only [hp]

lemma first_abs (a : v.Bounded f h) {n j : ℕ} (hj : j ≤ h) (hn : n < 4^j) :
    |v.pfx f n| ≤ 3*(2:ℝ)^j := (a.bound j hj n hn).trans (by linarith)

theorem arbitrary (a : v.Bounded f h) {n : ℕ} (hn : n < 4^h) :
    |v.pfx f n| ≤ 6*Real.sqrt n := by
  by_cases hz : n=0
  · simp [hz,pfx_nil]
  let j := Nat.log 4 n
  have hj : j < h := by
    by_contra! he
    exact hn.not_ge ((Nat.pow_le_pow_right (by decide) he).trans (Nat.pow_log_le_self _ hz))
  have h1 := a.first_abs (j:=j+1) hj (Nat.lt_pow_succ_log_self (by decide : 1 < 4) n)
  have he : (2:ℝ)^j ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul, mul_comm j,pow_mul]
    norm_num
    exact_mod_cast (Nat.pow_log_le_self 4 hz)
  rw [pow_succ] at h1
  linarith
end Bounded

end Tape

end FlatGraphs.Strips
end

/-! ## Leading pair first, and first axis bit before the second within each plane -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Strip

variable {h : ℕ}

def uncons (h : ℕ) : Point (h+1) ≃ₗ[Bit] (Point 1 × Point h) where
  toFun z := ((fun _ => z.1 0,fun _ => z.2 0),
    fun i => z.1 i.succ, fun i => z.2 i.succ)
  invFun z := (Fin.cons (z.1.1 0) z.2.1,Fin.cons (z.1.2 0) z.2.2)
  left_inv x := by
    apply Prod.ext <;> funext i <;> cases i using Fin.cases <;> simp
  right_inv z := by
    apply Prod.ext <;> apply Prod.ext <;> funext i <;> simp
    all_goals rw [Subsingleton.elim i 0]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def plane : Tape (Point 1) := (Tape.word 1).join (Tape.word 1)

def stream : (h : ℕ) → Tape (Point h)
  | 0 => (Tape.word 0).join (Tape.word 0)
  | h+1 => Tape.pull (uncons h) (plane.join (stream h))

theorem stream_width (h : ℕ) : (stream h).width = 2*h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change (stream h).width+2 = _
    omega

lemma stream_number (h : ℕ) (x : Point h) : (stream h).no x < 4^h := by
  have hx := (stream h).number x
  rw [stream_width,pow_mul] at hx
  exact hx

theorem phase_split (f z : Point (h+1)) :
    amp f z = amp (uncons h f).1 (uncons h z).1 * amp (uncons h f).2 (uncons h z).2 := by
  simp only [amp,← sign_add,inner]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ (n:=h) (fun i => (z.1+f.2) i*z.2 i),
    Fin.sum_univ_one,Fin.sum_univ_one]
  change sign (_+_+(_+_)) = sign (_+_+(_+_))
  apply congrArg sign
  change f.1 0*z.1 0 + (∑ i : Fin h, f.1 i.succ*z.1 i.succ) +
    ((z.1 0+f.2 0)*z.2 0+(∑ i : Fin h, (z.1 i.succ+f.2 i.succ)*z.2 i.succ)) =
    f.1 0*z.1 0 + (z.1 0+f.2 0)*z.2 0 +
    ((∑ i : Fin h, f.1 i.succ*z.1 i.succ) +
      (∑ i : Fin h, (z.1 i.succ+f.2 i.succ)*z.2 i.succ))
  abel

lemma step_number (z : Point (h+1)) :
    (stream (h+1)).no z =
    plane.no (uncons h z).1 * 4^h + (stream h).no (uncons h z).2 := by
  rw [stream,Tape.no_pull,show (plane.join (stream h)).no (uncons h z) = _ from
    Tape.no_join plane (stream h) (uncons h z).1 (uncons h z).2,stream_width,pow_mul]
  rfl

def byRank (h : ℕ) : Point h ≃ Fin (4^h) where
  toFun x := ⟨(stream h).no x, stream_number _ x⟩
  invFun i := (stream h).read i.val
  left_inv _ := Tape.read_no _ _
  right_inv i := by
    apply Fin.ext
    exact (stream h).no_read (by rw [stream_width,pow_mul];exact i.isLt)

end Strip

end FlatGraphs.Strips
end

/-! ## Prefixes of any product of hyperbolic planes, in the stated pair order -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Strip

variable {h : ℕ}

theorem pfx_size {X : Type*} [AddCommGroup X] [Module Bit X] [Fintype X]
    (v : Tape X) (t : ℕ) (ht : t ≤ 2^v.width) :
    ∑ z, (if v.no z < t then (1:ℕ) else 0) = t := by
  have he : ∑ z, (if v.no z < t then (1:ℕ) else 0) =
      ∑ i : Fin (2^v.width), if i.val < t then (1:ℕ) else 0 :=
    Fintype.sum_equiv v.equiv _ _ (fun z => rfl)
  rw [he,Fin.sum_univ_eq_sum_range (fun i => if i < t then (1:ℕ) else 0)]
  have h : (range (2^v.width)).filter (fun i => i < t) = range t := by
    ext i; simp only [mem_filter,mem_range]; omega
  rw [← sum_filter,h,sum_const,card_range,smul_eq_mul,mul_one]

theorem short_abs {X : Type*} [AddCommGroup X] [Module Bit X] [Fintype X]
    (v : Tape X) (f : X → ℝ) (hf : ∀ z, |f z| = 1) (t : ℕ) (ht : t ≤ 2^v.width) :
    |v.pfx f t| ≤ t := by
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  have he := congrArg (fun n : ℕ => (n:ℝ)) (pfx_size v t ht)
  push_cast at he
  exact (sum_congr rfl fun i _ => by split <;> simp [hf]).trans he

lemma plane_ok (f : Point 1) : plane.Bounded (amp f) 1 := by
  refine ⟨rfl,fun z => abs_sign _, by rw [complete,full_abs],?_⟩
  intro k hk n hn
  refine (short_abs plane _ (fun z => abs_sign _) n ?_).trans ?_
  · change n ≤ 4
    exact hn.le.trans (Nat.pow_le_pow_right (by decide : 0 < (4:ℕ)) hk)
  interval_cases k <;> norm_num at hn ⊢
  · have := show n=0 by omega
    simp [this]
  exact_mod_cast (show n ≤ 3 by omega)

theorem stream_ok (f : Point h) : (stream h).Bounded (amp f) h := by
  induction h with
  | zero =>
    refine ⟨rfl,fun z => abs_sign _, by rw [complete,full_abs],?_⟩
    intro k hk n hn
    have hk0 : k=0 := by omega
    subst k
    rw [pow_zero] at hn
    simp [show n=0 by omega,Tape.pfx_nil]
  | succ h ih =>
    rw [stream,show amp f = fun z => amp (uncons h f).1 (uncons h z).1 *
      amp (uncons h f).2 (uncons h z).2 from funext (phase_split f)]
    have hh := (((plane_ok (uncons h f).1).prod (ih (uncons h f).2)).pull (uncons h))
    rw [add_comm 1] at hh
    exact hh

end Strip

end FlatGraphs.Strips
end
