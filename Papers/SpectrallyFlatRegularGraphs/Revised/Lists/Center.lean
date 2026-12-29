import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Amplitudes

/-! ## Averaging over all 256 translations of the actual shortened table -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

namespace Sheet
variable (s : Sheet)

variable (e : ℕ)

def ampList (k : Key s.m) (f : s.Alt e) :=
  2 * ∑ z, if s.short e k z then (s.untwisted e).wave f z else 0

def planned (f : s.Alt e) := whole f.2.1 * s.center f.2.2

def temporary (f : s.Alt e) (i : Piece s.m) (σ : Fin 256) :=
  s.ampList e (some (i,σ)) f - s.planned e f

def fixed (f : s.Alt e) :=
  2*s.trueP e * (∑ z, (s.untwisted e).wave f z)

def finalAmp (f : s.Alt e) (k : Key s.m) := s.ampList e k f - s.fixed e f

lemma row_projection (f : s.Alt e) (i : Piece s.m) (σ : Fin 256) :
    s.ampList e (some (i,σ)) f =
      ∑ x : Row, amp f.2.1 (x+rowOf σ)*s.value f.2.2 (s.trim i (row x)) := by
  rw [ampList,Fintype.sum_prod_type,sum_eq_single (0:Point e)]
  · rw [Fintype.sum_prod_type, Finset.mul_sum]
    have he := Equiv.sum_comp (Equiv.addRight (rowOf σ))
      (fun x => amp f.2.1 (x+rowOf σ)*s.value f.2.2 (s.trim i (row x)))
    rw [← he]
    refine sum_congr rfl fun x _ => ?_
    simp only [value,Equiv.coe_addRight,add_assoc,Twisted.twice,add_zero,Finset.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [short,decide_true,Bool.true_and,wave_alt,at_zero,one_mul]
    split <;> ring
  · intro x _ hx; simp [short,hx]
  simp

lemma row_difference (f : s.Alt e) (i : Piece s.m) (σ : Fin 256) :
    s.temporary e f i σ =
      ∑ x : Row, amp f.2.1 (x+rowOf σ) *
        (s.value f.2.2 (s.trim i (row x)) - s.center f.2.2) := by
  rw [temporary,s.row_projection,planned]
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul]
  have he : (∑ x, amp f.2.1 (x+rowOf σ)) = whole f.2.1 :=
    (Equiv.sum_comp (Equiv.addRight (rowOf σ)) (amp f.2.1)).trans (complete _)
  rw [he]

theorem averaged (f : s.Alt e) (i : Piece s.m) :
    (∑ σ, (s.temporary e f i σ)^2) = 256*s.expense i f.2.2 := by
  have ht := translations f.2.1
    (fun x => s.value f.2.2 (s.trim i (row x)) - s.center f.2.2)
  rw [show vol 4 = 256 by norm_num [vol]] at ht
  refine Eq.trans ?_ ht
  exact Fintype.sum_equiv symbol.symm _ _ fun σ => by rw [s.row_difference]

namespace Valid
variable {s} (v : s.Valid)
include v

theorem temporary_bound (hm : s.m ≤ 9*2^s.w) (f : s.Alt e) :
    (∑ i : Piece s.m, (i.len:ℝ)*∑ σ, (s.temporary e f i σ)^2) ≤
      256*(s.m*s.t*(1-s.p) + 68*s.t) := by
  simp_rw [s.averaged, mul_left_comm (_:ℝ) 256 (s.expense _ _)]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (v.rows_bound _ hm) (by norm_num)

end Valid

end Sheet

end FlatGraphs.Strips
end

/-! ## The working and ambient centers coincide on a full span and are small on a proper suffix -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

namespace Sheet
variable (s : Sheet)

variable (e : ℕ)
lemma p_order : s.trueP e ≤ s.p := by
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast s.S_pos)
    (by exact_mod_cast s.after e)

lemma p0_nonneg : 0 ≤ s.trueP e := by unfold trueP;positivity

lemma fixed_sq (f : s.Alt e) : (s.fixed e f)^2 = s.trueP e*s.t := by
  have he := congrArg (fun z : ℝ => z^2) (s.all_prefix e f).total
  change |∑ z, (s.untwisted e).wave f z|^2 = ((2:ℝ)^s.depth e)^2 at he
  rw [sq_abs,← pow_mul,mul_comm (s.depth e),pow_mul] at he
  have ht : (4:ℝ)^s.depth e * 4 = s.size e := by exact_mod_cast s.total e
  have hp : 0 < (s.size e:ℝ) := by exact_mod_cast s.posSize e
  rw [fixed,mul_pow,he,trueP]
  norm_num
  field_simp
  nlinarith only [ht]

lemma planned_sq (f : s.Alt e) : (s.planned e f)^2 = s.p*s.t := by
  rw [planned,mul_pow,s.c_sq, sq (whole f.2.1),whole_sq]
  have ht : 256 * (s.u:ℝ)^2*s.L = s.S := by rw [S,cap];push_cast;ring
  have hp : 0 < (s.S:ℝ) := by exact_mod_cast s.S_pos
  rw [p]
  norm_num [vol]
  field_simp
  linarith only [congrArg (fun z : ℝ => (s.t:ℝ)^2*z) ht]

lemma fixed_eq (f : s.Alt 0) : s.fixed 0 f = s.planned 0 f := by
  have hf : (∑ z, (s.untwisted 0).wave f z) =
      whole f.2.1*(∑ z, s.colSign f.2.2 z) := by
    rw [Fintype.sum_prod_type]
    simp only [s.wave_alt, Fintype.sum_subsingleton _ (0:Point 0),at_zero,one_mul]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,← Finset.sum_mul,complete]
  have hp : s.trueP 0 = s.p := by simp [trueP,p,size]
  rw [fixed,hf,hp,planned,center]
  linarith only [congrArg (fun a : ℝ => s.p*whole f.2.1*a) (s.full f.2.2)]

def changeAt (f : s.Alt e) := s.planned e f - s.fixed e f

lemma change_cost (ht : e≠0 → s.p * ((2:ℝ)^s.w)^2 ≤ 3/16) (hm : s.m ≤ 9*2^s.w)
    (f : s.Alt e) : ((s.m:ℝ)*s.changeAt e f)^2 ≤ 81*s.t := by
  by_cases he : e=0
  · subst e; rw [changeAt,s.fixed_eq,sub_self,mul_zero];simp
  have hs : (s.changeAt e f)^2 ≤ 4*s.p*s.t := by
    have h := sq_nonneg (s.planned e f+s.fixed e f)
    rw [changeAt]
    nlinarith only [s.fixed_sq e f,s.planned_sq e f,h,
      mul_le_mul_of_nonneg_right (s.p_order e) (Nat.cast_nonneg (α:=ℝ) s.t)]
  have hb : (s.m:ℝ) ≤ 9*2^s.w := by exact_mod_cast hm
  rw [mul_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hb 2) hs
    (sq_nonneg _) (sq_nonneg _)).trans ?_
  have := mul_le_mul_of_nonneg_right (ht he) (Nat.cast_nonneg (α:=ℝ) s.t)
  linarith [Nat.cast_nonneg (α:=ℝ) s.t]

end Sheet

end FlatGraphs.Strips
end

/-! ## Full translated lists, including the exposed reserve and the exact number omitted -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

namespace Sheet
variable (s : Sheet)

variable (e : ℕ)

def reblock : s.Space e ≃ Point e × Row × s.FullCol where
  toFun z := (z.1.1,z.1.2.1,z.1.2.2,z.2)
  invFun z := ((z.1,z.2.1,z.2.2.1),z.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma all_rows {A : Type*} [AddCommMonoid A] (σ : Fin 256)
    (F : Row → s.FullCol → A) :
    (∑ z : s.Space e, if z.1.1 = 0 then F (z.1.2.1+rowOf σ) (z.1.2.2,z.2) else 0) =
      ∑ x, ∑ c, F x c := by
  rw [← (s.reblock e).symm.sum_comp, Fintype.sum_prod_type, sum_eq_single (0:Point e)]
  · simp only [reblock,Equiv.coe_fn_symm_mk,if_true]
    rw [Fintype.sum_prod_type]
    exact Equiv.sum_comp (Equiv.addRight (rowOf σ)) (fun x => ∑ c, F x c)
  · intro x _ hx; simp [reblock,hx]
  simp

lemma order_tail (z : s.Space e) :
    s.miss e none z ↔ s.t/4*4 ≤ (s.order e).no z ∧ (s.order e).no z < s.t := by
  simp only [miss,chosen,short,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    s.number_order,decide_eq_false_iff_not]
  have : plane.no z.2 < 4 := plane.number _
  omega

namespace Valid
variable {s} (v : s.Valid)
include v

lemma fits (e : ℕ) : s.t < 2^(s.order e).width := by
  rw [s.full_power]
  have := s.after e
  have := v.hi
  have := s.S_pos
  omega

def reserve (k : Key s.m) : s.Space e :=
  match k with
  | none => (s.order e).read s.t
  | some (_,σ) => s.shift e σ ((0,v.lastRow,s.nextCol.1),s.nextCol.2)

theorem outside (k : Key s.m) : s.chosen e k (v.reserve e k) = false := by
  rcases k with _|⟨i,σ⟩
  · simp [reserve,chosen,(s.order e).no_read (v.fits e)]
  simp [chosen,reserve,shift,add_assoc,Twisted.twice,v.last_no,s.blank_at]

theorem actual_list (k : Key s.m) :
    (∑ z, if s.chosen e k z then (1:ℕ) else 0) = s.t := by
  rcases k with _|⟨i,σ⟩
  · simpa [chosen] using pfx_size (s.order e) s.t (v.fits e).le
  have h := s.all_rows e σ (fun x c => if s.original i (row x) c.1 c.2 then (1:ℕ) else 0)
  refine Eq.trans (sum_congr rfl fun z _ => ?_) (h.trans (v.actual i))
  by_cases hx : z.1.1=0 <;> simp [chosen,hx]

theorem omitted (k : Key s.m) :
    (∑ z, if s.miss e k z then (1:ℕ) else 0) = s.t%4 := by
  rcases k with _|⟨i,σ⟩
  · have ht (z : s.Space e) :
        (if s.miss e none z then (1:ℕ) else 0) +
          (if (s.order e).no z < s.t/4*4 then 1 else 0) =
          (if (s.order e).no z < s.t then 1 else 0) := by
      simp only [s.order_tail];split_ifs <;> omega
    have hh := sum_congr (s₁:=univ) rfl (fun z _ => ht z)
    rw [sum_add_distrib,pfx_size _ _ ((Nat.div_mul_le_self _ _).trans (v.fits e).le),
      pfx_size _ _ (v.fits e).le] at hh
    omega
  have h := s.all_rows e σ (fun x c =>
    if s.original i (row x) c.1 c.2 ∧ ¬s.trim i (row x) c.1 then (1:ℕ) else 0)
  refine Eq.trans (sum_congr rfl fun z _ => ?_) (h.trans (v.cut_count i))
  by_cases hx : z.1.1=0 <;> simp [miss,chosen,short,hx]

end Valid

end Sheet

end FlatGraphs.Strips
end

/-! ## Restoring the actual center by a quadratic Young inequality and treating zero separately -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

namespace Sheet
variable (s : Sheet)

variable (e : ℕ)

lemma young {n x z t : ℝ} (hn : 1 ≤ n) (hc : (n*z)^2 ≤ 81*t) :
    n*(x+z)^2 ≤ (n+1)*x^2+162*t := by
  have hh : n*z^2 ≤ (n*z)^2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  linarith only [sq_nonneg (x-n*z),hc,hh]

def sumSq (e : ℕ) (f : s.Alt e) :=
  ∑ i : Piece s.m, (i.len:ℝ)*∑ σ : Fin 256, (s.finalAmp e f (some (i,σ)))^2

lemma m_pos : (1:ℝ) ≤ s.m := by exact_mod_cast s.hm

lemma stacked (f : s.Alt e) (hc : ((s.m:ℝ)*s.changeAt e f)^2 ≤ 81*s.t) :
    s.m*s.sumSq e f ≤
      ((s.m:ℝ)+1)*(∑ i : Piece s.m, (i.len:ℝ)*∑ σ, (s.temporary e f i σ)^2) +
        (s.m:ℝ)*(256*(162*s.t)) := by
  have ht (i : Piece s.m) :
      (s.m:ℝ)*(∑ σ : Fin 256, s.finalAmp e f (some (i,σ))^2) ≤
        ((s.m:ℝ)+1)*(∑ σ, s.temporary e f i σ^2) + 256*(162*s.t) := by
    have hs : 256*(162*(s.t:ℝ)) = ∑ _ : Fin 256, 162*(s.t:ℝ) := by simp
    rw [hs,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine sum_le_sum fun σ _ => ?_
    have he : s.finalAmp e f (some (i,σ)) = s.temporary e f i σ + s.changeAt e f := by
      rw [finalAmp,temporary,changeAt];ring
    rw [he]
    exact young s.m_pos hc
  have hl : (s.m:ℝ)*(256*(162*s.t)) =
      ∑ i : Piece s.m, (i.len:ℝ)*(256*(162*s.t)) := by
    rw [← sum_mul,← Nat.cast_sum,length_sum]
  rw [sumSq,hl,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (s.m:ℝ) (i.len:ℝ),mul_left_comm ((s.m:ℝ)+1) (i.len:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left (ht i) (by positivity)

namespace Valid
variable {s} (v : s.Valid)
include v

theorem weighted (ht : e≠0 → s.p*((2:ℝ)^s.w)^2 ≤ 3/16)
    (hm : s.m ≤ 9*2^s.w) (f : s.Alt e) :
    s.sumSq e f ≤ 256*(s.m*s.t*(1-s.trueP e)+299*s.t) := by
  have hs := (s.stacked e f (s.change_cost e ht hm f)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (v.temporary_bound e hm f) (by positivity)) (le_refl _))
  apply le_of_mul_le_mul_left (hs.trans ?_) (by have := s.m_pos;linarith)
  linarith only [mul_le_mul_of_nonneg_left (s.p_order e)
    (by positivity : 0 ≤ (s.m:ℝ)^2*s.t),
    mul_nonneg (by positivity : 0 ≤ (s.m:ℝ)*s.t) s.p_nonneg,
    mul_le_mul_of_nonneg_right s.m_pos (Nat.cast_nonneg (α:=ℝ) s.t)]

lemma root_cut (f : s.Alt e) :
    |s.ampList e none f| ≤ 6*Real.sqrt s.t := by
  have ht : s.t/4 < 4^s.depth e := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 4),s.total,← s.full_power]
    exact v.fits e
  have h1 := (s.all_prefix e f).arbitrary ht
  have h2 : 2 * Real.sqrt ((s.t/4:ℕ):ℝ) ≤ Real.sqrt s.t := by
    rw [Real.le_sqrt (by positivity) (by positivity),mul_pow,
      Real.sq_sqrt (by positivity)]
    norm_num
    exact_mod_cast (show 4*(s.t/4) ≤ s.t by omega)
  have hx : s.ampList e none f =
      2*(s.alt e).pfx ((s.untwisted e).wave f) (s.t/4) := by
    simp only [ampList,short,Tape.pfx,decide_eq_true_eq]
  rw [hx,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

theorem root_error (f : s.Alt e) :
    s.finalAmp e f none ^ 2 ≤ 49*s.t := by
  have he : |s.fixed e f| ≤ Real.sqrt s.t := by
    rw [Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs,s.fixed_sq]
    exact mul_le_of_le_one_left (by positivity) ((s.p_order e).trans (by linarith [v.half]))
  have hb : |s.finalAmp e f none| ≤ 7*Real.sqrt s.t :=
    (abs_sub _ _).trans (by linarith [v.root_cut e f])
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt (by positivity)]; ring

end Valid

end Sheet

end FlatGraphs.Strips
end
