import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Signs
import Papers.SpectrallyFlatRegularGraphs.Revised.Intervals.Lengths

/-! ## Three legal partitions of the complete product, with explicit row order -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Strip

variable {h : ℕ}

def first (x : Word h) (k : ℕ) : Prop := ∀ l : Fin h, l.val < k → x l = 0
instance (x : Word h) (k : ℕ) : Decidable (first x k) := by unfold first;infer_instance

def source (x : Word h) (j : Fin h) := first x j.val ∧ x j = 1
instance (x : Word h) (j : Fin h) : Decidable (source x j) := by unfold source;infer_instance

inductive Shape (h : ℕ)
  | free | axis | origin | split (j : Fin h)
deriving DecidableEq, Repr

def vertical (z : Point h) := z.1 = 0 ∧ z.2 ≠ 0
instance (z : Point h) : Decidable (vertical z) := by unfold vertical;infer_instance

def slot (s : Shape h) (z : Point h) : Fin 3 :=
  match s with
  | .free => 0
  | .axis => if vertical z then 0 else 1
  | .origin => if z = 0 then 0 else 1
  | .split j => if source z.1 j then (if z.2 j = 0 then 0 else 1) else 2

def part (f : Point h) (s : Shape h) (r : Fin 3) :=
  ∑ z, if slot s z = r then amp f z else 0

def gain (f : Point h) (s : Shape h) :=
  (∑ r : Fin 3, part f s r^2) - vol h

lemma add_parts (f : Point h) (s : Shape h) : ∑ r, part f s r = whole f := by
  unfold part
  rw [sum_comm]
  simp [complete]

lemma centered (f : Point h) (s : Shape h) (L c : ℝ) :
    (∑ r, (L*part f s r-c)^2) =
      (L*whole f-c)^2 + 2*c^2 + L^2*gain f s := by
  simp only [sub_sq,mul_pow,Finset.sum_add_distrib,Finset.sum_sub_distrib,←
    Finset.sum_mul,← Finset.mul_sum,add_parts,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,gain]
  have hx := whole_sq f
  push_cast
  rw [sq (whole f),hx]
  ring

@[simp] lemma free_part (f : Point h) (r : Fin 3) :
    part f .free r = if r = 0 then whole f else 0 := by
  by_cases hr : r = 0
  · simp [hr,part,slot,complete]
  simp [hr,part,slot,Ne.symm hr]

@[simp] lemma free_gain (f : Point h) : gain f .free = 0 := by
  simp [gain,ite_pow,sq,whole_sq]

lemma two (f : Point h) (s : Shape h) (p : ℝ) (hp : part f s 0 = p)
    (he : ∀ z, slot s z ≠ 2) :
    gain f s = p^2 + (whole f - p)^2 - vol h := by
  have h2 : part f s 2 = 0 := by simp [part,he]
  have hs := add_parts f s
  rw [Fin.sum_univ_three,h2,add_zero,hp] at hs
  have h1 : part f s 1 = whole f - p := by linarith
  rw [gain,Fin.sum_univ_three,hp,h1,h2,zero_pow (by decide),add_zero]

lemma origin_gain (f : Point h) : gain f .origin = -2*(whole f-1) := by
  rw [two f _ 1]
  · rw [← whole_sq f];ring
  · simp [part,slot]
  intro z; simp [slot];split <;> decide

def tail (x : Word h) := (if x=0 then D h else 0)-1

lemma axis_part (f : Point h) : part f .axis 0 = tail f.2 := by
  have h1 := in_strip f 0
  have hp : (∑ y : Word h, amp f (0,y)) = if f.2=0 then D h else 0 := by
    by_cases he : f.2 = 0
    · simpa [he,whole] using h1
    simpa [he,Ne.symm he] using h1
  rw [part,Fintype.sum_prod_type,sum_eq_single (0:Word h)]
  · rw [tail,← hp,eq_sub_iff_add_eq]
    rw [← show (∑ y : Word h, if y=0 then amp f (0,y) else 0) = 1 by
      simp [amp], ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    by_cases hy : y=0 <;> simp [slot,vertical,hy]
  · intro x _ hx; simp [slot,vertical,hx]
  simp

theorem axis_gain (f : Point h) :
    gain f .axis = 2*(whole f-1) - 4*tail f.2 := by
  rw [two f _ _ (axis_part f) (by intro z; simp only [slot];split <;> decide),← whole_sq f]
  by_cases ht : f.2=0
  · simp [whole,ht,tail];ring
  rw [tail,if_neg ht]
  ring

end Strip

end FlatGraphs.Strips
end

/-! ## Exactly the source and partner survive the two projections of a strip -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Strip

variable {h : ℕ}

def partner (x : Word h) (j : Fin h) := x + LexBits.axis j

lemma first_next (x : Word h) (j : Fin h) :
    first x (j.val+1) ↔ first x j.val ∧ x j = 0 := by
  constructor
  · intro hx; exact ⟨fun k hk => hx k (by omega),hx j (by omega)⟩
  rintro ⟨hx,hj⟩ k hk
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with ht|ht
  · exact hx k ht
  rw [Fin.ext ht,hj]

lemma partnered (x : Word h) (j : Fin h) :
    source (partner x j) j ↔ first x (j.val+1) := by
  have hh : first (partner x j) j.val ↔ first x j.val := by
    unfold first
    apply forall_congr'
    intro i
    by_cases hi : i.val < j.val
    · simp [hi,partner,LexBits.axis,Fin.ne_of_lt hi]
    simp [hi]
  rw [source,hh,first_next]
  simp [partner,LexBits.axis]

def swap (f : Point h) (j : Fin h) : Point h := (f.1,partner f.2 j)

lemma swap_sign (f z : Point h) (j : Fin h) :
    amp (swap f j) z = amp f z * sign (z.2 j) := by
  simp only [amp,swap,partner,← add_assoc,inner_left]
  rw [comm (LexBits.axis j),axis]
  simp only [sign_add,mul_assoc]

def project (f : Point h) (j : Fin h) :=
  ∑ z : Point h, if source z.1 j then amp f z else 0

lemma sum_source (f : Point h) (j : Fin h) :
    project f j = if source f.2 j then whole f else 0 := by
  rw [project,Fintype.sum_prod_type,sum_eq_single f.2]
  · by_cases h : source f.2 j <;> simp [h,in_strip]
  · intro x _ hx; by_cases h : source x j <;> simp [h,in_strip,hx]
  simp

theorem two_outputs (f : Point h) (j : Fin h) :
    part f (.split j) 0+part f (.split j) 1 = project f j ∧
    part f (.split j) 0-part f (.split j) 1 = project (swap f j) j := by
  unfold part project
  rw [← sum_add_distrib,← sum_sub_distrib]
  constructor <;> apply sum_congr rfl <;> intro z _ <;>
    by_cases hs : source z.1 j <;> rcases binary (z.2 j) with he|he <;>
    simp [hs,slot,swap_sign,he]

/-- Increments are kept unnormalized until the row totals are assembled. -/
def probe (x : Word h) (b : ℕ) : ℝ := if first x b then 1 else 0

def move (x : Word h) (j : ℕ) := probe x (j+1)-probe x j/2

lemma eq_gain {p q r u a b : ℝ} (ha : p+q = a) (hb : p-q = b) (hr : p+q+r = u) :
    p^2+q^2+r^2-u*u = (a^2+b^2)/2 + (u-a)^2-u^2 := by
  rw [← ha,← hb,← hr]
  ring

theorem split_gain (f : Point h) (j : Fin h) :
    gain f (.split j) = vol h * move f.2 j.val := by
  have hy := add_parts f (.split j)
  rw [Fin.sum_univ_three] at hy
  rw [gain,Fin.sum_univ_three,← whole_sq f,
    eq_gain (two_outputs f j).1 (two_outputs f j).2 hy,
    sum_source,sum_source,show (swap f j).2 = partner f.2 j from rfl]
  have hk := whole_sq (swap f j)
  have hf := whole_sq f
  simp only [partnered]
  simp only [move,probe,first_next,source]
  by_cases hh : first f.2 j.val <;> rcases binary (f.2 j) with he|he <;>
    norm_num [hh,he] <;> nlinarith only [hk,hf]

end Strip

end FlatGraphs.Strips
end

/-! ## The one-chain telescoping identity and quantitative endpoints -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Strip

variable {h : ℕ}

def potential (x : Word h) (j : ℕ) := (2:ℝ)^j*probe x j - 1

lemma level (x : Word h) (j : ℕ) :
    (2:ℝ)^(j+1)*move x j = potential x (j+1)-potential x j := by
  unfold potential move; rw [pow_succ];ring

lemma begin_zero (x : Word h) : potential x 0 = 0 := by
  simp [potential,probe,first]

lemma finish_tail (x : Word h) : potential x h = tail x := by
  have he : first x h ↔ x = 0 := by
    exact ⟨fun hf => funext fun i => hf i i.isLt,fun ht i _ => by simp [ht]⟩
  simp only [tail,potential,probe,he,D]
  split <;> ring

lemma pow_le (j : ℕ) : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)

lemma bounded (x : Word h) (j : ℕ) : |potential x j| ≤ (2:ℝ)^j := by
  have := pow_le j
  rw [abs_le,potential,probe]
  split <;> constructor <;> linarith

lemma mass (h : ℕ) : D h ≤ vol h := pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma one (h : ℕ) : 1 ≤ vol h := (pow_le h).trans (mass h)

lemma tail_le (x : Word h) : |tail x| ≤ vol h := by
  rw [← finish_tail]
  exact (bounded x h).trans (mass h)

lemma small (x : Word h) (j : ℕ) : |move x j| ≤ 1/2 := by
  have ht : first x (j+1) → first x j := fun hf i hi => hf i (by omega)
  rw [abs_le,move,probe,probe]
  split_ifs <;> norm_num
  tauto

theorem chain (x : Word h) :
    ∑ j ∈ range h, (4:ℝ)*2^(j+1)*move x j = 4*tail x := by
  simp_rw [mul_assoc,level]
  rw [← Finset.mul_sum,sum_range_sub,finish_tail,begin_zero,sub_zero]

lemma whole_gap (f : Point h) : |2*(whole f-1)| ≤ 4 * vol h := by
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hv := (full_abs f).le.trans (mass h)
  have := one h
  rw [abs_le] at hv
  have ht : |whole f-1| ≤ 2*vol h := abs_le.mpr (by constructor <;> linarith)
  linarith

end Strip

end FlatGraphs.Strips
end

/-! ## Assigning the non-negligible probes to distinct basic powers in one layer -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Strip

variable {h : ℕ}

open Chain

def target (h H e : ℕ) := 2*h+e-(H+3)

def rule (h H e : ℕ) : Shape h :=
  if H+3 ≤ 2*h+e then
    if he : target h H e < h then .split ⟨target h H e,he⟩ else .free
  else .free

/-- A zero-based probe j represents a first one in position j+1.
The matching length is exactly J times its correction coefficient. -/
theorem match_size {H e : ℕ} (he : H+3 ≤ 2*h+e) :
    (2:ℝ)^e * vol h = 4 * 2^H * 2^(target h H e+1) := by
  have hv : vol h = 2^(2*h) := by rw [pow_mul];norm_num [vol]
  have hx : e+2*h = 2+H+(target h H e+1) := by unfold target;omega
  rw [hv,← pow_add,hx,pow_add,pow_add 2 2 H]
  norm_num

def state (x : Word h) (H e : ℕ) :=
  potential x (min h (target h H e))

theorem pay (f : Point h) (H e : ℕ) :
    (2:ℝ)^e * gain f (rule h H e) =
      4*2^H * (state f.2 H (e+1)-state f.2 H e) := by
  by_cases he : H+3 ≤ 2*h+e
  · rw [rule,if_pos he]
    have ht : target h H (e+1) = target h H e+1 := by unfold target;omega
    by_cases hg : target h H e < h
    · rw [dif_pos hg,split_gain,← mul_assoc,match_size he,mul_assoc,level,
        state,state,ht,min_eq_right hg,min_eq_right hg.le]
    rw [dif_neg hg,free_gain,state,state,ht,min_eq_left (by omega),
      min_eq_left (by omega),sub_self,mul_zero,mul_zero]
  have ht : target h H (e+1) = target h H e := by unfold target;omega
  rw [rule,if_neg he,free_gain,state,state,ht,sub_self,mul_zero,mul_zero]

theorem initial_error (x : Word h) (H : ℕ) :
    |4 * (2:ℝ)^H * state x H 0| ≤ vol h := by
  have hv : 0 ≤ vol h := le_trans zero_le_one (one h)
  by_cases he : 2*h ≤ H+3
  · simpa only [state,target,Nat.add_zero,Nat.sub_eq_zero_of_le he,Nat.min_zero,
      begin_zero,mul_zero,abs_zero] using hv
  rw [state,abs_mul,abs_of_pos (by positivity : 0 < 4*(2:ℝ)^H)]
  refine (mul_le_mul_of_nonneg_left (bounded x _) (by positivity : 0 ≤ 4*(2:ℝ)^H)).trans ?_
  have ht : 2+H+min h (target h H 0) ≤ 2*h := by unfold target;omega
  have hk := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ht
  rw [pow_add,pow_add 2 2 H,pow_mul] at hk
  norm_num [vol] at hk ⊢
  exact hk

variable {m : ℕ}

def big (i : Piece m) : Shape h :=
  if i.first then rule h (height m) i.bit else .free

lemma sum_big (f : Point h) (m : ℕ) :
    (∑ i : Piece m, (i.len:ℝ) * gain f (big i)) =
      ∑ e ∈ range (height m), (2:ℝ)^e * gain f (rule h (height m) e) := by
  rw [gather _ (fun e c => if c = 0 then (2:ℝ)^e * gain f (rule h (height m) e) else 0)
    (fun i => by simp [big,Piece.first,Piece.len];split <;> simp)]
  have hx (e : ℕ) : 0 < repetitions m e := by unfold repetitions;omega
  simp only [sum_ite_eq',mem_range,hx,if_true]

theorem one_chain (f : Point h) (m : ℕ) (hh : 3 ≤ h) :
    |(∑ i : Piece m, (i.len:ℝ) * gain f (big i)) - 4*total m*tail f.2| ≤ vol h := by
  have ht : state f.2 (height m) (height m) = tail f.2 := by
    rw [state,min_eq_left (by unfold target;omega),finish_tail]
  rw [sum_big]
  simp_rw [pay f]
  rw [← Finset.mul_sum,sum_range_sub,ht,total,Nat.cast_pow,Nat.cast_ofNat,mul_sub,
    sub_right_comm,sub_self,zero_sub,abs_neg]
  exact initial_error _ _

end Strip

end FlatGraphs.Strips
end
