import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Range

/-! ## §5.1. Basic and optional copies of the same length, encoded by digits of m+1 -/
noncomputable section
namespace FlatGraphs.Strips
open Finset

namespace Chain

def height (m : ℕ) := Nat.log 2 (m+1)
def total (m : ℕ) := 2^height m
def repetitions (m e : ℕ) := 1+((m+1)/2^e)%2
def done (m e : ℕ) := (m+1)/2^e-1
def start (m e : ℕ) := 2^(e+1)*done m (e+1)
def finish (m e : ℕ) := 2^e*done m e

variable (m : ℕ)

lemma lower : total m ≤ m+1 := Nat.pow_log_le_self _ (by omega)
lemma upper : m+1 < 2*total m := by
  rw [total,← pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide) _

lemma basic_span : total m - 1 ≤ m ∧ m ≤ 2*(total m-1) := by
  have := lower m
  have := upper m
  omega

lemma rep (e : ℕ) : repetitions m e = 1 ∨ repetitions m e = 2 := by
  unfold repetitions; omega

lemma copies {e : ℕ} (h : e < height m) :
    repetitions m e = 1 + ((m - (total m - 1))/2^e)%2 := by
  have h₀ : 0 < total m := pow_pos (by decide) _
  have h₁ := lower m
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h
  have hb : m+1 = m - (total m - 1) + total m := by omega
  have hd : total m = 2^e * (2*2^a) := by
    unfold total; rw [ha,pow_add,pow_succ];ring
  rw [repetitions,hb]
  rw [hd]
  rw [Nat.add_mul_div_left _ _ (pow_pos (by decide : 0< (2:ℕ)) _)]
  omega

lemma done_zero : done m 0 = m := by simp [done]
lemma done_top : done m (height m) = 0 := by
  have ht := (Nat.div_lt_iff_lt_mul
    (show 0 < total m from pow_pos (by decide) _)).mpr (upper m)
  change (m+1)/total m-1 = 0
  omega

lemma recurrence {e : ℕ} (h : e < height m) :
    done m e = 2*done m (e+1)+repetitions m e := by
  have hh : 1 ≤ (m+1)/2^(e+1) := (Nat.le_div_iff_mul_le (pow_pos (by decide) _)).mpr
    (by rw [one_mul];exact (Nat.pow_le_pow_right (by decide) h).trans (lower m))
  unfold done repetitions
  rw [pow_succ,← Nat.div_div_eq_div_mul] at hh ⊢
  omega

lemma concat {e : ℕ} (h : e < height m) :
    start m e + repetitions m e*2^e = finish m e := by
  rw [start,finish,recurrence m h,pow_succ]
  ring

lemma start_zero : finish m 0 = m := by rw [finish,done_zero, pow_zero,one_mul]
lemma finish_top : finish m (height m) = 0 := by rw [finish,done_top,mul_zero]

lemma anti {e f : ℕ} (he : e ≤ f) (hf : f ≤ height m) : finish m f ≤ finish m e := by
  induction f, he using Nat.le_induction with
  | base => exact le_rfl
  | succ f _ ih =>
    apply le_trans _ (ih (by omega))
    change start m f ≤ _
    rw [← concat m hf]
    exact Nat.le_add_right _ _

lemma remaining {e : ℕ} (he : e ≤ height m) :
    finish m e + (2^e-1) ≤ m := by
  have h : 1 ≤ (m+1)/2^e := (Nat.le_div_iff_mul_le (pow_pos (by decide) _)).mpr
    (by rw [one_mul];exact (Nat.pow_le_pow_right (by decide) he).trans (lower m))
  have hh := Nat.mul_div_le (m+1) (2^e)
  have ht : 1 ≤ (2:ℕ)^e := Nat.one_le_pow _ _ (by decide)
  have hm := Nat.le_mul_of_pos_right (2^e) h
  rw [finish,done,Nat.mul_sub, mul_one]
  omega

end Chain

end FlatGraphs.Strips
end

/-! ## Ordered length positions, prefix multipliers and the basic-copy total -/
noncomputable section
namespace FlatGraphs.Strips
open Finset

namespace Chain

abbrev Piece (m : ℕ) := Σ e : Fin (height m), Fin (repetitions m e)
variable {m : ℕ}

namespace Piece
variable (i : Piece m)
abbrev bit := i.1.val
abbrev copy := i.2.val
abbrev len := 2^i.bit
def atRank := start m i.bit + i.copy*i.len
def k := 2*done m (i.bit+1)+i.copy+1
def first : Prop := i.copy = 0
instance : Decidable i.first := by unfold first;infer_instance

lemma index : i.bit < height m := i.1.isLt
lemma here : i.copy < repetitions m i.bit := i.2.isLt
lemma once : i.copy ≤ 1 := by have := i.here;rcases rep m i.bit with h|h <;> omega
lemma pos : 0 < i.len := pow_pos (by decide) _
lemma bound : i.atRank+i.len ≤ finish m i.bit := by
  rw [atRank,← concat m i.index,add_assoc,← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ i.here) _
lemma fits : i.atRank+i.len ≤ m :=
  i.bound.trans ((anti m (Nat.zero_le _) i.index.le).trans_eq (start_zero m))
lemma start_eq : i.k*i.len = i.atRank+i.len := by
  rw [k,atRank,start,len,pow_succ];ring
lemma k_le : i.k ≤ m :=
  (Nat.le_mul_of_pos_right i.k i.pos).trans (i.start_eq.le.trans i.fits)

lemma earlier (j : Piece m) (h : j.bit < i.bit) : i.atRank+i.len ≤ j.atRank :=
  i.bound.trans ((anti m h i.index.le).trans (Nat.le_add_right _ _))

lemma diff (j : Piece m) (h : i ≠ j) :
    i.atRank+i.len ≤ j.atRank ∨ j.atRank+j.len ≤ i.atRank := by
  rcases lt_trichotomy i.bit j.bit with hl|he|hr
  · exact .inr (j.earlier i hl)
  · obtain ⟨e,u⟩ := i
    obtain ⟨f,v⟩ := j
    have hef : e = f := Fin.ext he
    subst f
    rcases lt_trichotomy u.val v.val with hl|he|hr
    · left
      rw [atRank,atRank,add_assoc,← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _
    · exact (h (by rw [Fin.ext he])).elim
    · right
      rw [atRank,atRank,add_assoc,← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _
  · exact .inl (i.earlier j hr)

end Piece

theorem gather {A : Type*} [AddCommMonoid A] (f : Piece m → A)
    (g : ℕ → ℕ → A) (he : ∀ i, f i = g i.bit i.copy) :
    ∑ i, f i = ∑ e ∈ range (height m), ∑ c ∈ range (repetitions m e), g e c := by
  rw [Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun e _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun c _ => he ⟨e,c⟩

lemma length_sum (m : ℕ) : ∑ i : Piece m, i.len = m := by
  rw [gather _ (fun e _ => 2^e) (fun _ => rfl)]
  simp only [sum_const,card_range,smul_eq_mul]
  have ha (j : ℕ) (hj : j ≤ height m) :
      (∑ e ∈ range j, repetitions m e * 2^e) + finish m j = m := by
    induction j with
    | zero => simp [start_zero]
    | succ j ih =>
      rw [sum_range_succ,add_assoc,add_comm (repetitions m j*2^j),show finish m (j+1) = start m j from rfl,concat m hj]
      exact ih (by omega)
  simpa [finish_top] using ha _ le_rfl

lemma piece_sum (m : ℕ) : Fintype.card (Piece m) ≤ 2*height m := by
  rw [Fintype.card_sigma]
  apply le_trans (b := ∑ _e : Fin (height m), 2)
  · apply sum_le_sum
    intro e _
    rw [Fintype.card_fin]
    rcases rep m e with h|h <;> omega
  simp [mul_comm]

lemma basic_sum (m : ℕ) : ∑ i : Piece m, (if i.first then i.len else 0) = total m-1 := by
  rw [gather (fun i : Piece m => if i.first then i.len else 0) (fun e c => if c = 0 then 2^e else 0) (fun _ => rfl)]
  have ht (e : ℕ) : 0 < repetitions m e := by unfold repetitions;omega
  simp only [sum_ite_eq',mem_range,ht,if_true,total]
  have ha (j : ℕ) : (∑ e ∈ range j, 2^e) + 1 = 2^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [sum_range_succ,pow_succ];omega
  have := ha (height m)
  omega

end Chain

end FlatGraphs.Strips
end

/-! ## A greedy subcollection of any target weight up to m, with the first copy first -/
noncomputable section
namespace FlatGraphs.Strips
open Finset

namespace Chain

def left (m b e : ℕ) : ℕ :=
  if e < height m then
    let r := left m b (e+1)
    r-min (repetitions m e) (r/2^e)*2^e
  else b
termination_by height m-e

def take (m b e c : ℕ) : Bool := decide ((c+1)*2^e ≤ left m b (e+1))
def picked {m : ℕ} (b : ℕ) (i : Piece m) := take m b i.bit i.copy

variable {m b : ℕ}

lemma left_top (m b : ℕ) : left m b (height m) = b := by rw [left,if_neg (lt_irrefl _)]

lemma greedy_step (m b : ℕ) {e : ℕ} (he : e < height m) :
    (∑ c ∈ range (repetitions m e), if take m b e c then 2^e else 0) + left m b e =
      left m b (e+1) := by
  let r := left m b (e+1)
  have hf : (range (repetitions m e)).filter (fun c => take m b e c = true) =
      range (min (repetitions m e) (r/2^e)) := by
    ext c
    simp only [mem_filter,mem_range,take,decide_eq_true_eq,lt_min_iff,←
      Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^e)]
    rfl
  rw [← sum_filter,hf,sum_const,card_range,smul_eq_mul,left,if_pos he]
  exact Nat.add_sub_of_le ((Nat.mul_le_mul_right _ (min_le_right _ _)).trans
    (Nat.div_mul_le_self _ _))

lemma fits_left (hb : b ≤ m) {e : ℕ} (he : e ≤ height m) :
    left m b e + finish m e ≤ m := by
  induction he using Nat.decreasingInduction with
  | self => rw [left_top,finish_top,add_zero];exact hb
  | of_succ e he ih =>
    rw [left,if_pos he]
    dsimp only
    by_cases hl : repetitions m e ≤ left m b (e+1)/2^e
    · rw [min_eq_left hl,← concat m he]
      have ht := (Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^e)).mp hl
      change _ + start m e ≤ _ at ih
      omega
    · rw [min_eq_right (le_of_not_ge hl),← Nat.mod_eq_sub_div_mul]
      have := Nat.mod_lt (left m b (e+1)) (pow_pos (by decide : 0 < (2:ℕ)) e)
      have := remaining m he.le
      omega

theorem greedy (hb : b ≤ m) :
    ∑ i : Piece m, (if picked b i then i.len else 0) = b := by
  rw [gather (fun i : Piece m => if picked b i then i.len else 0) (fun e c => if take m b e c then 2^e else 0) (fun _ => rfl)]
  have ha (j : ℕ) (hj : j ≤ height m) :
      (∑ e ∈ range j, ∑ c ∈ range (repetitions m e), if take m b e c then 2^e else 0) =
      left m b j := by
    induction j with
    | zero =>
      have hh := fits_left hb (Nat.zero_le _)
      rw [start_zero] at hh
      rw [sum_range_zero];omega
    | succ j ih =>
      rw [sum_range_succ,ih (by omega),add_comm,greedy_step m b hj]
  rw [ha _ le_rfl,left_top]

lemma first_rule (m b e : ℕ) :
    (take m b e 0 ↔ 2^e ≤ left m b (e+1)) ∧
    (take m b e 1 ↔ 2^e ≤ left m b (e+1) - if take m b e 0 then 2^e else 0) := by
  simp only [take,decide_eq_true_eq,Nat.zero_add,Nat.one_mul]
  have := pow_pos (by decide : 0 < (2:ℕ)) e
  rw [show (1:ℕ)+1=2 from rfl]
  exact ⟨trivial, by split <;> omega⟩

end Chain

end FlatGraphs.Strips
end
