import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Bases

/-! ## Walsh coefficients of a real function -/

noncomputable section
namespace FlatGraphs.Fourier
open Finset
variable {E : Type*} [AddCommGroup E] [Module Bit E] [Fintype E] [Fintype (Labels E)]

def coeff (f : Labels E → ℝ) (c : E) :=
  (∑ l, f l * sign (l c)) / (Fintype.card E : ℝ)

end FlatGraphs.Fourier
end

/-! ## Intervals of free binary coordinates, including zero-dimensional prefixes -/
namespace FlatGraphs.Words
open Coarse Fourier Finset

variable {d l a k : ℕ}

def get (v : Word d) (i : ℕ) := if h : i < d then v ⟨i,h⟩ else 0
def readAt (a k : ℕ) (v : Word d) : Word k := fun i => get v (a+i.val)
def place (d a : ℕ) (w : Word l) : Word d :=
  fun i => if a ≤ i.val then get w (i.val-a) else 0

def region (d a l : ℕ) : Finset (Word d) :=
  univ.filter (fun v => ∀ i : Fin d, v i ≠ 0 → a ≤ i.val ∧ i.val < a+l)

abbrev prefixSpace (d p : ℕ) := region d 0 p

theorem get_inside (v : Word d) {i : ℕ} (hi : i < d) : get v i = v ⟨i,hi⟩ :=
  dif_pos hi

theorem mem_region {v : Word d} :
    v ∈ region d a l ↔ ∀ i : Fin d, v i ≠ 0 → a ≤ i.val ∧ i.val < a+l := by
  simp [region]

lemma place_mem (d a : ℕ) (w : Word l) : place d a w ∈ region d a l := by
  apply mem_region.mpr
  intro i hi
  simp only [place,get] at hi
  split_ifs at hi <;> first | contradiction | omega

lemma place_read {v : Word d} (hv : v ∈ region d a l) :
    place d a (readAt a l v) = v := by
  funext i
  rw [place]
  by_cases hi : a ≤ i.val ∧ i.val < a+l
  · rw [if_pos hi.1,get_inside _ (by omega),readAt]
    dsimp
    rw [Nat.add_sub_of_le hi.1]
    exact get_inside _ i.isLt
  · have hz : v i = 0 := Classical.byContradiction fun h => hi (mem_region.mp hv i h)
    rw [hz]
    split
    · rw [get,dif_neg (by omega)]
    · rfl

theorem read_place (h : a+l ≤ d) (w : Word l) :
    readAt a l (place d a w) = w := by
  funext i
  rw [readAt,get_inside _ (by omega),place]
  simp only [Nat.le_add_right,if_true,Nat.add_sub_cancel_left]
  exact get_inside _ i.isLt

theorem region_card (h : a+l ≤ d) : (region d a l).card = 2^l := by
  rw [← word_count,← card_univ]
  apply card_bij (fun v _ => readAt a l v)
  · exact fun _ _ => mem_univ _
  · intro v hv w hw he
    exact (place_read hv).symm.trans ((congrArg (place d a) he).trans (place_read hw))
  · exact fun w _ => ⟨place d a w,place_mem _ _ _,read_place h _⟩

end FlatGraphs.Words

/-! ## Walsh coefficients of binary cylinders, including the empty prefix -/
noncomputable section
namespace FlatGraphs.LexBits
open Fourier Coarse Finset Words
variable {k p : ℕ}

def cylinder (y : Labels (Word k)) (p : ℕ) (l : Labels (Word k)) :=
  (∑ x ∈ prefixSpace k p, sign (y x) * sign (l x)) / 2^p

def Matches (y l : Labels (Word k)) (p : ℕ) : Prop :=
  ∀ i : Fin k, i.val < p → word y i = word l i

variable {y l : Labels (Word k)}

lemma value {c : Word k} (he : Matches y l p) (hc : c ∈ prefixSpace k p) : y c = l c := by
  rw [apply_eq,apply_eq l]
  apply sum_congr rfl
  intro i _
  by_cases hi : c i = 0
  · simp [hi]
  · rw [he i (by have := mem_region.mp hc i hi;omega)]

lemma inside (hp : p ≤ k) (he : Matches y l p) : cylinder y p l = 1 := by
  have ht (c) (hc : c ∈ prefixSpace k p) : sign (y c) * sign (l c) = 1 := by
    rw [value he hc,sq_sign]
  rw [cylinder,sum_congr rfl ht,sum_const,region_card (show 0+p ≤ k by omega),nsmul_eq_mul]
  push_cast
  rw [mul_one,div_self (by positivity)]

lemma shift_mem (i : Fin k) (hi : i.val < p) {x : Word k} (hx : x ∈ prefixSpace k p) :
    x + axis i ∈ prefixSpace k p := by
  apply mem_region.mpr
  intro j hj
  by_cases he : j = i
  · subst j;exact ⟨Nat.zero_le _,by omega⟩
  · exact mem_region.mp hx _ (by simpa [axis,Pi.single_apply,he] using hj)

lemma outside (he : ¬ Matches y l p) : cylinder y p l = 0 := by
  unfold Matches at he
  push Not at he
  obtain ⟨i,hi,hd⟩ := he
  let f : Word k → ℝ := fun x => sign (y x) * sign (l x)
  have hu : ∑ x ∈ prefixSpace k p, f (x + axis i) = ∑ x ∈ prefixSpace k p, f x := by
    apply sum_bij' (fun x _ => x + axis i) (fun x _ => x + axis i)
    · exact fun _ hx => shift_mem i hi hx
    · exact fun _ hx => shift_mem i hi hx
    · intro x _
      funext j
      simp only [Pi.add_apply,add_assoc,show ∀ a : Bit, a+a = 0 by decide,add_zero]
    · intro x _
      funext j
      simp only [Pi.add_apply,add_assoc,show ∀ a : Bit, a+a = 0 by decide,add_zero]
    · exact fun _ _ => rfl
  have hn : sign (y (axis i)) * sign (l (axis i)) = -1 := by
    rw [← sign_sub]
    exact if_neg (sub_ne_zero.mpr hd)
  have hf (x : Word k) : f (x + axis i) = -f x := by
    dsimp only [f]
    rw [map_add,map_add,sign_add,sign_add,mul_mul_mul_comm,hn,mul_neg_one]
  simp_rw [hf,sum_neg_distrib] at hu
  have hz : ∑ x ∈ prefixSpace k p, f x = 0 := by linarith
  exact (congrArg (fun a : ℝ => a / 2^p) hz).trans (zero_div _)

variable [Fintype (Labels (Word k))]

theorem coeff_cylinder (y : Labels (Word k)) (p : ℕ) (c : Word k) :
    coeff (cylinder y p) c = if c ∈ prefixSpace k p then sign (y c) / 2^p else 0 := by
  simp only [coeff,cylinder,div_mul_eq_mul_div,sum_mul,mul_assoc]
  rw [← sum_div,sum_comm]
  simp_rw [← mul_sum,orth_dual]
  simp [card_labels, mul_ite, sum_ite_eq']
  split <;> field_simp
  simp

end FlatGraphs.LexBits
end

/-! ## Exact disjoint cylinder expansion of every initial interval -/
noncomputable section
namespace FlatGraphs.LexBits
open Fourier Coarse Finset Words
variable {k : ℕ}

def initial (y l : Labels (Word k)) : ℝ := if rank l < rank y then 1 else 0

def piece (y : Labels (Word k)) (i : Fin k) (l : Labels (Word k)) : ℝ :=
  if word y i = 1 then cylinder (y + test i) (i.val+1) l else 0

lemma test_word (i j : Fin k) (y : Labels (Word k)) :
    word (y+test i) j = word y j + if j = i then 1 else 0 := by
  simp [word,test,axis,Pi.single_apply,eq_comm]

lemma match_flip {y l : Labels (Word k)} {i : Fin k} (hy : word y i = 1) :
    Matches (y + test i) l (i.val+1) ↔ Earlier l y i := by
  constructor
  · intro h
    refine ⟨?_,hy,fun j hj => ?_⟩
    · have he := h i (by omega)
      rw [test_word,if_pos rfl,hy,show (1:Bit)+1 = 0 by decide] at he
      exact he.symm
    · have he := h j (by omega)
      rw [test_word,if_neg hj.ne,add_zero] at he
      exact he.symm
  · intro h j hj
    rw [test_word]
    by_cases he : j = i
    · subst j
      rw [if_pos rfl,hy,h.1]
      decide
    · rw [if_neg he,add_zero]
      exact (h.2.2 j (by omega)).symm

theorem piece_eq (y l : Labels (Word k)) (i : Fin k) :
    piece y i l = 1 ↔ Earlier l y i := by
  rw [piece]
  by_cases hy : word y i = 1
  · rw [if_pos hy,← match_flip hy]
    by_cases h : Matches (y+test i) l (i.val+1)
    · exact iff_of_true (inside i.isLt h) h
    · rw [outside h]
      exact iff_of_false zero_ne_one h
  · rw [if_neg hy]
    exact iff_of_false zero_ne_one (fun h => hy h.2.1)

theorem piece_zero {y l : Labels (Word k)} {i : Fin k} (h : ¬ Earlier l y i) :
    piece y i l = 0 := by
  rw [piece]
  split
  · next hy => exact outside (mt (match_flip hy).mp h)
  · rfl

theorem decompose (y l : Labels (Word k)) : initial y l = ∑ i, piece y i l := by
  rw [initial]
  split
  · next h =>
    obtain ⟨i,hi⟩ := earlier_iff.mp h
    rw [sum_eq_single i (fun j _ hj => piece_zero fun he => hj (he.unique hi))
      (by simp),(piece_eq _ _ _).mpr hi]
  · next h =>
    exact (sum_eq_zero (fun _ _ => piece_zero (fun he => h he.lt))).symm

variable [Fintype (Labels (Word k))]

theorem coeff_piece (y : Labels (Word k)) (i : Fin k) (c : Word k) :
    coeff (piece y i) c = if word y i = 1 ∧ c ∈ prefixSpace k (i.val+1)
      then sign (y c) * sign (c i) / 2^(i.val+1) else 0 := by
  by_cases h : word y i = 1
  · rw [show piece y i = cylinder (y + test i) (i.val+1) by funext l; simp [piece,h],
      coeff_cylinder]
    simp [h,sign_add,test]
  · simp [coeff,piece,h]

theorem coeff_initial (y : Labels (Word k)) (c : Word k) :
    coeff (initial y) c = ∑ i, coeff (piece y i) c := by
  simp only [coeff,decompose,sum_mul]
  rw [sum_comm,← sum_div]

end FlatGraphs.LexBits
end
