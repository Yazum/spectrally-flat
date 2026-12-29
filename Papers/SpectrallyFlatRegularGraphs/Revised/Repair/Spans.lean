import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Rectangles
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Oracle

/-! ## Ordered endpoints of consecutive groups -/
namespace FlatGraphs.Rect
open Finset

def breaks (U V a j : ℕ) := U * min j a + V * (j-a)

lemma breaks_mono (U V a : ℕ) : Monotone (breaks U V a) := by
  intro i j hij
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_min_right _ hij))
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hij _))

lemma breaks_step (U V a j : ℕ) :
    breaks U V a (j+1) = breaks U V a j + if j < a then U else V := by
  unfold breaks
  split
  · next h =>
    rw [min_eq_left h,min_eq_left h.le,Nat.sub_eq_zero_of_le h,
      Nat.sub_eq_zero_of_le h.le,mul_zero,add_zero,add_zero,Nat.mul_succ]
  · next h =>
    rw [min_eq_right (by omega),min_eq_right (by omega),
      show j+1-a = j-a+1 by omega,Nat.mul_succ,add_assoc]

end FlatGraphs.Rect

/-! ## Ordered groups of variable positive sizes -/
namespace FlatGraphs.Rect
open Finset

structure Partition (n g : ℕ) where
  p : ℕ → ℕ
  start : p 0 = 0
  finish : p g = n
  mono : Monotone p
  step : ∀ i < g, p i < p (i+1)

namespace Partition
variable {n g : ℕ} (P : Partition n g)

def left (k : Fin g) := P.p k
def right (k : Fin g) := P.p (k.val+1)
def size (k : Fin g) := P.right k - P.left k

lemma part (k : Fin g) : P.left k < P.right k := P.step _ k.isLt

lemma upper (k : Fin g) : P.right k ≤ n :=
  (P.mono k.isLt).trans_eq P.finish

lemma positive (k : Fin g) : 0 < P.size k := Nat.sub_pos_of_lt (P.part k)

lemma order {k l : Fin g} (h : k < l) : P.right k ≤ P.left l := P.mono h

lemma next {k l : Fin g} (h : l.val = k.val+1) : P.right k = P.left l :=
  congrArg P.p h.symm

def locate (i : Fin n) : Fin g :=
  ⟨Prefix.unrank P.p g i.val,(Prefix.unrank_spec P.start (show i.val < P.p g by rw [P.finish]; exact i.isLt)).1⟩

lemma location (i : Fin n) : P.left (P.locate i) ≤ i.val ∧ i.val < P.right (P.locate i) :=
  (Prefix.unrank_spec P.start (show i.val < P.p g by rw [P.finish]; exact i.isLt)).2

lemma locate_eq {i : Fin n} {k : Fin g} (h : P.left k ≤ i.val ∧ i.val < P.right k) :
    P.locate i = k := Fin.ext (Prefix.unrank_eq P.start P.mono k.isLt h)

def place (k : Fin g) (u : Fin (P.size k)) : Fin n :=
  ⟨P.left k+u.val,by
    have hl := u.isLt
    unfold size at hl
    have := P.upper k
    omega⟩

lemma locate_place (k : Fin g) (u : Fin (P.size k)) :
    P.locate (P.place k u) = k := by
  apply P.locate_eq
  have hl := u.isLt
  unfold size at hl
  simp only [place]
  omega

lemma place_inj (k : Fin g) : Function.Injective (P.place k) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def base (k : Fin g) := P.place k ⟨0,P.positive k⟩

lemma image_part (k : Fin g) :
    univ.image (P.place k) = slice n (P.left k) (P.right k) := by
  ext i
  rw [mem_image,mem_slice]
  constructor
  · rintro ⟨u,_,rfl⟩
    have h := P.location (P.place k u)
    rwa [P.locate_place] at h
  · intro hi
    refine ⟨⟨i.val-P.left k,by unfold size; omega⟩,mem_univ _,Fin.ext ?_⟩
    exact Nat.add_sub_of_le hi.1

theorem sum_part {M : Type*} [AddCommMonoid M] (k : Fin g) (f : Fin n → M) :
    ∑ i ∈ slice n (P.left k) (P.right k), f i = ∑ u, f (P.place k u) := by
  rw [← P.image_part,sum_image (P.place_inj k).injOn]

end Partition
end FlatGraphs.Rect

/-! ## Counting within one group in its local coordinates -/
namespace FlatGraphs.Rect.Partition
open Finset
variable {n g : ℕ} (P : Partition n g)

def block (B : Board n) (k : Fin g) : Board (P.size k) :=
  fun i j => B (P.place k i) (P.place k j)

lemma sum_inside {M : Type*} [AddCommMonoid M] (k : Fin g)
    (f : Fin n → M) {x y : ℕ} (hx : P.left k ≤ x) (hy : y ≤ P.right k) :
    ∑ i ∈ slice n x y, f i =
      ∑ i ∈ slice (P.size k) (x-P.left k) (y-P.left k), f (P.place k i) := by
  have he : slice n x y =
      (slice (P.size k) (x-P.left k) (y-P.left k)).image (P.place k) := by
    ext i
    rw [mem_slice,mem_image]
    constructor
    · intro hi
      refine ⟨⟨i.val-P.left k,by unfold size; omega⟩,mem_slice.mpr ?_,Fin.ext ?_⟩
      · dsimp only
        omega
      · exact Nat.add_sub_of_le (hx.trans hi.1)
    · rintro ⟨j,hj,rfl⟩
      rw [mem_slice] at hj
      simp only [place]
      omega
  rw [he,sum_image (P.place_inj k).injOn]

lemma local_edges (B : Board n) (k : Fin g)
    {a b x y : ℕ} (ha : P.left k ≤ a) (hb : b ≤ P.right k)
    (hx : P.left k ≤ x) (hy : y ≤ P.right k) :
    edges B a b x y = edges (P.block B k)
      (a-P.left k) (b-P.left k) (x-P.left k) (y-P.left k) := by
  rw [edges,edges,P.sum_inside k _ ha hb]
  exact sum_congr rfl (fun _ _ => P.sum_inside k _ hx hy)

lemma within_iff (k : Fin g) (i : Fin n) :
    i ∈ slice n (P.left k) (P.right k) ↔ P.locate i = k := by
  rw [mem_slice]
  exact ⟨fun h => P.locate_eq h,by rintro rfl; exact P.location i⟩

lemma crossing {x y : ℕ} {k : Fin g} (hl : P.left k < x) (hr : x ≤ P.right k)
    (hxy : x ≤ y) {i j : Fin n} (hi : i.val < x) (hj : y ≤ j.val) :
    P.locate i ≤ k ∧ k ≤ P.locate j := by
  constructor
  · by_contra! h
    exact hi.not_ge (hr.trans ((P.order h).trans (P.location i).1))
  · by_contra! h
    exact (P.location j).2.not_ge (((P.order h).trans hl.le).trans (hxy.trans hj))

lemma crossing_same {x y : ℕ} {k : Fin g} (hl : P.left k < x) (hr : x ≤ P.right k)
    (hxy : x ≤ y) {i j : Fin n} (hi : i.val < x) (hj : y ≤ j.val) :
    P.locate i = P.locate j ↔ P.left k ≤ i.val ∧ j.val < P.right k := by
  obtain ⟨h₁,h₂⟩ := P.crossing hl hr hxy hi hj
  constructor
  · intro he
    have hm := le_antisymm h₁ (he.symm ▸ h₂)
    have hm' := he.symm.trans hm
    exact ⟨by rw [← hm]; exact (P.location i).1,by rw [← hm']; exact (P.location j).2⟩
  · rintro ⟨hi',hj'⟩
    exact (P.locate_eq ⟨hi',hi.trans_le hr⟩).trans
      (P.locate_eq ⟨hl.le.trans (hxy.trans hj),hj'⟩).symm

end FlatGraphs.Rect.Partition

/-! ## Endpoints, final remainder and equitable thirds -/
noncomputable section
namespace FlatGraphs.Triangle
open Rect

variable {n R h : ℕ}

/-- There are exactly this many groups, including the last, possibly enlarged one. -/
def groups (n R : ℕ) := n / (30*R)

def cut (n R j : ℕ) := if j < groups n R then j*(30*R) else n

lemma cut_le (n R j : ℕ) : cut n R j ≤ n := by
  unfold cut
  split
  · next h =>
    exact (Nat.mul_le_mul_right _ h.le).trans (Nat.div_mul_le_self _ _)
  · exact le_rfl

def blocks (hr : 500 ≤ R) (hn : 30*R ≤ n) : Partition n (groups n R) where
  p := cut n R
  start := by
    rw [cut,if_pos (show 0 < groups n R from Nat.div_pos hn (by omega)),zero_mul]
  finish := by simp [cut]
  mono := by
    intro i j hij
    by_cases h : j < groups n R
    · rw [cut,cut,if_pos h,if_pos (hij.trans_lt h)]
      exact Nat.mul_le_mul_right _ hij
    · rw [show cut n R j = n by simp [cut,h]]
      exact cut_le _ _ _
  step i hi := by
    have hl : (i+1)*(30*R) ≤ n :=
      (Nat.mul_le_mul_right (30*R) hi).trans (Nat.div_mul_le_self _ _)
    rw [cut,if_pos hi,cut]
    rw [Nat.succ_mul] at hl
    split
    · rw [Nat.succ_mul _ (30*R)]; omega
    · omega

section Layout
variable (hr : 500 ≤ R) (hn : 30*R ≤ n)

theorem block_size (k : Fin (groups n R)) :
    30*R ≤ (blocks hr hn).size k ∧ (blocks hr hn).size k < 60*R := by
  change 30*R ≤ cut n R (k.val+1) - cut n R k ∧
    cut n R (k.val+1) - cut n R k < 60*R
  rw [cut,cut,if_pos k.isLt]
  split
  · rw [Nat.succ_mul _ (30*R)]; omega
  next he =>
    have hk : k.val+1 = groups n R := by omega
    have hl : (k.val+1)*(30*R) ≤ n := by rw [hk]; exact Nat.div_mul_le_self _ _
    have hu : n < (k.val+1+1)*(30*R) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < 30*R)).mp (by change groups n R < _; omega)
    rw [Nat.succ_mul] at hl
    rw [Nat.succ_mul _ (30*R),Nat.succ_mul _ (30*R)] at hu
    omega

end Layout

def cells (hh : 3 ≤ h) : Partition h 3 where
  p := breaks (h/3+1) (h/3) (h%3)
  start := by simp [breaks]
  finish := by
    rw [breaks,min_eq_right (by omega),add_mul,one_mul,add_right_comm,← mul_add]
    rw [show h%3+(3-h%3) = 3 by omega]
    omega
  mono := breaks_mono _ _ _
  step j _ := by rw [breaks_step]; split <;> omega

theorem cell_size (hh : 3 ≤ h) (i : Fin 3) :
    (cells hh).size i = h/3 + if i.val < h%3 then 1 else 0 := by
  change breaks (h/3+1) (h/3) (h%3) (i.val+1) - breaks (h/3+1) (h/3) (h%3) i.val = _
  rw [breaks_step,Nat.add_sub_cancel_left]
  split <;> omega

end FlatGraphs.Triangle
end
