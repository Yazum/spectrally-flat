import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Rectangles
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Oracle

/-! ## The rectangle counter -/
namespace FlatGraphs

theorem Ranks.sorted {n d : ℕ} (r : Ranks n d) (v : Fin n) : StrictMono (r.query v) := by
  intro i j hij
  apply lt_of_not_ge
  intro h
  have he := r.mono v (show (r.query v j).val ≤ (r.query v i).val from h)
  rw [(r.query_spec v j).1,(r.query_spec v i).1] at he
  exact hij.not_ge he

namespace Rect

abbrev Counter := ℕ → ℕ → ℕ → ℕ → ℕ

def entries (n : ℕ) (c : Counter) : Board n :=
  fun i j => c i (i.val+1) j (j.val+1)

variable {n d : ℕ}

structure Simple (B : Board n) (d : ℕ) : Prop where
  symm : B.IsSymm
  bit : ∀ i j, B i j ≤ 1
  loopless : ∀ i, B i i = 0
  degree : ∀ i, ∑ j, B i j = d

structure Sorted (n d : ℕ) where
  count : Counter
  simple : Simple (entries n count) d
  exact_count : ∀ a b x y, count a b x y = edges (entries n count) a b x y

def checked {B : Board n} (h : Simple B d) (c : Counter)
    (hc : ∀ a b x y, c a b x y = edges B a b x y) : Sorted n d := by
  have he : entries n c = B := by
    ext i j
    exact (hc _ _ _ _).trans (offset B i j)
  exact ⟨c,he.symm ▸ h,by rw [he]; exact hc⟩

namespace Sorted
variable (S : Sorted n d)

def rank (i : Fin n) (t : ℕ) := S.count i (i.val+1) 0 t

def member (i j : Fin n) : Bool := decide (0 < S.count i (i.val+1) j (j.val+1))

lemma rank_sum (i : Fin n) (t : ℕ) :
    S.rank i t = ∑ j ∈ slice n 0 t, entries n S.count i j :=
  (S.exact_count _ _ _ _).trans (row_sum _ _ _ _)

theorem step (i j : Fin n) :
    S.rank i (j.val+1) = S.rank i j + entries n S.count i j := by
  rw [rank,rank,S.exact_count,S.exact_count,extend_prefix]

def ranks : Ranks n d where
  count := S.rank
  start i := by rw [rank_sum,empty le_rfl,Finset.sum_empty]
  total i := by rw [rank_sum,full,S.simple.degree]
  mono i x y h := by
    rw [rank_sum,rank_sum]
    exact Finset.sum_le_sum_of_subset (fun j hj => mem_slice.mpr
      ⟨Nat.zero_le _,(mem_slice.mp hj).2.trans_le h⟩)
  step i j := by rw [step]; exact Nat.add_le_add_left (S.simple.bit i j) _
  loopless i := by rw [step,S.simple.loopless,add_zero]
  symmetric i j h := by
    rw [step] at h
    rw [step,show entries n S.count j i = entries n S.count i j from
      congrFun (congrFun S.simple.symm.eq i) j]
    omega

def oracle := S.ranks.oracle

theorem adjacent (i j : Fin n) :
    S.oracle.graph.Adj i j ↔ 0 < entries n S.count i j := by
  rw [oracle,Ranks.oracle_adj]
  change S.rank i j < S.rank i (j.val+1) ↔ _
  rw [step]
  omega

theorem membership (i j : Fin n) : S.member i j ↔ S.oracle.graph.Adj i j := by
  rw [member,decide_eq_true_eq,S.adjacent]
  rfl

theorem ordered (v : Fin n) : StrictMono (S.oracle.get v) := S.ranks.sorted v

theorem rank_get (v : Fin n) (i : Fin d) : S.rank v (S.oracle.get v i) = i.val :=
  (S.ranks.query_spec v i).1

theorem get_iff (v w : Fin n) (i : Fin d) :
    S.oracle.get v i = w ↔ S.member v w ∧ S.rank v w = i.val := by
  rw [membership]
  constructor
  · rintro rfl
    exact ⟨⟨i,rfl⟩,S.rank_get v i⟩
  · rintro ⟨⟨j,rfl⟩,hj⟩
    rw [rank_get] at hj
    rw [Fin.ext hj]

theorem matrix : S.oracle.graph.adjMatrix ℕ = entries n S.count := by
  ext i j
  simp only [SimpleGraph.adjMatrix_apply,S.adjacent]
  have := S.simple.bit i j
  split <;> omega

theorem counts (a b x y : ℕ) :
    S.count a b x y = edges (S.oracle.graph.adjMatrix ℕ) a b x y := by
  rw [S.matrix,S.exact_count]

end Sorted
end Rect
end FlatGraphs

/-! ## Counting rectangles by differences of prefixes -/
namespace FlatGraphs.Rect
open Finset
variable {n d : ℕ} {B : Board n}

def headCount (B : Board n) (x y : ℕ) := edges B 0 x 0 y

theorem Simple.head (h : Simple B d) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) :
    headCount B x y + edges B 0 x y n = x*d := by
  rw [headCount,← right_split B (Nat.zero_le y) hy,edges,full]
  simp only [h.degree,sum_const,smul_eq_mul,slice_card hx,Nat.sub_zero]

theorem four_corners (B : Board n) {a b x y : ℕ} (ha : a ≤ b) (hx : x ≤ y) :
    edges B a b x y =
      headCount B b y + headCount B a x - (headCount B a y + headCount B b x) := by
  simp only [headCount]
  rw [left_split B (Nat.zero_le a) ha 0 y,left_split B (Nat.zero_le a) ha 0 x,
    right_split B (Nat.zero_le x) hx a b]
  omega

lemma clipped (B : Board n) (a b x y : ℕ) :
    edges B a b x y = edges B (min n a) (min n b) (min n x) (min n y) := by
  have e (u v : ℕ) : slice n (min n u) (min n v) = slice n u v := by
    ext i
    rw [mem_slice,mem_slice]
    omega
  rw [edges,edges,e,e]

def separateHead (d : ℕ) (f : ℕ → ℕ → ℕ) (x y : ℕ) :=
  if x ≤ y then x*d - f x y else y*d - f y x

def fromSeparated (n d : ℕ) (f : ℕ → ℕ → ℕ) : Counter :=
  fun a b x y =>
    let p := fun s t => separateHead d f (min n s) (min n t)
    if a ≤ b ∧ x ≤ y then p b y + p a x - (p a y + p b x) else 0

theorem head_eq (h : Simple B d) {f : ℕ → ℕ → ℕ}
    (hf : ∀ x y, x ≤ y → y ≤ n → f x y = edges B 0 x y n)
    {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) : separateHead d f x y = headCount B x y := by
  unfold separateHead
  split
  · next he =>
    rw [hf _ _ he hy,← h.head hx hy,Nat.add_sub_cancel]
  · next he =>
    rw [hf _ _ (le_of_not_ge he) hx,← h.head hy hx,Nat.add_sub_cancel]
    exact symmetric h.symm _ _ _ _

theorem recover (h : Simple B d) {f : ℕ → ℕ → ℕ}
    (hf : ∀ x y, x ≤ y → y ≤ n → f x y = edges B 0 x y n)
    (a b x y : ℕ) : fromSeparated n d f a b x y = edges B a b x y := by
  unfold fromSeparated
  dsimp only
  split
  · next he =>
    rw [clipped B a b x y,four_corners B (min_le_min_left _ he.1) (min_le_min_left _ he.2)]
    simp only [head_eq h hf (min_le_left _ _) (min_le_left _ _)]
  · next he =>
    by_cases ha : a ≤ b
    · have hy : y ≤ x := by omega
      simp [edges,empty hy]
    simp [edges,empty (le_of_not_ge ha)]

end FlatGraphs.Rect
