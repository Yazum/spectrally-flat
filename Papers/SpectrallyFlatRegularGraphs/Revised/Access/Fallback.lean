import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Scale
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Tiles

/-! ## Counts on overlapping intervals in the complement -/
namespace FlatGraphs.Rect
open Finset
variable {n d : ℕ} {B : Board n}

def compl (B : Board n) : Board n :=
  fun i j => if i = j then 0 else 1-B i j

lemma Simple.complete (h : Simple B d) (i j : Fin n) :
    B i j + compl B i j + (if i = j then 1 else 0) = 1 := by
  unfold compl
  have := h.bit i j
  by_cases h' : i = j
  · subst j
    simp [h.loopless]
  · simp only [if_neg h']
    omega

theorem Simple.complement (h : Simple B d) : Simple (compl B) (n-1-d) := by
  refine ⟨?_,?_,?_,?_⟩
  · ext i j
    simp only [Matrix.transpose_apply,compl,eq_comm (a := j) (b := i)]
    rw [show B j i = B i j from congrFun (congrFun h.symm.eq i) j]
  · intro i j
    unfold compl
    split <;> omega
  · intro i
    simp [compl]
  · intro i
    have he := sum_congr (s₁ := (univ : Finset (Fin n))) rfl (fun j _ => h.complete i j)
    simp only [sum_add_distrib,h.degree,sum_ite_eq,mem_univ,if_true,sum_const,
      card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at he
    omega

def span (n a b : ℕ) := min n b - min n a

lemma span_eq (n a b : ℕ) : (slice n a b).card = span n a b := by
  have he : slice n a b = slice n (min n a) (min n b) := by
    ext i
    rw [mem_slice,mem_slice]
    omega
  rw [he,slice_card (min_le_left _ _),span]

lemma meet_eq (n a b x y : ℕ) :
    slice n a b ∩ slice n x y = slice n (max a x) (min b y) := by
  ext i
  rw [mem_inter,mem_slice,mem_slice,mem_slice]
  omega

lemma diag_bits (n a b x y : ℕ) :
    (∑ i ∈ slice n a b, ∑ j ∈ slice n x y, if i = j then 1 else 0) =
      span n (max a x) (min b y) := by
  simp only [sum_ite_eq]
  rw [← sum_filter]
  have he : (slice n a b).filter (fun i => i ∈ slice n x y) = slice n a b ∩ slice n x y := by
    ext i
    simp
  rw [he,meet_eq,sum_const,smul_eq_mul,mul_one,span_eq]

def complementCount (n : ℕ) (c : Counter) : Counter := fun a b x y =>
  span n a b * span n x y - span n (max a x) (min b y) - c a b x y

theorem Simple.complement_count (h : Simple B d) (a b x y : ℕ) :
    complementCount n (edges B) a b x y = edges (compl B) a b x y := by
  have he := sum_congr (s₁ := slice n a b) rfl (fun i _ =>
    sum_congr (s₁ := slice n x y) rfl (fun j _ => h.complete i j))
  simp only [sum_add_distrib,diag_bits,sum_const,smul_eq_mul,mul_one,span_eq] at he
  rw [complementCount,edges,edges]
  omega

def Sorted.complement (s : Sorted n d) : Sorted n (n-1-d) :=
  checked s.simple.complement (complementCount n s.count) fun a b x y => by
    rw [← s.simple.complement_count]
    simp only [complementCount,s.exact_count]

end FlatGraphs.Rect

/-! ## One counter answers every query, including the empty degree case -/
namespace FlatGraphs.Rect
variable {n d : ℕ}

/-- All four kinds of query refer to the same simple graph. -/
structure ExactQueries (S : Sorted n d) : Prop where
  regular : S.oracle.graph.IsRegularOfDegree d
  intervals : ∀ a b x y, S.count a b x y = edges (S.oracle.graph.adjMatrix ℕ) a b x y
  member : ∀ v w, S.member v w ↔ S.oracle.graph.Adj v w
  rank : ∀ v t, S.rank v t = ∑ j ∈ slice n 0 t, S.oracle.graph.adjMatrix ℕ v j
  lookup : ∀ v w i, S.oracle.get v i = w ↔ S.member v w ∧ S.rank v w = i.val
  increasing : ∀ v, StrictMono (S.oracle.get v)
  list : ∀ v, Function.Bijective (fun i => (⟨S.oracle.get v i, i, rfl⟩ : S.oracle.graph.neighborSet v))
  loopless : ∀ v i, S.oracle.get v i ≠ v
  reverse : ∀ v i, ∃ j, S.oracle.get (S.oracle.get v i) j = v

theorem Sorted.exact_queries (S : Sorted n d) : ExactQueries S :=
  ⟨S.oracle.regular, S.counts, S.membership, fun v t => by rw [S.matrix,S.rank_sum],
    S.get_iff, S.ordered, S.oracle.bijective_neighbors, S.oracle.loopless, S.oracle.reverse⟩

end FlatGraphs.Rect

/-! ## A binary board with real entries -/
noncomputable section
namespace FlatGraphs.Rect
open Matrix
open scoped Matrix.Norms.L2Operator
variable {n d : ℕ}

def proj (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := 1 - flat (1/(n:ℝ))

lemma projection_cost (hn : 0 < n) : ‖proj n‖ ≤ 1 := by
  have hf : star (proj n) = proj n := by
    unfold proj
    rw [star_sub,star_one]
    congr 1
  have hp : proj n * proj n = proj n := by
    unfold proj
    rw [sub_mul,one_mul,mul_sub,mul_one,flat_mul_flat,Fintype.card_fin]
    rw [show (n:ℝ)*(1/n*(1/n)) = 1/n by field_simp]
    abel
  have h := CStarRing.norm_star_mul_self (x := proj n)
  rw [hf,hp] at h
  nlinarith [sq_nonneg (‖proj n‖-1)]

lemma Sorted.matrix_real (s : Sorted n d) :
    s.oracle.graph.adjMatrix ℝ = (entries n s.count).map Nat.cast := by
  rw [← s.matrix]
  ext i j
  simp only [Matrix.map_apply,SimpleGraph.adjMatrix_apply]
  split <;> simp

lemma Sorted.complement_entries (s : Sorted n d) :
    entries n s.complement.count = compl (entries n s.count) := by
  ext i j
  change complementCount n s.count i (i.val+1) j (j.val+1) = _
  rw [← offset (compl _) i j,← s.simple.complement_count]
  simp only [complementCount,s.exact_count]

theorem Sorted.center_complement (s : Sorted n d) (hd : d < n) :
    centered s.complement.oracle.graph (n-1-d) =
      -centered s.oracle.graph d - proj n := by
  have hn := Nat.zero_lt_of_lt hd
  rw [centered,centered,s.matrix_real,s.complement.matrix_real,s.complement_entries,proj,
    Fintype.card_fin,Nat.cast_sub (by omega : d ≤ n-1),Nat.cast_sub hn,Nat.cast_one]
  ext i j
  simp only [Matrix.sub_apply,Matrix.map_apply,flat_apply,Matrix.neg_apply,Matrix.one_apply]
  have h := s.simple.complete i j
  have h' : (entries n s.count i j:ℝ) + compl (entries n s.count) i j +
      (if i = j then (1:ℝ) else 0) = 1 := by exact_mod_cast h
  have hh : ((n:ℝ)-1-d)/n = 1-1/(n:ℝ)-(d:ℝ)/n := by field_simp
  linarith

theorem Sorted.complement_cost (s : Sorted n d) (hd : d < n) :
    radius s.complement.oracle.graph (n-1-d) ≤ radius s.oracle.graph d + 1 := by
  rw [radius,radius,s.center_complement hd]
  exact (norm_sub_le _ _).trans (add_le_add (norm_neg _).le
    (projection_cost (Nat.zero_lt_of_lt hd)))

end FlatGraphs.Rect
end

/-! ## The same degree and order convention in every branch, including zero degree -/
namespace FlatGraphs.Uniform
open Rect
variable {n d e : ℕ}

def small (n d : ℕ) := min d (n-1-d)

lemma small_lt (hd : d < n) : small n d < n := (min_le_left _ _).trans_lt hd

lemma small_even (hd : d < n) (he : Even (n*d)) : Even (n*small n d) := by
  unfold small
  rcases le_total d (n-1-d) with h|h
  · rwa [min_eq_left h]
  rw [min_eq_right h,Nat.mul_sub,Nat.even_sub (Nat.mul_le_mul_left n (by omega : d ≤ n-1))]
  exact iff_of_true (Nat.even_mul_pred_self n) he

lemma small_scale (hd : d < n) : scale n (small n d) ≤ scale n d := by
  have hn := Nat.zero_lt_of_lt hd
  have ha : small n d ≤ d := min_le_left _ _
  have hb : small n d+d ≤ n := by unfold small;omega
  have hh : (small n d:ℝ) ≤ d := by exact_mod_cast ha
  have hu : (small n d:ℝ)+d ≤ n := by exact_mod_cast hb
  apply (sq_le_sq₀ (show 0 ≤ scale n (small n d) from Real.sqrt_nonneg _)
    (show 0 ≤ scale n d from Real.sqrt_nonneg _)).mp
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  rw [scale_sq (small_lt hd),scale_sq hd]
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hu)]

def transport (he : e = d) (S : Sorted n e) : Sorted n d := he ▸ S

theorem transport_cost (he : e = d) (S : Sorted n e) :
    radius (transport he S).oracle.graph d = radius S.oracle.graph e := by subst d;rfl

def restore (hd : d < n) (S : Sorted n (small n d)) : Sorted n d :=
  if h : d ≤ n-1-d then transport (min_eq_left h) S
  else transport (show n-1-small n d = d by unfold small;omega) S.complement

theorem restore_cost (hd : d < n) (S : Sorted n (small n d)) :
    radius (restore hd S).oracle.graph d ≤ radius S.oracle.graph (small n d) + 1 := by
  rw [restore]
  split
  · rw [transport_cost]; exact le_add_of_nonneg_right (by norm_num)
  · rw [transport_cost];exact S.complement_cost (small_lt hd)

end FlatGraphs.Uniform

/-! ## Circulant fallback, also with constant-formula directed interval counts -/
namespace FlatGraphs.Rect
open Finset
variable {n d : ℕ}

lemma fallback_iff (h : d < n) (hp : Even (n*d)) (i j : Fin n) :
    (Oracle.fallback h hp).graph.Adj i j ↔
     (1 ≤ delta i j ∧ delta i j < d/2+1) ∨
     (n-d/2 ≤ delta i j ∧ delta i j < n) ∨
     (n/2 ≤ delta i j ∧ delta i j < n/2 + d%2) := by
  have he (k : Fin d) :
      (Oracle.fallback h hp).get i k = j ↔ delta i j = Oracle.offset n d k :=
    Fin.ext_iff.trans (wrap_iff (Oracle.offset_range h k).2)
  constructor
  · rintro ⟨k,hk⟩
    have hh := (he k).mp hk
    unfold Oracle.offset at hh
    split_ifs at hh <;> omega
  · rintro (hl|hr|hm)
    · refine ⟨⟨delta i j-1,by omega⟩,(he _).mpr ?_⟩
      simp only [Oracle.offset]
      split_ifs <;> omega
    · refine ⟨⟨d/2+(n-delta i j-1),by omega⟩,(he _).mpr ?_⟩
      simp only [Oracle.offset]
      split_ifs <;> omega
    · refine ⟨⟨d-1,by omega⟩,(he _).mpr ?_⟩
      simp only [Oracle.offset]
      split_ifs <;> omega

def circulant (n d : ℕ) : Board n :=
  shifts n 1 (d/2+1) + shifts n (n-d/2) n + shifts n (n/2) (n/2+d%2)

theorem fallback_matrix (h : d < n) (hp : Even (n*d)) :
    (Oracle.fallback h hp).graph.adjMatrix ℕ = circulant n d := by
  ext i j
  have hh := Nat.even_mul.mp hp
  simp only [Nat.even_iff] at hh
  simp only [SimpleGraph.adjMatrix_apply,fallback_iff,circulant,Matrix.add_apply,shifts]
  split_ifs <;> omega

theorem simple_oracle (o : Oracle n d) : Simple (o.graph.adjMatrix ℕ) d := by
  refine ⟨?_,?_,?_,?_⟩
  · exact SimpleGraph.isSymm_adjMatrix _
  · intro i j
    simp only [SimpleGraph.adjMatrix_apply]
    split <;> omega
  · intro i
    simp
  · intro i
    refine Eq.trans ?_ (o.regular i)
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.neighborFinset_eq_filter]
    simp [SimpleGraph.adjMatrix_apply]

theorem simple_circulant (h : d < n) (hp : Even (n*d)) : Simple (circulant n d) d := by
  rw [← fallback_matrix h hp]
  exact simple_oracle _

def circulantCount (n d : ℕ) : Counter := fun a b x y =>
  shiftCount n 1 (d/2+1) a b x y + shiftCount n (n-d/2) n a b x y +
    shiftCount n (n/2) (n/2+d%2) a b x y

theorem count_circulant (h : d < n) (a b x y : ℕ) :
    circulantCount n d a b x y = edges (circulant n d) a b x y := by
  unfold circulantCount circulant
  rw [edges_add,edges_add,shift_count (by omega) (by omega),shift_count (by omega) le_rfl,
    shift_count (by omega) (by omega)]

def Sorted.fallback (h : d < n) (hp : Even (n*d)) : Sorted n d :=
  checked (simple_circulant h hp) _ (count_circulant h)

end FlatGraphs.Rect
