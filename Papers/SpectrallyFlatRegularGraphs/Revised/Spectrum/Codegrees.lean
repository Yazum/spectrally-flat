import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Center

/-! ## An integer variance bound in terms of the fractional part -/

noncomputable section
open Finset
namespace FlatGraphs

def psi (x : ℝ) := Int.fract x * (1 - Int.fract x)

lemma psi_nonneg (x : ℝ) : 0 ≤ psi x :=
  mul_nonneg (Int.fract_nonneg x) (sub_nonneg.mpr (Int.fract_lt_one x).le)

lemma psi_le_left (x : ℝ) : psi x ≤ x - ⌊x⌋ := by
  change psi x ≤ Int.fract x
  unfold psi
  nlinarith [sq_nonneg (Int.fract x)]

lemma psi_le_right (x : ℝ) : psi x ≤ (⌊x⌋ : ℝ) + 1 - x := by
  have e := Int.floor_add_fract x
  unfold psi
  nlinarith [sq_nonneg (1 - Int.fract x)]

private lemma psi_lip_aux {x y : ℝ} (h : x ≤ y) : |psi x - psi y| ≤ y - x := by
  rcases (Int.floor_mono h).eq_or_lt with eq | lt
  · have e : Int.fract y - Int.fract x = y - x := by
      simp only [Int.fract, eq]
      ring
    rw [abs_le]
    have hx := Int.fract_nonneg x
    have hy := Int.fract_nonneg y
    have ux := Int.fract_lt_one x
    have uy := Int.fract_lt_one y
    have hp : 0 ≤ Int.fract y - Int.fract x := by rw [e]; exact sub_nonneg.mpr h
    unfold psi
    constructor <;> nlinarith [mul_nonneg hp (add_nonneg hx hy),
      mul_nonneg hp (show 0 ≤ 2 - (Int.fract x + Int.fract y) by linarith)]
  · have hh : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast (Int.add_one_le_iff.mpr lt)
    rw [abs_le]
    constructor <;> linarith [psi_nonneg x, psi_nonneg y, psi_le_left y,
      psi_le_right x, Int.floor_le y, Int.lt_floor_add_one x]

theorem psi_lipschitz (x y : ℝ) : |psi x - psi y| ≤ |x - y| := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr h)]
    exact psi_lip_aux h
  · rw [abs_sub_comm (psi x), abs_of_nonneg (sub_nonneg.mpr h)]
    exact psi_lip_aux h

/-- Chord at the two integers bracketing the mean. The square may be
centered at any other point. -/
lemma lattice_chord (z : ℕ) (μ t : ℝ) :
    psi μ + (μ - t)^2 + (2 * (⌊μ⌋ : ℝ) + 1 - 2*t) * (z - μ) ≤ ((z : ℝ) - t)^2 := by
  have e : 0 ≤ ((z : ℝ) - ⌊μ⌋) * (z - (⌊μ⌋ : ℝ) - 1) := by
    rcases le_or_gt (z : ℤ) ⌊μ⌋ with h | h
    · have hz : (z : ℝ) ≤ ⌊μ⌋ := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hz : (⌊μ⌋ : ℝ) + 1 ≤ z := by exact_mod_cast (Int.add_one_le_iff.mpr h)
      exact mul_nonneg (by linarith) (by linarith)
  unfold psi Int.fract
  linarith

theorem lattice_variance {ι : Type*} (s : Finset ι) (c : ι → ℕ) (μ t : ℝ)
    (h : (∑ i ∈ s, (c i : ℝ)) = s.card * μ) :
    (s.card : ℝ) * (psi μ + (μ - t)^2) ≤ ∑ i ∈ s, ((c i : ℝ) - t)^2 := by
  have H := sum_le_sum (s := s) fun i _ => lattice_chord (c i) μ t
  rw [sum_add_distrib, ← mul_sum, sum_sub_distrib, h, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul, sub_self, mul_zero, add_zero] at H
  exact H

end FlatGraphs
end

/-! ## The fourth moment and integer codegrees

The mean off the diagonal is d(d-1)/(n-1). Centering the spectral matrix
instead subtracts d²/n from all entries, including those on the diagonal.
-/

noncomputable section
namespace FlatGraphs
open Matrix Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ}

def beta (n d : ℕ) := (d : ℝ)^2 / n
def offMean (n d : ℕ) := (d : ℝ) * (d - 1 : ℝ) / (n - 1 : ℝ)

def codeg (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) : ℕ :=
  Fintype.card (G.commonNeighbors i j)

lemma codeg_entry (i j : V) :
    (G.adjMatrix ℝ ^ 2) i j = (codeg G i j : ℝ) := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk]
  exact congrArg Nat.cast (Fintype.card_congr (G.walkLengthTwoEquivCommonNeighbors i j))

omit [DecidableEq V] in
lemma codeg_self (hd : G.IsRegularOfDegree d) (i : V) : codeg G i i = d := by
  unfold codeg
  rw [← Set.toFinset_card]
  simp [SimpleGraph.commonNeighbors, ← SimpleGraph.neighborFinset_def, hd i]

theorem codeg_sum (hd : G.IsRegularOfDegree d) (i : V) :
    ∑ j ∈ univ.erase i, (codeg G i j : ℝ) = (d : ℝ) * (d - 1 : ℝ) := by
  have e := congrArg (fun M : Matrix V V ℝ => M i i) (adj_pow_flat hd 1 2)
  dsimp only at e
  rw [Matrix.mul_apply] at e
  simp only [codeg_entry, flat_apply, mul_one] at e
  rw [← add_sum_erase _ _ (mem_univ i), codeg_self hd] at e
  linarith

theorem codeg_mean (hd : G.IsRegularOfDegree d) (hn : 1 < Fintype.card V) (i : V) :
    ∑ j ∈ univ.erase i, (codeg G i j : ℝ) =
      ((univ.erase i).card : ℝ) * offMean (Fintype.card V) d := by
  have h : (Fintype.card V : ℝ) - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast hn.ne')
  rw [codeg_sum hd, card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub (by omega),
    Nat.cast_one, offMean]
  field_simp

theorem fourth_identity [Nonempty V] (hd : G.IsRegularOfDegree d) :
    (cycleHom G 4 : ℝ) - (d : ℝ)^4 =
      (Fintype.card V : ℝ) * (d - beta (Fintype.card V) d)^2 +
      ∑ i, ∑ j ∈ univ.erase i, ((codeg G i j : ℝ) - beta (Fintype.card V) d)^2 := by
  rw [cycleHom_centered hd (by decide : 0 < 4), add_sub_cancel_left,
    show (4 : ℕ) = 2 + 2 by decide, pow_add, centered_pow hd (by decide : 0 < 2),
    Matrix.trace]
  have hs := (G.isSymm_adjMatrix (α := ℝ)).pow 2
  have const (x : ℝ) : (Fintype.card V : ℝ) * x = ∑ _i : V, x := by simp
  rw [const, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  have e (j : V) : (G.adjMatrix ℝ ^ 2) j i = (G.adjMatrix ℝ ^ 2) i j :=
    congrArg (fun M : Matrix V V ℝ => M i j) hs
  simp only [Matrix.sub_apply, flat_apply]
  simp_rw [e]
  simp only [codeg_entry, ← sq, beta]
  rw [← add_sum_erase _ _ (mem_univ i), codeg_self hd]

theorem fourth_lower [Nonempty V] (hd : G.IsRegularOfDegree d)
    (hn : 1 < Fintype.card V) :
    let n := Fintype.card V
    (n : ℝ) * (d - beta n d)^2 + n * ((n : ℝ) - 1) * psi (offMean n d) ≤
      (cycleHom G 4 : ℝ) - (d : ℝ)^4 := by
  dsimp only
  rw [fourth_identity hd, mul_assoc _ _ (psi _)]
  refine add_le_add le_rfl ?_
  have const (x : ℝ) : (Fintype.card V : ℝ) * x = ∑ _i : V, x := by simp
  rw [const]
  refine sum_le_sum fun i _ => ?_
  refine le_trans ?_ (lattice_variance _ _ _ _ (codeg_mean hd hn i))
  rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub (by omega), Nat.cast_one]
  apply mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
  exact sub_nonneg.mpr (by exact_mod_cast hn.le)

end FlatGraphs
end

/-! ## Normalized inequalities before taking any limit -/

noncomputable section
namespace FlatGraphs
open Matrix Finset
open scoped Matrix.Norms.L2Operator

def penalty (n d : ℕ) := psi (beta n d) / beta n d

lemma penalty_nonneg (n d : ℕ) : 0 ≤ penalty n d :=
  div_nonneg (psi_nonneg _) (by unfold beta; positivity)

theorem mean_shift {n d : ℕ} (hn : 1 < n) (hd : d ≤ n) :
    ((n : ℝ) - 1) * |beta n d - offMean n d| = d * (1 - (d : ℝ) / n) := by
  have h : 1 < (n : ℝ) := by exact_mod_cast hn
  have h' : (d : ℝ) ≤ n := by exact_mod_cast hd
  have hn0 : 0 < (n : ℝ) := by linarith
  have h1 : 0 < (n : ℝ) - 1 := by linarith
  have he : ((n : ℝ) - 1) * (beta n d - offMean n d) = d * (1 - (d : ℝ) / n) := by
    unfold beta offMean
    field_simp
    ring
  rw [← he, ← abs_of_pos h1, ← abs_mul, abs_of_pos h1, he, abs_of_nonneg]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ((div_le_one hn0).mpr h'))

theorem penalty_transfer {n d : ℕ} (hn : 1 < n) (hd : d ≤ n) :
    (n : ℝ)/2 * psi (beta n d) ≤ ((n : ℝ)-1)*psi (offMean n d) + d := by
  have h : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have e := (le_abs_self _).trans (psi_lipschitz (beta n d) (offMean n d))
  have el := mul_le_mul_of_nonneg_left e (show 0 ≤ (n : ℝ) - 1 by linarith)
  rw [mean_shift hn hd] at el
  have h0 : 0 ≤ (d : ℝ) / n := by positivity
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ)/2 - 1 by linarith) (psi_nonneg (beta n d)),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) d) h0]

variable {V : Type*} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

def fourRatio (d : ℕ) : ℝ :=
  ((cycleHom G 4 : ℝ) - (d : ℝ)^4) / (Fintype.card V * (d : ℝ)^2)

variable {G} [Nonempty V]

theorem normalized_lower (hd : G.IsRegularOfDegree d) (hn : 1 < Fintype.card V)
    (hp : 0 < d) :
    (1 - (d : ℝ) / Fintype.card V)^2 ≤ fourRatio G d := by
  have h := fourth_lower hd hn
  have hn' : 1 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (Fintype.card V : ℝ) := by positivity
  have hd0 : 0 < (d : ℝ) := by positivity
  apply (le_div_iff₀ (show 0 < (Fintype.card V : ℝ) * (d : ℝ)^2 by positivity)).mpr
  refine le_trans ?_ h
  have e : (1 - (d : ℝ) / Fintype.card V)^2 * (Fintype.card V * (d : ℝ)^2) =
      Fintype.card V * (d - beta (Fintype.card V) d)^2 := by
    unfold beta
    field_simp
  rw [e]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hn0.le (by linarith)) (psi_nonneg _))

theorem normalized_upper (hd : G.IsRegularOfDegree d) (hp : 0 < d) :
    fourRatio G d ≤ (radius G d / Real.sqrt d)^2 := by
  have hn0 : 0 < (Fintype.card V : ℝ) := by positivity
  have hd0 : 0 < (d : ℝ) := by positivity
  rw [fourRatio, div_pow, Real.sq_sqrt hd0.le, div_le_iff₀ (by positivity)]
  refine (fourth_upper hd).trans ?_
  field_simp
  nlinarith [mul_nonneg hd0.le (sq_nonneg (radius G d))]

theorem normalized_penalty (hd : G.IsRegularOfDegree d) (hn : 1 < Fintype.card V)
    (hp : 0 < d) :
    penalty (Fintype.card V) d ≤
      2 * (fourRatio G d - (1 - (d : ℝ) / Fintype.card V)^2 + 1 / (d : ℝ)) := by
  have hn0 : 0 < (Fintype.card V : ℝ) := by positivity
  have hd0 : 0 < (d : ℝ) := by positivity
  obtain ⟨i⟩ := ‹Nonempty V›
  have hdn := G.degree_lt_card_verts i
  rw [hd i] at hdn
  have h := mul_le_mul_of_nonneg_left (penalty_transfer hn hdn.le) hn0.le
  have l := fourth_lower hd hn
  dsimp only at l
  have e : (Fintype.card V : ℝ) * (d - beta (Fintype.card V) d)^2 =
      (1 - (d : ℝ) / Fintype.card V)^2 * (Fintype.card V * (d : ℝ)^2) := by
    unfold beta
    field_simp
  rw [e] at l
  apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card V : ℝ) * (d : ℝ)^2 by positivity)
  have e1 : penalty (Fintype.card V) d * (Fintype.card V * (d : ℝ)^2) =
      (Fintype.card V : ℝ)^2 * psi (beta (Fintype.card V) d) := by
    unfold penalty beta
    field_simp
  rw [e1, mul_assoc 2, add_mul, sub_mul, fourRatio, div_mul_cancel₀ _ (by positivity),
    show 1 / (d : ℝ) * (Fintype.card V * (d : ℝ)^2) = Fintype.card V * (d : ℝ) by
      field_simp]
  linarith

end FlatGraphs
end

/-! ## Necessary conditions on arbitrary sparse parameter sequences

The event of attaining the fourth-moment bound and the event of attaining the
norm bound each quantify over a family of witnesses. We do not infer a sharp
norm bound on an arbitrary fourth-moment witness.
-/

noncomputable section
namespace FlatGraphs
open Filter Topology

/-- An actual labelled, loopless, simple regular graph. -/
structure Regular (n d : ℕ) where
  graph : SimpleGraph (Fin n)
  [decAdj : DecidableRel graph.Adj]
  regular : graph.IsRegularOfDegree d

attribute [instance] Regular.decAdj

def Regular.normRatio {n d : ℕ} (G : Regular n d) : ℝ :=
  radius G.graph d / Real.sqrt d

def Regular.c4Ratio {n d : ℕ} (G : Regular n d) : ℝ :=
  fourRatio G.graph d

structure Sparse (n d : ℕ → ℕ) : Prop where
  valid : ∀ t, d t < n t ∧ Even (n t * d t)
  order : Tendsto n atTop atTop
  degree : Tendsto d atTop atTop
  density : Tendsto (fun t => (d t : ℝ) / n t) atTop (𝓝 0)

def AttainsRadius (n d : ℕ → ℕ) : Prop :=
  ∃ G : ∀ t, Regular (n t) (d t), Tendsto (fun t => (G t).normRatio) atTop (𝓝 1)

def AttainsFourth (n d : ℕ → ℕ) : Prop :=
  ∃ G : ∀ t, Regular (n t) (d t), Tendsto (fun t => (G t).c4Ratio) atTop (𝓝 1)

def IntegerCondition (n d : ℕ → ℕ) : Prop :=
  Tendsto (fun t => penalty (n t) (d t)) atTop (𝓝 0)

variable {n d : ℕ → ℕ}

theorem Sparse.radius_to_fourth (hs : Sparse n d) (G : ∀ t, Regular (n t) (d t))
    (h : Tendsto (fun t => (G t).normRatio) atTop (𝓝 1)) :
    Tendsto (fun t => (G t).c4Ratio) atTop (𝓝 1) := by
  have lo : Tendsto (fun t => (1 - (d t : ℝ) / n t)^2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hs.density).pow 2
  have hi : Tendsto (fun t => (G t).normRatio^2) atTop (𝓝 1) := by
    simpa using h.pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [hs.order.eventually (eventually_gt_atTop 1),
      hs.degree.eventually (eventually_gt_atTop 0)] with t hn hd
    haveI : NeZero (n t) := ⟨by omega⟩
    simpa only [Fintype.card_fin] using
      normalized_lower (G t).regular (by simpa only [Fintype.card_fin] using hn) hd
  · filter_upwards [hs.degree.eventually (eventually_gt_atTop 0)] with t hd
    haveI : NeZero (n t) := ⟨((Nat.zero_le _).trans_lt (hs.valid t).1).ne'⟩
    exact normalized_upper (G t).regular hd

theorem Sparse.fourth_to_integer (hs : Sparse n d)
    (G : ∀ t, Regular (n t) (d t))
    (h : Tendsto (fun t => (G t).c4Ratio) atTop (𝓝 1)) : IntegerCondition n d := by
  have lo : Tendsto (fun t => (1 - (d t : ℝ) / n t)^2) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hs.density).pow 2
  have lim : Tendsto (fun t => 1 / (d t : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs.degree)
  have hi : Tendsto (fun t => 2 * ((G t).c4Ratio - (1 - (d t : ℝ) / n t)^2 +
      1 / (d t : ℝ))) atTop (𝓝 0) := by
    simpa using ((h.sub lo).add lim).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    (Eventually.of_forall fun t => penalty_nonneg _ _) ?_
  filter_upwards [hs.order.eventually (eventually_gt_atTop 1),
    hs.degree.eventually (eventually_gt_atTop 0)] with t hn hd
  haveI : NeZero (n t) := ⟨by omega⟩
  simpa only [Fintype.card_fin] using
    normalized_penalty (G t).regular (by simpa only [Fintype.card_fin] using hn) hd

theorem sparse_necessity (hs : Sparse n d) :
    (AttainsRadius n d → AttainsFourth n d) ∧
    (AttainsFourth n d → IntegerCondition n d) := by
  constructor
  · rintro ⟨G,h⟩
    exact ⟨G, hs.radius_to_fourth G h⟩
  · rintro ⟨G,h⟩
    exact hs.fourth_to_integer G h

end FlatGraphs
end
