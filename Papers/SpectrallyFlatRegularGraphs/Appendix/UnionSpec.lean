import Papers.SpectrallyFlatRegularGraphs.Appendix.Adjacency

/-! # Sums over blocks and the extra copies of the constant eigenvalue -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

variable {d n m ℓ : ℕ}

def spec (F : Regular n d) (f : ℝ → ℝ) : ℝ := ∑ i, f ((adjHermitian F.graph).eigenvalues i)

/-- On the chosen labeling the two adjacency blocks are disjoint.
The identity holds for every observable, including absolute value and shifted absolute value. -/
theorem union_spec (F : Regular n d) (G : Regular m d) (h : n+m = ℓ) :
    ∃ H : Regular ℓ d, ∀ f, spec H f = spec F f + spec G f := by
  have ha := Adjacency.of_regular F
  have hb := Adjacency.of_regular G
  have hc := ha.blocks hb
  obtain ⟨H,e,he⟩ := hc.graph (n:=ℓ) (by simp only [Fintype.card_sum,Fintype.card_fin,h])
  refine ⟨H,fun f => ?_⟩
  exact (spectrum_relabel (adjHermitian H.graph) hc.herm e he f).trans
    (spectrum_sum ha.herm hb.herm hc.herm f)

lemma empty_spec (d : ℕ) : ∃ H : Regular 0 d, ∀ f, spec H f = 0 := by
  let H : Regular 0 d := ⟨⊥, fun i => Fin.elim0 i⟩
  exact ⟨H, fun _ => by simp [spec]⟩

theorem copies (F : Regular n d) (k : ℕ) :
    ∃ H : Regular (k*n) d, ∀ f, spec H f = k * spec F f := by
  induction k with
  | zero =>
    rw [Nat.zero_mul]; simpa using empty_spec d
  | succ k ih =>
    obtain ⟨G,hg⟩ := ih
    obtain ⟨H,hh⟩ := union_spec G F (Nat.succ_mul k n).symm
    exact ⟨H, fun f => by rw [hh,hg,Nat.cast_succ,add_mul,one_mul]⟩

theorem two_sizes (F : Regular n d) (G : Regular m d) {a b : ℕ} (h : a*n + b*m = ℓ) :
    ∃ H : Regular ℓ d, ∀ f, spec H f = a * spec F f + b * spec G f := by
  obtain ⟨F',hf⟩ := copies F a
  obtain ⟨G',hg⟩ := copies G b
  obtain ⟨H,hh⟩ := union_spec F' G' h
  exact ⟨H,fun f => by rw [hh,hf,hg]⟩

def atDegree (d : ℕ) (a : ℝ) := if a = d then (1:ℝ) else 0

lemma main_copy (F : Regular n d) (hn : 0 < n) : 1 ≤ spec F (atDegree d) := by
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i,hi⟩ := (spectral_iff (adjHermitian F.graph) (d:ℝ)).mpr
    ⟨1,one_ne_zero,by ext j; rw [SimpleGraph.adjMatrix_mulVec_apply]; simp [F.regular j]⟩
  unfold spec
  rw [← add_sum_erase _ _ (mem_univ i),hi]
  apply le_add_of_le_of_nonneg (by simp [atDegree])
  exact sum_nonneg fun j _ => by unfold atDegree; split <;> simp

/-- Removing one principal mode after a disjoint union leaves at least b−1 copies.
It does not matter whether the individual blocks were connected. -/
theorem extra_copies (F : Regular n d) (hn : 0 < n) (hd : 0 < d)
    {b : ℕ} (hb : 2 ≤ b) (h : b ≤ spec F (atDegree d)) :
    b - (1:ℝ) ≤ ∑ i, atDegree d (eig F.graph d i) ∧ radius F.graph d = d := by
  letI : NeZero n := ⟨hn.ne'⟩
  have h₁ := Revised.Modes.remove_one F (atDegree d)
  have hz : atDegree d 0 = 0 := if_neg (by exact (Nat.cast_pos.mpr hd).ne)
  change spec F (atDegree d) + atDegree d 0 = atDegree d d + _ at h₁
  rw [hz,show atDegree d d = 1 from if_pos rfl] at h₁
  have hh : (b:ℝ) - 1 ≤ ∑ i, atDegree d (eig F.graph d i) := by linarith
  refine ⟨hh,le_antisymm ?_ ?_⟩
  · refine (radius_le_iff F.regular (by positivity)).mpr ?_
    intro a x hx _ he
    obtain ⟨i,hi⟩ := (spectral_iff (adjHermitian F.graph) a).mpr ⟨x,hx,he⟩
    rw [← hi]
    apply (spectral_le (adjHermitian F.graph) _).trans
    apply norm_of_row_bound (adjHermitian F.graph) (by positivity)
    intro j
    rw [← (Adjacency.of_regular F).rows j]
    apply sum_le_sum
    intro k _
    rw [SimpleGraph.adjMatrix_apply]; split <;> simp
  by_contra! ht
  have hz' (i) : atDegree d (eig F.graph d i) = 0 := by
    apply if_neg
    exact (lt_of_le_of_lt (le_abs_self _) ((eig_bound F.graph d i).trans_lt ht)).ne
  simp only [hz',sum_const_zero] at hh
  have : (2:ℝ) ≤ b := by exact_mod_cast hb
  linarith

end FlatGraphs.Appendix
