import Papers.SpectrallyFlatRegularGraphs.Appendix.Maximum

/-! # Filling the leftover vertices and using the exact complementary spectrum -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

variable {r n v d : ℕ}

lemma brick_of_small (G : Regular n r) (hn : 0 < n) (hr : r ≤ 3) : Brick r := by
  have h : (r:ℝ) ≤ 3 := by exact_mod_cast hr
  refine ⟨n,hn,G,le_trans (b:=1) ?_ ?_⟩
  · rw [sub_le_iff_le_add]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  exact (one_le_div (by positivity : (0:ℝ) < n)).mpr (shifted_floor G)

/-- Two isolated vertices for r=0, and Kᵣ,ᵣ for r=1,2,3. -/
lemma small_brick (hr : r ≤ 3) : Brick r := by
  rcases r.eq_zero_or_pos with e|h
  · subst r
    exact brick_of_small (Oracle.fallback (by decide : 0 < 2) (by simp)).asRegular (by decide) hr
  let A : Matrix (Fin r) (Fin r) ℝ := flat 1
  have ha : Adjacency (fromBlocks 0 A A 0) r := by
    constructor
    · ext (i|i) (j|j) <;> simp [A]
    · rintro (i|i) (j|j) <;> simp [A]
    · rintro (i|i) <;> simp
    · rintro (i|i) <;> simp [Fintype.sum_sum_type,A]
  obtain ⟨G,_⟩ := ha.graph (n:=r+r) (by simp)
  exact brick_of_small G (by omega) hr

theorem split_tail (hr : r < n) (he : Even (n*r)) (hv : 0 < v) (hf : Even (v*r)) :
    ∃ k m : ℕ, k = (n-r-1)/v ∧ k*v+m = n ∧ r < m ∧ m ≤ r+v ∧ Even (m*r) := by
  let k := (n-r-1)/v
  let m := (n-r-1)%v + r+1
  have ha : k*v+m = n := by
    have hh := Nat.mod_add_div (n-r-1) v
    rw [mul_comm v] at hh
    unfold m k; omega
  refine ⟨k,m,rfl,ha,by unfold m; omega,by unfold m; have := Nat.mod_lt (n-r-1) hv; omega,?_⟩
  rw [← ha,add_mul,mul_assoc] at he
  exact (Nat.even_add.mp he).mp (hf.mul_left _)

/-- The implied constant depends on r through one finite witness. The cyclic tail
is the offset graph, including the antipodal matching when r is odd. -/
theorem Brick.fixed_loss (hb : Brick r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, r < n → Even (n*r) →
      (n:ℝ)*Real.sqrt ((r:ℝ)+1)-C ≤ M n (n-1-r) := by
  obtain ⟨v,hv,F,hF⟩ := hb
  let x := Real.sqrt ((r:ℝ)+1)
  have hx : 0 ≤ x := Real.sqrt_nonneg _
  refine ⟨((r:ℝ)+v)*x + 2*(r+1),by positivity,?_⟩
  intro n hr he
  obtain ⟨k,m,_,hs,hm,hu,hme⟩ := split_tail hr he hv (regular_even F)
  let G := (Oracle.fallback hm hme).asRegular
  obtain ⟨K,hk⟩ := copies F k
  obtain ⟨H,hh⟩ := union_spec K G hs
  have hi : (x-1)*v ≤ shiftedEnergy F :=
    (le_div_iff₀ (by positivity : (0:ℝ) < v)).mp hF
  have hz := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) k)
  have hh' := hh (fun z => |1+z|)
  rw [hk,spec_shift,spec_shift,spec_shift] at hh'
  have hnm : (k:ℝ)*v + m = n := by exact_mod_cast hs
  have hl : (m:ℝ) ≤ r + (v:ℝ) := by exact_mod_cast hu
  have hj := mul_le_mul_of_nonneg_right hl hx
  have hp := congrArg (fun z : ℝ => z*x) hnm
  dsimp only at hp
  apply le_trans _ (le_max (opposite H))
  rw [complement_exact hr]
  linarith only [hz,hh',hnm,hp,hj,shifted_floor G,Nat.cast_nonneg (α:=ℝ) m]

def benchmark (n d : ℕ) : ℝ := Real.sqrt ((n:ℝ)*d*(n-d))

lemma benchmark_upper (h : d < n) :
    benchmark n d ≤ n * Real.sqrt (((n-1-d:ℕ):ℝ)+1) := by
  have hn : 1 ≤ n := by omega
  rw [Nat.cast_sub (show d ≤ n-1 by omega),Nat.cast_sub hn,Nat.cast_one]
  have hl : (d:ℝ) ≤ n := by exact_mod_cast h.le
  apply Real.sqrt_le_iff.mpr
  rw [mul_pow,Real.sq_sqrt (by linarith)]
  exact ⟨by positivity,by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg ((n:ℝ)-d))]⟩

theorem Brick.fixed_bound (hb : Brick r) {ε : ℝ} (heps : 0 < ε) :
    ∃ N : ℕ, ∀ n d : ℕ, N ≤ n → d < n → Even (n*d) → n-1-d = r →
      (1-ε)*benchmark n d ≤ M n d := by
  obtain ⟨C,_,hC⟩ := hb.fixed_loss
  obtain ⟨N,hN⟩ := exists_nat_gt (C/ε)
  refine ⟨N,fun n d hn hd he hr => ?_⟩
  have hi : C ≤ n*ε := (div_le_iff₀ heps).mp (hN.le.trans (by exact_mod_cast hn))
  have hu := benchmark_upper hd
  rw [hr] at hu
  have hw : 1 ≤ Real.sqrt ((r:ℝ)+1) :=
    Real.le_sqrt_of_sq_le (by linarith [Nat.cast_nonneg (α:=ℝ) r])
  have hz := hC n (by omega) (hr ▸ complement_valid hd he)
  rw [show n-1-r=d by omega] at hz
  rcases le_total ε 1 with ha|ha
  · apply le_trans (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr ha))
    nlinarith [mul_le_mul_of_nonneg_left hw (show 0 ≤ n*ε by positivity)]
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _))
    (max_nonneg hd he)

end FlatGraphs.Appendix
