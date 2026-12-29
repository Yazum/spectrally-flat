import Papers.SpectrallyFlatRegularGraphs.Appendix.SpectralSums

/-! # Exact complementary spectrum, including a repeated principal eigenvalue -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {I : Type*} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ}

/-- Subtract the all-ones matrix from a symmetric matrix with row sum t.
Exactly one copy of t is replaced. -/
theorem subtract_ones [Nonempty I] (ha : A.IsHermitian) (hb : B.IsHermitian)
    (he : B = A - flat 1) {t : ℝ}
    (hr : ∀ a, A * flat a = flat (t*a)) (hc : ∀ a, flat a * A = flat (t*a))
    (f : ℝ → ℝ) :
    (∑ i, f (hb.eigenvalues i)) + f t =
      (∑ i, f (ha.eigenvalues i)) + f (t-Fintype.card I) := by
  let n : ℝ := Fintype.card I
  have hn : 0 < n := by unfold n; positivity
  have hp (k : ℕ) : A^k * flat 1 = flat (t^k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',Matrix.mul_assoc,ih,hr,pow_succ']
  have hq (k : ℕ) : B^k = A^k + flat (((t-n)^k-t^k)/n) := by
    induction k with
    | zero => ext; simp
    | succ k ih =>
      rw [pow_succ,ih,he,add_mul,mul_sub,mul_sub,hp,hc,flat_mul_flat,pow_succ,pow_succ,pow_succ]
      ext i j
      simp only [add_apply,sub_apply,flat_apply]
      change _ - _ + (_ - n*_) = _
      field_simp
      ring
  let x := Sum.elim hb.eigenvalues (fun _ : Unit => t)
  let y := Sum.elim ha.eigenvalues (fun _ : Unit => t-n)
  have hw (k : ℕ) : ∑ i, x i ^ k = ∑ i, y i ^ k := by
    simp only [x,y,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,
      ← trace_pow_spectral hb,← trace_pow_spectral ha,hq,trace_add]
    have hf (z : ℝ) : (flat z : Matrix I I ℝ).trace = n*z := by simp [Matrix.trace,n]
    rw [hf,mul_div_cancel₀ _ hn.ne']
    ring
  simpa only [x,y,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,n] using
    sums_of_powers hw f

lemma energy_neg (ha : A.IsHermitian) : energy ha.neg = energy ha := by
  have he (k : ℕ) : ((-A)^k).trace = ∑ i, (-ha.eigenvalues i)^k := by
    rw [show -A = (-1:ℝ) • A by simp,smul_pow,trace_smul,smul_eq_mul,
      trace_pow_spectral ha,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← mul_pow,neg_one_mul]
  simpa only [energy,abs_neg] using traces_spectrum (x:=fun i => -ha.eigenvalues i) ha.neg he (abs ·)

variable {n r : ℕ}

def shiftedEnergy (G : Regular n r) := shiftMass (adjHermitian G.graph)

def opposite (G : Regular n r) : Regular n (n-1-r) :=
  ⟨G.graphᶜ,by simpa only [Fintype.card_fin] using G.regular.compl⟩

lemma adj_compl (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    -(Gᶜ.adjMatrix ℝ) = 1 + G.adjMatrix ℝ - flat 1 := by
  ext i j
  by_cases e : i=j
  · subst j; simp
  by_cases h : G.Adj i j <;> simp [SimpleGraph.compl_adj,e,h]

theorem complement_exact (hr : r < n) (G : Regular n r) :
    graphEnergy (opposite G).graph = n + shiftedEnergy G - 2*((r:ℝ)+1) := by
  letI : NeZero n := ⟨by omega⟩
  let A := G.graph.adjMatrix ℝ
  have ht (a : ℝ) : (1+A) * flat a = flat (((r:ℝ)+1)*a) := by
    rw [add_mul,one_mul,adj_flat G.regular]
    ext; simp; ring
  have hu (a : ℝ) : flat a * (1+A) = flat (((r:ℝ)+1)*a) := by
    rw [mul_add,mul_one,flat_adj G.regular]
    ext; simp; ring
  have h := subtract_ones (isHermitian_one.add (adjHermitian G.graph))
    (adjHermitian (opposite G).graph).neg (adj_compl G.graph) ht hu (abs ·)
  have hn : (r:ℝ)+1 ≤ n := by exact_mod_cast hr
  rw [Fintype.card_fin,abs_of_nonneg (by positivity : (0:ℝ) ≤ r+1),
    abs_of_nonpos (by linarith : (r:ℝ)+1-n ≤ 0)] at h
  unfold graphEnergy
  rw [← energy_neg]
  unfold shiftedEnergy shiftMass energy
  linarith only [h]

lemma shifted_floor (G : Regular n r) : (n:ℝ) ≤ shiftedEnergy G := by
  simpa only [Fintype.card_fin] using
    shiftMass_lower (adjHermitian G.graph) (by simp [Matrix.trace])

theorem complete_energy (hn : 0 < n) :
    graphEnergy ((⊥ : SimpleGraph (Fin n))ᶜ) = 2*(n:ℝ)-2 := by
  let G : Regular n 0 := ⟨⊥,fun i => by simp⟩
  have ht : G.graph.adjMatrix ℝ = 0 := by ext; simp [G]
  have h : shiftedEnergy G = n := by
    have hz : (1 : Matrix (Fin n) (Fin n) ℝ) + G.graph.adjMatrix ℝ = 1 := by rw [ht,add_zero]
    apply Eq.trans (traces_spectrum (isHermitian_one.add (adjHermitian G.graph))
      (x:=fun _ : Fin n => (1:ℝ)) (by intro k; rw [hz]; simp) (abs ·))
    simp
  exact (complement_exact hn G).trans (by rw [h]; push_cast; ring)

/-- The order-scale error for general (not necessarily regular) complements. -/
theorem complement_cost (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    |graphEnergy Gᶜ - graphEnergy G| ≤ 2*(n:ℝ)-2 := by
  let K := (⊥ : SimpleGraph (Fin n))ᶜ
  have h : K.adjMatrix ℝ = Gᶜ.adjMatrix ℝ + G.adjMatrix ℝ := by
    ext i j
    by_cases e : i=j
    · subst j; simp
    by_cases g : G.Adj i j <;> simp [K,SimpleGraph.compl_adj,e,g]
  have ht : graphEnergy K = 2*(n:ℝ)-2 := complete_energy hn
  have hb {U V : Matrix (Fin n) (Fin n) ℝ} (hU : U.IsHermitian) (hV : V.IsHermitian)
      (he : K.adjMatrix ℝ = U+V) : energy hU - energy hV ≤ graphEnergy K := by
    obtain ⟨L,hL,hw⟩ := energy_witness hU
    have ha := pairing_le (adjHermitian K) hL
    have hc := pairing_le hV (K:=-L) (by rwa [norm_neg])
    rw [neg_mul,trace_neg] at hc
    change _ ≤ graphEnergy K at ha
    rw [he,mul_add,trace_add,hw] at ha
    linarith only [ha,hc]
  rw [← ht,abs_le]
  exact ⟨by rw [neg_le,neg_sub]; exact hb (adjHermitian G) (adjHermitian Gᶜ) (h.trans (add_comm _ _)),
    hb (adjHermitian Gᶜ) (adjHermitian G) h⟩

end FlatGraphs.Appendix
