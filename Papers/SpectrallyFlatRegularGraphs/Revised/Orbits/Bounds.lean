import Papers.SpectrallyFlatRegularGraphs.Revised.Arithmetic.Loss
import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Output

/-! ## One-sided residual estimates at the prime window -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology

namespace Stage
variable (i : Stage)

theorem almost_whole : (i.k:ℝ)*i.n ≤ (i.k*i.M₁+(i.k:ℝ))*i.r := by
  have hr := i.rpos
  have hm : i.n ≤ (i.M₁+1)*i.r :=
    (Nat.div_lt_iff_lt_mul hr |>.mp (Nat.lt_succ_self i.M₁)).le
  simpa only [← mul_assoc,mul_add,mul_one] using (show (i.k:ℝ)*i.n ≤ i.k*((i.M₁+1:ℝ)*i.r)
    by exact_mod_cast Nat.mul_le_mul_left i.k hm)

theorem band_error : i.targetR ≤ i.r ∧
    (i.r:ℝ) ≤ i.targetR + 2*eta i.n*i.targetR := by
  have hl : (1+eta i.n)*i.targetR ≤ i.r := i.band.1
  have hr : (i.r:ℝ) ≤ (1+2*eta i.n)*i.targetR := i.band.2
  have he : 0 < eta i.n*i.targetR := mul_pos i.valid.eta_pos i.valid.target_pos
  constructor <;> linarith

theorem lost {u : ℝ} (hu : 0 ≤ u)
    (h : (i.k:ℝ)*i.n = (1-u)*i.targetR*i.d) :
    (i.H:ℝ) ≤ (u+2*eta i.n)*i.d + i.k := by
  have hr : (0:ℝ) < i.r := by exact_mod_cast i.rpos
  have he : (1-u-2*eta i.n)*i.r ≤ (1-u)*i.targetR := by
    linarith only [i.band_error.2,mul_le_mul_of_nonneg_left i.band_error.1 hu,
      mul_le_mul_of_nonneg_left i.band_error.1 i.valid.eta_pos.le]
  have ht : ((1-u-2*eta i.n)*i.d)*i.r ≤ (i.k*i.M₁+(i.k:ℝ))*i.r :=
    calc _ = (1-u-2*eta i.n)*i.r*i.d := by ring
         _ ≤ (1-u)*i.targetR*i.d := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)
         _ = (i.k:ℝ)*i.n := h.symm
         _ ≤ _ := i.almost_whole
  have hm : (i.H:ℝ)+i.k*i.M₁ = i.d := by exact_mod_cast i.sum
  linarith only [le_of_mul_le_mul_right ht hr,hm]

end Stage

namespace Stage
variable (i : Stage)

theorem residual_cases :
    (up i.n i.d ∧ i.targetR = (1 + penalty (beta i.n i.d))*i.d ∧
      (i.H:ℝ) ≤ 2*eta i.n*i.d+i.k) ∨
    (up i.n i.d = false ∧ i.targetR = i.d ∧
      (i.H:ℝ) ≤ (penalty (beta i.n i.d)^2+2*eta i.n)*i.d+i.k) := by
  rcases i.valid.common.mass_split with ⟨hu,ht,hm⟩|⟨hu,ht,hm⟩
  · refine .inl ⟨hu,ht,?_⟩
    simpa only [zero_add] using i.lost (u:=0) le_rfl (by rw [sub_zero,one_mul];exact hm)
  · exact .inr ⟨hu,ht,i.lost (sq_nonneg _) hm⟩

theorem residual :
    (i.r:ℝ) ≤ (1+penalty (beta i.n i.d)+4*eta i.n)*i.d ∧
    (i.H:ℝ) ≤ (penalty (beta i.n i.d)^2+2*eta i.n)*i.d+i.k := by
  have hl : i.targetR ≤ (1+penalty (beta i.n i.d))*i.d ∧
      (i.H:ℝ) ≤ (penalty (beta i.n i.d)^2+2*eta i.n)*i.d+i.k := by
    rcases i.residual_cases with h|h
    · exact ⟨h.2.1.le,h.2.2.trans (by gcongr;exact le_add_of_nonneg_left (sq_nonneg _))⟩
    · refine ⟨?_,h.2.2⟩
      rw [h.2.1]
      exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (nonnegative i.valid.pos))
  refine ⟨i.band_error.2.trans ?_,hl.2⟩
  have ht : i.targetR ≤ 2*i.d := i.valid.target_bounds.2
  linarith only [hl.1,mul_le_mul_of_nonneg_left ht i.valid.eta_pos.le]

end Stage

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## The loss at scale one over the input length for the lower branch -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology
set_option exponentiation.threshold 1024

def margin (n : ℕ) := ((bits n:ℝ)^1)⁻¹

lemma square_margin (n : ℕ) : margin n ^ 2 = eta n := by
  rw [margin,inv_pow,← pow_mul]
  rfl

variable {n d : ℕ}

lemma Range.margin_bounds (s : Range n d) : 0 < margin n ∧ margin n ≤ 1/2 := by
  have h : (0:ℝ) < bits n := by exact_mod_cast Nat.zero_lt_of_lt s.large
  refine ⟨by unfold margin; positivity,?_⟩
  apply (sq_le_sq₀ (by unfold margin;positivity) (by norm_num)).mp
  rw [square_margin]
  convert s.eta_bound using 1
  norm_num

def Room (n d : ℕ) := bits n^66 ≤ d

lemma Range.spare (s : Range n d) (h : Room n d) :
    (count n d:ℝ) ≤ eta n*d ∧ 1 ≤ eta n*d ∧ density n d ≤ eta n := by
  have hn : (0:ℝ) < n := by exact_mod_cast s.npos
  have hd : (0:ℝ) < d := by exact_mod_cast s.dpos
  have hn' : (0:ℝ) < bits n := by exact_mod_cast Nat.zero_lt_of_lt s.large
  have hk : (bits n:ℝ)^64 ≤ eta n*d := by
    rw [eta,inv_mul_eq_div,le_div_iff₀ (by positivity),← pow_add]
    exact_mod_cast h
  have hl : (count n d:ℝ) ≤ eta n*d :=
    le_trans (by exact_mod_cast s.rounded.2.1) hk
  refine ⟨hl,le_trans (by exact_mod_cast s.rounded.1) hl,?_⟩
  rw [density,div_le_iff₀ hn]
  apply le_of_mul_le_mul_right _ hd
  rw [← sq,mul_right_comm]
  have hu : (d:ℝ)^2 ≤ n*(bits n:ℝ)^64 := by exact_mod_cast s.top
  exact hu.trans (by rw [mul_comm (n:ℝ)];exact mul_le_mul_of_nonneg_right hk hn.le)

theorem input_room : ∀ᶠ j in Input.large, Room j.n j.d :=
  (Input.roomy 66).mono fun _ h => h.le

theorem stage_room : ∀ᶠ j in Stage.large, Room j.n j.d :=
  Stage.large_input.eventually input_room

namespace Stage
variable (i : Stage)

theorem roots (hr : Room i.n i.d) :
    let e := penalty (beta i.n i.d)
    let a := margin i.n
    Real.sqrt i.r ≤ (1+e+2*a)*Real.sqrt i.d ∧
    Real.sqrt i.H ≤ (e+2*a)*Real.sqrt i.d := by
  intro e a
  have ha : 0 < a := i.valid.margin_bounds.1
  have he : 0 ≤ e := nonnegative i.valid.pos
  have hx : a^2 = eta i.n := square_margin _
  obtain ⟨h₁,h₂⟩ := i.residual
  constructor
  · apply root_le (by positivity)
    apply h₁.trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    change 1+e+4*eta i.n ≤ _
    rw [← hx]
    nlinarith [mul_nonneg he ha.le]
  · apply root_le (by positivity)
    have hs := (i.valid.spare hr).1
    apply h₂.trans
    calc
      _ ≤ (e^2+2*eta i.n)*i.d+eta i.n*i.d := add_le_add_right hs _
      _ = (e^2+3*eta i.n)*i.d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [← hx];nlinarith [mul_nonneg he ha.le])
        (Nat.cast_nonneg _)

end Stage

theorem Range.scale_cost (s : Range n d) (h : Room n d) :
    1 ≤ margin n * Real.sqrt d ∧
    Real.sqrt d ≤ (1+2*margin n)*FlatGraphs.scale n d := by
  obtain ⟨ha,ht⟩ := s.margin_bounds
  have hn : (0:ℝ) < n := by exact_mod_cast s.npos
  obtain ⟨_,h₁,h₂⟩ := s.spare h
  have hs := positive_scale s.lt s.dpos
  constructor
  · apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [one_pow,mul_pow,square_margin,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact h₁
  · have he : FlatGraphs.scale n d ^ 2 = d*(1-density n d) := by
      apply mul_left_cancel₀ hn.ne'
      rw [scale_sq s.lt,density]
      field_simp
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg _),mul_pow,he,mul_left_comm]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _)
      (absorb_density ha.le ht (by rw [square_margin];exact h₂))

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Proposition on the entire closed small range, including the extra unit for the complement -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Rect Uniform Filter Topology

def coefficient : ℝ := 8 + 4*factor
def error (n d : ℕ) := coefficient * (margin n + penalty (beta n d))

theorem coefficient_pos : 0 < coefficient := by
  have := factor_pos
  unfold coefficient
  positivity

theorem Range.error_pos {n d : ℕ} (s : Range n d) : 0 < error n d :=
  mul_pos coefficient_pos (add_pos_of_pos_of_nonneg s.margin_bounds.1 (nonnegative s.pos))

lemma combine {e a u v z y : ℝ} (he : 0 ≤ e) (ha : 0 < a) (hb : a ≤ 1/2)
    (hz : 0 ≤ z) (hy : 0 ≤ y) (hu : u ≤ (1+e+2*a)*z) (hv : v ≤ (e+2*a)*z)
    (hs : 1 ≤ a*z) (ht : z ≤ (1+2*a)*y) :
    u + factor*v + 1 ≤ (1+coefficient*(a+e))*y := by
  have hf := factor_pos
  have h₀ := mul_le_mul_of_nonneg_left hv hf.le
  have h₁ : 1+e+2*a+factor*(e+2*a)+a ≤ 1+(3+2*factor)*(a+e) := by
    linarith [mul_nonneg hf.le he]
  calc
    _ ≤ (1+e+2*a+factor*(e+2*a)+a)*z := by linarith only [hu,h₀,hs]
    _ ≤ (1+(3+2*factor)*(a+e))*((1+2*a)*y) := mul_le_mul h₁ ht hz (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc,coefficient]
      apply mul_le_mul_of_nonneg_right _ hy
      linarith only [he,mul_le_mul_of_nonneg_left hb
        (show 0 ≤ (3+2*factor)*(a+e) by positivity)]

namespace Scheme
variable (s : Scheme)

theorem quantitative (he : Even (s.n*s.d)) (ha : s.absorbs) (h : Room s.n s.d) :
    radius (s.output he).oracle.graph s.d + 1 ≤
      (1+error s.n s.d)*FlatGraphs.scale s.n s.d := by
  have hm := s.valid.margin_bounds
  have hd := s.valid.scale_cost h
  have hr := s.toStage.roots h
  apply (add_le_add_left (s.six he ha) 1).trans
  exact combine (nonnegative s.valid.pos) hm.1 hm.2 (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hr.1 hr.2 hd.1 hd.2

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## One threshold for the small-ratio estimate, uniform also in field representation -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Rect Uniform Filter Topology

theorem eventually_low (tz : ThornerZaman) :
    ∀ᶠ i in Input.large, ∀ (f : FieldWords) (he : Even (i.n*i.d)),
      radius (low f i.n i.d i.valid.lt he).oracle.graph i.d + 1 ≤
        (1+error i.n i.d)*FlatGraphs.scale i.n i.d := by
  apply Stage.transfer tz
  apply Plan.transfer
  filter_upwards [Plan.large_stage.eventually Stage.eventually_absorbs,
    Plan.large_stage.eventually stage_room] with i ha hr
  intro f he
  rw [plan_output]
  exact (i.assemble f).quantitative he ha hr

theorem uniform_small (tz : ThornerZaman) :
    ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ) (hd : d < n) (he : Even (n*d)),
      1/2 ≤ beta n d → beta n d ≤ (bits n:ℝ)^64 →
      ∀ f, radius (low f n d hd he).oracle.graph d + 1 ≤
        (1+coefficient*((bits n:ℝ)⁻¹ + penalty (beta n d)))*FlatGraphs.scale n d := by
  obtain ⟨T,hT⟩ := Input.uniform_threshold (eventually_low tz)
  filter_upwards [eventually_ge_atTop T,bits_grow.eventually (eventually_ge_atTop 2)]
    with n hn hN
  intro d hd he lo hi f
  obtain ⟨a,b⟩ := (between hd 64).mp ⟨lo,hi⟩
  have h := hT ⟨n,d,hd,hN,a,b⟩ hn f he
  simpa only [error,margin,pow_one] using h

end FlatGraphs.OrbitPlane.Cayley
end
