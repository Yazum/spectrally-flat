import Papers.SpectrallyFlatRegularGraphs.Revised.Arithmetic.Scale
import Mathlib.Data.Real.StarOrdered

/-! ## Root errors with no rate constraint on approaching an integer -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Filter Topology

lemma root_le {a x y : ℝ} (ha : 0 ≤ a) (h : x ≤ a^2*y) :
    Real.sqrt x ≤ a * Real.sqrt y := by
  apply (Real.sqrt_le_sqrt h).trans
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha]

end FlatGraphs.OrbitPlane
end

/-! ## Absorbing the effect of density in the normalization -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Uniform Filter Topology

variable {n d : ℕ}

lemma positive_scale (hd : d < n) (h : 0 < d) : 0 < FlatGraphs.scale n d := by
  have hn := h.trans hd
  have hd' : 0 < density n d := by unfold density;positivity
  have hp : density n d < 1 :=
    (div_lt_one (by positivity : (0:ℝ)<n)).mpr (by exact_mod_cast hd)
  have := sub_pos.mpr hp
  unfold FlatGraphs.scale
  positivity

theorem absorb_density {x a : ℝ} (ha : 0 ≤ a) (ht : a ≤ 1/2) (hx : x ≤ a^2) :
    1 ≤ (1+2*a)^2*(1-x) := by
  have hu : x ≤ a := by nlinarith
  calc
    _ ≤ (1+2*a)*(1-a) := by nlinarith
    _ ≤ (1+2*a)^2*(1-a) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

end FlatGraphs.OrbitPlane
end

/-! ## The two rounding losses -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Uniform Filter Topology

variable {n d : ℕ}

lemma Range.mass_split (s : Range n d) :
    (up n d ∧ target n d = (1 + penalty (beta n d))*d ∧
      (count n d:ℝ)*n = target n d*d) ∨
    (up n d = false ∧ target n d = d ∧
      (count n d:ℝ)*n = (1 - penalty (beta n d)^2)*target n d*d) := by
  have hn : (0:ℝ) < n := by exact_mod_cast s.npos
  have hd : (0:ℝ) < d := by exact_mod_cast s.dpos
  have hb := s.pos
  have hm : beta n d*n = (d:ℝ)^2 := div_mul_cancel₀ _ hn.ne'
  rcases s.rounding with ⟨hu,hk,hp⟩|⟨hu,_,hk,hp⟩
  · have he : (d:ℝ)^2 ≤ count n d*n := by
      rw [← hm,hk]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) hn.le
    have ht : (count n d:ℝ)*n = target n d*d := by
      rw [target,mass,max_eq_right (by exact_mod_cast he : d^2 ≤ count n d*n),
        div_mul_cancel₀ _ hd.ne',Nat.cast_mul]
    refine Or.inl ⟨hu,?_,ht⟩
    have hx : (1+penalty (beta n d))*beta n d = count n d := by
      rw [hp,hk,above,add_mul,div_mul_cancel₀ _ hb.ne']
      ring
    apply mul_right_cancel₀ hd.ne'
    rw [← ht, mul_assoc,← sq,← hm,← mul_assoc,hx]
  · have he : (count n d:ℝ)*n ≤ (d:ℝ)^2 := by
      rw [← hm,hk]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le hb.le) hn.le
    have ht : target n d = d := by
      rw [s.target_eq,max_eq_left ((div_le_iff₀ hd).mpr (by rwa [← sq]))]
    refine Or.inr ⟨hu,ht,?_⟩
    have hx : (1-penalty (beta n d)^2)*beta n d = count n d := by
      rw [hp,hk,below,Real.sq_sqrt
        (div_nonneg (sub_nonneg.mpr (Nat.floor_le hb.le)) hb.le),
        sub_mul,div_mul_cancel₀ _ hb.ne']
      ring
    rw [ht,mul_assoc,← sq,← hm,← mul_assoc,hx]

end FlatGraphs.OrbitPlane
end
