import Papers.SpectrallyFlatRegularGraphs.Appendix.MathonLimit
import Papers.SpectrallyFlatRegularGraphs.Appendix.RmsScale
import Papers.SpectrallyFlatRegularGraphs.Revised.IntegerCriterion

/-! # The examples at order twice a square, and the RMS form of Mathon’s limit -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

open Filter Topology

theorem Mathon.flat {k : ℕ} (hk : 0<k) :
    ∃ N Q : ℕ → ℕ, Sparse N Q ∧ Tendsto (fun i => beta (N i) (Q i)) atTop (𝓝 (k:ℝ)) ∧
      ∃ G : ∀ i, Regular (N i) (Q i), (∀ i, N i*k+1=Q i^2 ∧
        Mathon.Presents k (G i) ∧ radius (G i).graph (Q i) = Real.sqrt (Q i)) ∧
        Tendsto (fun i => RMS.ratio (G i)) atTop (𝓝 1) := by
  obtain ⟨N,Q,h,hb,G,hg,ht⟩ := Mathon.integer_limit hk
  exact ⟨N,Q,h,hb,G,hg,(RMS.on_sparse h G).mpr ht⟩

namespace TwiceSquare

def order (i : ℕ) := 2*(i+2)^2
def deg (j i : ℕ) := j*(i+2)

variable {j : ℕ}

lemma parameters (i j : ℕ) : beta (order i) (deg j i) = (j:ℝ)^2/2 := by
  have hp : (0:ℝ) < i+2 := by positivity
  simp only [order,deg,beta,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
  field_simp

lemma sparse (hj : 0<j) (hu : j≤3) : Sparse order (deg j) := by
  have h (i : ℕ) : deg j i < order i := by
    unfold deg order
    nlinarith [Nat.mul_le_mul_right (i+2) hu]
  have hg : Tendsto (deg j) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro i
    change i ≤ j*(i+2)
    nlinarith
  refine ⟨fun i => ⟨h i,(even_two.mul_right _).mul_right _⟩,
    tendsto_atTop_mono (fun i => (h i).le) hg,hg,?_⟩
  have he : Tendsto (fun i : ℕ => (j:ℝ)/2/(i+2:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun i => show (i:ℝ) ≤ i+2 by linarith) tendsto_natCast_atTop_atTop)
  apply he.congr'
  filter_upwards with i
  simp only [order,deg,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat]
  field_simp

theorem obstruction : ¬AttainsFourth order (deg 3) ∧ ¬AttainsRadius order (deg 3) := by
  obtain ⟨hab,hbc,hcd⟩ := Revised.necessity (sparse (j:=3) (by decide) (by decide))
  have h : ¬AttainsFourth order (deg 3) := by
    intro h'
    have hs : Tendsto (fun i => beta (order (id i)) (deg 3 (id i))) atTop (𝓝 (9/2:ℝ)) := by
      simp_rw [parameters]
      norm_num
    obtain ⟨k,_,he⟩ := hcd.mp (hbc h') id strictMono_id _ hs
    have hk : 9 = 2*k := by exact_mod_cast (show (9:ℝ) = 2*k by linarith)
    omega
  exact ⟨h,fun hr => h (hab hr)⟩

theorem possible (tz : OrbitPlane.ThornerZaman) :
    ∃ G : ∀ i, Regular (order i) (deg 2 i),
      Tendsto (fun i => RMS.ratio (G i)) atTop (𝓝 1) ∧
      Tendsto (fun i => (G i).c4Ratio) atTop (𝓝 1) := by
  have h := sparse (j:=2) (by decide) (by decide)
  have hl : Revised.PositiveIntegerLimits order (deg 2) := by
    intro s _ a ha
    have hb : Tendsto (fun i => beta (order (s i)) (deg 2 (s i))) atTop (𝓝 (2:ℝ)) := by
      simp_rw [parameters]
      norm_num
    exact ⟨2,by decide,by simpa using tendsto_nhds_unique ha hb⟩
  obtain ⟨f⟩ := Strips.engine_exists
  obtain ⟨hr,hc⟩ := (Revised.theorem2 tz h).2.2.2 ((Revised.cluster_test h).mpr hl) f
  exact ⟨Revised.series f h,(RMS.on_sparse h _).mpr hr,hc⟩

end TwiceSquare

end FlatGraphs.Appendix
