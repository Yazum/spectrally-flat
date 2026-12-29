import Papers.SpectrallyFlatRegularGraphs.Revised.Construction
import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Cycles

/-! ## The integer criterion, including arbitrary alternations across the two cutoffs -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Strips Rect Filter Topology

open OrbitPlane (ThornerZaman)
set_option exponentiation.threshold 9000

variable {n d : ℕ → ℕ}

def series (f : Engine) (h : Sparse n d) (j : ℕ) :=
  regular f (h.valid j).1 (h.valid j).2

lemma via_error (f : Engine) (h : Sparse n d) {e : ℕ → ℝ}
    (hl : Tendsto e atTop (𝓝 0))
    (hu : ∀ᶠ j in atTop, radius (series f h j).graph (d j) ≤ (1+e j)*scale (n j) (d j)) :
    Tendsto (fun j => (series f h j).normRatio) atTop (𝓝 1) := by
  refine h.squeeze _ (u:=fun j => (1+e j)*scale (n j) (d j)) ?_ hu
  simpa only [add_zero,mul_one,mul_div_assoc] using (hl.const_add 1).mul h.scale_ratio

theorem escaping (tz : ThornerZaman) (f : Engine) (h : Sparse n d)
    (hb : Tendsto (fun j => beta (n j) (d j)) atTop atTop) :
    Tendsto (fun j => (series f h j).normRatio) atTop (𝓝 1) := by
  have hu := (goes.comp hb).const_mul C
  rw [mul_zero] at hu
  apply via_error _ _ hu
  filter_upwards [h.order.eventually (global_range tz),h.room 2,
    hb.eventually (eventually_ge_atTop 1)] with j hj hn hg
  exact hj _ (h.valid j).1 (h.valid j).2 (by omega) hg f

theorem at_integer (tz : ThornerZaman) (f : Engine) (h : Sparse n d)
    {k : ℕ} (hk : 0 < k)
    (hb : Tendsto (fun j => beta (n j) (d j)) atTop (𝓝 (k:ℝ))) :
    Tendsto (fun j => (series f h j).normRatio) atTop (𝓝 1) := by
  have hp : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hc := (psi_vanishes_iff (by positivity : (0:ℝ)<k)).mpr ⟨k,hk,rfl⟩
  have hl := ((psi_continuous.tendsto _).comp hb).div hb (by positivity)
  rw [hc,zero_div] at hl
  have ha := (hb.eventually (lt_mem_nhds (by linarith : (1:ℝ)/2 < k))).mono
    (fun _ hj => hj.le)
  have he := OrbitPlane.penalty_zero ha hl
  have hN : Tendsto (fun j => (bits (n j):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (bits_grow.comp h.order)
  have ht := (tendsto_inv_atTop_zero.comp hN).add he
  rw [zero_add] at ht
  have hv := ht.const_mul OrbitPlane.Cayley.coefficient
  rw [mul_zero] at hv
  apply via_error _ _ hv
  filter_upwards [h.order.eventually (low_range tz),h.room 2,ha,
    hb.eventually (gt_mem_nhds (by linarith : (k:ℝ) < k+1)),
    ((tendsto_pow_atTop (by decide : (64:ℕ) ≠ 0)).comp hN).eventually
      (eventually_ge_atTop ((k:ℝ)+1))] with j hj hn lo hi hu
  exact hj _ (h.valid j).1 (h.valid j).2 (by omega) lo (hi.le.trans hu) f

theorem mixed (tz : ThornerZaman) (f : Engine) (h : Sparse n d)
    (hc : IntegerCondition n d) :
    Tendsto (fun j => (series f h j).normRatio) atTop (𝓝 1) := by
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨u,hu,hz⟩ := sparse_subsequence h hc s hs
  have hy := h.subseq (hs.comp hu.tendsto_atTop)
  refine ⟨u,?_⟩
  rcases hz with hm|⟨k,hk,hm⟩
  · exact escaping tz f hy hm
  exact at_integer tz f hy hk hm

end FlatGraphs.Revised
end

/-! ## Theorem 2. Independent witnesses, the parameter test and one prescribed output -/
noncomputable section
namespace FlatGraphs.Revised
open Uniform Strips Rect Filter Topology

open OrbitPlane (ThornerZaman)
set_option exponentiation.threshold 9000

variable {n d : ℕ → ℕ}

def PositiveIntegerLimits (n d : ℕ → ℕ) : Prop :=
  ∀ s : ℕ → ℕ, StrictMono s → ∀ a : ℝ,
    Tendsto (fun t => beta (n (s t)) (d (s t))) atTop (𝓝 a) →
      ∃ k : ℕ, 0 < k ∧ a = k

theorem cluster_test (h : Sparse n d) :
    IntegerCondition n d ↔ PositiveIntegerLimits n d := by
  rw [sparse_integer_iff h]
  constructor
  · exact fun he s hs => he s hs.tendsto_atTop
  intro he s hs a ha
  obtain ⟨u,hu,hf⟩ := strictMono_subseq_of_tendsto_atTop hs
  exact he _ hf a (ha.comp hu.tendsto_atTop)

theorem labelled_four {m k : ℕ} (G : Regular m k) :
    G.c4Ratio = ((Nat.card (SimpleGraph.cycleGraph 4 →g G.graph):ℝ) - (k:ℝ)^4) /
      (m * (k:ℝ)^2) := by
  rw [Regular.c4Ratio,fourRatio,cycleHom_eq_card (by decide : 2 ≤ 4),Fintype.card_fin]

theorem necessity (h : Sparse n d) :
    (AttainsRadius n d → AttainsFourth n d) ∧
    (AttainsFourth n d → IntegerCondition n d) ∧
    (IntegerCondition n d ↔ PositiveIntegerLimits n d) :=
  ⟨(sparse_necessity h).1,(sparse_necessity h).2,cluster_test h⟩

theorem theorem2 (tz : ThornerZaman) (h : Sparse n d) :
    (AttainsRadius n d ↔ AttainsFourth n d) ∧
    (AttainsFourth n d ↔ IntegerCondition n d) ∧
    (IntegerCondition n d ↔ PositiveIntegerLimits n d) ∧
    (IntegerCondition n d → ∀ f,
      Tendsto (fun j => (series f h j).normRatio) atTop (𝓝 1) ∧
      Tendsto (fun j => (series f h j).c4Ratio) atTop (𝓝 1)) := by
  obtain ⟨hr,hc,hd⟩ := necessity h
  have hg : IntegerCondition n d → AttainsRadius n d := by
    obtain ⟨f⟩ := engine_exists
    exact fun hz => ⟨series f h,mixed tz f h hz⟩
  exact ⟨⟨hr,hg ∘ hc⟩,⟨hc,hr ∘ hg⟩,hd,fun hz f =>
    ⟨mixed tz f h hz,h.radius_to_fourth _ (mixed tz f h hz)⟩⟩

end FlatGraphs.Revised
end
