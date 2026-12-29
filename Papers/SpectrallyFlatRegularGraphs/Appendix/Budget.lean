import Papers.SpectrallyFlatRegularGraphs.Appendix.EditCost

/-! # An arbitrary graph under a fixed edge budget and its extremal energy -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Budget
open Filter Topology
variable {n d : ℕ} {c : ℝ}

/-- All labeled ordinary graphs, with no imposed degree sequence. -/
structure AnyGraph (n : ℕ) where
  graph : SimpleGraph (Fin n)
  [decAdj : DecidableRel graph.Adj]

attribute [instance] AnyGraph.decAdj

instance : Finite (AnyGraph n) := Finite.of_injective AnyGraph.graph (by
  rintro @⟨G,h⟩ @⟨H,k⟩ e
  change G=H at e
  subst H
  cases Subsingleton.elim h k
  rfl)

def Within (c : ℝ) (G : AnyGraph n) := (G.graph.edgeFinset.card:ℝ) ≤ c*n^2/2

def size (n : ℕ) := (n:ℝ)*Real.sqrt n

def curve (c : ℝ) := Real.sqrt (c*(1-c))

lemma size_eq (n : ℕ) : size n = (n:ℝ)^((3:ℝ)/2) := by
  rcases n.eq_zero_or_pos with hn|hn
  · simp [hn,size,Real.zero_rpow (by norm_num : (3:ℝ)/2 ≠ 0)]
  rw [show (3:ℝ)/2 = 1+1/2 by norm_num,Real.rpow_add (by positivity),Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  rfl

lemma size_pos (hn : 0 < n) : 0 < size n := by unfold size; positivity

lemma curve_pos (hc : 0 < c) (hu : c < 1) : 0 < curve c :=
  Real.sqrt_pos.mpr (mul_pos hc (sub_pos.mpr hu))

lemma curve_sq (hc : 0 ≤ c) (hu : c ≤ 1) : curve c ^ 2 = c*(1-c) :=
  Real.sq_sqrt (mul_nonneg hc (sub_nonneg.mpr hu))

lemma mass_scale (n d : ℕ) : n*scale n d = size n * curve (density n d) := by
  rw [size,curve,scale_factor]
  ring

/-- Nikiforov's Conjecture 5 for a specified constant. -/
def AtBudget (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ G : AnyGraph n, Within c G ∧
    (1-ε)*(n:ℝ)^((3:ℝ)/2)*Real.sqrt (c*(1-c)) ≤ graphEnergy G.graph

def Conjecture5 : Prop := ∀ c : ℝ, 0 < c → c ≤ 1/2 → AtBudget c

lemma exists_best (n : ℕ) (hc : 0 ≤ c) :
    ∃ G : AnyGraph n, Within c G ∧
      ∀ H : AnyGraph n, Within c H → graphEnergy H.graph ≤ graphEnergy G.graph := by
  classical
  letI := Fintype.ofFinite (AnyGraph n)
  let s := univ.filter (fun G : AnyGraph n => Within c G)
  let E : AnyGraph n := ⟨⊥⟩
  have hempty (J : AnyGraph n) (h : ∀ u v, ¬ J.graph.Adj u v) : Within c J := by
    unfold Within
    have hem : J.graph.edgeFinset = ∅ := by
      ext e; induction e using Sym2.inductionOn with
      | _ i j => simp [h]
    rw [hem,card_empty,Nat.cast_zero]
    positivity
  have h₀ := hempty E (fun _ _ => by simp [E])
  obtain ⟨G,hg,hw⟩ := exists_max_image s (fun H => graphEnergy H.graph)
    ⟨E,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  exact ⟨G,(mem_filter.mp hg).2,fun H hH => hw H (mem_filter.mpr ⟨mem_univ _,hH⟩)⟩

def best (hc : 0 ≤ c) (n : ℕ) := (exists_best n hc).choose

lemma under (hc : 0 ≤ c) (n : ℕ) : Within c (best hc n) := (exists_best n hc).choose_spec.1

def yieldEnergy (G : AnyGraph n) : ℝ := graphEnergy G.graph / size n

theorem almost (hb : AtBudget c) (hc : 0 ≤ c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (1-ε)*curve c ≤ yieldEnergy (best hc n) := by
  filter_upwards [hb ε he,eventually_gt_atTop 0] with n hn h
  obtain ⟨H,hH,hg⟩ := hn
  refine (le_div_iff₀ (size_pos h)).mpr ?_
  have ht := (exists_best n hc).choose_spec.2 H hH
  rw [size_eq,curve,mul_right_comm]
  exact hg.trans ht

end Budget

end FlatGraphs.Appendix
