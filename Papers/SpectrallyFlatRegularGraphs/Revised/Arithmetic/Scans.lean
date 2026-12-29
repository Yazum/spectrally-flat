import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.GCongr

/-! ## Short-circuit scans. Every earlier failure and the number of attempted positions -/
noncomputable section
namespace FlatGraphs.OrbitPlane

/-- Start at c and try at most f entries. No list of size f is formed. -/
def scan (ok : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | c, f+1 => if ok c then some c else scan ok (c+1) f

def steps (ok : ℕ → Bool) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | c, f+1 => if ok c then 1 else steps ok (c+1) f + 1

variable {ok : ℕ → Bool} {c f x : ℕ}

theorem missed :
    scan ok c f = none ↔ ∀ y, c ≤ y → y < c+f → ok y = false := by
  induction f generalizing c with
  | zero => simp [scan]; omega
  | succ f ih =>
    rw [scan]
    by_cases h : ok c
    · rw [if_pos h]
      exact iff_of_false (by simp) (fun a => by simpa [h] using a c le_rfl (by omega))
    rw [if_neg h,ih]
    constructor
    · intro a y hy ht
      rcases Nat.eq_or_lt_of_le hy with e|e
      · exact e ▸ Bool.eq_false_iff.mpr h
      · exact a y e (by omega)
    · exact fun a y hy ht => a y (by omega) (by omega)

theorem chosen (h : scan ok c f = some x) :
    c ≤ x ∧ x < c+f ∧ ok x ∧ (∀ y, c ≤ y → y < x → ok y = false) ∧
      steps ok c f = x-c+1 := by
  induction f generalizing c with
  | zero => simp [scan] at h
  | succ f ih =>
    rw [scan] at h
    rw [steps]
    by_cases ha : ok c
    · rw [if_pos ha] at h ⊢
      cases h
      exact ⟨le_rfl,by omega,ha,fun _ _ _ => by omega,by omega⟩
    rw [if_neg ha] at h ⊢
    obtain ⟨ha',hb,hc,hd,he⟩ := ih h
    refine ⟨by omega,by omega,hc,fun y hy ht => ?_,by omega⟩
    rcases Nat.eq_or_lt_of_le hy with e|e
    · exact e ▸ Bool.eq_false_iff.mpr ha
    exact hd y e ht

theorem bounded (hc : c ≤ x) (hf : x < c+f) (hx : ok x) :
    ∃ y, scan ok c f = some y ∧ y ≤ x := by
  cases h : scan ok c f with
  | none => have hx' := missed.mp h _ hc hf; simp [hx] at hx'
  | some y =>
    refine ⟨y,rfl,?_⟩
    apply Nat.le_of_not_lt
    intro hy
    have he := (chosen h).2.2.2.1 x hc hy
    simp [hx] at he

theorem calls_le (ok : ℕ → Bool) (c f : ℕ) : steps ok c f ≤ f := by
  induction f generalizing c with
  | zero => simp [steps]
  | succ f ih =>
    rw [steps]
    split
    · omega
    exact Nat.succ_le_succ (ih _)

theorem calls_missed (h : scan ok c f = none) : steps ok c f = f := by
  induction f generalizing c with
  | zero => rfl
  | succ f ih =>
    rw [scan] at h
    rw [steps]
    split
    · next h' => simp [h'] at h
    · next h' => rw [if_neg h'] at h; rw [ih h]

end FlatGraphs.OrbitPlane
end
