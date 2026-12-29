import Papers.SpectrallyFlatRegularGraphs.Revised.Spectrum.Codegrees

/-! ## Prefix unranking by bisection -/

namespace FlatGraphs.Prefix

def locate (f : ℕ → ℕ) (x : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | k+1, lo, hi =>
    let mid := (lo + hi) / 2
    if f mid ≤ x then locate f x k mid hi else locate f x k lo mid

theorem locate_spec {f : ℕ → ℕ} {x lo hi k : ℕ}
    (h : lo < hi) (hk : hi - lo ≤ 2^k) (hl : f lo ≤ x) (hu : x < f hi) :
    let i := locate f x k lo hi
    lo ≤ i ∧ i < hi ∧ f i ≤ x ∧ x < f (i+1) := by
  induction k generalizing lo hi with
  | zero =>
    rw [Nat.pow_zero] at hk
    have e : lo+1 = hi := by omega
    exact ⟨le_rfl, h, hl, e.symm ▸ hu⟩
  | succ k ih =>
    rw [Nat.pow_succ] at hk
    let mid := (lo + hi) / 2
    have hm : lo ≤ mid ∧ mid < hi := by unfold mid; omega
    rw [locate]
    dsimp only
    by_cases he : f mid ≤ x
    · simp only [if_pos (show f ((lo + hi)/2) ≤ x from he)]
      obtain ⟨h₀,h₁,h₂,h₃⟩ := ih (lo := mid) (hi := hi) hm.2 (by unfold mid; omega) he hu
      exact ⟨hm.1.trans h₀, h₁, h₂, h₃⟩
    · have hlt : lo < mid := lt_of_le_of_ne hm.1 (fun e => he (e ▸ hl))
      simp only [if_neg (show ¬f ((lo + hi)/2) ≤ x from he)]
      obtain ⟨h₀,h₁,h₂,h₃⟩ := ih hlt (by unfold mid; omega) hl (not_le.mp he)
      exact ⟨h₀, h₁.trans hm.2, h₂, h₃⟩

def unrank (f : ℕ → ℕ) (n x : ℕ) := locate f x (n.log2 + 1) 0 n

theorem unrank_spec {f : ℕ → ℕ} {x n : ℕ} (hf : f 0 = 0) (hx : x < f n) :
    unrank f n x < n ∧ f (unrank f n x) ≤ x ∧ x < f (unrank f n x + 1) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hk : n ≤ 2^(n.log2 + 1) := Nat.lt_log2_self.le
  exact (locate_spec hn hk (by rw [hf]; omega) hx).2

theorem unique {f : ℕ → ℕ} (hm : Monotone f) {x i j : ℕ}
    (hi : f i ≤ x ∧ x < f (i+1)) (hj : f j ≤ x ∧ x < f (j+1)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim ((hi.2.trans_le ((hm h).trans hj.1)).false)
  · exact h
  · exact False.elim ((hj.2.trans_le ((hm h).trans hi.1)).false)

theorem unrank_eq {f : ℕ → ℕ} (hf : f 0 = 0) (hm : Monotone f)
    {n i x : ℕ} (hi : i < n) (hx : f i ≤ x ∧ x < f (i+1)) : unrank f n x = i :=
  unique hm (unrank_spec hf (hx.2.trans_le (hm hi))).2 hx

end FlatGraphs.Prefix

/-! ## Local neighbor lists and the uniform fallback

An oracle answers in its own ordering. The index at the other endpoint
can differ. The fallback is the same for all queries at fixed parameters.
-/

namespace FlatGraphs
open Finset

structure Oracle (n d : ℕ) where
  get : Fin n → Fin d → Fin n
  distinct : ∀ v, Function.Injective (get v)
  loopless : ∀ v i, get v i ≠ v
  reverse : ∀ v i, ∃ j, get (get v i) j = v

namespace Oracle
variable {n d : ℕ} (o : Oracle n d)

def graph : SimpleGraph (Fin n) where
  Adj v w := ∃ i, o.get v i = w
  symm := by
    rintro v _ ⟨i, rfl⟩
    exact o.reverse v i
  loopless := ⟨fun v h => by obtain ⟨i,hi⟩ := h; exact o.loopless v i hi⟩

instance : DecidableRel o.graph.Adj := fun v w =>
  inferInstanceAs (Decidable (∃ i, o.get v i = w))

theorem bijective_neighbors (v : Fin n) :
    Function.Bijective (fun i => (⟨o.get v i, i, rfl⟩ : o.graph.neighborSet v)) := by
  constructor
  · intro i j e
    exact o.distinct v (congrArg Subtype.val e)
  · rintro ⟨w, i, rfl⟩
    exact ⟨i, rfl⟩

theorem regular : o.graph.IsRegularOfDegree d := by
  intro v
  have he : o.graph.neighborFinset v = univ.image (o.get v) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, graph, mem_image, mem_univ, true_and]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, he, card_image_of_injective _ (o.distinct v),
    card_univ, Fintype.card_fin]

def asRegular : Regular n d where
  graph := o.graph
  regular := o.regular

def offset (n d i : ℕ) : ℕ :=
  if i < d / 2 then i+1 else
  if i < 2 * (d / 2) then n - (i - d / 2 + 1) else n / 2

def wrap (n v s : ℕ) := if v + s < n then v + s else v + s - n

theorem offset_range (h : d < n) (i : Fin d) : 0 < offset n d i ∧ offset n d i < n := by
  unfold offset
  split_ifs <;> omega

theorem offset_inj (h : d < n) : Function.Injective (fun i : Fin d => offset n d i) := by
  intro i j e
  apply Fin.ext
  dsimp only [offset] at e
  split_ifs at e <;> omega

theorem offset_pair (h : d < n) (he : Even (n*d)) (i : Fin d) :
    ∃ j : Fin d, offset n d j = n - offset n d i := by
  by_cases hi : i.val < d/2
  · refine ⟨⟨i.val+d/2, by omega⟩, ?_⟩
    dsimp [offset]
    split_ifs <;> omega
  by_cases hj : i.val < 2*(d/2)
  · refine ⟨⟨i.val-d/2, by omega⟩, ?_⟩
    dsimp [offset]
    split_ifs <;> omega
  · have hn : Even n := (Nat.even_mul.mp he).resolve_right (by rw [Nat.even_iff]; omega)
    rw [Nat.even_iff] at hn
    refine ⟨i, ?_⟩
    simp only [offset, if_neg hi, if_neg hj]
    omega

def cyclicGet (h : d < n) (v : Fin n) (i : Fin d) : Fin n :=
  ⟨wrap n v (offset n d i), by
    have := offset_range h i
    unfold wrap
    split <;> omega⟩

def fallback (h : d < n) (he : Even (n*d)) : Oracle n d where
  get := cyclicGet h
  distinct v i j e := by
    have hi := offset_range h i
    have hj := offset_range h j
    apply offset_inj h
    have hv := congrArg Fin.val e
    dsimp only [cyclicGet, wrap] at hv ⊢
    split_ifs at hv <;> omega
  loopless v i e := by
    have hi := offset_range h i
    have hv := congrArg Fin.val e
    dsimp only [cyclicGet, wrap] at hv
    split at hv <;> omega
  reverse v i := by
    obtain ⟨j, hj⟩ := offset_pair h he i
    have hi := offset_range h i
    refine ⟨j, Fin.ext ?_⟩
    dsimp only [cyclicGet, wrap]
    rw [hj]
    split_ifs <;> omega

end Oracle
end FlatGraphs

/-! ## A common graph from local prefix counts

All queries use the same prefix function. The count below position j
excludes that position. The increment is either zero or one.
-/

namespace FlatGraphs

structure Ranks (n d : ℕ) where
  count : Fin n → ℕ → ℕ
  start : ∀ v, count v 0 = 0
  total : ∀ v, count v n = d
  mono : ∀ v, Monotone (count v)
  step : ∀ v w : Fin n, count v (w.val+1) ≤ count v w + 1
  loopless : ∀ v : Fin n, count v (v.val+1) = count v v
  symmetric : ∀ v w : Fin n,
    count v w < count v (w.val+1) → count w v < count w (v.val+1)

namespace Ranks
variable {n d : ℕ} (r : Ranks n d)

def query (v : Fin n) (i : Fin d) : Fin n :=
  ⟨Prefix.unrank (r.count v) n i.val,
    (Prefix.unrank_spec (r.start v) (show i.val < r.count v n by rw [r.total]; exact i.isLt)).1⟩

theorem query_spec (v : Fin n) (i : Fin d) :
    r.count v (r.query v i) = i.val ∧
      r.count v ((r.query v i).val+1) = i.val+1 := by
  have h : r.count v (r.query v i) ≤ i.val ∧
      i.val < r.count v ((r.query v i).val+1) :=
    (Prefix.unrank_spec (r.start v)
      (show i.val < r.count v n by rw [r.total]; exact i.isLt)).2
  have := r.step v (r.query v i)
  omega

theorem query_iff (v w : Fin n) :
    (∃ i, r.query v i = w) ↔ r.count v w < r.count v (w.val+1) := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [(r.query_spec v i).1, (r.query_spec v i).2]
    exact Nat.lt_succ_self _
  · intro hw
    have hd : r.count v w < d := by
      exact (hw.trans_le (r.mono v w.isLt)).trans_eq (r.total v)
    exact ⟨⟨_,hd⟩, Fin.ext (Prefix.unrank_eq (r.start v) (r.mono v) w.isLt ⟨le_rfl, hw⟩)⟩

def oracle : Oracle n d where
  get := r.query
  distinct v i j he := by
    apply Fin.ext
    rw [← (r.query_spec v i).1, ← (r.query_spec v j).1, he]
  loopless v i he := by
    have h := (r.query_iff v v).mp ⟨i, he⟩
    rw [r.loopless] at h
    exact h.false
  reverse v i := (r.query_iff _ _).mpr (r.symmetric _ _ ((r.query_iff _ _).mp ⟨i, rfl⟩))

theorem oracle_adj (v w : Fin n) :
    r.oracle.graph.Adj v w ↔ r.count v w < r.count v (w.val+1) := r.query_iff v w

end Ranks
end FlatGraphs
