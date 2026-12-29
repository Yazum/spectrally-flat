import Papers.SpectrallyFlatRegularGraphs.Revised.Switching.First
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Tiles

/-! ## The least reflection avoiding every retained first edge -/
noncomputable section
namespace FlatGraphs.Reflection
open Finset

variable {F : Type*} {D k : ℕ} [NeZero D]

def reflect (s : Fin D) : Equiv.Perm (Fin D) where
  toFun j := s-j
  invFun j := s-j
  left_inv _ := sub_sub_cancel _ _
  right_inv _ := sub_sub_cancel _ _

theorem reflect_iff (s i j : Fin D) : reflect s i = j ↔ i+j = s := by
  change s-i = j ↔ _
  rw [sub_eq_iff_eq_add,add_comm j,eq_comm]

namespace First
variable (H : First F D k)

def Good : Prop := ∀ a b, (H.forbidden a b).card < D

theorem good_of_digits {p : ℕ} (L : H.Digits p) (hp : 2*D < p) (hd : 4*k < D) : H.Good :=
  fun a b => (forbidden_card L hp a b).trans_lt hd

def eligible (a b : F) := univ \ H.forbidden a b

omit [NeZero D] in
lemma some_eligible (h : H.Good) (a b : F) : (H.eligible a b).Nonempty := by
  rw [← card_pos,eligible,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  exact Nat.sub_pos_of_lt (h a b)

def choice (a b : F) : Fin D :=
  if h : (H.eligible a b).Nonempty then (H.eligible a b).min' h else 0

lemma chosen (h : H.Good) (a b : F) : H.choice a b ∉ H.forbidden a b := by
  rw [choice,dif_pos (H.some_eligible h a b)]
  exact (mem_sdiff.mp (min'_mem _ _)).2

theorem mirror (a b : F) : H.choice a b = H.choice b a := by
  have h : H.eligible a b = H.eligible b a := by rw [eligible,eligible,same_forbidden]
  simp only [choice,h]

theorem avoids (h : H.Good) (a b : F) (i j : Fin D) (he : H.seen a b i j) :
    reflect (H.choice a b) i ≠ j := by
  intro hx
  exact H.chosen h a b ((H.mem_forbidden a b _).mpr ⟨i,j,he,(reflect_iff _ _ _).mp hx⟩)

end First

end FlatGraphs.Reflection
end

/-! ## Switch only a witnessed matching. Decide on full fibers before clipping -/
noncomputable section
namespace FlatGraphs.Reflection
open Finset

/-- One full bijection per enabled pair. The identity has already been
removed. Disabled pairs contribute no edges, irrespective of the bijection. -/
structure Layer (F : Type*) (D : ℕ) where
  onPair : F → F → Bool
  off : ∀ a, onPair a a = false
  symm : ∀ a b, onPair a b = onPair b a
  next : F → F → Equiv.Perm (Fin D)
  inverse : ∀ a b, onPair a b → (next a b).symm = next b a

namespace Layer

variable {F : Type*} {D k : ℕ} (M : Layer F D) (H : First F D k)

def old (a b : F) (i j : Fin D) : Bool :=
  M.onPair a b && decide (M.next a b i = j)

lemma old_iff (a b : F) (i j : Fin D) : M.old a b i j ↔ M.onPair a b ∧ M.next a b i = j := by
  simp [old]

lemma old_swap (a b : F) (i j : Fin D) : M.old a b i j = M.old b a j i := by
  apply Bool.eq_iff_iff.mpr
  rw [old_iff,old_iff,← M.symm a b]
  apply and_congr_right
  intro ha
  rw [← M.inverse a b ha,Equiv.symm_apply_eq,eq_comm]

def realEdge (a b : F) (i j : Fin D) : Bool :=
  H.live a i && H.live b j && M.old a b i j

lemma real_iff (a b : F) (i j : Fin D) :
    M.realEdge H a b i j ↔ H.live a i ∧ H.live b j ∧ M.onPair a b ∧ M.next a b i = j := by
  simp only [realEdge,Bool.and_eq_true,old_iff,and_assoc]

lemma real_swap (a b : F) (i j : Fin D) :
    M.realEdge H a b i j = M.realEdge H b a j i := by
  rw [realEdge,realEdge,M.old_swap,Bool.and_comm (H.live a i)]

@[simp] lemma no_self (a : F) (i j : Fin D) : M.realEdge H a a i j = false := by
  simp [realEdge,old,M.off]

def conflict (a b : F) (i j : Fin D) : Bool := H.seen a b i j && M.old a b i j

theorem conflict_iff (a b : F) (i j : Fin D) :
    M.conflict H a b i j ↔ H.seen a b i j ∧ M.realEdge H a b i j := by
  simp only [conflict,Bool.and_eq_true,realEdge]
  rw [H.seen_iff]
  tauto

def triggered (a b : F) : Bool :=
  (List.finRange D).any fun i => M.conflict H a b i (M.next a b i)

theorem triggered_iff (a b : F) :
    M.triggered H a b ↔ ∃ i j, M.conflict H a b i j := by
  simp only [triggered,List.any_eq_true,List.mem_finRange,true_and]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i,_,hi⟩
  · rintro ⟨i,j,h⟩
    have hj := ((M.real_iff H a b i j).mp ((M.conflict_iff H a b i j).mp h).2).2.2.2
    exact ⟨i,by rwa [hj]⟩

theorem triggered_symm (a b : F) : M.triggered H a b = M.triggered H b a := by
  apply Bool.eq_iff_iff.mpr
  rw [triggered_iff,triggered_iff]
  constructor <;> rintro ⟨i,j,h⟩ <;> refine ⟨j,i,?_⟩ <;>
    rwa [conflict,H.seen_swap,M.old_swap]

variable [NeZero D]

def switched : Layer F D where
  onPair := M.onPair
  off := M.off
  symm := M.symm
  next a b := if M.triggered H a b then reflect (H.choice a b) else M.next a b
  inverse a b hab := by
    rw [M.triggered_symm H a b,H.mirror a b]
    split
    · rfl
    exact M.inverse a b hab

lemma same_links (a b : F) : (M.switched H).onPair a b = M.onPair a b := rfl

theorem untouched {a b : F} (h : M.triggered H a b = false) :
    (M.switched H).next a b = M.next a b := by simp [switched,h]

theorem reflected {a b : F} (h : M.triggered H a b) (i j : Fin D) :
    (M.switched H).next a b i = j ↔ i+j = H.choice a b := by
  simp only [switched,h,if_true,reflect_iff]

/-- Avoidance holds against every actual first edge, not just the witness. -/
theorem no_repeat (hg : H.Good) {a b : F} {i j : Fin D} (h : H.seen a b i j) :
    (M.switched H).realEdge H a b i j = false := by
  by_contra! hc
  have hx := ((M.switched H).real_iff H a b i j).mp (by simpa using hc)
  by_cases ht : M.triggered H a b
  · exact H.avoids hg a b i j h ((reflect_iff _ _ _).mpr ((M.reflected H ht i j).mp hx.2.2.2))
  · have he : M.triggered H a b = false := by simpa using ht
    rw [M.untouched H he] at hx
    exact ht ((M.triggered_iff H a b).mpr ⟨i,j,(M.conflict_iff H a b i j).mpr
      ⟨h,(M.real_iff H a b i j).mpr hx⟩⟩)

end Layer

end FlatGraphs.Reflection
end

/-! ## Complete matching counts and the unique pair of partial fibers -/
noncomputable section
namespace FlatGraphs.Reflection
open Rect Finset

variable {F : Type*} {D k m : ℕ}

def inspect (π : Equiv.Perm (Fin D)) (x y : ℕ) :=
  ∑ i : Fin D, if i.val < x ∧ (π i).val < y then 1 else 0

namespace Layer
variable (M : Layer F D)

def panel (a b : F) : Board D :=
  Matrix.of fun i j => if M.old a b i j then 1 else 0

def localHead (a b : F) (x y : ℕ) : ℕ := headCount (M.panel a b) x y

theorem panel_swap (a b : F) : (M.panel a b).transpose = M.panel b a := by
  ext i j
  rw [Matrix.transpose_apply,panel,panel,Matrix.of_apply,Matrix.of_apply,M.old_swap]

theorem local_swap (a b : F) (x y : ℕ) : M.localHead a b x y = M.localHead b a y x := by
  rw [localHead,localHead,headCount,headCount,← M.panel_swap a b,Rect.transpose]

theorem inspect_eq (a b : F) (x y : ℕ) :
    M.localHead a b x y = if M.onPair a b then inspect (M.next a b) x y else 0 := by
  by_cases h : M.onPair a b
  · rw [localHead,headCount,edges,if_pos h,inspect]
    simp only [panel,Matrix.of_apply,M.old_iff,h,true_and,sum_ite_eq,mem_slice,Nat.zero_le]
    rw [slice,sum_filter]
    exact sum_congr rfl fun i _ => by simp [ite_and]
  · simp [localHead,headCount,edges,panel,old_iff,h]

lemma full_right (a b : F) {x y : ℕ} (h : D ≤ y) :
    M.localHead a b x y = if M.onPair a b then (slice D 0 x).card else 0 := by
  rw [M.inspect_eq]
  congr 1
  have hl (i : Fin D) : (M.next a b i).val < y := (M.next a b i).isLt.trans_le h
  simp only [inspect,hl,and_true,slice,Nat.zero_le,true_and,← sum_filter,sum_const,
    smul_eq_mul,mul_one]

variable [NeZero D] (H : First F D k)

theorem fixed (a b : F) {x y : ℕ} (h : x = 0 ∨ D ≤ x ∨ y = 0 ∨ D ≤ y) :
    (M.switched H).localHead a b x y = M.localHead a b x y := by
  rcases h with rfl|h|rfl|h
  · simp [localHead,headCount,edges]
  · rw [local_swap,local_swap M,full_right _ _ _ h,full_right M _ _ h,same_links]
  · simp [localHead,headCount,edges]
  · rw [full_right _ _ _ h,full_right M _ _ h,same_links]

end Layer

section Prefixes

variable (M : Layer (Fin m) D)

def panelHead (x y : ℕ) (a b : Fin m) :=
  M.localHead a b (x-D*a.val) (y-D*b.val)

theorem panels (x y : ℕ) :
    headCount (tiled M.panel) x y = ∑ a, ∑ b, panelHead M x y a b := by
  have h := tile_count (A := M.panel) (C := fun i j => edges (M.panel i j))
    (fun _ _ _ _ _ _ => rfl) 0 x 0 y
  simpa only [headCount,tileCount,Nat.zero_sub,panelHead,Layer.localHead] using h.symm

variable [NeZero D] (H : First (Fin m) D k)

lemma cut_address {x : ℕ} {a : Fin m} (h : a.val ≠ x/D) :
    x-D*a.val = 0 ∨ D ≤ x-D*a.val := by
  rcases lt_or_gt_of_ne h with h|h
  · have hl := (Nat.le_div_iff_mul_le (NeZero.pos D)).mp (show a.val+1 ≤ x/D from h)
    rw [mul_comm,Nat.mul_succ] at hl
    omega
  · have hu := (Nat.div_lt_iff_lt_mul (NeZero.pos D)).mp h
    rw [mul_comm] at hu
    omega

theorem unaffected {a b : Fin m} {x y : ℕ} (h : a.val ≠ x/D ∨ b.val ≠ y/D) :
    panelHead (M.switched H) x y a b = panelHead M x y a b := by
  apply M.fixed H
  rcases h with h|h
  · rcases cut_address h with ht|ht
    · exact Or.inl ht
    · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr (cut_address h))

end Prefixes

end FlatGraphs.Reflection
end
