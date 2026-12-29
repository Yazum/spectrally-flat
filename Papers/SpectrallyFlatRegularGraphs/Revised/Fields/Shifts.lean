import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Translations
import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Coordinates

/-! ## Counting a matching without iterating over the field -/
namespace FlatGraphs.Digit
open Finset Rect

variable {p a : ℕ} [NeZero p]

def fits (z : Option (ZMod p)) (x : ZMod p) : ℕ :=
  if z = none ∨ z = some x then 1 else 0

omit [NeZero p] in
theorem constraint (c : Cylinder p a) (v : Word p a) :
    (∏ i, fits (c i) (v i)) = if Accept c v then 1 else 0 := by
  simp only [fits,Fintype.prod_ite_zero,prod_const_one,Accept]
  split_ifs <;> rfl

def twoCyl (t : Word p a) (c d : Cylinder p a) :=
  ∏ i, ∑ x : ZMod p, fits (c i) x * fits (d i) (t i - x)

theorem twoCyl_eq (t : Word p a) (c d : Cylinder p a) :
    twoCyl t c d = ∑ v : Word p a,
      (if Accept c v then 1 else 0) * (if Accept d (t-v) then 1 else 0) := by
  have h := Fintype.prod_sum (κ := fun _ : Fin a => ZMod p)
    (fun i x => fits (c i) x * fits (d i) (t i - x))
  refine h.trans ?_
  apply sum_congr rfl
  intro v _
  rw [prod_mul_distrib,constraint,← constraint d (t-v)]
  rfl

def fast (t : Word p a) (b d : ℕ) :=
  ∑ c ∈ parts p a b, ∑ e ∈ parts p a d, twoCyl t (cyl b c) (cyl d e)

theorem fast_as_sum (t : Word p a) (b d : ℕ) :
    fast t b d = ∑ v : Word p a,
      (if (encode v).val < b then 1 else 0) * (if (encode (t-v)).val < d then 1 else 0) := by
  unfold fast
  simp_rw [twoCyl_eq]
  simp_rw [sum_comm (s := parts p a d) (t := univ)]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  simp_rw [← mul_sum,cover,← sum_mul,cover]

theorem fast_eq (t : Word p a) (b d : ℕ) :
    fast t b d = oneShift (decode p a) t b d := by
  rw [fast_as_sum,← Equiv.sum_comp (decode p a)]
  simp only [encode,Equiv.symm_apply_apply,oneShift,slice,filter_filter]
  rw [← Nat.cast_id (filter _ _).card,← sum_boole]
  apply sum_congr rfl
  intro i _
  simp only [zero_le,true_and]
  split_ifs <;> simp_all

end FlatGraphs.Digit

/-! ## Reading a list of additive shifts in prime-field coordinates -/
noncomputable section
namespace FlatGraphs.Digit
open Rect Finset
variable {p a : ℕ} [NeZero p] {G : Type*} [AddCommGroup G]
    (e : Fin (p^a) ≃ G) (b : G ≃+ Word p a)

theorem via_coordinates (h : ∀ i, b (e i) = decode p a i)
    (t : G) (x y : ℕ) : fast (b t) x y = oneShift e t x y := by
  have hh (i) : (decode p a).symm (b t - decode p a i) = e.symm (t - e i) := by
    apply (decode p a).injective
    rw [Equiv.apply_symm_apply,← h (e.symm _),Equiv.apply_symm_apply,map_sub,h]
  simp only [fast_eq,oneShift,hh]

def localShifts (S : ℕ → ℕ → Finset G) (i j x y : ℕ) :=
  ∑ t ∈ S i j, fast (b t) x y

theorem local_eq (h : ∀ i, b (e i) = decode p a i)
    (S : ℕ → ℕ → Finset G) : localShifts b S = pairShift e S := by
  funext i j x y
  simp only [localShifts,pairShift,via_coordinates e b h]

theorem field_eq {p a : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
    (f : Basis p a K) (S : ℕ → ℕ → Finset K) :
    localShifts f.toAddEquiv S = pairShift (listEquiv f) S :=
  local_eq _ _ (normal f) S

def comparisons (p a : ℕ) [NeZero p] (x y : ℕ) :=
  ∑ _i ∈ parts p a x, ∑ _j ∈ parts p a y, ∑ _z : Fin a, Fintype.card (ZMod p)

theorem comparisons_le (x y : ℕ) :
    comparisons p a x y ≤ (a*p+1)*((a*p+1)*(a*p)) := by
  simp only [comparisons,ZMod.card,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact Nat.mul_le_mul (size _ _ _) (Nat.mul_le_mul_right _ (size _ _ _))

theorem fast_le (t : Word p a) (x y : ℕ) : fast t x y ≤ p^a := by
  rw [fast_eq,oneShift]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem local_le {w : ℕ} {S : ℕ → ℕ → Finset G} (i j x y : ℕ) (h : (S i j).card ≤ w) :
    (∑ _t ∈ S i j, comparisons p a x y) ≤ w*((a*p+1)*((a*p+1)*(a*p))) ∧
    localShifts b S i j x y ≤ w*p^a := by
  rw [sum_const,smul_eq_mul]
  refine ⟨Nat.mul_le_mul h (comparisons_le _ _),?_⟩
  exact (sum_le_card_nsmul _ _ _ (fun t _ => fast_le (b t) x y)).trans (Nat.mul_le_mul_right _ h)

end FlatGraphs.Digit
end
