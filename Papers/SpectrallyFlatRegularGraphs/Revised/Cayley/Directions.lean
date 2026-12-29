import Papers.SpectrallyFlatRegularGraphs.Revised.Operators.Lines
import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Translations

/-! ## §3.4. Five coordinates and the exact complete-line character sum -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Finset Polynomial

namespace Curve
variable {K : Type*} [Field K]

def powers (v : K × K) (j : Fin 5) := v.2 * v.1 ^ j.val

variable [DecidableEq K] [Fintype K]
    {θ : AddChar K ℂ} (d : Fin 5 → K)

omit [Fintype K] in
lemma exceptional (hd : d ≠ 0) (A : Finset K) :
    (A.filter fun z => (ofFn 5 d).eval z = 0).card ≤ 4 := by
  let T := A.filter fun z => (ofFn 5 d).eval z = 0
  by_contra! hn
  have hz : ofFn 5 d = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun z : T => z.val) Subtype.val_injective (fun z => (mem_filter.mp z.property).2)
    (by rw [Fintype.card_coe];exact (ofFn_natDegree_lt (by decide : 0 < 5) d).trans_le hn)
  exact hd (injective_ofFn _ (hz.trans (ofFn_zero _).symm))

theorem whole (ht : θ ≠ 0) (A : Finset K) :
    ∑ z ∈ A, ∑ s ∈ univ.erase (0:K), θ ((ofFn 5 d).eval z * s) =
    ((A.filter fun z => (ofFn 5 d).eval z = 0).card:ℂ) * Fintype.card K - A.card := by
  simp only [Phase.complete ht,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem whole_bound (ht : θ ≠ 0) (hd : d ≠ 0) (A : Finset K) :
    ‖∑ z ∈ A, ∑ s ∈ univ.erase (0:K), θ ((ofFn 5 d).eval z * s)‖ ≤
      5*(Fintype.card K:ℝ) := by
  rw [whole d ht]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_natCast]
  have h : (↑((A.filter fun z => (ofFn 5 d).eval z = 0).card):ℝ) ≤ 4 :=
    by exact_mod_cast exceptional d hd A
  have ha : (A.card:ℝ) ≤ Fintype.card K := by exact_mod_cast card_le_univ A
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (Fintype.card K))]

variable {Y : Type*} [AddCommGroup Y]

theorem direction_sum (π : (Fin 5 → K) →+ Y) (hπ : Function.Surjective π)
    {χ : AddChar Y ℂ} (hχ : χ ≠ 0) (A : Finset K) :
    ‖∑ v ∈ A ×ˢ (univ.erase (0:K)), χ (π (powers v))‖ ≤ 5*(Fintype.card K:ℝ) := by
  obtain ⟨ψ,hψ⟩ := Layer.character K
  obtain ⟨c,hc,h⟩ := Phase.pull π hπ hχ hψ
  have he (z s : K) : χ (π (powers (z,s))) = ψ ((ofFn 5 c).eval z * s) := by
    rw [h,Layer.eval_list,sum_mul]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [powers]
    ring
  rw [sum_product]
  simp_rw [he]
  exact whole_bound c hψ hc A

end Curve

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## §3.4. Keeping the two leading field coordinates in both projections -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Digit Words Finset

namespace Curve
variable {K : Type*} [Field K] [Algebra (ZMod base) K] {m l j : ℕ}
  (w : Basis base m K)

/-- The first two coordinates in order, then an initial segment of the last three. -/
def project (h : l ≤ 3*m) : (Fin 5 → K) →+ Label K (Word base l) where
  toFun v := ((v 0,v 1),leading w h (fun i => v i.succ.succ))
  map_zero' := Prod.ext rfl (map_zero (leading w h))
  map_add' v z := by
    refine Prod.ext rfl ?_
    exact map_add (leading w h) (fun i => v i.succ.succ) (fun i => z i.succ.succ)

theorem onto (h : l ≤ 3*m) : Function.Surjective (project w h) := by
  rintro ⟨⟨x,y⟩,z⟩
  obtain ⟨v,rfl⟩ := leading_onto w h z
  let u : Fin 5 → K := Fin.cons x (Fin.cons y v)
  have hu : (fun i : Fin 3 => u i.succ.succ) = v := by funext i; simp [u]
  refine ⟨u,Prod.ext ?_ ?_⟩
  · change (u 0,u 1) = (x,y)
    change (u 0,u (Fin.succ (0 : Fin 4))) = (x,y)
    simp [u]
  · exact congrArg (leading w h) hu

def shift (h : l ≤ 3*m) (v : K × K) := project w h (powers v)
lemma front (h : l ≤ 3*m) (v : K × K) : (shift w h v).1 = (v.2,v.2*v.1) := by
  rw [shift,project]
  simp [powers]

def unpack (h : l ≤ 3*m) (v : K × K) := (shift w h v).2

lemma odd (h : l ≤ 3*m) (z c : K) : shift w h (z,-c) = -shift w h (z,c) := by
  have he : powers (z,-c) = -powers (z,c) := by funext i; exact neg_mul _ _
  rw [shift,shift,he,map_neg]

lemma compose {b : ℕ} (hb : l ≤ b) (hj : j ≤ l) (x : Word base b) :
    high hj (high hb x) = high (hj.trans hb) x := by
  funext i
  rw [high_apply,high_apply,high_apply]
  exact congrArg x (Fin.ext (by dsimp;omega))

lemma restrict (h : l ≤ 3*m) (hj : j ≤ l) (v : K × K) :
    high hj (unpack w h v) = unpack w (hj.trans h) v := by
  exact compose h hj (pack 3 w (Words.reverse 3 K (fun i => powers v i.succ.succ)))

variable [DecidableEq K] [Fintype K]
def slopes (w : Basis base m K) (a : ℕ) := univ.filter fun z => key w z < a
def list (a : ℕ) := slopes w a ×ˢ (univ.erase (0:K))
def set (h : l ≤ 3*m) (a : ℕ) := (list w a).image (shift w h)

lemma mem_list {a : ℕ} {v : K × K} :
    v ∈ list w a ↔ key w v.1 < a ∧ v.2 ≠ 0 := by simp [list,slopes]

lemma list_unique (h : l ≤ 3*m) (a : ℕ) : Set.InjOn (shift w h) ↑(list w a) := by
  intro v hv u _ he
  have hg := congrArg Prod.fst he
  rw [front,front,Prod.mk.injEq] at hg
  exact Prod.ext (mul_left_cancel₀ (((mem_list w).mp hv).2)
    (hg.2.trans (by rw [hg.1]))) hg.1

omit [DecidableEq K] in
lemma card_slopes {a : ℕ} (ha : a ≤ base^m) : (slopes w a).card = a := by
  refine Eq.trans ?_ (card_range a)
  apply card_bij (fun x _ => key w x)
  · exact fun _ h => mem_range.mpr (mem_filter.mp h).2
  · exact fun _ _ _ _ h => key_injective w h
  · intro i hi
    have hl := mem_range.mp hi
    exact ⟨get w i,mem_filter.mpr ⟨mem_univ _,by rwa [key_get w (hl.trans_le ha)]⟩,
      key_get w (hl.trans_le ha)⟩

theorem size (h : l ≤ 3*m) {a : ℕ} (ha : a ≤ base^m) :
    (set w h a).card = a*(base^m-1) := by
  rw [set,card_image_of_injOn (list_unique w h a),list,card_product,
    card_slopes w ha,card_erase_of_mem (mem_univ _),card_univ,Digit.card_eq w]

theorem sum_bound (h : l ≤ 3*m) (a : ℕ)
    (χ : AddChar (Label K (Word base l)) ℂ) (hχ : χ ≠ 0) :
    ‖∑ v ∈ set w h a, χ v‖ ≤ 5*((base^m:ℕ):ℝ) := by
  rw [set,sum_image (list_unique w h a),← Digit.card_eq w]
  exact direction_sum _ (onto w h) hχ _

end Curve

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## §3.4. Recovering the unique translation by one division -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Digit Words Finset

namespace Curve
variable {m j l : ℕ} {K : Type*} [Field K] [Algebra (ZMod base) K]
    [DecidableEq K] (w : Basis base m K) (h : l ≤ 3*m) (a : ℕ)

def jump (u : K × K) : Option (Word base l) :=
  if u.1 = 0 then none else if key w (u.2/u.1) < a then some (unpack w h (u.2/u.1,u.1))
  else none

lemma jump_iff (u : K × K) (t : Word base l) :
    jump w h a u = some t ↔ u.1 ≠ 0 ∧ key w (u.2/u.1) < a ∧
       unpack w h (u.2/u.1,u.1) = t := by unfold jump;split_ifs <;> simp_all

lemma jump_reverse {u : K × K} {t : Word base l} (hu : jump w h a u = some t) :
    jump w h a (-u) = some (-t) := by
  rw [jump_iff] at hu ⊢
  simp only [Prod.fst_neg,Prod.snd_neg,neg_ne_zero,neg_div_neg_eq]
  refine ⟨hu.1,hu.2.1,?_⟩
  rw [← hu.2.2,unpack,unpack,odd]
  rfl

theorem jump_high (hj : j ≤ l) (u : K × K) :
    jump w (hj.trans h) a u = (jump w h a u).map (high hj) := by
  unfold jump
  split
  · rfl
  split
  · rw [Option.map_some,restrict]
  · rfl

variable [Fintype K]

lemma contains (u : K × K) (t : Word base l) :
    (u,t) ∈ set w h a ↔ jump w h a u = some t := by
  rw [set,mem_image,jump_iff]
  constructor
  · rintro ⟨⟨z,c⟩,hc,he⟩
    obtain ⟨hk,hc⟩ := (mem_list w).mp hc
    change key w z < a at hk
    change c ≠ 0 at hc
    have hu : (c,c*z) = u := (front w h (z,c)).symm.trans (congrArg Prod.fst he)
    rw [← hu]
    simp only [mul_div_cancel_left₀ _ hc]
    exact ⟨hc,hk,congrArg Prod.snd he⟩
  · rintro ⟨hu,hk,he⟩
    exact ⟨(u.2/u.1,u.1),(mem_list w).mpr ⟨hk,hu⟩,
      Prod.ext (by rw [front,mul_div_cancel₀ _ hu]) he⟩

lemma minus_iff (x y : Label K (Word base l)) :
    y - x ∈ set w h a ↔ jump w h a (x.1-y.1) = some (x.2-y.2) := by
  rw [show y-x = (y.1-x.1,y.2-x.2) from rfl, contains]
  constructor <;> intro he <;> simpa only [neg_sub] using jump_reverse w h a he

lemma zero_out : (0 : Label K (Word base l)) ∉ set w h a := by
  change ((0,0),0) ∉ _
  rw [contains]
  simp [jump]

end Curve

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Reading one cut pair of first-coordinate blocks by a pencil of translates -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Digit Words Finset

namespace Curve
variable {m l : ℕ} {K : Type*} [Field K] [Algebra (ZMod base) K]
    [DecidableEq K] (w : Basis base m K) (a : ℕ) (c u v : K)

def hit : ℕ := if c = 0 then 0 else if key w ((u-v)/c) < a then 1 else 0

lemma hit_reverse : hit w a (-c) v u = hit w a c u v := by
  simp [hit,show (v-u)/ -c = (u-v)/c by rw [div_neg,← neg_div,neg_sub]]

lemma active (hl : l ≤ 3*m) :
    (if (jump w hl a (c,u-v)).isSome then 1 else 0 : ℕ) = hit w a c u v := by
  simp only [jump,hit]
  split_ifs <;> simp_all

lemma hits (hc : c ≠ 0) (ha : a ≤ base^m) :
    hit w a c u v = ∑ t ∈ range a, if u-v = c*get w t then 1 else 0 := by
  have e (t : ℕ) (ht : t ∈ range a) :
      u-v = c*get w t ↔ key w ((u-v)/c) = t := by
    rw [mul_comm c,← div_eq_iff hc]
    exact ⟨fun h => by rw [h,key_get _ ((mem_range.mp ht).trans_le ha)],
      fun h => by rw [← h,get_key]⟩
  rw [hit,if_neg hc]
  apply Eq.trans _ (sum_congr (s₁ := range a) rfl
    (f := fun t => if key w ((u-v)/c) = t then 1 else (0:ℕ))
    (fun t ht => if_congr (e t ht).symm rfl rfl))
  simp

def stretch : K →ₗ[ZMod base] K where
  toFun z := c*z
  map_add' := mul_add c
  map_smul' := fun r z => mul_smul_comm r c z

def read (x y : ℕ) :=
  if c = 0 then 0 else pencil w w (stretch c) 0 x y a

variable [Fintype K]

theorem degree (ha : a ≤ base^m) :
    ∑ v, hit w a c u v = if c = 0 then 0 else a := by
  by_cases hc : c = 0
  · simp [hit,hc]
  simp_rw [hits w a c u _ hc ha]
  rw [sum_comm,if_neg hc]
  have hr (v t : K) : u-v = t ↔ v = u-t := by
    rw [sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm t v,eq_comm]
  simp [hr]

theorem read_eq (ha : a ≤ base^m) {x y : ℕ} (hx : x ≤ base^m) (hy : y ≤ base^m) :
    read w a c x y = ∑ i ∈ range x, ∑ j ∈ range y, hit w a c (get w i) (get w j) := by
  by_cases hc : c = 0
  · simp [read,hit,hc]
  rw [read,if_neg hc,pencil_eq _ _ _ _ _ _ ha]
  simp_rw [zero_add,pair_sum w _ hx hy,hits w a c _ _ hc ha]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end Curve

end FlatGraphs.OrbitPlane.Cayley
end
