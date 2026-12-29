import Papers.SpectrallyFlatRegularGraphs.Revised.Arithmetic.Scale
import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Counts

/-! ## Prime alphabet -/
noncomputable section
namespace FlatGraphs.OrbitPlane

scoped instance baseFact : Fact base.Prime := ⟨base_prime⟩

end FlatGraphs.OrbitPlane
end

/-! ## The base of the digit system -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Uniform Filter Topology

lemma base_large : 1 < base := base_prime.one_lt
lemma base_pos : 0 < base := base_prime.pos

end FlatGraphs.OrbitPlane
end

/-! ## Ordered products of vector coordinates. Low digit has index zero -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Digit Finset

namespace Words
abbrev Model (h : ℕ) (X : Type*) [AddCommGroup X] [Module (ZMod base) X] :=
  X ≃ₗ[ZMod base] Word base h
variable {h l : ℕ} {X Y : Type*} [AddCommGroup X] [Module (ZMod base) X]
    [AddCommGroup Y] [Module (ZMod base) Y]
    (e : Model h X) (f : Model l Y)

def idWord (h : ℕ) : Model h (Word base h) := LinearEquiv.refl _ _
def get (i : ℕ) := e.symm (digits base h i)
def key (v : X) : ℕ := (encode (e v)).val
def order : Fin (base^h) ≃ X := (decode base h).trans e.symm.toEquiv

lemma get_eq (v : Fin (base^h)) : get e v = order e v := by
  rw [get,digits_fin];rfl

lemma repr (i : ℕ) : e (get e i) = digits base h i := e.apply_symm_apply _
lemma lt (v : X) : key e v < base^h := (encode _).isLt

lemma get_key (v : X) : get e (key e v) = v := by
  rw [key,get_eq]
  exact (order e).apply_symm_apply v

lemma key_injective : Function.Injective (key e) :=
  Function.LeftInverse.injective (get_key e)

lemma key_get {i : ℕ} (hi : i < base^h) : key e (get e i) = i := by
  apply digits_injective (lt e _) hi
  rw [← repr e, get_key]
  exact repr e i

lemma key_mod (i : ℕ) : key e (get e i) = i % base^h := by
  have he : get e (i%base^h) = get e i := by
    unfold get
    have hh := digits_fin (p := base) (a := h) (Rect.within (pow_pos base_pos _) i)
    exact congrArg e.symm (hh.trans (digits_eq i (pow_pos base_pos h)).symm)
  rw [← he,key_get e (Nat.mod_lt _ (pow_pos base_pos _))]

def product : Model (l+h) (X × Y) :=
  ((e.prodCongr f).trans (LinearEquiv.prodComm _ _ _)).trans (splitWords base l h).symm

lemma product_get (z : ℕ) :
    get (product e f) z = (get e (z/base^l),get f z) := by
  refine Prod.ext (e.injective ?_) (f.injective ?_)
  · change e (e.symm (last base l h (digits base (l+h) z))) = _
    rw [LinearEquiv.apply_symm_apply,repr,← window_eq l (le_refl (l+h)) z]
    rfl
  · change f (f.symm (first base l h (digits base (l+h) z))) = _
    rw [LinearEquiv.apply_symm_apply,repr]
    rfl

variable [Fintype X]

include e in
lemma card : Fintype.card X = base^h :=
  (Fintype.card_congr (order e).symm).trans (Fintype.card_fin _)

lemma sum_get (A : X → ℕ) {x : ℕ} (hx : x ≤ base^h) :
    ∑ i ∈ range x, A (get e i) = ∑ v, before x (e v) * A v := by
  have he (v : X) : before x (e v) * A v = if key e v < x then A v else 0 := by
    rw [before,key,ite_mul,one_mul,zero_mul]
  simp only [he,← sum_filter]
  apply sum_bij (fun j _ => get e j)
  · intro j hj
    have hh := mem_range.mp hj
    exact mem_filter.mpr ⟨mem_univ _,by rw [key_get e (hh.trans_le hx)];exact hh⟩
  · intro i hi j hj hg
    have hh := congrArg (key e) hg
    rwa [key_get e ((mem_range.mp hi).trans_le hx),key_get e ((mem_range.mp hj).trans_le hx)] at hh
  · intro v hv
    exact ⟨_,mem_range.mpr (mem_filter.mp hv).2,get_key e v⟩
  · exact fun _ _ => rfl

end Words

end FlatGraphs.OrbitPlane
end

/-! ## Prefix projections in the prescribed most-significant-first order -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Digit

namespace Words
variable {l b a h : ℕ} {X Y : Type*} [AddCommGroup X] [Module (ZMod base) X]
    [AddCommGroup Y] [Module (ZMod base) Y]
    (e : Model h X) (f : Model l Y)

lemma get_mod (i : ℕ) : get e (i % base^h) = get e i := by
  rw [← key_mod e,get_key]

def high (hl : l ≤ b) : Word base b →ₗ[ZMod base] Word base l :=
  window (b-l) (Nat.sub_add_cancel hl).le

lemma high_apply (hl : l ≤ b) (v : Word base b) (i : Fin l) :
    high hl v i = v ⟨b-l+i.val,by omega⟩ := rfl

lemma high_onto (hl : l ≤ b) : Function.Surjective (high hl) := by
  intro u
  let w : Word base b := fun j =>
    if hj : j.val-(b-l)<l then u ⟨_,hj⟩ else 0
  refine ⟨w,?_⟩
  funext i
  rw [high_apply]
  simp only [w,Nat.add_sub_cancel_left,dif_pos i.isLt]

lemma high_digits (hl : l ≤ b) (x : ℕ) :
    high hl (digits base b x) = digits base l (x/base^(b-l)) :=
  window_eq (b-l) (Nat.sub_add_cancel hl).le x

/-- Reverse the order of the field blocks before little-endian packing.
No digit inside an individual field coordinate is reversed. -/
def reverse (a : ℕ) (X : Type*) [AddCommGroup X] [Module (ZMod base) X] :
    (Fin a → X) ≃ₗ[ZMod base] (Fin a → X) where
  toFun v i := v (Fin.revPerm i)
  invFun v i := v (Fin.revPerm.symm i)
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {K : Type*} [Field K] [Algebra (ZMod base) K] (w : Basis base h K)

def leading (hfit : b ≤ a*h) :
    (Fin a → K) →ₗ[ZMod base] Word base b :=
  (high hfit).comp (((reverse a K).trans (pack a w)).toLinearMap)

theorem leading_onto (hfit : b ≤ a*h) : Function.Surjective (leading w hfit) :=
  (high_onto hfit).comp (((reverse a K).trans (pack a w)).surjective)

end Words

end FlatGraphs.OrbitPlane
end
