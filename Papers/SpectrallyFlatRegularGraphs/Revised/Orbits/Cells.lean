import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Representatives
import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Shifts
import Papers.SpectrallyFlatRegularGraphs.Revised.Switching.Reads

/-! ## The real low digit, dummy slots, and the four possible forbidden sums per root -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Digit Rect Reflection

lemma slot_val {n m D : ℕ} (hn : n ≤ m*D) (x : Fin n) :
    D*(slots hn x).1.val + (slots hn x).2.val = x.val := by
  rw [add_comm]
  exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply (x.castLE hn))

namespace Stage
variable (i : Stage) {F : Type*} [Field F] [Algebra (ZMod i.p) F]
    [DecidableEq F] (e : Basis i.p i.a F)

scoped instance DNZ (i : Stage) : NeZero i.D := ⟨by
  have := i.room_fiber.2
  omega⟩

theorem short_fiber : i.D < i.r := by
  have := i.room_fiber.1
  exact lt_of_lt_of_le (show i.D < i.p by omega)
    (Nat.le_self_pow i.pos.ne' _)

def test (x y : ℕ) (t : Fin i.k) :=
  decide (Digit.elt e x + Digit.elt e y = i.value e (x/i.r) (y/i.r) (i.gamma t))

def frontTest (m : ℕ) : First (Fin m) i.D i.k where
  live u j := decide (i.D*u.val+j.val < i.n)
  test u v j l := i.test e (i.D*u.val+j.val) (i.D*v.val+l.val)
  symmetric u v j l := by
    apply exists_congr
    intro t
    unfold test
    rw [add_comm (Digit.elt e _),i.value_comm]

theorem clips (m : ℕ) : Retains (i.frontTest e m) i.n := by
  intro u j
  simp [frontTest,add_comm]

def low (u v : ℕ) (t : Fin i.k) :=
  e (i.value e u v (i.gamma t)) ⟨0,i.pos⟩

theorem tested_digit (x y : ℕ) (t : Fin i.k) (h : i.test e x y t) :
    (↑(x%i.r):ZMod i.p) + ↑(y%i.r) = i.low e (x/i.r) (y/i.r) t := by
  rw [test,decide_eq_true_eq] at h
  have h₀ (z : ℕ) : e (Digit.elt e z) ⟨0,i.pos⟩ = ((z%i.r:ℕ):ZMod i.p) := by
    rw [Digit.elt,Digit.normal,← digits_fin]
    simp [digits,Rect.within,r]
  rw [low,← h,map_add,Pi.add_apply,h₀,h₀]

def forbiddenInput (m : ℕ) : (i.frontTest e m).Digits i.p :=
  First.fromRanks _ i.short_fiber (fun u => i.D*u.val) (i.low e)
    fun _ _ _ _ _ _ _ => i.tested_digit e _ _ _

theorem forbidden (m : ℕ) (u v : Fin m) :
    ((i.frontTest e m).forbidden u v).card ≤ 4*i.k :=
  First.forbidden_card (i.forbiddenInput e m) i.room_fiber.1 u v

theorem correct_test (x y : Fin i.n) :
    (∃ t, i.test e x y t) ↔ i.first e x y = 1 := by
  rw [i.first_one]
  refine ⟨?_,?_⟩
  · rintro ⟨t,ht⟩
    exact ⟨i.gamma t,of_decide_eq_true ht⟩
  · rintro ⟨c,hc⟩
    obtain ⟨t,rfl⟩ := i.gamma.surjective c
    exact ⟨t,decide_eq_true hc⟩

theorem seen {m : ℕ} (hn : i.n ≤ m*i.D) (x y : Fin i.n) :
    (i.frontTest e m).seen (slots hn x).1 (slots hn y).1 (slots hn x).2 (slots hn y).2 ↔
      i.first e x y = 1 := by
  rw [First.seen_iff,and_iff_right (Reflection.retained (i.clips e m) hn x),
    and_iff_right (Reflection.retained (i.clips e m) hn y)]
  simp only [frontTest,slot_val]
  exact i.correct_test e x y

theorem front_eq {m : ℕ} (hn : i.n ≤ m*i.D) : front (i.frontTest e m) hn = i.first e := by
  ext x y
  simp only [front,Matrix.of_apply,i.seen e hn]
  have := (i.first_binary e).bit x y
  split <;> omega

end Stage

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Centered norm of the unshifted orbit table on the actual n ranks -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Digit Finset Rect
open scoped Matrix.Norms.L2Operator

namespace Stage
variable (i : Stage) {F : Type*} [Field F] [Algebra (ZMod i.p) F] [DecidableEq F]
    (e : Basis i.p i.a F)

theorem first_sum (x y : Fin i.n) :
    (i.first e x y : ℝ) =
    ∑ c, if i.Y e x + i.Y e y = i.value e (i.cell x) (i.cell y) c then (1:ℝ) else 0 := by
  rw [i.first_at]
  push_cast
  rw [← Finset.sum_ite_eq (i.shifts e (i.cell x) (i.cell y)) (i.Y e x+i.Y e y)
    (fun _ => (1:ℝ)), shifts, Finset.sum_image (i.distinct e _ _).injOn]

variable [Fintype F]

theorem first_center :
    ‖realBoard (i.first e) - flat ((i.k:ℝ)/i.r)‖ ≤ Real.sqrt i.r := by
  let P := AddMonoidHom.id F
  let b : Fin i.cells → F := 0
  have hj : Function.Injective fun x => (i.cell x,i.Y e x) := by
    intro x y he
    obtain ⟨h,g⟩ := Prod.mk.inj he
    exact i.inject (Prod.ext h ((listEquiv e).injective g))
  have hu := Orbit.crop _ _ P (i.act e) Function.surjective_id hj b
  have hc : Fintype.card F = i.r := Digit.card_eq e
  rw [hc] at hu
  convert hu using 1
  congr 1
  ext x y
  rw [Matrix.sub_apply,realBoard_apply,i.first_sum,flat_apply,Orbit.shifted,
    Matrix.of_apply,i.order,hc]
  simp only [b,Pi.zero_apply,add_zero]
  rfl
end Stage

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Direct two-interval access for the actual orbit truncation -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Digit Finset Rect

namespace Stage
variable (i : Stage) {F : Type*} [Field F] [Algebra (ZMod i.p) F]
    [DecidableEq F] (e : Basis i.p i.a F)

/-- One affine call per multiplier only on the two cut labels. -/
def head₁ := cellHead i.r (fun u v => u*(v*i.k)) (fun _ v => v*i.k)
  (localShifts e.toAddEquiv (i.shifts e))

def boxes₁ := fromHeads i.n (i.head₁ e)

theorem head₁_eq {x y : ℕ} (hx : x ≤ i.n) (hy : y ≤ i.n) :
    i.head₁ e x y = headCount (i.first e) x y := by
  rw [head₁,Digit.field_eq]
  exact (additive_summaries _ _ _ (fun _ _ => by simp) (fun _ _ => by simp)).cellHead_eq
    (i.first_rows e) hx hy

theorem boxes₁_eq (a b x y : ℕ) : i.boxes₁ e a b x y = edges (i.first e) a b x y :=
  fromHeads_eq (fun _ _ => i.head₁_eq e) a b x y

theorem one_cut (u v x y : ℕ) :
    let w := i.a*i.p
    (∑ _c ∈ i.shifts e u v, comparisons i.p i.a x y) ≤ i.k*((w+1)*((w+1)*w)) ∧
    localShifts e.toAddEquiv (i.shifts e) u v x y ≤ i.k*i.r :=
  local_le _ _ _ _ _ (i.width e u v).le

theorem load_one : Fintype.card (Fin i.a × Fin i.L.h) ≤ i.a*i.p :=
  i.L.visits i.a

end Stage

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## First-layer alphabet, rank and head costs on the full closed low range -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Trial Digit Finset Rect
set_option exponentiation.threshold 1024

namespace Stage
variable (i : Stage) {F : Type*} [Field F] [Algebra (ZMod i.p) F]
    [DecidableEq F] (e : Basis i.p i.a F)

lemma p_le : i.p ≤ i.r := Nat.le_self_pow i.pos.ne' _
lemma k_le : i.k ≤ i.p := (Nat.le_of_dvd (by have := i.odd; omega) i.divides).trans
  (Nat.sub_le _ _)

theorem r_fits : Trial.fits (i.N+2) i.r :=
  (((fit_input i.n).le i.valid.lt.le).product (show Trial.fits 2 3 by unfold Trial.fits;decide)).le
    (by rw [mul_comm]; exact i.ok.big)

theorem words (x : Fin i.n) (j : ℕ) (hj : j ≤ i.a) :
    bits (i.packed x) ≤ i.N+2 ∧ bits (i.p^j) ≤ i.N+2 ∧
    bits (i.L.count j) ≤ i.N+2 ∧ bits (i.k*i.r) ≤ i.N+2+(i.N+2) := by
  have hf := i.r_fits.le (Nat.pow_le_pow_right i.prime.pos hj)
  exact ⟨(i.r_fits.le (i.below x).le).bits_le, hf.bits_le,
    (hf.le (i.L.room j).le).bits_le,
    ((i.r_fits.le (i.k_le.trans i.p_le)).product i.r_fits).bits_le⟩

theorem rectangle_bits (a b x y : ℕ) :
    bits (i.boxes₁ e a b x y) ≤ 2*i.N := by
  rw [i.boxes₁_eq,two_mul]
  exact (((fit_input _).product (fit_input _)).le (raw_le (i.first_binary e) a b x y)).bits_le

/-- Count scalar tests and cylinders over the same low range as the search. -/
theorem calls (tz : ThornerZaman) :
    ∃ c : ℕ, ∀ j : Stage,
      let h := (j.N+2)*j.N^c
      Layer.Alphabet.passes j.digitsEquiv j.k ≤ j.N^c+j.N^c*j.N^c ∧
      Fintype.card (Fin j.a × Fin j.L.h) ≤ h ∧
      ∀ (E : Type*) [Field E] [Algebra (ZMod j.p) E] [DecidableEq E]
        (f : Basis j.p j.a E) (u v x y : ℕ), ∑ _s ∈ j.shifts f u v, comparisons j.p j.a x y ≤
          j.N^64*((h+1)*((h+1)*h)) := by
  obtain ⟨c,hc⟩ := polynomial tz
  refine ⟨c,fun j => ?_⟩
  intro h
  have hp := hc j
  have ha := j.exponent_le
  have hh : j.a*j.p ≤ h := Nat.mul_le_mul ha hp
  refine ⟨j.scans.trans (Nat.add_le_add hp (Nat.mul_le_mul hp hp)), j.load_one.trans hh,
    fun E _ _ _ f u v x y => ?_⟩
  apply (j.one_cut f u v x y).1.trans
  exact Nat.mul_le_mul j.toInput.kBound (Nat.mul_le_mul (Nat.add_le_add_right hh 1)
    (Nat.mul_le_mul (Nat.add_le_add_right hh 1) hh))

theorem packet_bound (t : Reflection.Packet i.D i.k) :
    let L := 16*base*(i.N^64+1)
    t.cost ≤ 5 + 4*(1 + 3*L + L^2*i.N^64) := by
  intro L
  have hk := i.toInput.kBound
  have hd : i.D ≤ L := (fiber_bounds i.k).2.le.trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right hk _))
  apply t.cost_le.trans
  gcongr

end Stage

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## §3.3. The scalar orbit matrix and its local reflection data -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Rect
open scoped Matrix.Norms.L2Operator

namespace Stage

/-- No prime-distribution input occurs here. The winning pair is part
of the index, and all field models with the specified coordinates work. -/
theorem firstOrbit (i : Stage) {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod i.p) F] (e : Digit.Basis i.p i.a F) :
    i.k = Fintype.card i.Gamma ∧ Function.Bijective (i.allWords e) ∧
    (∀ x, i.rank e (i.Z e x) (i.Y e x) = x.val) ∧
    Binary (i.first e) ∧
    (∀ x y, i.first e x y = 1 ↔ ∃ c : i.Gamma,
      i.Y e x + i.Y e y = i.scale F c * i.Z e x * i.Z e y) ∧
    ‖realBoard (i.first e) - flat ((i.k:ℝ)/i.r)‖ ≤ Real.sqrt i.r ∧
    (∀ x, i.k*i.M₁ ≤ ∑ y, i.first e x y ∧ ∑ y, i.first e x y ≤ i.k*i.M₁+i.k) ∧
    (∀ (x : Fin i.n) a b, b-a < i.r → edges (i.first e) x (x.val+1) a b ≤ 2*i.k) ∧
    (∀ a b x y, i.boxes₁ e a b x y = edges (i.first e) a b x y) ∧
    ∀ m (hn : i.n ≤ m*i.D),
       Reflection.front (i.frontTest e m) hn = i.first e ∧
       Reflection.Retains (i.frontTest e m) i.n ∧
       ∀ u v, ((i.frontTest e m).forbidden u v).card ≤ 4*i.k := by
  refine ⟨i.order.symm,i.bijective e,i.correct_rank e,i.first_binary e,?_,i.first_center e,
    i.first_degree e,fun x _ _ h => i.first_short e x h,i.boxes₁_eq e,
    fun m hn => ⟨i.front_eq e hn,i.clips e m,i.forbidden e m⟩⟩
  intro x y
  simp only [i.first_one e,i.equation e]

end Stage

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Before truncating (3.4), the complete ordered frame and its first n positions -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Digit Finset Rect
open scoped Matrix.Norms.L2Operator

namespace Stage
variable (i : Stage) {F : Type*} [Field F] [Algebra (ZMod i.p) F]
    (e : Basis i.p i.a F)

abbrev Frame (F : Type*) := Fin (i.L.count i.a) × F
def frameIndex (x : Fin i.n) : i.Frame F := (Fin.castLE i.space (i.cell x),i.Y e x)
def frameRank (z : i.Frame F) := z.1.val*i.r+((listEquiv e).symm z.2).val

theorem frame_rank (x : Fin i.n) : i.frameRank e (i.frameIndex e x) = x.val := by
  simp only [frameIndex,frameRank,Fin.val_castLE,Y,Equiv.symm_apply_apply]
  exact i.rank_decomp x

theorem frame_injective : Function.Injective (i.frameIndex e) := by
  intro x y h
  exact Fin.ext ((i.frame_rank e x).symm.trans (by rw [h,i.frame_rank]))

def baseWord (u : Fin (i.L.count i.a)) := i.letters.actual e u.val

def lineValue (u v : Fin (i.L.count i.a)) (c : i.Gamma) :=
  i.scale F c * (i.baseWord e u * i.baseWord e v)

theorem line_inj (u v : Fin (i.L.count i.a)) : Function.Injective (i.lineValue e u v) := by
  have hu := i.letters.actual_ne_zero e u.isLt
  have hv := i.letters.actual_ne_zero e v.isLt
  intro c d h
  exact i.letters.scalar_faithful (K:=F) (mul_right_cancel₀ (mul_ne_zero hu hv)
    h)

variable [DecidableEq F]

def frame : Matrix (i.Frame F) (i.Frame F) ℝ :=
  Matrix.of fun x y => ∑ c, if x.2+y.2 = i.lineValue e x.1 y.1 c then 1 else 0

theorem frame_binary (x y : i.Frame F) :
    i.frame e x y = if x.2+y.2 ∈ univ.image (i.lineValue e x.1 y.1) then 1 else 0 := by
  rw [frame,Matrix.of_apply,← Finset.sum_ite_eq (univ.image (i.lineValue e x.1 y.1))
    (x.2+y.2) (fun _ => (1:ℝ)),Finset.sum_image (i.line_inj e _ _).injOn]

theorem first_prefix :
    realBoard (i.first e) = (i.frame e).submatrix (i.frameIndex e) (i.frameIndex e) := by
  ext x y
  rw [realBoard_apply,i.first_sum,Matrix.submatrix_apply,frame,Matrix.of_apply]
  simp only [frameIndex,Fin.val_castLE,lineValue,baseWord,value,rep_ok i e (i.cell x).isLt,
    rep_ok i e (i.cell y).isLt]
  rfl

variable [Fintype F]

theorem frame_block (x : i.Frame F) (u : Fin (i.L.count i.a)) :
    (∑ y : F, i.frame e x (u,y)) = i.k := by
  simp only [frame,Matrix.of_apply]
  rw [sum_comm]
  conv_rhs => rw [← i.order]
  simp [← eq_sub_iff_add_eq']

theorem frame_center :
    ‖i.frame e - flat ((i.k:ℝ)/i.r)‖ ≤ Real.sqrt i.r := by
  have hg : Function.Injective (Orbit.act (i.scale F) (i.baseWord e)) :=
    i.letters.act_injective e le_rfl
  have h := Orbit.seed_bound _ _ (AddMonoidHom.id F) hg Function.surjective_id
  have hn : Fintype.card F = i.r := Digit.card_eq e
  rw [hn] at h
  have he : i.frame e - flat ((i.k:ℝ)/i.r) =
      Orbit.raw (i.scale F) (i.baseWord e) (AddMonoidHom.id F) := by
    ext x y
    rw [Matrix.sub_apply,flat_apply,Orbit.raw,Matrix.of_apply,i.order,hn]
    rfl
  rw [he]; exact h

end Stage

end FlatGraphs.OrbitPlane.Cayley
end
