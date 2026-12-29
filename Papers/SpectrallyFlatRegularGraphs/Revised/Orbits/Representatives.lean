import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Tests
import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Leaders
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Translations

/-! ## First orbit alphabet and deterministic subgroup roster -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Finset Layer

namespace Stage

scoped instance primeFact (i : Stage) : Fact i.p.Prime := ⟨i.prime⟩
scoped instance kNZ (i : Stage) : NeZero i.k := ⟨Nat.ne_zero_of_lt i.toInput.kPos⟩
scoped instance nNZ (i : Stage) : NeZero i.n := ⟨i.toInput.nPos.ne'⟩

variable (i : Stage)
abbrev Gamma := rootsOfUnity i.k (ZMod i.p)
abbrev letters := Alphabet.prime i.p i.k
abbrev L := i.letters.leaders
abbrev cells := ceilQuot i.n i.r
abbrev digitsEquiv := (ZMod.finEquiv i.p).toEquiv
abbrev tested := Alphabet.marks i.digitsEquiv i.k

theorem order : Fintype.card i.Gamma = i.k :=
  Alphabet.order _ _ (by rw [ZMod.card]; exact i.divides)

theorem full : i.L.count i.a * i.k + 1 = i.r := by
  have h := i.letters.full_size i.a
  rw [i.order] at h
  exact h

theorem space : i.cells ≤ i.L.count i.a := by
  apply i.ok.capacity.trans
  change (i.r-1) / i.k ≤ _
  rw [← i.full,Nat.add_sub_cancel,Nat.mul_div_cancel _ i.toInput.kPos]

/-- Scanning the small multiplication table actually returns the required leaders. -/
theorem retained : Alphabet.retained i.digitsEquiv i.k = i.letters.good :=
  Alphabet.retained_eq i.digitsEquiv _ _

theorem scans : Alphabet.passes i.digitsEquiv i.k ≤ i.p+i.p*i.p :=
  Alphabet.passes_le i.digitsEquiv

def rootOf (j : i.tested) : i.Gamma :=
  rootsOfUnity.mkOfPowEq _ (mem_filter.mp j.property).2

def liftRoot (c : i.Gamma) : i.tested :=
  ⟨i.digitsEquiv.symm c.val.val,by
    rw [tested,Alphabet.marks,mem_filter,i.digitsEquiv.apply_symm_apply]
    exact ⟨mem_univ _,(mem_rootsOfUnity' _ _).mp c.property⟩⟩

def fromTest : ↥i.tested ≃ i.Gamma where
  toFun := i.rootOf
  invFun := i.liftRoot
  left_inv j := Subtype.ext (i.digitsEquiv.symm_apply_apply j.val)
  right_inv c := Subtype.ext (Units.val_injective (i.digitsEquiv.apply_symm_apply c.val.val))

lemma ntest : i.tested.card = i.k := by
  rw [← Fintype.card_coe,Fintype.card_congr i.fromTest,i.order]

/-- Index by increasing tested prime digit. -/
def gamma : Fin i.k ≃ i.Gamma :=
  (i.tested.orderIsoOfFin i.ntest).toEquiv.trans i.fromTest

theorem rank_lt (x : Fin i.n) : x.val / i.r < i.cells :=
  (Nat.div_lt_iff_lt_mul i.rpos).mpr (x.isLt.trans_le (ceilQuot_mul i.n i.rpos))

def cell (x : Fin i.n) : Fin i.cells := ⟨_,i.rank_lt x⟩
def label (x : Fin i.n) : Fin i.r := ⟨_,Nat.mod_lt x.val i.rpos⟩

theorem rank_decomp (x : Fin i.n) :
    (i.cell x).val*i.r + (i.label x).val = x.val := Nat.div_add_mod' x.val i.r

theorem inject : Function.Injective fun x => (i.cell x,i.label x) := by
  intro x y he
  obtain ⟨h,g⟩ := Prod.mk.inj he
  apply Fin.ext
  exact (i.rank_decomp x).symm.trans (by rw [h,g,i.rank_decomp])

end Stage

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Canonical first words, rank recovery and the translated cylinders -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Layer Digit

namespace Stage
variable (i : Stage) {F : Type*} [Field F] [Algebra (ZMod i.p) F]
    (e : Basis i.p i.a F)

/-- Harmless extension off the grid, so the matching-count routine is total. -/
def rep (j : ℕ) : F := if j < i.cells then i.letters.actual e j else 1

theorem rep_ok {j : ℕ} (hj : j < i.cells) :
    i.rep e j = i.letters.actual e j := if_pos hj

theorem rep_ne (j : ℕ) : i.rep e j ≠ 0 := by
  rw [rep]
  split
  · next hj => exact i.letters.actual_ne_zero e (hj.trans_le i.space)
  · exact one_ne_zero

abbrev Z (x : Fin i.n) := i.rep e (i.cell x)
abbrev Y (x : Fin i.n) := listEquiv e (i.label x)
abbrev scale (F : Type*) [Field F] [Algebra (ZMod i.p) F] := i.letters.scalar F

theorem act : Function.Injective (Orbit.act (i.scale F)
    (fun j : Fin i.cells => i.rep e j)) := by
  simp only [rep,Fin.isLt,if_true]
  exact i.letters.act_injective e i.space

def packed (x : Fin i.n) := i.L.number i.a (i.cell x)
def cylinder (x : Fin i.n) : Fin i.a × Fin i.p := i.L.kind i.space (i.cell x)
theorem below (x : Fin i.n) : i.packed x < i.r :=
  i.L.bounded ((i.cell x).isLt.trans_le i.space)

theorem pieces {x y : Fin i.n} (h : i.cylinder x = i.cylinder y) :
    i.packed x + (i.cell y).val = i.packed y + (i.cell x).val :=
  i.L.translated i.space h

theorem Z_word (x : Fin i.n) : e (i.Z e x) = digits i.p i.a (i.packed x) := by
  rw [Z,i.rep_ok e (i.cell x).isLt,Alphabet.prime_order]; rfl

theorem Y_word (x : Fin i.n) : e (i.Y e x) = digits i.p i.a (i.label x) := by
  rw [Y,normal,digits_fin]

def rank (z y : F) : ℕ :=
  i.L.lookup i.a ((listEquiv e).symm z) * i.r + ((listEquiv e).symm y).val

theorem correct_rank (x : Fin i.n) : i.rank e (i.Z e x) (i.Y e x) = x.val := by
  have hs : (listEquiv e).symm (i.Z e x) = (⟨i.packed x,i.below x⟩ : Fin i.r) := by
    rw [Equiv.symm_apply_eq]
    apply e.injective
    rw [i.Z_word,normal]
    exact digits_fin (p := i.p) (a := i.a) ⟨_,i.below x⟩
  rw [rank,Y,hs,Equiv.symm_apply_apply]
  exact (congrArg (fun u => u*i.r+(i.label x).val)
    (i.L.lookup_number ((i.cell x).isLt.trans_le i.space))).trans (i.rank_decomp x)

theorem Z_inj {x y : Fin i.n} (h : i.Z e x = i.Z e y) : i.cell x = i.cell y := by
  have hs := congrArg e h
  rw [i.Z_word,i.Z_word] at hs
  exact Fin.ext (i.L.unique ((i.cell x).isLt.trans_le i.space)
    ((i.cell y).isLt.trans_le i.space) (digits_injective (i.below x) (i.below y) hs))

theorem distinguish {x y : Fin i.n} (h : i.Z e x = i.Z e y) (g : i.Y e x = i.Y e y) :
    x = y := by
  apply Fin.ext
  rw [← i.correct_rank e x,← i.correct_rank e y,h,g]

end Stage

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## The k distinct matchings of (3.4), including diagonal entries -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Digit Finset Rect

namespace Stage
variable (i : Stage) {F : Type*} [Field F] [Algebra (ZMod i.p) F] (e : Basis i.p i.a F)

def value (u v : ℕ) (c : i.Gamma) :=
  i.scale F c * (i.rep e u * i.rep e v)

theorem value_comm (u v : ℕ) : i.value e u v = i.value e v u := by
  funext c
  rw [value,value,mul_comm (i.rep e u)]

theorem distinct (u v : ℕ) : Function.Injective (i.value e u v) := by
  intro c d h
  exact i.letters.scalar_faithful (K := F) (mul_right_cancel₀
    (mul_ne_zero (i.rep_ne e u) (i.rep_ne e v)) h)

theorem equation (x y : Fin i.n) (c : i.Gamma) :
    i.value e (i.cell x) (i.cell y) c =
      i.scale F c * i.Z e x * i.Z e y := by
  rw [value,mul_assoc]

theorem partner {x y z : Fin i.n} {c : i.Gamma}
    (hy : i.Y e x + i.Y e y = i.value e (i.cell x) (i.cell y) c)
    (hz : i.Y e x + i.Y e z = i.value e (i.cell x) (i.cell z) c)
    (he : i.Z e y = i.Z e z) : y = z := by
  rw [i.Z_inj e he] at hy
  exact i.distinguish e he (add_left_cancel (hy.trans hz.symm))

variable [DecidableEq F]

def shifts (u v : ℕ) := univ.image (i.value e u v)

theorem width (u v : ℕ) : (i.shifts e u v).card = i.k := by
  rw [shifts,card_image_of_injective _ (i.distinct e u v),card_univ,i.order]

theorem shifts_comm (u v : ℕ) : i.shifts e u v = i.shifts e v u := by
  rw [shifts,shifts,i.value_comm]

def first := additiveGrid (listEquiv e) i.n i.rpos (i.shifts e)

theorem first_at (x y : Fin i.n) : i.first e x y =
    if i.Y e x + i.Y e y ∈ i.shifts e (i.cell x) (i.cell y) then 1 else 0 := rfl

theorem first_one (x y : Fin i.n) : i.first e x y = 1 ↔
    ∃ c : i.Gamma, i.Y e x + i.Y e y = i.value e (i.cell x) (i.cell y) c := by
  rw [i.first_at,shifts]
  simp [eq_comm]

theorem first_binary : Binary (i.first e) :=
  additive_binary _ _ _ fun u v _ _ => i.shifts_comm e u v

theorem first_rows : CellRows (i.first e) i.r (fun _ _ => i.k) :=
  additive_rows _ _ _ (i.shifts_comm e) (i.width e)

theorem first_bound : CellBound (i.first e) i.r i.k :=
  additive_bound _ _ _ fun u v => (i.width e u v).le

theorem first_degree (x : Fin i.n) : i.k*i.M₁ ≤ ∑ y, i.first e x y ∧
    ∑ y, i.first e x y ≤ i.k*i.M₁+i.k := by
  have hb := (i.first_bound e).partial_cell i.rpos x
  rw [(i.first_rows e).total x,sum_const,card_range,smul_eq_mul,mul_comm]
  exact ⟨Nat.le_add_right _ _,Nat.add_le_add_left hb _⟩

theorem first_short (x : Fin i.n) {a b : ℕ} (h : b-a < i.r) :
    edges (i.first e) x (x.val+1) a b ≤ 2*i.k :=
  (i.first_bound e).short h x le_rfl

end Stage

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## All nonzero words and the least leading prime digit -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Digit

namespace Stage
variable (i : Stage) {F : Type*} [Field F] [Algebra (ZMod i.p) F] (e : Basis i.p i.a F)

theorem topDigit (x : ℕ) (h : x < i.L.count i.a) :
    let w := e (i.letters.actual e x)
    let j := i.letters.head h
    (∀ l : Fin i.a, j < l → w l = 0) ∧ w j ≠ 0 ∧
      ∀ c : i.Gamma, (w j).val ≤ (c.val.val*w j).val := by
  dsimp only
  rw [Layer.Alphabet.actual,LinearEquiv.apply_symm_apply]
  refine ⟨fun l => i.letters.past h l,?_,?_⟩
  · rw [i.letters.leading h]
    exact i.letters.nz _
  · intro c
    rw [i.letters.leading h]
    have hh (x : ZMod i.p) : x.val = (i.digitsEquiv.symm x).val := by
      conv => lhs; rw [← i.digitsEquiv.apply_symm_apply x]
      exact Layer.Alphabet.small_value i.p _
    rw [hh,hh (c.val.val*_)]
    change (i.digitsEquiv.symm (i.digitsEquiv _)).val ≤ _
    rw [Equiv.symm_apply_apply]
    exact i.letters.least _ c

abbrev All := Fin (i.L.count i.a) × i.Gamma

def allWords : Option i.All → F
  | none => 0
  | some z => i.scale F z.2 * i.letters.actual e z.1

theorem all_nonzero (z : i.All) : i.allWords e (some z) ≠ 0 := by
  refine mul_ne_zero ?_ (i.letters.actual_ne_zero e z.1.isLt)
  exact (map_ne_zero (algebraMap (ZMod i.p) F)).mpr (i.letters.unit z.2)

theorem bijective [Fintype F] : Function.Bijective (i.allWords e) := by
  have hj : Function.Injective (i.allWords e) := by
    intro x y
    cases x <;> cases y
    · simp
    · exact fun he => (i.all_nonzero e _ he.symm).elim
    · exact fun he => (i.all_nonzero e _ he).elim
    · exact fun he => congrArg some (i.letters.act_injective e (le_refl _) he)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨hj,?_⟩
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fin,i.order,Digit.card_eq e]
  exact i.full

end Stage

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## The minimum is taken in the entire scalar orbit, including all suffix digits -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Layer Digit

namespace Stage
variable (i : Stage) {F : Type*} [Field F] [Algebra (ZMod i.p) F] (e : Basis i.p i.a F)

lemma coords (c : i.Gamma) (z : F) :
    e (i.scale F c * z) = c.val.val • e z := by
  change e (algebraMap (ZMod i.p) F c.val.val * z) = _
  rw [← Algebra.smul_def,map_smul]

theorem least_word (x : Fin (i.L.count i.a)) (c : i.Gamma) :
    (listEquiv e).symm (i.letters.actual e x) ≤
      (listEquiv e).symm (i.scale F c * i.letters.actual e x) := by
  obtain ⟨hz,hn,hle⟩ := i.topDigit e x x.isLt
  let v := e (i.letters.actual e x)
  let j := i.letters.head x.isLt
  rcases (hle c).eq_or_lt with ht|ht
  · have ha : c.val.val * v j = 1 * v j :=
      (ZMod.val_injective _ ht).symm.trans (one_mul _).symm
    have hc := mul_right_cancel₀ hn ha
    have he : i.scale F c = 1 :=
      (congrArg (algebraMap (ZMod i.p) F) hc).trans (map_one _)
    rw [he,one_mul]
  apply le_of_lt
  apply First.lt (i:=j)
  have hw (z : F) : decode i.p i.a ((listEquiv e).symm z) = e z := by
    rw [← normal e,Equiv.apply_symm_apply]
  rw [hw,hw,i.coords e]
  refine ⟨ht,?_⟩
  intro y hy
  simp only [Pi.smul_apply,hz y hy,smul_zero]

end Stage

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## The increasing order of the full prime-field transversal -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Layer Digit

lemma number_increases (l : Leaders) (hc : StrictMono (fun i : Fin l.h => l.code i))
    {x y a : ℕ} (hx : x < l.count a) (hy : y < l.count a) (h : x < y) :
    l.number a x < l.number a y := by
  rcases lt_trichotomy (l.place a x) (l.place a y) with hp|hp|hp
  · apply (l.interval hx).2.trans_le
    exact (Nat.pow_le_pow_right (Nat.zero_lt_of_lt l.grow) hp).trans (l.interval hy).1
  · obtain ⟨hlx,hux,he⟩ := l.location hx
    obtain ⟨hly,huy,hf⟩ := l.location hy
    rw [hp] at hlx hux he
    have hd : l.pick a x ≤ l.pick a y := by
      unfold Leaders.pick
      rw [hp]
      exact Nat.div_le_div_right (Nat.sub_le_sub_right h.le _)
    rcases hd.eq_or_lt with heq|hlt
    · rw [heq] at he hlx
      rw [he,hf]
      omega
    have hh : l.code (l.pick a x) < l.code (l.pick a y) :=
      @hc ⟨_,l.valid hx⟩ ⟨_,l.valid hy⟩ hlt
    have hw := Nat.mul_le_mul_right (l.B^l.place a y) hh
    rw [Nat.succ_mul] at hw
    rw [he,hf]
    unfold Leaders.right
    omega
  · have hn := ((l.position hy).2.2.trans_le (l.mono hp)).trans_le (l.position hx).2.1
    exact (h.asymm hn).elim

namespace Stage
variable (i : Stage) {F : Type*} [Field F] [Algebra (ZMod i.p) F] (e : Basis i.p i.a F)

theorem actual_code (x : Fin (i.L.count i.a)) :
    ((listEquiv e).symm (i.letters.actual e x)).val = i.L.number i.a x := by
  have hb : i.L.number i.a x < i.p^i.a :=
    (i.L.interval x.isLt).2.trans_le
      (Nat.pow_le_pow_right (Nat.zero_lt_of_lt i.L.grow) (i.L.position x.isLt).1)
  have hw : (listEquiv e).symm (i.letters.actual e x) = ⟨_,hb⟩ := by
    rw [Equiv.symm_apply_eq]
    apply e.injective
    rw [Layer.Alphabet.prime_order,normal]
    exact digits_fin (p:=i.p) (a:=i.a) ⟨_,hb⟩
  exact congrArg Fin.val hw

theorem increasing :
    StrictMono (fun x : Fin (i.L.count i.a) => (listEquiv e).symm (i.letters.actual e x)) := by
  intro x y h
  rw [Fin.lt_def,i.actual_code,i.actual_code]
  exact number_increases i.L i.letters.code_order x.isLt y.isLt h

end Stage

end FlatGraphs.OrbitPlane.Cayley
end
