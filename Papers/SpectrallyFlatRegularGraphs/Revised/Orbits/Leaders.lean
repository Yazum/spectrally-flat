import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Symbols
import Papers.SpectrallyFlatRegularGraphs.Revised.Operators.Orbits
import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Coordinates

/-! ## Every representative lies on a known translated interval -/
namespace FlatGraphs.Layer.Leaders
open Finset Rect
variable (l : Leaders) {a i j x y : ℕ}

def left (i j : ℕ) := l.count i + j*l.B^i
def right (i j : ℕ) := l.code j*l.B^i

lemma location (hx : x < l.count a) :
    let i := l.place a x
    let j := l.pick a x
    l.left i j ≤ x ∧ x < l.left i j + l.B^i ∧
    l.number a x = l.right i j + (x-l.left i j) := by
  dsimp only
  let i := l.place a x
  have hh := (l.position hx).2.1
  have he := Summaries.chop (x-l.count i) (l.B^i)
  have hm₀ := Nat.zero_le ((x-l.count i)%l.B^i)
  have hm := Nat.mod_lt (x-l.count i) (l.power i)
  unfold left right number pick
  dsimp only [i] at he hm hm₀ ⊢
  omega

lemma here (hx : x < l.count a) (hi : i < a) (hj : j < l.h) :
    l.left i j ≤ x ∧ x < l.left i j+l.B^i ↔ i = l.place a x ∧ j = l.pick a x := by
  constructor
  · rintro ⟨ha,hb⟩
    unfold left at ha hb
    have he := Nat.mul_le_mul_right (l.B^i) hj
    rw [Nat.succ_mul] at he
    have hk := l.index hi (show l.count i ≤ x by omega)
      (by rw [step];omega)
    refine ⟨hk.symm,?_⟩
    rw [pick,hk]
    exact (CellRows.cell_index (l.power i) (by omega)
      (by rw [Nat.succ_mul];omega)).symm
  · rintro ⟨rfl,rfl⟩
    exact ⟨(l.location hx).1,(l.location hx).2.1⟩

lemma bounded (hx : x < l.count a) : l.number a x < l.B^a :=
  (l.interval hx).2.trans_le (Nat.pow_le_pow_right (Nat.zero_lt_of_lt l.grow) (l.position hx).1)

lemma digit (_hx : x < l.count a) :
    l.number a x / l.B^(l.place a x) = l.code (l.pick a x) := by
  rw [number]
  exact CellRows.cell_index (l.power _) (Nat.le_add_right _ _) (by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left (Nat.mod_lt _ (l.power _)) _)

lemma offset (hx : x < l.count a) :
    l.number a x + l.left (l.place a x) (l.pick a x) =
      l.right (l.place a x) (l.pick a x) + x := by
  obtain ⟨ha,_,hb⟩ := l.location hx
  rw [hb,Nat.add_assoc,Nat.sub_add_cancel ha]

lemma unique (hx : x < l.count a) (hy : y < l.count a) (he : l.number a x = l.number a y) :
    x = y := by
  have h₀ (u v) (hu : u < l.count a) (hv : v < l.count a) (h : l.number a u = l.number a v) :
      l.place a u ≤ l.place a v := by
    by_contra! hn
    have ht := Nat.pow_le_pow_right (Nat.zero_lt_of_lt l.grow) hn
    exact (l.interval hv).2.not_ge (ht.trans ((l.interval hu).1.trans_eq h))
  have hp := le_antisymm (h₀ x y hx hy he) (h₀ y x hy hx he.symm)
  have hd := l.digit hx
  rw [he,hp,l.digit hy] at hd
  have hr := l.inj _ _ (l.valid hy) (l.valid hx) hd
  have ho := l.offset hx
  rw [he,hp,← hr,l.offset hy] at ho
  exact (Nat.add_left_cancel ho).symm

end FlatGraphs.Layer.Leaders

/-! ## A leading-symbol transversal for the scalar action on the extension field -/
noncomputable section
namespace FlatGraphs.Layer.Alphabet
variable {F C : Type*} [Field F] [Fintype F] [Group C] [Fintype C]
    (u : Alphabet F C) {a x y : ℕ}

def read (a x : ℕ) (i : Fin a) : F :=
  u.word ⟨u.leaders.number a x / u.B^i.val % u.B,
    Nat.mod_lt _ (Nat.zero_lt_of_lt u.pos)⟩

def head (hx : x < u.leaders.count a) : Fin a :=
  ⟨u.leaders.place a x,(u.leaders.position hx).1⟩

def choice (hx : x < u.leaders.count a) : u.good :=
  u.roster ⟨u.leaders.pick a x,u.leaders.valid hx⟩

lemma leading (hx : x < u.leaders.count a) :
    u.read a x (u.head hx) = u.word (u.choice hx).val := by
  apply congrArg u.word
  apply Fin.ext
  change u.leaders.number a x / u.leaders.B^(u.leaders.place a x) % u.leaders.B = _
  rw [u.leaders.digit hx,Nat.mod_eq_of_lt (u.leaders.small _ (u.leaders.valid hx))]
  change (if h : u.leaders.pick a x < u.good.card then
    (u.roster ⟨u.leaders.pick a x,h⟩).val.val else 0) = _
  rw [dif_pos (show u.leaders.pick a x < u.good.card from u.leaders.valid hx)]
  rfl

lemma past (hx : x < u.leaders.count a) (i : Fin a) (hi : u.head hx < i) :
    u.read a x i = 0 := by
  rw [read,u.zero]
  have hh := Nat.pow_le_pow_right (Nat.zero_lt_of_lt u.leaders.grow)
    (show u.leaders.place a x + 1 ≤ i.val from hi)
  change u.leaders.number a x / u.leaders.B^i.val % u.leaders.B = 0
  rw [Nat.div_eq_of_lt ((u.leaders.interval hx).2.trans_le hh), Nat.zero_mod]

lemma same (hx : x < u.leaders.count a) (hy : y < u.leaders.count a)
    (h : u.read a x = u.read a y) : x = y := by
  have hh (k : ℕ) (hk : k ≤ a) :
      u.leaders.number a x / u.B^k = u.leaders.number a y / u.B^k := by
    induction hk using Nat.decreasingInduction with
    | self =>
      exact (Nat.div_eq_of_lt (u.leaders.bounded hx)).trans (Nat.div_eq_of_lt (u.leaders.bounded hy)).symm
    | of_succ k hk ih =>
      have hm := congrArg Fin.val (u.word.injective (congrFun h ⟨k,hk⟩))
      change u.leaders.number a x / u.B^k % u.B = u.leaders.number a y / u.B^k % u.B at hm
      rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at ih
      exact (Nat.mod_add_div _ u.B).symm.trans (by rw [hm,ih,Nat.mod_add_div])
  exact u.leaders.unique hx hy (by simpa using hh 0 (Nat.zero_le _))

lemma transversal (hx : x < u.leaders.count a) (hy : y < u.leaders.count a)
    {c d : C} (h : u.c c • u.read a x = u.c d • u.read a y) :
    x = y ∧ c = d := by
  have he : u.head hx = u.head hy := by
    rcases lt_trichotomy (u.head hx) (u.head hy) with hl|hl|hl
    · have ht := congrFun h (u.head hy)
      rw [Pi.smul_apply,Pi.smul_apply,u.past hx _ hl,u.leading hy,smul_zero,smul_eq_mul] at ht
      exact (mul_ne_zero (u.unit _) (u.nz _) ht.symm).elim
    · exact hl
    · have ht := congrFun h (u.head hx)
      rw [Pi.smul_apply,Pi.smul_apply,u.past hy _ hl,u.leading hx,smul_zero,smul_eq_mul] at ht
      exact (mul_ne_zero (u.unit _) (u.nz _) ht).elim
  have ht := congrFun h (u.head hx)
  rw [Pi.smul_apply,Pi.smul_apply,u.leading hx,he,u.leading hy] at ht
  have hc : (u.choice hx,c) = (u.choice hy,d) := u.symbol_injective ht
  have hd : c = d := congrArg Prod.snd hc
  subst d
  refine ⟨u.same hx hy ?_,rfl⟩
  exact smul_right_injective _ (u.unit c) h

end FlatGraphs.Layer.Alphabet
end

/-! ## Inverting the least-digit order by a scan over its small cylinders -/
noncomputable section
namespace FlatGraphs.Layer.Leaders
open Finset

variable (l : Leaders) {a i j x y : ℕ}

lemma cylinder (hi : i < a) (hj : j < l.h) (hu : y < l.B^i) :
    l.left i j + y < l.count a ∧
    l.number a (l.left i j+y) = l.right i j + y := by
  have hb : l.left i j + y < l.count a := by
    apply lt_of_lt_of_le _ (l.mono hi)
    rw [step,left]
    have := Nat.mul_le_mul_right (l.B^i) hj
    rw [Nat.succ_mul] at this
    omega
  have hx := (l.here hb hi hj).mp ⟨by omega,by omega⟩
  have ht := (l.location hb).2.2
  rw [← hx.1,← hx.2,Nat.add_sub_cancel_left] at ht
  exact ⟨hb,ht⟩

/-- Inverse on representatives, zero on words outside this list.
No traversal of the possibly large set of words. -/
def lookup (a u : ℕ) :=
  ∑ ij : Fin a × Fin l.h,
    if l.right ij.1 ij.2 ≤ u ∧ u < l.right ij.1 ij.2 + l.B^ij.1.val then
      l.left ij.1 ij.2 + (u-l.right ij.1 ij.2) else 0

theorem lookup_number (hx : x < l.count a) :
    l.lookup a (l.number a x) = x := by
  let i : Fin a := ⟨_,(l.position hx).1⟩
  let j : Fin l.h := ⟨_,l.valid hx⟩
  have hl : l.left i j ≤ x ∧ x < l.left i j + l.B^i.val ∧
      l.number a x = l.right i j + (x-l.left i j) := l.location hx
  rw [lookup,Fintype.sum_eq_single (i,j)]
  · dsimp only
    rw [if_pos (by omega)]
    omega
  · rintro ⟨u,v⟩ hn
    dsimp only
    split
    · rename_i h
      obtain ⟨hb,he⟩ := l.cylinder u.isLt v.isLt (y := l.number a x - l.right u v)
        (by omega)
      rw [Nat.add_sub_of_le h.1] at he
      have he' := l.unique hb hx he
      have hm := (l.here hx u.isLt v.isLt).mp ⟨by omega,by omega⟩
      exact (hn (Prod.ext (Fin.ext hm.1) (Fin.ext hm.2))).elim
    · rfl

lemma visits (a : ℕ) : Fintype.card (Fin a × Fin l.h) ≤ a*l.B := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ l.width.le

end FlatGraphs.Layer.Leaders
end

/-! ## Affine pieces of a rank map -/
namespace FlatGraphs.Layer.Leaders
open Digit
variable (l : Leaders) {p a m M : ℕ} (hM : M ≤ l.count m)

def kind (hM : M ≤ l.count m) (i : Fin M) : Fin m × Fin l.B :=
  let hi := i.isLt.trans_le hM
  (⟨l.place m i,(l.position hi).1⟩, ⟨l.pick m i,(l.valid hi).trans l.width⟩)

theorem translated {i j : Fin M} (h : l.kind hM i = l.kind hM j) :
    l.number m i + j = l.number m j + i := by
  have hp : l.place m i = l.place m j := congrArg Fin.val (Prod.mk.inj h).1
  have ht : l.pick m i = l.pick m j := congrArg Fin.val (Prod.mk.inj h).2
  have hh := l.offset (i.isLt.trans_le hM)
  rw [hp,ht] at hh
  have := l.offset (j.isLt.trans_le hM)
  omega

end FlatGraphs.Layer.Leaders

/-! ## Compression indices from scalar orbits of extension-field words -/
noncomputable section
namespace FlatGraphs.Layer.Alphabet
variable {F C K : Type*} [Field F] [Fintype F] [Group C] [Fintype C] [Field K] [Algebra F K]
    (u : Alphabet F C) {a M : ℕ} (e : K ≃ₗ[F] (Fin a → F))

def actual (x : ℕ) := e.symm (u.read a x)

def scalar (K : Type*) [Field K] [Algebra F K] : C →* K :=
  (algebraMap F K).toMonoidHom.comp u.c

lemma actual_ne_zero {x : ℕ} (h : x < u.leaders.count a) : u.actual e x ≠ 0 := by
  intro hn
  have ht := congrArg e hn
  rw [actual,LinearEquiv.apply_symm_apply,map_zero] at ht
  exact u.nz _ ((u.leading h).symm.trans (congrFun ht _))

omit [Fintype F] [Fintype C] in
lemma scalar_faithful : Function.Injective (u.scalar K) :=
  fun _ _ he => u.faithful ((algebraMap F K).injective he)

theorem act_injective (h : M ≤ u.leaders.count a) :
    Function.Injective (Orbit.act (u.scalar K) (fun i : Fin M => u.actual e i.val)) := by
  rintro ⟨i,c⟩ ⟨j,d⟩ he
  change algebraMap F K (u.c c) * u.actual e i.val =
    algebraMap F K (u.c d) * u.actual e j.val at he
  rw [← Algebra.smul_def,← Algebra.smul_def] at he
  have ht := congrArg e he
  rw [map_smul,map_smul,actual,actual,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply] at ht
  obtain ⟨hi,hc⟩ := u.transversal (i.isLt.trans_le h) (j.isLt.trans_le h) ht
  exact Prod.ext (Fin.ext hi) hc

end FlatGraphs.Layer.Alphabet
end

/-! ## Representatives in increasing prime digit order -/
noncomputable section
namespace FlatGraphs.Layer.Alphabet
open Digit
variable (p k : ℕ) [Fact p.Prime] [NeZero k]

omit [NeZero k] in
lemma small_value (x : Fin p) : (ZMod.finEquiv p x).val = x.val := by
  cases p with
  | zero => exact (Nat.not_prime_zero Fact.out).elim
  | succ p => rfl

def prime : Alphabet (ZMod p) (rootsOfUnity k (ZMod p)) :=
  fromUnits _ k (Fact.out : p.Prime).one_lt (ZMod.finEquiv p).toEquiv fun i => by
    change ZMod.finEquiv p i = 0 ↔ _
    rw [← small_value p i, ZMod.val_eq_zero]

variable {p k} {K : Type*} [Field K] [Algebra (ZMod p) K] {a : ℕ}

theorem prime_order (e : Basis p a K) (i : ℕ) :
    e ((prime p k).actual e i) = digits p a ((prime p k).leaders.number a i) := by
  rw [actual,LinearEquiv.apply_symm_apply]
  funext j
  apply ZMod.val_injective
  rw [val_digits]
  exact small_value p ⟨_ ,Nat.mod_lt _ (NeZero.pos _)⟩

end FlatGraphs.Layer.Alphabet
end
