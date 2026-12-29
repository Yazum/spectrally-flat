import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Words

/-! ## Exception rule in slope order, with nonzero scalar varying fastest -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Coarse

structure Fan (E L : Type*) [Field E] [Algebra Bit E] [Field L] [Algebra Bit L] where
  split : E ≃ₗ[Bit] L × L
  order : Tape L

namespace Fan
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [Field L] [Algebra Bit L] [Fintype L] (f : Fan E L)

abbrev width (_ : Fan E L) := Fintype.card L - 1

omit [Fintype E] in
lemma pos : 0 < f.width := Nat.sub_pos_of_lt Fintype.one_lt_card

omit [Fintype E] in
lemma cap : f.width+1 = 2^f.order.width := by
  rw [← f.order.card,width,Nat.sub_add_cancel (Fintype.card_pos (α:=L))]

include f in
lemma area : Fintype.card E = Fintype.card L * Fintype.card L :=
  (Fintype.card_congr f.split.toEquiv).trans (Fintype.card_prod _ _)

/-- The vertical direction is never reached, including at half density. -/
lemma enough {t : ℕ} (h : 2*t ≤ Fintype.card E) :
    t ≤ Fintype.card L*f.width := by
  have hh : 2 ≤ Fintype.card L := Fintype.one_lt_card
  rw [f.area] at h
  have : Fintype.card L ≤ 2*f.width := by unfold width;omega
  nlinarith [Nat.mul_le_mul_left (Fintype.card L) this]

def line (z a : L) := f.split.symm (a,a*z)

def point (i : ℕ) :=
  f.line (f.order.read (i/f.width)) (f.order.read (i%f.width+1))

def rank (x : E) := f.order.no ((f.split x).2/(f.split x).1)*f.width+
    (f.order.no (f.split x).1-1)

omit [Fintype E] in
lemma point_words (i : ℕ) :
    f.split (f.point i) = (f.order.read (i%f.width+1),
      f.order.read (i%f.width+1)*f.order.read (i/f.width)) :=
  f.split.apply_symm_apply _

omit [Fintype E] in
lemma scalar {a : ℕ} (ha : a < f.width) : f.order.read (a+1) ≠ 0 := by
  intro h
  have hh := congrArg f.order.no h
  rw [f.order.no_read (by rw [← f.cap];omega),f.order.no_zero] at hh
  omega

omit [Fintype E] in
lemma first (i : ℕ) : (f.split (f.point i)).1 ≠ 0 := by
  rw [f.point_words];exact f.scalar (Nat.mod_lt _ f.pos)

omit [Fintype E] in
lemma nonzero (i : ℕ) : f.point i ≠ 0 :=
  fun h => f.first i (by rw [h,map_zero];rfl)

omit [Fintype E] in
lemma roundtrip {i : ℕ} (hi : i < Fintype.card L*f.width) :
    f.rank (f.point i) = i := by
  have ha := Nat.mod_lt i f.pos
  have hb := (Nat.div_lt_iff_lt_mul f.pos).mpr hi
  rw [rank,f.point_words]
  simp only [mul_div_cancel_left₀ _ (f.scalar ha),f.order.no_read
    (show i/f.width < 2^f.order.width by rwa [← f.order.card]),
    f.order.no_read (show i%f.width+1 < 2^f.order.width by rw [← f.cap];omega),
    Nat.add_sub_cancel]
  rw [mul_comm,Nat.div_add_mod]

end Fan

end FlatGraphs.Strips
end

/-! ## Lexicographic prefixes of nonvertical rays -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Coarse

namespace Fan
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [Field L] [Algebra Bit L] [Fintype L] (f : Fan E L)

omit [Fintype E] [Fintype L] in
lemma linear (z a b : L) : f.line z (a+b) = f.line z a + f.line z b := by
  rw [line,line,line,← map_add]
  simp only [Prod.mk_add_mk,add_mul]

omit [Fintype E] [Fintype L] in
lemma zero (z : L) : f.line z 0 = 0 := by simpa only [line,zero_mul] using map_zero f.split.symm

omit [Fintype E] in
lemma hit (i j : ℕ) (hj : j < f.width) :
    f.point (i*f.width+j) = f.line (f.order.read i) (f.order.read (j+1)) := by
  have hd : (i*f.width+j)/f.width=i := by
    rw [mul_comm,Nat.mul_add_div f.pos, Nat.div_eq_of_lt hj,add_zero]
  rw [point,hd,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hj]

section
variable {M : Type*} [AddCommMonoid M] (g : E → M)

omit [Fintype E] in
lemma groups (a : ℕ) :
    (∑ i ∈ range (a*f.width), g (f.point i)) =
      ∑ j ∈ range a, ∑ i ∈ range f.width,
        g (f.line (f.order.read j) (f.order.read (i+1))) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
    exact congrArg (_ + ·) (sum_congr rfl fun i hi => by rw [f.hit _ _ (mem_range.mp hi)])

omit [Fintype E] in
theorem pieces (t : ℕ) :
    (∑ i ∈ range t, g (f.point i)) =
      (∑ j ∈ range (t/f.width), ∑ i ∈ range f.width,
        g (f.line (f.order.read j) (f.order.read (i+1)))) +
        (∑ i ∈ range (t%f.width),
          g (f.line (f.order.read (t/f.width)) (f.order.read (i+1)))) := by
  conv_lhs =>
    rw [show t=t/f.width*f.width+t%f.width by rw [mul_comm,Nat.div_add_mod],
      sum_range_add,f.groups]
  exact congrArg (_ + ·) (sum_congr rfl fun i hi => by
    rw [f.hit _ _ ((mem_range.mp hi).trans (Nat.mod_lt _ f.pos))])

omit [Fintype E] in
lemma nonzero_sum (z : L) :
    (∑ i ∈ range f.width, g (f.line z (f.order.read (i+1)))) + g 0 =
     ∑ a, g (f.line z a) := by
  have hz : f.order.read 0 = 0 := by rw [← f.order.no_zero,f.order.read_no]
  have h := Equiv.sum_comp f.order.equiv.symm (fun a => g (f.line z a))
  change (∑ i : Fin (2^f.order.width), g (f.line z (f.order.read i))) = _ at h
  rw [Fin.sum_univ_eq_sum_range (fun i => g (f.line z (f.order.read i))),← f.cap,
    sum_range_succ',hz,f.zero] at h
  exact h

end

end Fan

end FlatGraphs.Strips
end

/-! ## At most one entire direction lies in the kernel -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Coarse

namespace Fan
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [Field L] [Algebra Bit L] [Fintype L] (f : Fan E L)

omit [Fintype E] [Fintype L] in
theorem span {z z' : L} (h : z ≠ z') (v : E) :
    ∃ a b, v = f.line z a + f.line z' b := by
  let x := f.split v
  let a := (x.2-x.1*z')/(z-z')
  refine ⟨a,x.1-a,f.split.injective ?_⟩
  rw [map_add,line,line,f.split.apply_symm_apply,f.split.apply_symm_apply]
  change x = _
  refine Prod.ext (by simp) ?_
  change x.2 = a*z + (x.1-a)*z'
  have he : a*(z-z') = x.2-x.1*z' := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
  linear_combination -he

def lost (l : Labels E) (z : L) : Prop := ∀ a, l (f.line z a) = 0

omit [Fintype E] [Fintype L] in
lemma unique {l : Labels E} (hl : l ≠ 0) {z z' : L} (h : f.lost l z) (h' : f.lost l z') :
    z=z' := by
  by_contra hn
  apply hl
  ext v
  obtain ⟨a,b,he⟩ := f.span hn v
  rw [he,map_add,h,h',add_zero]
  rfl

omit [Fintype E] in
lemma ray (l : Labels E) (z : L) [Decidable (f.lost l z)] :
    (∑ i ∈ range f.width, sign (l (f.line z (f.order.read (i+1))))) =
      (if f.lost l z then (Fintype.card L:ℝ) else 0)-1 := by
  have h := f.nonzero_sum (fun x => sign (l x)) z
  rw [map_zero,sign_zero] at h
  rw [eq_sub_iff_add_eq,h]
  split
  · next he => unfold lost at he; simp [he]
  next he =>
    obtain ⟨a,ha⟩ := not_forall.mp he
    exact cancel (fun x => l (f.line z x)) (fun x y => by simp only [f.linear,map_add]) ha

omit [Fintype E] in
lemma total {l : Labels E} (hl : l ≠ 0) {n : ℕ} (hn : n ≤ Fintype.card L) :
    |∑ j ∈ range n, ∑ i ∈ range f.width,
        sign (l (f.line (f.order.read j) (f.order.read (i+1))))| ≤ Fintype.card L := by
  classical
  simp_rw [f.ray,sum_sub_distrib,← sum_filter,sum_const,card_range,nsmul_eq_mul,mul_one]
  have h : ((range n).filter fun j => f.lost l (f.order.read j)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    obtain ⟨ham,hal⟩ := mem_filter.mp ha
    obtain ⟨hbm,hbl⟩ := mem_filter.mp hb
    rw [f.order.card] at hn
    have hr := congrArg f.order.no (f.unique hl hal hbl)
    rwa [f.order.no_read ((mem_range.mp ham).trans_le hn),
      f.order.no_read ((mem_range.mp hbm).trans_le hn)] at hr
  rw [abs_le]
  constructor
  · have h' : (n:ℝ) ≤ Fintype.card L := by exact_mod_cast hn
    exact le_sub_iff_add_le.mpr (le_trans (b:=0) (by linarith only [h']) (by positivity))
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (mul_le_of_le_one_left
      (by positivity) (by exact_mod_cast h))

end Fan

end FlatGraphs.Strips
end

/-! ## Absolute character bound for every permitted replacement prefix -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Coarse

namespace Fan
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [Field L] [Algebra Bit L] [Fintype L] (f : Fan E L)

theorem character {l : Labels E} (hl : l ≠ 0) {t : ℕ} (ht : 2*t ≤ Fintype.card E) :
    |∑ i ∈ range t, sign (l (f.point i))| ≤ 2*Real.sqrt (Fintype.card E) := by
  have h : (t/f.width) ≤ Fintype.card L := Nat.div_le_of_le_mul (by
    rw [mul_comm];exact f.enough ht)
  have h' : (t%f.width:ℕ) ≤ Fintype.card L := (Nat.mod_lt _ f.pos).le.trans (Nat.sub_le _ _)
  have hv : Real.sqrt (Fintype.card E) = Fintype.card L := by
    rw [f.area,Nat.cast_mul,← sq,Real.sqrt_sq (by positivity)]
  have hs := f.pieces (fun x => sign (l x)) t
  rw [hs,hv,two_mul]
  refine (abs_add_le _ _).trans (add_le_add (f.total hl h)
    ((abs_sum_le_sum_abs _ _).trans ?_))
  simp only [abs_sign,sum_const,card_range,nsmul_eq_mul,mul_one]
  exact_mod_cast h'

lemma bounds {t : ℕ} (ht : 2*t ≤ Fintype.card E) :
    ∀ i : Fin t, f.rank (f.point i.val) = i.val :=
  fun i => f.roundtrip (i.isLt.trans_le (f.enough ht))

end Fan

end FlatGraphs.Strips
end
