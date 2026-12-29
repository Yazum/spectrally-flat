import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Bases

/-! ## Signs on a hyperbolic product and its complete strips, including the empty product -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Strip

variable {h : ℕ}

abbrev Point (h : ℕ) := Word h × Word h
abbrev D (h : ℕ) := (2:ℝ)^h
abbrev vol (h : ℕ) := (4:ℝ)^h

def inner (x y : Word h) : Bit := ∑ i, x i * y i

lemma comm (x y : Word h) : inner x y = inner y x := by simp [inner,mul_comm]

lemma inner_left (x y z : Word h) : inner (x+y) z = inner x z + inner y z := by
  simp [inner,add_mul,sum_add_distrib]

lemma inner_right (x y z : Word h) : inner x (y+z) = inner x y + inner x z := by
  simp [inner,mul_add,sum_add_distrib]

@[simp] lemma inner_left_zero (x : Word h) : inner 0 x = 0 := by simp [inner]
@[simp] lemma inner_right_zero (x : Word h) : inner x 0 = 0 := by simp [inner]

lemma axis (x : Word h) (i : Fin h) : inner x (LexBits.axis i) = x i := by
  simp [inner,LexBits.axis,Pi.single_apply]

lemma dsq (h : ℕ) : D h * D h = vol h := by
  rw [D,← mul_pow]
  norm_num [vol]

lemma duality (x : Word h) :
    (∑ y, sign (inner x y)) = if x = 0 then D h else 0 := by
  split
  · next ht => simp [ht,D]
  · next ht =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ht
    exact cancel (inner x) (inner_right x) (b:= LexBits.axis i) (by rw [axis];exact hi)

/-- The common scalar sign attached to the eigenline (ν, λ). -/
def amp (f z : Point h) := sign (inner f.1 z.1 + inner (z.1+f.2) z.2)

def whole (f : Point h) := D h * sign (inner f.1 f.2)

@[simp] lemma at_zero (f : Point h) : amp f 0 = 1 := by simp [amp]

lemma amp_mul (f x y : Point h) :
    amp f x * amp f y =
      sign (inner x.1 y.2 + inner x.2 y.1) * amp f (x+y) := by
  simp only [amp, Prod.fst_add, Prod.snd_add,← sign_add,inner_left,inner_right]
  rw [comm x.2 y.1]
  congr 1
  have he : inner x.1 y.2 + inner y.1 x.2 + (inner x.1 y.2 + inner y.1 x.2) = 0 :=
    Twisted.twice _
  conv => lhs; rw [← zero_add (inner f.1 x.1), ← he]
  abel

lemma in_strip (f : Point h) (x : Word h) :
    (∑ y, amp f (x,y)) = if x = f.2 then whole f else 0 := by
  simp only [amp,sign_add,← mul_sum,duality]
  have ht : x+f.2 = 0 ↔ x = f.2 := by
    have hs : -f.2 = f.2 := neg_eq_of_add_eq_zero_right (Twisted.twice f.2)
    rw [← eq_neg_iff_add_eq_zero,hs]
  simp only [ht]
  split
  · next hx => rw [hx,whole,mul_comm]
  rw [mul_zero]

theorem complete (f : Point h) : ∑ z, amp f z = whole f := by
  simp [Fintype.sum_prod_type,in_strip]

lemma whole_sq (f : Point h) : whole f * whole f = vol h := by
  rw [whole,mul_mul_mul_comm,dsq,sq_sign,mul_one]

lemma full_abs (f : Point h) : |whole f| = D h := by
  rw [whole,abs_mul,abs_sign,mul_one,abs_of_nonneg (by unfold D;positivity)]

lemma total_card (h : ℕ) : Fintype.card (Point h) = 4^h := by
  rw [Fintype.card_prod,word_count,← mul_pow]
  rfl

end Strip

end FlatGraphs.Strips
end

/-! ## Translation averaging and chirped Walsh orthogonality on each alternating product -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

namespace Strip

variable {h : ℕ}

def pair (x y : Point h) : Bit := inner x.1 y.2 + inner x.2 y.1

lemma pleft (x y z : Point h) : pair (x+y) z = pair x z + pair y z := by
  simp only [pair,Prod.fst_add,Prod.snd_add,inner_left]
  abel

lemma swap_pair (x y : Point h) : pair x y = pair y x := by
  rw [pair,pair,comm x.1,comm x.2,add_comm]

lemma add_amp (f x y : Point h) :
    amp f (x+y) = sign (pair x y)*amp f x *amp f y := by
  rw [mul_assoc,amp_mul,← mul_assoc,pair,sq_sign,one_mul]

lemma sum_pairing (x : Point h) :
    (∑ y, sign (pair x y)) = if x = 0 then vol h else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [pair,sign_add,← Finset.sum_mul,← Finset.mul_sum,duality]
  by_cases hx : x.1=0 <;> by_cases hy : x.2=0 <;> simp [Prod.ext_iff,hx,hy,dsq]

lemma trans_orth (f x y : Point h) :
    (∑ t, amp f (x+t) * amp f (y+t)) = if x=y then vol h else 0 := by
  have he (t : Point h) : amp f (x+t)*amp f (y+t) =
      sign (pair (x+y) t) * (amp f x * amp f y) := by
    rw [add_amp,add_amp,pleft,sign_add,mul_mul_mul_comm _ (amp f t),show amp f t * amp f t = 1 from sq_sign _,mul_one]
    ring
  simp_rw [he]
  rw [← Finset.sum_mul,sum_pairing]
  have hx : x+y=0 ↔ x=y := by rw [← eq_neg_iff_add_eq_zero,
    neg_eq_of_add_eq_zero_right (Twisted.twice y)]
  simp only [hx]
  split
  · next ht => simp [ht,amp]
  rw [zero_mul]

theorem translations (f : Point h) (r : Point h → ℝ) :
    (∑ s, (∑ x, amp f (x+s)*r x)^2) = vol h * ∑ x, r x^2 := by
  simp only [sq,Finset.sum_mul_sum]
  rw [sum_comm]
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm,sum_eq_single x]
  · simp_rw [mul_mul_mul_comm (amp f _) (r x) (amp f _) (r x)]
    rw [← Finset.sum_mul,trans_orth,if_pos rfl]
  · intro y _ hy
    simp_rw [mul_mul_mul_comm (amp f _) (r x) (amp f _) (r y)]
    rw [← Finset.sum_mul,trans_orth,if_neg (Ne.symm hy),zero_mul]
  simp

lemma same_point (f z : Point h) : |amp f z| = 1 := abs_sign _

theorem orthogonal (x y : Point h) :
    (∑ f, amp f x * amp f y) = if x=y then vol h else 0 := by
  have he (f : Point h) : amp f x * amp f y =
      sign (inner x.1 x.2 + inner y.1 y.2) *
        (sign (inner (x.1+y.1) f.1) * sign (inner (x.2+y.2) f.2)) := by
    simp only [amp,← sign_add,inner_left]
    rw [comm f.1 x.1,comm f.1 y.1,comm f.2 x.2,comm f.2 y.2]
    congr 1
    abel
  simp_rw [he]
  rw [← Finset.mul_sum,Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,← Finset.sum_mul,duality]
  have hx (u v : Word h) : u+v=0 ↔ u=v := by rw [← eq_neg_iff_add_eq_zero,
    neg_eq_of_add_eq_zero_right (Twisted.twice v)]
  simp only [hx]
  by_cases ht : x=y
  · subst y
    rw [Twisted.twice,sign_zero,if_pos rfl,if_pos rfl,if_pos rfl,dsq,one_mul]
  rw [if_neg ht]
  by_cases hv : x.1=y.1
  · simp [show x.2 ≠ y.2 from fun h => ht (Prod.ext hv h)]
  simp [hv]

end Strip

end FlatGraphs.Strips
end

/-! ## The common terminal-plane orthogonal factor, for any nonsingular terminal pairing -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Finset

open Matrix
abbrev EndPair := Strip.Point 1

structure Terminal where
  B : LinearMap.BilinForm Bit EndPair
  sym : B.IsSymm
  nd : B.Nondegenerate

namespace Terminal
variable (t : Terminal)

def factor : Matrix EndPair EndPair ℝ :=
  Matrix.of fun x y => sign (t.B (x+y) y)/2

lemma mul_pow (x y z : EndPair) :
    t.factor x z*t.factor y z = sign (t.B (x+y) z)/4 := by
  have he : t.B (x+z) z + t.B (y+z) z = t.B (x+y) z := by
    simp only [map_add,LinearMap.add_apply]
    rw [add_add_add_comm,Twisted.twice,add_zero]
  simp only [factor,of_apply]
  rw [← he,sign_add]
  ring

theorem orth : t.factor*t.factorᵀ = 1 := by
  ext x y
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [transpose_apply,t.mul_pow,← Finset.sum_div]
  by_cases hx : x=y
  · subst y
    rw [Twisted.twice]
    simp only [map_zero,LinearMap.zero_apply,sign_zero,sum_const,card_univ,
      Strip.total_card,nsmul_eq_mul,if_true]
    norm_num
  have hn : x+y ≠ 0 := by
    rw [Ne,← eq_neg_iff_add_eq_zero,neg_eq_of_add_eq_zero_right (Twisted.twice y)]
    exact hx
  have hz : ∃ w, t.B (x+y) w ≠ 0 := by
    by_contra! he
    exact hn (t.nd.1 _ he)
  obtain ⟨z,hz⟩ := hz
  rw [cancel _ (map_add _) hz,zero_div,if_neg hx]

lemma reverse : t.factorᵀ*t.factor = 1 := mul_eq_one_comm.mp t.orth

end Terminal

end FlatGraphs.Strips
end
