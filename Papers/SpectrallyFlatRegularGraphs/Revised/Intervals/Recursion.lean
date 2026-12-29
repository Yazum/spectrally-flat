import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Bases

/-! ## Signed permutation matrices on a group with one binary type bit -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Fourier Finset

namespace Weyl

abbrev Form (W : Type*) [AddCommGroup W] [Module Bit W] := LinearMap.BilinForm Bit W
abbrev Point (D W : Type*) := (D × Bit) × W
abbrev Mat (D W : Type*) := Matrix (Point D W) (Point D W) ℝ

variable {D W : Type*} [AddCommGroup D] [AddCommGroup W] [Module Bit W]
  [Fintype D] [Fintype W] [DecidableEq D] [DecidableEq W]

def unit (B : Form W) (d : D) (b : Bit) (z w : W) : Mat D W :=
  Matrix.of fun x y => if y = x+((d,b),z) then sign (B w y.2) else 0

variable (B : Form W) (d d' : D) (b b' : Bit) (z w z' w' : W)

omit [Fintype W] [DecidableEq W] in
lemma self_inv (x : W) : -x = x := neg_eq_of_add_eq_zero_right (Twisted.twice x)

omit [Fintype W] [Fintype D] in
lemma zero : unit B (0:D) 0 0 0 = 1 := by
  ext x y
  change (if y = x+0 then sign (B 0 y.2) else 0) = (1 : Mat D W) x y
  simp [Matrix.one_apply,eq_comm]

theorem mul :
    unit B d b z w * unit B d' b' z' w' =
      sign (B w z') • unit B (d+d') (b+b') (z+z') (w+w') := by
  ext x y
  rw [Matrix.mul_apply,sum_eq_single (x+((d,b),z))]
  · simp only [unit,of_apply,if_true,smul_apply,smul_eq_mul,add_assoc]
    change _ * (if y = x+((d+d',b+b'),z+z') then _ else _) = _
    split
    · subst y
      simp only [Prod.snd_add,map_add,LinearMap.add_apply,sign_add]
      have he := sq_sign (B w z')
      linear_combination -(sign (B w x.2) * sign (B w z) * sign (B w' x.2) *
        sign (B w' z) * sign (B w' z')) * he
    · simp
  · intro a _ ha
    simp [unit,ha]
  · simp

omit [Fintype W] [Fintype D] in
theorem tr : (unit B d b z w)ᵀ = sign (B w z) • unit B (-d) b z w := by
  ext x y
  have he : x = y+((d,b),z) ↔ y = x+((-d,b),z) := by
    rw [eq_comm,← eq_sub_iff_add_eq,sub_eq_add_neg]
    change y = x+((-d,-b),-z) ↔ _
    rw [self_inv b,self_inv z]
  simp only [unit,transpose_apply,of_apply,he,smul_apply,smul_eq_mul]
  split
  · subst y
    simp only [Prod.snd_add,map_add,sign_add]
    rw [mul_left_comm,sq_sign,mul_one]
  · simp

theorem orth : unit B d b z w * (unit B d b z w)ᵀ = 1 := by
  rw [tr,Matrix.mul_smul,mul,add_neg_cancel,Twisted.twice b,Twisted.twice z,Twisted.twice w,
    zero,smul_smul,sq_sign,one_smul]

theorem compatible (h : B w z' = B w' z) :
    Commute (unit B d b z w) (unit B d' b' z' w') := by
  unfold Commute SemiconjBy
  rw [mul,mul,h,add_comm d,add_comm b,add_comm z,add_comm w]

theorem opposite (h : B w z' + B w' z = 1) :
    unit B d b z w * unit B d' b' z' w' =
      -(unit B d' b' z' w' * unit B d b z w) := by
  have hs : sign (B w z') = -sign (B w' z) := by
    rw [eq_sub_of_add_eq h,sign_sub,sign_one,neg_one_mul]
  rw [mul,mul,hs,neg_smul,add_comm d,add_comm b,add_comm z,add_comm w]

end Weyl

end FlatGraphs.Strips
end

/-! ## Ordered orthonormal directions and even prefix words -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Fourier Finset

namespace Weyl

variable {W : Type*} [AddCommGroup W] [Module Bit W]

structure Frame (B : Form W) (r k : ℕ) where
  sym : B.IsSymm
  v : ℕ → W
  basis : ∀ i j, i < r+k+4 → j < r+k+4 → B (v i) (v j) = if i = j then 1 else 0

namespace Frame
variable {B : Form W} {r k : ℕ} (a : Frame B r k)

abbrev c := a.v r
abbrev f := a.v (r+1)
abbrev g := a.v (r+2)
abbrev node (i : ℕ) := a.v (r+3+i)
def edge (i : ℕ) := a.node i + a.node (i+1)
def init (j : ℕ) := ∑ i ∈ range j, a.v i
def prefixWord (j : ℕ) := a.init j + if j%2=1 then a.f else 0

include a in
lemma flip (u v : W) : B u v = B v u := a.sym.eq _ _

lemma zero_of_ne {x y : ℕ} (hx : x < r+k+4) (hy : y < r+k+4) (e : x ≠ y) :
    B (a.v x) (a.v y) = 0 := by rw [a.basis x y hx hy,if_neg e]

lemma self {x : ℕ} (hx : x < r+k+4) : B (a.v x) (a.v x) = 1 := by
  rw [a.basis x x hx hx,if_pos rfl]

lemma v_init {i j : ℕ} (hi : i < r+k+4) (hj : j ≤ r) :
    B (a.v i) (a.init j) = if i < j then 1 else 0 := by
  rw [init,map_sum]
  refine (sum_congr rfl (g := fun z => if i=z then (1:Bit) else 0)
    (fun z hz => a.basis i z hi (by have := mem_range.mp hz;omega))).trans ?_
  simp

lemma v_pre {i j : ℕ} (hi : i < r+k+4) (hj : j ≤ r) (hf : i ≠ r+1) :
    B (a.v i) (a.prefixWord j) = if i < j then 1 else 0 := by
  rw [prefixWord,map_add,a.v_init hi hj]
  split_ifs <;> simp [a.zero_of_ne hi (by omega) hf,f]

lemma pre_e {i j : ℕ} (hi : i < r) (hj : j < r) :
    B (a.prefixWord j) (a.v i) = if i < j then 1 else 0 := by
  rw [a.flip,a.v_pre (by omega) hj.le (by omega)]

lemma pre_zero {i : ℕ} (hi : i < r) :
    B (a.prefixWord i) (a.v i) = 0 := by rw [a.pre_e hi hi,if_neg (lt_irrefl _)]

include a in
lemma self_sum (x y : W) : B (x+y) (x+y) = B x x + B y y := by
  simp only [map_add,LinearMap.add_apply]
  rw [a.flip y x,add_assoc,← add_assoc (B x y),Twisted.twice,zero_add]

lemma self_init {j : ℕ} (hj : j ≤ r) : B (a.init j) (a.init j) = (j:Bit) := by
  induction j with
  | zero => simp [init]
  | succ j ih =>
    rw [show a.init (j+1) = a.init j+a.v j from sum_range_succ _ _,
      a.self_sum,ih (by omega),a.self (by omega),Nat.cast_succ]

lemma even_pre {j : ℕ} (hj : j < r) : B (a.prefixWord j) (a.prefixWord j) = 0 := by
  rw [prefixWord,a.self_sum,a.self_init hj.le]
  have hh : (j:Bit) = ((j%2:ℕ):Bit) := (ZMod.natCast_mod j 2).symm
  rw [hh]
  split
  · next h => rw [h,Nat.cast_one,a.self (by omega),Twisted.twice]
  · next h => rw [show j%2=0 by omega];simp

end Frame

end Weyl

end FlatGraphs.Strips
end

/-! ## The path of adjacent directions and its exact high-bit recursion -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Fourier Finset

namespace Weyl

variable {W : Type*} [AddCommGroup W] [Module Bit W]

namespace Frame
variable {B : Form W} {r k : ℕ} (a : Frame B r k)

def walk (b x : ℕ) := ∑ i ∈ range b, if x.testBit i then a.edge i else 0
def offset (b x : ℕ) (ε : Fin 2) := a.walk b x + if ε = 1 then a.edge b else 0
def Late (z : W) := ∀ j ≤ r+2, B (a.v j) z = 0

@[simp] lemma walk_nil (x : ℕ) : a.walk 0 x = 0 := by simp [walk]

lemma walk_left {b x : ℕ} (h : x < 2^b) : a.walk (b+1) x = a.walk b x := by
  simp [walk,sum_range_succ,Nat.testBit_lt_two_pow h]

lemma walk_right {b x : ℕ} (h : x < 2^b) :
    a.walk (b+1) (x+2^b) = a.walk b x+a.edge b := by
  rw [walk,sum_range_succ,add_comm x,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow h]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.testBit_two_pow_add_gt (mem_range.mp hi)]

lemma edge_zero {i : ℕ} (h : i < k) : B (a.edge i) (a.edge i) = 0 := by
  rw [edge,a.self_sum,node,node,a.self (by omega),a.self (by omega),Twisted.twice]

lemma separated {i j : ℕ} (h : j < k) (he : i+1 < j) :
    B (a.edge i) (a.edge j) = 0 := by
  simp only [edge,node,map_add,LinearMap.add_apply]
  repeat rw [a.basis _ _ (by omega) (by omega)]
  split_ifs <;> first | omega | simp

lemma adjacent {i : ℕ} (h : i+1 < k) :
    B (a.edge i) (a.edge (i+1)) = 1 := by
  simp only [edge,node,map_add,LinearMap.add_apply]
  repeat rw [a.basis _ _ (by omega) (by omega)]
  split_ifs <;> first | omega | simp

lemma walk_far {b : ℕ} (h : b+1 < k) (x : ℕ) : B (a.walk b x) (a.edge (b+1)) = 0 := by
  rw [walk,map_sum,LinearMap.sum_apply]
  apply sum_eq_zero
  intro i hi
  split
  · exact a.separated h (by have := mem_range.mp hi;omega)
  simp

lemma even_walk {b : ℕ} (h : b ≤ k) (x : ℕ) : B (a.walk b x) (a.walk b x) = 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [walk,sum_range_succ,a.self_sum,← walk,ih (by omega)]
    split
    · rw [a.edge_zero h,add_zero]
    simp

lemma even_offset {b : ℕ} (h : b < k) (x : ℕ) (ε : Fin 2) :
    B (a.offset b x ε) (a.offset b x ε) = 0 := by
  rw [offset,a.self_sum,a.even_walk h.le]
  split
  · rw [a.edge_zero h,add_zero]
  simp

lemma late_edge {b : ℕ} (h : b < k) : a.Late (a.edge b) := by
  intro j hj
  rw [edge,map_add,node,node]
  rw [a.zero_of_ne (by omega) (by omega) (by omega),
    a.zero_of_ne (by omega) (by omega) (by omega),add_zero]

lemma late {b : ℕ} (h : b < k) (x : ℕ) (ε : Fin 2) : a.Late (a.offset b x ε) := by
  intro j hj
  rw [offset,map_add,walk,map_sum]
  have ht : (∑ i ∈ range b, B (a.v j) (if x.testBit i then a.edge i else 0)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    split
    · exact a.late_edge ((mem_range.mp hi).trans h) j hj
    simp
  rw [ht,zero_add]
  split
  · exact a.late_edge h _ hj
  simp

end Frame

end Weyl

end FlatGraphs.Strips
end

/-! ## The complementary binary pair on the cyclic shifts, before diagonalization -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Fourier Finset

namespace Weyl

variable {W : Type*} [AddCommGroup W] [Module Bit W]

namespace Frame
variable {B : Form W} {r k : ℕ} (a : Frame B r k)
variable {D : Type*} [AddCommGroup D] [Fintype D] [Fintype W]
    [DecidableEq D] [DecidableEq W]

def pitch (τ : D) (b : ℕ) (ε : Fin 2) : Mat D W :=
  ∑ x ∈ range (2^b), unit B (x • τ) 0 (a.offset b x ε) (a.offset b x ε)

def delay (B : Form W) (d : D) : Mat D W := unit B d 0 0 0

def blade (D : Type*) [AddCommGroup D] [DecidableEq D] (i : ℕ) : Mat D W :=
  unit B 0 0 (a.edge i) (a.edge i)

variable (τ : D)

variable (B) in
lemma delay_right (d e : D) (z w : W) :
    unit B d 0 z w * delay B e = unit B (d+e) 0 z w := by
  rw [delay,mul,map_zero,sign_zero,one_smul,add_zero,add_zero,add_zero]

omit [Fintype W] [DecidableEq W] in
lemma scalar {b : ℕ} (h : b+1 < k) (x : ℕ) :
    B (a.offset b x 0) (a.edge (b+1)) = 0 ∧ B (a.offset b x 1) (a.edge (b+1)) = 1 := by
  simp [offset,map_add,a.walk_far h,a.adjacent h]

omit [Fintype W] [DecidableEq W] in
lemma topLeft {b x : ℕ} (hx : x < 2^b) :
    a.offset (b+1) x 0 = a.offset b x 0 := by simp [offset,a.walk_left hx]

omit [Fintype W] [DecidableEq W] in
lemma topRight {b x : ℕ} (hx : x < 2^b) :
    a.offset (b+1) (x+2^b) 0 = a.offset b x 1 := by simp [offset,a.walk_right hx]

omit [Fintype W] [DecidableEq W] in
lemma endEdge (b x : ℕ) : a.offset b x 1 = a.offset b x 0+a.edge b := by simp [offset]

lemma stepA (b : ℕ) :
    a.pitch τ (b+1) 0 =
      a.pitch τ b 0 + a.pitch τ b 1 * delay B ((2^b:ℕ) • τ) := by
  rw [pitch,pow_succ,mul_two,sum_range_add,pitch,pitch,Matrix.sum_mul]
  congr 1
  · exact sum_congr rfl fun x hx => by rw [a.topLeft (mem_range.mp hx)]
  · exact sum_congr rfl fun x hx => by
      rw [add_comm (2^b) x,a.topRight (mem_range.mp hx),add_smul,delay_right]

lemma stepB {b : ℕ} (h : b+1 < k) :
    a.pitch τ (b+1) 1 =
      (a.pitch τ b 0 - a.pitch τ b 1 * delay B ((2^b:ℕ) • τ)) * a.blade D (b+1) := by
  rw [pitch,pow_succ,mul_two,sum_range_add,pitch,pitch,sub_mul,Matrix.sum_mul,Matrix.sum_mul,
    Matrix.sum_mul,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro x hx
    rw [a.endEdge,a.topLeft (mem_range.mp hx),blade,mul,(a.scalar h x).1,sign_zero,one_smul,
      add_zero,add_zero]
  · apply sum_congr rfl
    intro x hx
    rw [add_comm (2^b) x,a.endEdge,a.topRight (mem_range.mp hx),add_smul,delay_right,
      blade,mul,(a.scalar h x).2,sign_one,neg_smul,neg_neg,one_smul,add_zero,add_zero]

end Frame

end Weyl

end FlatGraphs.Strips
end

/-! ## Golay cancellation simultaneously on all cyclic frequencies and all offset eigenlines -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Fourier Finset

namespace Weyl

variable {W : Type*} [AddCommGroup W] [Module Bit W]

section
variable {I : Type*} [Fintype I] [DecidableEq I]
def gram (A : Matrix I I ℝ) := A*Aᵀ
lemma no_cost (X U : Matrix I I ℝ) (h : U*Uᵀ = 1) : gram (X*U) = gram X := by
  rw [gram,transpose_mul,← mul_assoc, mul_assoc X U Uᵀ,h,mul_one,gram]

lemma doubled (X Y U V : Matrix I I ℝ) (hu : U*Uᵀ = 1) (hv : V*Vᵀ = 1) :
    gram (X+Y*U) + gram ((X-Y*U)*V) =
      gram X+gram Y+(gram X+gram Y) := by
  rw [no_cost _ _ hv,← no_cost Y U hu]
  simp only [gram,transpose_add,transpose_sub,add_mul,sub_mul,mul_add,mul_sub]
  abel

end

namespace Frame
variable {B : Form W} {r k : ℕ} (a : Frame B r k)
variable {D : Type*} [AddCommGroup D] [Fintype D] [Fintype W]
    [DecidableEq D] [DecidableEq W]
variable (τ : D)
lemma singleton (ε : Fin 2) : gram (a.pitch τ 0 ε) = 1 := by
  rw [pitch,pow_zero,sum_range_one,gram,orth]

theorem golay {b : ℕ} (hb : b < k) :
    gram (a.pitch τ b 0) + gram (a.pitch τ b 1) =
      (2*(2:ℝ)^b) • (1 : Mat D W) := by
  induction b with
  | zero =>
    rw [a.singleton,a.singleton,pow_zero,mul_one,two_smul]
  | succ b ih =>
    rw [a.stepA τ b,a.stepB τ hb,delay,blade,doubled _ _ _ _ (orth _ _ _ _ _) (orth _ _ _ _ _),
      ih (by omega),← add_smul,pow_succ]
    congr 1
    ring

/-- The left endpoint of each positive interval is free, and the two
intervals in a pair need not start at the same cyclic shift. -/
def packet (b : ℕ) (ε : Fin 2) (d : D) := a.pitch τ b ε * delay B d

lemma packet_sum (b : ℕ) (ε : Fin 2) (d : D) :
    a.packet τ b ε d = ∑ x ∈ range (2^b), unit B (d+x • τ) 0 (a.offset b x ε)
      (a.offset b x ε) := by
  rw [packet,pitch,Matrix.sum_mul]
  exact sum_congr rfl fun x _ => by rw [delay_right,add_comm d]

theorem paired {b : ℕ} (hb : b < k) (d e : D) :
    gram (a.packet τ b 0 d) + gram (a.packet τ b 1 e) =
      (2*(2:ℝ)^b) • (1 : Mat D W) := by
  rw [packet,packet,delay,delay,no_cost _ _ (orth _ _ _ _ _),no_cost _ _ (orth _ _ _ _ _)]
  exact a.golay τ hb

end Frame

end Weyl

end FlatGraphs.Strips
end

/-! ## Diagonal cancellation for an array of anticommuting components -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Fourier Finset

namespace Weyl

open scoped Kronecker

variable {I J L : Type*} [Fintype J]

lemma tensor_tr (A : Matrix I I ℝ) (C : Matrix L L ℝ) :
    (A ⊗ₖ C)ᵀ = Aᵀ ⊗ₖ Cᵀ := rfl

lemma tensor_neg (A : Matrix I I ℝ) (C : Matrix L L ℝ) :
    (-A) ⊗ₖ C = -(A ⊗ₖ C) := by ext; simp [Matrix.kroneckerMap_apply]

lemma tensor_sum (A : Matrix I I ℝ) (C : J → Matrix L L ℝ) :
    (∑ j, A ⊗ₖ (C j)) = A ⊗ₖ (∑ j, C j) := by
  ext
  simp [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.mul_sum]

variable [Fintype I] [Fintype L]

lemma tensor_comm {A B : Matrix I I ℝ} {C D : Matrix L L ℝ}
    (h : Commute A B) (k : Commute C D) : Commute (A ⊗ₖ C) (B ⊗ₖ D) := by
  unfold Commute SemiconjBy
  rw [← mul_kronecker_mul,← mul_kronecker_mul,h.eq,k.eq]

lemma move (x y a b : Matrix I I ℝ) (ha : Commute a y) :
    x*a*(y*b) = x*y*(a*b) := by
  rw [← mul_assoc,ha.right_comm, mul_assoc]

lemma anticommute {x y a b : Matrix I I ℝ} {c d : Matrix L L ℝ}
    (ha : Commute a y) (hb : Commute b x) (hc : Commute x y)
    (he : Commute c d) (hf : a*b = -(b*a)) :
    ((x*a) ⊗ₖ c) * ((y*b) ⊗ₖ d) = -(((y*b) ⊗ₖ d) * ((x*a) ⊗ₖ c)) := by
  rw [← mul_kronecker_mul,← mul_kronecker_mul,move x y a b ha,move y x b a hb,
    hc.eq,he.eq,hf,mul_neg,tensor_neg]

lemma diagonal (X Y : J → Matrix I I ℝ)
    (h : ∀ i j, i ≠ j → X i * Y j = -(Y j * X i)) :
    (∑ i, X i) * (∑ j, Y j) + (∑ j, Y j) * (∑ i, X i) =
      ∑ i, (X i * Y i + Y i * X i) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, sum_comm (f:=fun j i => Y j * X i),
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib,sum_eq_single i]
  · intro j _ hj
    rw [h i j (Ne.symm hj),neg_add_cancel]
  · simp

lemma anti_square (X : J → Matrix I I ℝ) (h : ∀ i j, i ≠ j → X i * X j = -(X j * X i)) :
    (∑ i, X i) * (∑ j, X j) = ∑ i, X i * X i := by
  have hh := diagonal X X h
  rw [sum_add_distrib] at hh
  ext i j
  have ht := congrArg (fun m : Matrix I I ℝ => m i j) hh
  simp only [Matrix.add_apply] at ht
  linarith only [ht]

lemma flip_zero [DecidableEq I] (K U X Y : Matrix I I ℝ) (hk : Kᵀ = -K) (hu : Uᵀ = -U)
    (huu : U*Uᵀ = 1) (hxy : Xᵀ = Y) (hxx : X*X = Y*Y)
    (hku : Commute U K) (hxu : Commute U X) (hyu : Commute U Y)
    (hkx : Commute K X) (hky : Commute K Y) :
    gram (K+X+U*(K+Y)) = gram K + gram K + (X*Y+Y*X) := by
  have hy : Yᵀ = X := by rw [← hxy,transpose_transpose]
  have hp : U*U = -1 := by
    rw [hu, mul_neg] at huu
    exact neg_eq_iff_eq_neg.mp huu
  simp only [gram,transpose_add,transpose_mul,hk,hu,hy,hxy,add_mul,mul_add,mul_neg,
    neg_mul,neg_neg,← mul_assoc]
  simp only [← hku.eq,← hxu.eq,← hku.right_comm,← hxu.right_comm,
    ← hyu.right_comm, hp,neg_mul,one_mul,hkx.eq,hky.eq,
    hkx.right_comm,hky.right_comm]
  rw [mul_assoc U X X,hxx,← mul_assoc]
  abel

end Weyl

end FlatGraphs.Strips
end
