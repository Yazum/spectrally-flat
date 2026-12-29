import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Ceiling
import Papers.SpectrallyFlatRegularGraphs.Revised.Intervals.Square
import Papers.SpectrallyFlatRegularGraphs.Revised.Operators.Products
import Papers.SpectrallyFlatRegularGraphs.Revised.Operators.Sums

/-! ## Concrete weight matrices at each signed cyclic difference -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

namespace Sheet
variable (s : Sheet)

open Weyl Weyl.Frame Matrix
open scoped Matrix.Norms.L2Operator Kronecker

variable (e : ℕ)

def block (k : Key s.m) := (s.untwisted e).calcM (fun f => s.finalAmp e f k)

def weights : Weights s.m (s.Alt e) where
  root := s.block e none
  band i σ := s.block e (some (i,σ))
  sy0 := Resolution.sym _ _
  sy _ _ := Resolution.sym _ _
  c0 _ _ := Resolution.comm _ _ _
  comm _ _ _ _ := Resolution.comm _ _ _

def key {m : ℕ} (x y : Label m) : Key m :=
  match decode (y.1-x.1) with
  | none => none
  | some (_,v) => some (v.1.1,v.1.2.1)

lemma key_flip {m : ℕ} (x y : Label m) : key y x = key x y := by
  simp only [key,← neg_sub y.1 x.1,Chain.flip]
  rcases decode (y.1-x.1) with _|⟨b,v⟩ <;> rfl

lemma fetch (x y : Label s.m) :
    (s.weights e).forPair x y = s.block e (key x y) := by
  unfold Weights.forPair Weights.read key
  rcases decode (y.1-x.1) with _|⟨b,v⟩ <;> rfl

lemma entry (k : Key s.m) (x y : s.Alt e) :
    s.block e k x y = 2*((if s.short e k (x+y) then 1 else 0)-s.trueP e) *
      sign ((s.untwisted e).beta (x+y) y) :=
  (s.untwisted e).reduced _ _ x y

def loadAt (f : s.Alt e) := 2*s.finalAmp e f none ^ 2 + 8*s.sumSq e f

lemma load_nonneg (f : s.Alt e) : 0 ≤ s.loadAt e f := by
  unfold loadAt sumSq
  positivity

lemma aggregate :
    (2:ℝ) • ((s.weights e).root^2) + ∑ i : Piece s.m, (8*(i.len:ℝ)) •
      (∑ σ, ((s.weights e).band i σ)^2) = (s.untwisted e).calcM (s.loadAt e) := by
  simp only [weights,block,Resolution.sq_calc,Resolution.smul_calc,Resolution.sum_calc,
    Resolution.add_calc]
  congr 1
  funext f
  simp only [loadAt,sumSq,Finset.mul_sum,mul_assoc]

end Sheet

end FlatGraphs.Strips
end

/-! ## Norm bounds for products and the cyclic weighted square -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Fourier Finset

open scoped Matrix.Norms.L2Operator Kronecker
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma first_norm (M : Matrix I I ℝ) : ‖M ⊗ₖ (1 : Matrix J J ℝ)‖ ≤ ‖M‖ := by
  have eq : M ⊗ₖ (1 : Matrix J J ℝ) = along (Equiv.prodComm I J) (Equiv.prodComm I J) M := by
    ext x y
    simp [along, Matrix.one_apply, mul_ite]
  rw [eq]
  exact along_norm _ _ _

lemma second_norm (M : Matrix I I ℝ) : ‖(1 : Matrix J J ℝ) ⊗ₖ M‖ ≤ ‖M‖ := by
  have eq : (1 : Matrix J J ℝ) ⊗ₖ M = along (Equiv.refl _) (Equiv.refl _) M := by
    ext x y
    simp [along, Matrix.one_apply, ite_mul]
  rw [eq]
  exact along_norm _ _ _

lemma prod_norm (M : Matrix I I ℝ) (N : Matrix J J ℝ) : ‖M ⊗ₖ N‖ ≤ ‖M‖*‖N‖ := by
  have eq : M ⊗ₖ N = (M ⊗ₖ (1 : Matrix J J ℝ)) * ((1 : Matrix I I ℝ) ⊗ₖ N) := by
    rw [← Matrix.mul_kronecker_mul,mul_one,one_mul]
  rw [eq]
  exact (norm_mul_le _ _).trans (mul_le_mul (first_norm _) (second_norm _)
    (norm_nonneg _) (norm_nonneg _))

lemma norm_gram (M : Matrix I I ℝ) : ‖M‖^2 = ‖M*Mᵀ‖ := by
  have h := l2_opNorm_conjTranspose_mul_self Mᵀ
  have he := l2_opNorm_conjTranspose M
  rw [conjTranspose_eq_transpose_of_trivial] at he h
  rw [transpose_transpose,he] at h
  rw [sq,h]

namespace Weyl.Frame
open Chain
variable {W : Type*} [AddCommGroup W] [Module Bit W] [Fintype W] [DecidableEq W]
    {m : ℕ} {B : Form W} (a : Frame B (intervals m) (height m))
theorem gram_control (C : Weights m I) :
    ‖a.array C‖^2 ≤ ‖(2:ℝ) • (C.root^2) + ∑ i : Piece m, (8*(i.len:ℝ)) •
      (∑ σ, (C.band i σ)^2)‖ := by
  rw [norm_gram,a.square]
  exact second_norm _

end Weyl.Frame

end FlatGraphs.Strips
end

/-! ## Restoring the shared terminal plane by a single real tensor factor -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

namespace Sheet
variable (s : Sheet)

open Weyl Weyl.Frame Matrix
open scoped Matrix.Norms.L2Operator Kronecker

variable {W : Type*} [AddCommGroup W] [Module Bit W] [Fintype W] [DecidableEq W]
    {B : Form W} (a : Frame B (intervals s.m) (height s.m)) (e : ℕ) (o : Terminal)

theorem trimmed_bound (hc : ∀ f, s.loadAt e f ≤ s.ceiling e) :
    ‖a.array (s.weights e)‖ ≤ Real.sqrt (s.ceiling e) := by
  apply Real.le_sqrt_of_sq_le
  refine (a.gram_control _).trans ?_
  rw [s.aggregate]
  exact Resolution.bound _ ((s.load_nonneg e 0).trans (hc _)) fun f => by
    rw [abs_of_nonneg (s.load_nonneg e f)]
    exact hc _

lemma unit_norm (t : Terminal) : ‖t.factor‖ = 1 := by
  have hp := norm_gram t.factor
  rw [t.orth,norm_one] at hp
  nlinarith only [hp,norm_nonneg t.factor]

abbrev Index (e : ℕ) (W : Type*) := Label s.m × W × s.Space e
abbrev Table (e : ℕ) (W : Type*) := Matrix (s.Index e W) (s.Index e W) ℝ

def slope (x y : s.Space e) := (s.untwisted e).beta x.1 y.1 + o.B x.2 y.2

def transform (g : Key s.m → s.Space e → ℝ) : s.Table e W :=
  Matrix.of fun x y => if y.2.1 = x.2.1+a.directed x.1 y.1 then
    sign (B (a.directed y.1 x.1) y.2.1) *
      sign (s.slope e o (x.2.2+y.2.2) y.2.2) * g (key x.1 y.1) (x.2.2+y.2.2)
    else 0

def partialList (k : Key s.m) (z : s.Space e) :=
  (if s.short e k z.1 then 1 else 0)-s.trueP e
def wholeList (k : Key s.m) (z : s.Space e) :=
  (if s.chosen e k z then 1 else 0)-s.trueP e

def shuffle (W : Type*) : s.Index e W ≃ (Weyl.Point (Period s.m) W × s.Alt e) × EndPair :=
  ⟨fun x => (((x.1,x.2.1),x.2.2.1),x.2.2.2), fun x => (x.1.1.1,x.1.1.2,x.1.2,x.2),
    fun _ => rfl,fun _ => rfl⟩

omit [Fintype W] in
lemma restore (x y : s.Index e W) :
    s.transform a e o (s.partialList e) x y =
      (a.array (s.weights e) ⊗ₖ o.factor) (s.shuffle e W x) (s.shuffle e W y) := by
  simp only [transform,of_apply,Matrix.kroneckerMap_apply,shuffle,Equiv.coe_fn_mk,
    array,Terminal.factor,s.fetch,s.entry,partialList,slope,sign_add,Prod.fst_add,Prod.snd_add]
  split <;> ring

end Sheet

end FlatGraphs.Strips
end

/-! ## Operator control by absolute row and column totals in the two orders -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Finset

open scoped Matrix.Norms.L2Operator
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem by_totals {A : Matrix I I ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ i, ∑ j, |A i j| ≤ C) (hc : ∀ j, ∑ i, |A i j| ≤ C) :
    ‖A‖ ≤ C := by
  let M := Matrix.of fun i j => |A i j|
  have h : ‖A‖ ≤ ‖M‖ := norm_domination (fun i j => le_rfl)
  refine h.trans ((norm_from_load (L:=C^2) (sq_nonneg _) (fun i j => abs_nonneg _) ?_).trans
    (Real.sqrt_sq hC).le)
  intro j
  calc
    _ ≤ ∑ i, C*M i j := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hr i) (abs_nonneg _)
    _ ≤ C^2 := by rw [← Finset.mul_sum,sq];exact mul_le_mul_of_nonneg_left (hc j) hC

theorem via_relabel {J : Type*} [Fintype J] [DecidableEq J] [Nonempty I]
    (A : Matrix I I ℝ) (M : Matrix J J ℝ) (e : I ≃ J)
    (h : ∀ i j, A i j = M (e i) (e j)) : ‖A‖ ≤ ‖M‖ := by
  have eq : A = M.submatrix e.toEmbedding e.toEmbedding := Matrix.ext h
  rw [eq]
  exact norm_compress _ _

end FlatGraphs.Strips
end

/-! ## The omitted terminal entries cost at most three per type in both orders -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 700000

namespace Sheet
variable (s : Sheet)

open Weyl Weyl.Frame Matrix
open scoped Matrix.Norms.L2Operator Kronecker

variable {W : Type*} [AddCommGroup W] [Module Bit W] [Fintype W] [DecidableEq W]
    {B : Form W} (a : Frame B (intervals s.m) (height s.m)) (e : ℕ) (o : Terminal)

lemma types : Fintype.card (Label s.m) = s.T := by
  unfold Label Period
  rw [Fintype.card_prod,Fintype.card_fin,show Fintype.card Bit = 2 from ZMod.card 2,Chain.size,T]
  ring

def dropList (k : Key s.m) (z : s.Space e) : ℝ :=
  if s.miss e k z then 1 else 0

lemma drawn (k : Key s.m) (z : s.Space e) :
    s.wholeList e k z - s.partialList e k z = s.dropList e k z := by
  by_cases h : s.short e k z.1
  · simp [wholeList,partialList,dropList,miss,h,s.takes e k z h]
  simp [wholeList,partialList,dropList,miss,h]

def missBlock : s.Table e W :=
  s.transform a e o (s.wholeList e) - s.transform a e o (s.partialList e)

omit [Fintype W] in
lemma residual (x y : s.Index e W) :
    |s.missBlock a e o x y| = if y.2.1=x.2.1+a.directed x.1 y.1 then
      s.dropList e (key x.1 y.1) (x.2.2+y.2.2) else 0 := by
  simp only [missBlock,Matrix.sub_apply,transform,of_apply]
  split
  · rw [← mul_sub,s.drawn,abs_mul,abs_mul,abs_sign,abs_sign,one_mul,one_mul]
    unfold dropList
    split <;> simp
  simp

omit [Module Bit W] in
lemma disappear (v : s.Valid) (x : s.Index e W)
    (g : Label s.m → W) (k : Label s.m → Key s.m) :
    (∑ y : s.Index e W, if y.2.1=x.2.1+g y.1 then
        s.dropList e (k y.1) (x.2.2+y.2.2) else 0) = (s.T:ℝ)*(s.t%4:ℕ) := by
  have hh (j : Label s.m) :
      (∑ z, s.dropList e (k j) (x.2.2+z)) = (s.t%4:ℕ) := by
    refine (Equiv.sum_comp (Equiv.addLeft x.2.2) (s.dropList e (k j))).trans ?_
    unfold dropList
    exact_mod_cast v.omitted e (k j)
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,← ite_sum_zero, sum_ite_eq', mem_univ, if_true,hh,
    sum_const, card_univ,s.types,nsmul_eq_mul]

end Sheet

end FlatGraphs.Strips
end

/-! ## The nominal list theorem, including the full reserve fragments -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Chain Strip Fourier Coarse

set_option synthInstance.maxSize 32000
set_option maxHeartbeats 700000

namespace Sheet
variable (s : Sheet)

open Weyl Weyl.Frame Matrix
open scoped Matrix.Norms.L2Operator Kronecker

variable {W : Type*} [AddCommGroup W] [Module Bit W] [Fintype W] [DecidableEq W]
    {B : Form W} (a : Frame B (intervals s.m) (height s.m)) (e : ℕ) (o : Terminal)

omit [Fintype W] [DecidableEq W] in
lemma move_across (x y u : W) : y=x+u ↔ x=y+u := by
  constructor
  · rintro rfl;rw [add_assoc,Twisted.twice,add_zero]
  · rintro rfl;rw [add_assoc,Twisted.twice,add_zero]

lemma delta_norm (v : s.Valid) : ‖s.missBlock a e o‖ ≤ 3*s.T := by
  have ht : (s.T:ℝ)*(s.t%4:ℕ) ≤ 3*s.T := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show s.t%4 ≤ 3 by omega))
      (Nat.cast_nonneg _)
  apply by_totals (by positivity)
  · intro x
    simp only [s.residual]
    exact (s.disappear e v x (a.directed x.1) (key x.1)).le.trans ht
  intro y
  refine le_trans (le_of_eq ?_) ((s.disappear e v y (fun i => a.directed i y.1)
      (fun i => key i y.1)).le.trans ht)
  refine sum_congr rfl fun x _ => ?_
  rw [s.residual,add_comm x.2.2 y.2.2]
  exact if_congr (move_across _ _ _) rfl rfl

theorem lists (v : s.Valid) (hc : ∀ f, s.loadAt e f ≤ s.ceiling e) :
    ‖s.transform a e o (s.wholeList e)‖ ≤ Real.sqrt (s.ceiling e)+3*s.T := by
  have h : ‖s.transform a e o (s.partialList e)‖ ≤ Real.sqrt (s.ceiling e) := by
    refine (via_relabel _ _ (s.shuffle e W) (s.restore a e o)).trans
      ((prod_norm _ _).trans ?_)
    rw [unit_norm,mul_one]
    exact s.trimmed_bound a e hc
  rw [← add_sub_cancel_left (s.transform a e o (s.partialList e)) (s.transform a e o (s.wholeList e)),add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add h (s.delta_norm a e o v))

end Sheet

end FlatGraphs.Strips
end
