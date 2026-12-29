import Papers.SpectrallyFlatRegularGraphs.Revised.Intervals.Words

/-! ## Averaging over the two orientations and the common two-interval weight -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Fourier Finset

namespace Weyl

variable {W : Type*} [AddCommGroup W] [Module Bit W]

namespace Frame
open Chain
open scoped Kronecker

variable {m : ℕ} {I : Type*}
variable {B : Form W} (a : Frame B (intervals m) (height m))
    [Fintype W] [DecidableEq W] [Fintype I]
variable (C : Weights m I)

lemma line_gram (i : Band m) (b : Bool) :
    mirror (a.line i) b * mirror (a.line i) (!b) = gram (a.line i) := by
  cases b
  · rfl
  exact (a.central i i true false).eq

lemma atom_pair (j : Band m × Bool) :
    a.atom C j * a.back C j = gram (a.line j.1) ⊗ₖ (C.atBand j.1 * C.atBand j.1) ∧
    a.back C j * a.atom C j = gram (a.line j.1) ⊗ₖ (C.atBand j.1 * C.atBand j.1) := by
  have hf := a.line_gram j.1 (!j.2)
  rw [Bool.not_not] at hf
  exact ⟨(a.same_line C j j.2 (!j.2)).trans (by rw [a.line_gram]),
    (a.same_line C j (!j.2) j.2).trans (by rw [hf])⟩

lemma double_axis (j : Band m) :
    ∑ b : Bool, (a.atom C (j,b) * a.back C (j,b) + a.back C (j,b) * a.atom C (j,b)) =
      (4:ℝ) • (gram (a.line j) ⊗ₖ (C.atBand j * C.atBand j)) := by
  simp only [Fintype.sum_bool, (a.atom_pair C _).1, (a.atom_pair C _).2,
    show (4:ℝ) = 2+2 by norm_num,add_smul,two_smul]

lemma common_weight (i : Piece m) (s : Fin 256) :
    ∑ ε : Fin 2, (4:ℝ) • (gram (a.line (i,s,ε)) ⊗ₖ (C.atBand (i,s,ε) * C.atBand (i,s,ε))) =
    (1 : Mat (Period m) W) ⊗ₖ (((8:ℝ)*i.len) • ((C.band i s * C.band i s))) := by
  have h : gram (a.line (i,s,0)) + gram (a.line (i,s,1)) =
      (2*(2:ℝ)^i.bit) • (1 : Mat (Period m) W) := a.paired _ i.index _ _
  simp only [Fin.sum_univ_two,Weights.atBand,← smul_add,← add_kronecker,h,
    smul_kronecker,kronecker_smul,smul_smul,Piece.len,Nat.cast_pow,Nat.cast_ofNat]
  congr 1
  ring

def Weights.total := ∑ i : Piece m,
  (8*(i.len:ℝ)) • (∑ s, (C.band i s * C.band i s))

theorem polar_sum :
    a.forward C * (a.forward C)ᵀ + (a.forward C)ᵀ * a.forward C =
      (1 : Mat (Period m) W) ⊗ₖ C.total := by
  rw [a.backward,forward,diagonal (a.atom C) (a.back C) (fun i j h => a.disjoint C i j h i.2 (!j.2)),
    Fintype.sum_prod_type]
  simp only [a.double_axis]
  simp only [Fintype.sum_prod_type,a.common_weight]
  simp only [tensor_sum, ← Finset.smul_sum,Weights.total]

end Frame

end Weyl

end FlatGraphs.Strips
end

/-! ## The exceptional zero difference and the weighted square without choosing eigenvectors -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Fourier Finset

namespace Weyl

variable {W : Type*} [AddCommGroup W] [Module Bit W]

namespace Frame
open Chain
open scoped Kronecker

variable {m : ℕ} {I : Type*}
variable {B : Form W} (a : Frame B (intervals m) (height m))
    [Fintype W] [DecidableEq W] [Fintype I]
variable (C : Weights m I) [DecidableEq I]

def rootWord : Box m I W := a.polar (Period m) 0 (intervals m+2) ⊗ₖ C.root
def twist (I : Type*) [DecidableEq I] : Box m I W :=
  a.polar (Period m) 1 (intervals m) ⊗ₖ (1 : Matrix I I ℝ)

def combined : Box m I W :=
  a.rootWord C + a.forward C + a.twist I * (a.rootWord C + (a.forward C)ᵀ)

omit [DecidableEq I] in
lemma share (Z : Matrix I I ℝ) (hc : ∀ i s, Commute Z (C.band i s))
    (b : Bit) {l : ℕ} (hl : intervals m ≤ l) (hr : l ≤ intervals m+2)
    (hf : l ≠ intervals m+1) :
    Commute (a.polar (Period m) b l ⊗ₖ Z) (a.forward C) ∧
    Commute (a.polar (Period m) b l ⊗ₖ Z) (a.forward C)ᵀ := by
  rw [a.backward,forward]
  constructor <;> refine Commute.sum_right _ _ _ fun j _ => tensor_comm
    (Commute.mul_right (a.polar_packet j.1.1.index _ _ _ _ _ _)
      (a.polar_ray j.1.bound hl hr hf _ _)) (hc _ _)

theorem weighted_square :
    gram (a.combined C) = (1 : Mat (Period m) W) ⊗ₖ
      ((2:ℝ) • (C.root*C.root) + C.total) := by
  have hr : (a.rootWord C)ᵀ = -a.rootWord C := by
    rw [rootWord,tensor_tr,a.skew _ le_rfl,C.sy0,tensor_neg]
  have ht : (a.twist I)ᵀ = -a.twist I := by
    rw [twist,tensor_tr,a.skew _ (by omega),transpose_one,tensor_neg]
  have ho : a.twist I * (a.twist I)ᵀ = 1 := by
    rw [twist,tensor_tr,transpose_one,← mul_kronecker_mul,polar,orth,one_mul,
      one_kronecker_one]
  have hm : Commute (a.twist I) (a.rootWord C) :=
    tensor_comm (compatible _ _ _ _ _ _ _ _ _ (a.flip _ _)) (Commute.one_left _)
  have hs := a.share C 1 (fun _ _ => Commute.one_left _) 1 le_rfl (by omega) (by omega)
  have hk := a.share C C.root C.c0 0 (by omega) le_rfl (by omega)
  rw [combined,flip_zero _ _ _ _ hr ht ho rfl (a.equal_sq C) hm hs.1 hs.2 hk.1 hk.2,
    a.polar_sum,gram,rootWord,tensor_tr,C.sy0,← mul_kronecker_mul,polar,orth,
    two_smul,kronecker_add,kronecker_add]

end Frame

end Weyl

end FlatGraphs.Strips
end

/-! ## Reading the weighted operator in signed cyclic order -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Fourier Finset

namespace Weyl

variable {W : Type*} [AddCommGroup W] [Module Bit W]

namespace Frame
open Chain
open scoped Kronecker

variable {m : ℕ} {I : Type*}
variable {B : Form W} (a : Frame B (intervals m) (height m))
    [Fintype W] [DecidableEq W] [Fintype I]
variable (C : Weights m I) [DecidableEq I]

omit [DecidableEq I] in
lemma plain_pair (j : Band m) (u : Bool) :
    ∑ z : Fin j.len, (a.plain C u (pos ⟨j,z⟩) + a.plain C u (-pos ⟨j,z⟩)) =
      if u then ∑ b, a.back C (j,b) else ∑ b, a.atom C (j,b) := by
  have hp := a.slice C j false u
  have hn := a.slice C j true u
  rw [sum_add_distrib]
  cases u <;> simp only [Bool.false_eq_true,if_false,if_true,Fintype.sum_bool]
  · rw [add_comm]
    exact congrArg₂ (·+·) hn hp
  · exact congrArg₂ (·+·) hp hn

omit [DecidableEq I] in
lemma master_sum (u : Bool) :
    ∑ d, a.plain C u d = a.rootWord C + if u then (a.forward C)ᵀ else a.forward C := by
  rw [sum_cyclic,a.plain_zero,rootWord,a.backward,forward]
  congr 1
  cases u <;> simp only [a.plain_pair C, Bool.false_eq_true, if_true, if_false] <;>
    conv => rhs; rw [Fintype.sum_prod_type]

def emit (d : Period m) (t : Bit) : Box m I W :=
  unit B d t (a.word d (decide (t = 1))) (a.word (-d) (decide (t = 1))) ⊗ₖ C.read d

lemma emit_one (d : Period m) :
    a.twist I * a.plain C true d = a.emit C d 1 := by
  rw [twist,plain,← mul_kronecker_mul,one_mul,polar,mul]
  rw [a.polar_core]
  simp [emit,word,c]

omit [Fintype W] [DecidableEq I] in
lemma emit_zero (d : Period m) :
    a.plain C false d = a.emit C d 0 := by simp [plain,emit,word]

lemma packed :
    a.combined C = ∑ d : Period m, ∑ t : Bit, a.emit C d t := by
  have he : (univ : Finset Bit) = {0,1} := by decide
  rw [combined,show a.rootWord C+a.forward C = ∑ d, a.plain C false d from
      (a.master_sum C false).symm,show a.rootWord C+(a.forward C)ᵀ = ∑ d, a.plain C true d from
      (a.master_sum C true).symm, Matrix.mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun d _ => by rw [he,sum_pair (by decide),a.emit_one,a.emit_zero]

end Frame

end Weyl

end FlatGraphs.Strips
end

/-! ## The weighted square for the actual pair of directed words, §5.2 -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Fourier Finset

namespace Weyl

variable {W : Type*} [AddCommGroup W] [Module Bit W]

namespace Frame
open Chain
open scoped Kronecker

variable {m : ℕ} {I : Type*}
variable {B : Form W} (a : Frame B (intervals m) (height m))
    [Fintype W] [DecidableEq W] [Fintype I]
abbrev Label (m : ℕ) := Period m × Bit

def directed (x y : Label m) := a.word (y.1-x.1) (decide (x.2+y.2 = 1))

variable (C : Weights m I)

def Weights.forPair (x y : Label m) := C.read (y.1-x.1)

theorem Weights.reverse (x y : Label m) : C.forPair y x = C.forPair x y := by
  rw [forPair,forPair,← neg_sub,C.same]

/-- Weighted blocks. The first direction translates the column, the second signs it. -/
def array : Box m I W := Matrix.of fun x y =>
  if y.1.2 = x.1.2 + a.directed x.1.1 y.1.1 then
    sign (B (a.directed y.1.1 x.1.1) y.1.2) * C.forPair x.1.1 y.1.1 x.2 y.2 else 0

lemma encode_step {A : Type*} [AddCommGroup A] (x y d : A) :
    y = x+d ↔ d = y-x := by rw [eq_sub_iff_add_eq,add_comm d,eq_comm]

variable [DecidableEq I]
lemma entrywise : a.combined C = a.array C := by
  rw [a.packed]
  ext ⟨⟨⟨i,h⟩,x⟩,u⟩ ⟨⟨⟨j,t⟩,y⟩,v⟩
  simp only [Matrix.sum_apply,emit,unit,Matrix.kroneckerMap_apply,of_apply,Prod.mk_add_mk,
    Prod.mk.injEq,encode_step i j, encode_step h t]
  rw [sum_eq_single (j-i), sum_eq_single (t-h)]
  · simp [array,directed,Weights.forPair,neg_sub,sub_eq_add_neg t h,self_inv h,add_comm t h]
  · intro s _ hs; simp [hs]
  · simp
  · intro l _ hl; simp [hl]
  · simp

theorem square :
    (a.array C) * (a.array C)ᵀ = (1 : Mat (Period m) W) ⊗ₖ
      ((2:ℝ) • (C.root^2) + ∑ i : Piece m, (8*(i.len:ℝ)) • (∑ s, (C.band i s)^2)) := by
  rw [← a.entrywise]
  simp only [sq]
  exact a.weighted_square C

end Frame

end Weyl

end FlatGraphs.Strips
end
