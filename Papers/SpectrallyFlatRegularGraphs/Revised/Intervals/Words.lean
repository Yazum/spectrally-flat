import Papers.SpectrallyFlatRegularGraphs.Revised.Intervals.Reflection
import Papers.SpectrallyFlatRegularGraphs.Revised.Intervals.Differences

/-! ## Weighted components and their squares on the actual cyclic address space -/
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
abbrev Box (m : ℕ) (I W : Type*) := Matrix (Point (Period m) W × I) (Point (Period m) W × I) ℝ

structure Weights (m : ℕ) (I : Type*) [Fintype I] where
  root : Matrix I I ℝ
  band : Piece m → Fin 256 → Matrix I I ℝ
  sy0 : rootᵀ = root
  sy : ∀ i s, (band i s)ᵀ = band i s
  c0 : ∀ i s, Commute root (band i s)
  comm : ∀ i s j t, Commute (band i s) (band j t)

variable (C : Weights m I)

def Weights.atBand (j : Band m) := C.band j.1 j.2.1

def line (j : Band m) :=
  a.packet (1:Period m) j.1.bit j.2.2 (j.beginAt • (1:Period m))

def atom (j : Band m × Bool) : Box m I W :=
  (mirror (a.line j.1) j.2 * a.ray (Period m) j.1.idx j.2) ⊗ₖ C.atBand j.1

def back (j : Band m × Bool) : Box m I W :=
  (mirror (a.line j.1) (!j.2) * a.ray (Period m) j.1.idx j.2) ⊗ₖ C.atBand j.1

lemma central (i j : Band m) (u v : Bool) :
    Commute (mirror (a.line i) u) (mirror (a.line j) v) :=
  a.packets i.1.index j.1.index _ _ _ _ _ _ _

lemma along (i j : Band m) (u v : Bool) :
    Commute (mirror (a.line i) u) (a.ray (Period m) j.idx v) :=
  a.packet_ray i.1.index j.bound _ _ _ _ _

lemma atom_tr (j : Band m × Bool) : (a.atom C j)ᵀ = a.back C j := by
  have hs : (C.atBand j.1)ᵀ = C.atBand j.1 := C.sy _ _
  rw [atom,back,tensor_tr,hs,transpose_mul,a.ray_tr j.1.bound,mirror_tr,
    (a.along j.1 j.1 (!j.2) j.2).eq]

lemma disjoint (i j : Band m × Bool) (h : i ≠ j) (u v : Bool) :
    let X := (mirror (a.line i.1) u * a.ray (Period m) i.1.idx i.2) ⊗ₖ C.atBand i.1
    let Y := (mirror (a.line j.1) v * a.ray (Period m) j.1.idx j.2) ⊗ₖ C.atBand j.1
    X * Y = -(Y*X) := by
  apply anticommute (a.along _ _ _ _).symm (a.along _ _ _ _).symm (a.central _ _ _ _)
      (C.comm _ _ _ _)
  apply a.ray_cross i.1.bound j.1.bound
  exact or_iff_not_imp_left.mpr fun h₁ h₂ => h (Prod.ext (Band.inj (not_not.mp h₁)) h₂)

lemma same_line (j : Band m × Bool) (u v : Bool) :
    let X := (mirror (a.line j.1) u * a.ray (Period m) j.1.idx j.2) ⊗ₖ C.atBand j.1
    let Y := (mirror (a.line j.1) v * a.ray (Period m) j.1.idx j.2) ⊗ₖ C.atBand j.1
    X*Y = (mirror (a.line j.1) u * mirror (a.line j.1) v) ⊗ₖ (C.atBand j.1 * C.atBand j.1) := by
  dsimp only
  rw [← mul_kronecker_mul, move _ _ _ _ (a.along _ _ _ _).symm,
    a.ray_sq j.1.bound,mul_one]

lemma atom_sq (j : Band m × Bool) :
    a.atom C j * a.atom C j =
      (mirror (a.line j.1) j.2 * mirror (a.line j.1) j.2) ⊗ₖ (C.atBand j.1 * C.atBand j.1) :=
  a.same_line C j j.2 j.2

lemma back_sq (j : Band m × Bool) :
    a.back C j * a.back C j =
      (mirror (a.line j.1) (!j.2) * mirror (a.line j.1) (!j.2)) ⊗ₖ (C.atBand j.1 * C.atBand j.1) :=
  a.same_line C j (!j.2) (!j.2)

def forward : Box m I W := ∑ j, a.atom C j

lemma backward : (a.forward C)ᵀ = ∑ j, a.back C j := by
  simp only [forward,transpose_sum,a.atom_tr]

theorem equal_sq : a.forward C * a.forward C = (a.forward C)ᵀ * (a.forward C)ᵀ := by
  rw [a.backward, forward, anti_square (a.atom C) (fun i j h => a.disjoint C i j h i.2 j.2),
    anti_square (a.back C) (fun i j h => a.disjoint C i j h (!i.2) (!j.2)),
    Fintype.sum_prod_type]
  conv => rhs; rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool,Fintype.sum_bool,add_comm]
  simp only [a.atom_sq, a.back_sq,Bool.not_false,Bool.not_true]

end Frame

end Weyl

end FlatGraphs.Strips
end

/-! ## Words at an arbitrary ordered type difference and the unique weight at both orientations -/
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
def core (d : Period m) (u : Bool) : W :=
  match decode d with
  | none => a.g
  | some (b,⟨j,z⟩) => a.offset j.1.bit z.val j.2.2 + a.side j.idx (if u then !b else b)

def word (d : Period m) (u : Bool) := (if u then a.c else 0) + a.core d u

def Weights.read (C : Weights m I) (d : Period m) :=
  match decode d with
  | none => C.root
  | some (_,v) => C.atBand v.1

theorem Weights.same (C : Weights m I) (d : Period m) : C.read (-d) = C.read d := by
  simp only [read, Chain.flip]
  rcases decode d with _|⟨b,v⟩ <;> rfl

omit [Fintype W] [DecidableEq W] in
theorem ordered (v : Offset m) (u : Bool) :
    let j := v.1
    let t := a.offset j.1.bit v.2.val j.2.2
    a.word (pos v) u =
      (if u then a.c else 0)+(t+a.side j.idx u) ∧
    a.word (-pos v) u =
      (if u then a.c else 0)+(t+a.side j.idx (!u)) := by
  have hp : decode (pos v) = some (false,v) := decode_encode (some (false,v))
  have hn : decode (-pos v) = some (true,v) := decode_encode (some (true,v))
  simp only [word,core,hp,hn]
  cases u <;> exact ⟨rfl,rfl⟩

omit [Fintype W] [DecidableEq W] in
theorem none_word (u : Bool) :
    a.word 0 u = (if u then a.c else 0)+a.g := by simp [word,core,decode]

omit [Fintype W] [DecidableEq W] in
lemma polar_core (d : Period m) (u : Bool) : B a.c (a.core d u) = 0 := by
  unfold core
  rcases decode d with _|⟨b,j,z⟩
  · exact a.zero_of_ne (by omega) (by omega) (by omega)
  dsimp only
  rw [map_add,a.apart le_rfl (by omega) (by omega) j.bound,
    a.late j.1.index z.val j.2.2 (intervals m) (by omega),add_zero]

lemma address_pos (v : Offset m) : pos v =
    v.1.beginAt • (1:Period m) + v.2.val • (1:Period m) := by
  rw [← add_smul]
  have ht : idAt v < 2*Chain.size m+1 := by have := idAt_range v;omega
  suffices hl : ∀ i, i < 2*Chain.size m+1 → (i • (1:Period m)).val = i by
    exact Fin.ext (hl (idAt v) ht).symm
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    have he : (1:Period m).val = 1%(2*Chain.size m+1) := rfl
    rw [succ_nsmul,Fin.val_add,ih (by omega),he, Nat.mod_eq_of_lt (show 1 < 2*Chain.size m+1 by omega),
      Nat.mod_eq_of_lt (by omega)]

end Frame

end Weyl

end FlatGraphs.Strips
end

/-! ## Reassociating the signed shift sum by intervals and both bit values -/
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

def plain (u : Bool) (d : Period m) : Box m I W :=
  unit B d 0 (a.core d u) (a.core (-d) u) ⊗ₖ C.read d

omit [Fintype W] in
lemma plain_zero (u : Bool) :
    a.plain C u 0 = (a.polar (Period m) 0 (intervals m+2)) ⊗ₖ C.root := by
  simp [plain,core,decode,Weights.read,polar,g]

lemma terms (v : Offset m) (b u : Bool) :
    let j := v.1
    let z := a.offset j.1.bit v.2.val j.2.2
    a.plain C u (if b then -pos v else pos v) =
      (unit B (if b then -pos v else pos v) 0 z z *
        a.ray (Period m) j.idx (if u then !b else b)) ⊗ₖ C.atBand j := by
  have hp : decode (pos v) = some (false,v) := decode_encode (some (false,v))
  have hn : decode (-pos v) = some (true,v) := decode_encode (some (true,v))
  have hx (t : Bool) : B (a.offset v.1.1.bit v.2.val v.1.2.2) (a.side v.1.idx t) = 0 := by
    rw [a.flip,a.side_late (a.late v.1.1.index _ _) v.1.bound]
  dsimp only
  rw [ray,mul,hx,sign_zero,one_smul,add_zero,add_zero]
  cases b <;> cases u <;> simp [plain,core,Weights.read,neg_neg,hp,hn]

omit [DecidableEq W] [Fintype I] [Module Bit W] [AddCommGroup W] in
lemma sum_tensor {J : Type*} [Fintype J] (A : J → Mat (Period m) W)
    (R : Mat (Period m) W) (C' : Matrix I I ℝ) :
    ∑ j, (A j * R) ⊗ₖ C' = ((∑ j, A j)*R) ⊗ₖ C' := by
  rw [Matrix.sum_mul]
  ext x y
  simp [Matrix.sum_apply,Matrix.kroneckerMap_apply,Finset.sum_mul]

lemma slice (j : Band m) (b u : Bool) :
    ∑ z : Fin j.len, a.plain C u (if b then -pos ⟨j,z⟩ else pos ⟨j,z⟩) =
      (mirror (a.line j) b * a.ray (Period m) j.idx (if u then !b else b)) ⊗ₖ C.atBand j := by
  simp only [a.terms]
  rw [sum_tensor,line,a.direction j.1.index,← Fin.sum_univ_eq_sum_range]
  simp only [address_pos]

end Frame

end Weyl

end FlatGraphs.Strips
end
