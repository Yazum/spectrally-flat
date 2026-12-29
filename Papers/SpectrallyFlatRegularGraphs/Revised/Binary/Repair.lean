import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Position
import Papers.SpectrallyFlatRegularGraphs.Revised.Repair.Theorem

/-! ## Compress both summands through one order embedding -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

lemma embed (n : ℕ) (hn : n ≤ d.capacity) (p : ℝ) :
    let a : Fin n ↪ Place s E j := ⟨fun z => d.locate z.val,d.locate_inj hn⟩
    Rect.realBoard (d.matrix n) - flat p =
      (sheetGraph d.cell - flat p).submatrix a a := by
  intro a
  ext x y
  rfl

lemma compress (n : ℕ) (hn : n ≤ d.capacity) (hp : 0<n) (p : ℝ) :
    ‖Rect.realBoard (d.matrix n) - flat p‖ ≤ ‖sheetGraph d.cell - flat p‖ := by
  letI : Nonempty (Fin n) := ⟨⟨0,hp⟩⟩
  rw [d.embed n hn]
  exact norm_compress _ _

end Deck

end FlatGraphs.Strips
end

/-! ## Cost of replacing the combined center on the first n positions -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

open scoped Matrix.Norms.L2Operator

lemma positive_load : 0 ≤ i.load := by unfold load;positivity

lemma load_add : i.load ≤ (i.t:ℝ)+1 := by
  exact add_le_add le_rfl ((div_le_one i.SR).mpr (by
    by_cases hm : 0 < i.M
    · exact_mod_cast (i.rem_lt hm).le
    · have : i.M=0 := by omega
      simp [quota,this]))

lemma fraction :
    (i.M:ℝ) ≤ (i.n:ℝ)/i.Q ∧ (i.n:ℝ)/i.Q < i.M+1 := by
  constructor
  · exact (le_div_iff₀ i.QR).mpr (by exact_mod_cast Nat.div_mul_le_self _ _)
  exact (div_lt_iff₀ i.QR).mpr
    (by exact_mod_cast (Nat.div_lt_iff_lt_mul i.Qpos).mp (Nat.lt_succ_self i.M))

def centerCost := (i.R:ℝ)+i.M/i.S+i.t+1

namespace Pass
variable {i} (p : i.Pass)
include p
lemma center : |i.n*(i.load/i.Q) - i.d| ≤ i.centerCost := by
  rw [← mul_div_assoc,← div_mul_eq_mul_div,abs_le]
  have h₁ := mul_le_mul_of_nonneg_right i.fraction.1 i.positive_load
  have h₂ := mul_le_mul_of_nonneg_right i.fraction.2.le i.positive_load
  unfold centerCost
  constructor <;> linarith only [h₁,h₂,p.load_range.1,p.load_range.2,i.load_add,
    Nat.cast_nonneg (α:=ℝ) i.R,Nat.cast_nonneg (α:=ℝ) i.t,div_nonneg
      (Nat.cast_nonneg (α:=ℝ) i.M) i.SR.le]

theorem move : ‖(flat (i.load/i.Q) - flat i.p : Matrix (Fin i.n) (Fin i.n) ℝ)‖ ≤ i.centerCost := by
  rw [show (flat (i.load/i.Q) - flat i.p : Matrix (Fin i.n) (Fin i.n) ℝ) = flat (i.load/i.Q-i.p) by ext;rfl]
  apply (flat_norm _).trans
  rw [Fintype.card_fin]
  conv_lhs => lhs; rw [← abs_of_nonneg i.nR.le]
  rw [← abs_mul,mul_sub,Input.p,mul_div_cancel₀ _ i.nR.ne']
  exact p.center

lemma tiny : i.centerCost ≤ 2*i.R := by
  unfold centerCost
  have hr : 500 ≤ (i.R:ℝ) := by exact_mod_cast p.minR
  linarith only [p.row_check,hr,Nat.cast_nonneg (α:=ℝ) i.S]

end Pass

end Input

end FlatGraphs.Strips
end

/-! ## Complete cells and the two endpoint errors in a short interval -/
noncomputable section
namespace FlatGraphs.Strips
open Rect Finset

namespace Rank

lemma bounded_change {g : ℕ → ℕ} (hg : ∀ i, g i ≤ 1) {l r : ℕ} (h : l ≤ r) :
    (∑ i ∈ range l, g i) ≤ ∑ i ∈ range r, g i ∧
    ∑ i ∈ range r, g i ≤ (∑ i ∈ range l, g i)+(r-l) := by
  refine ⟨sum_le_sum_of_subset (range_mono h),?_⟩
  have hm : (∑ i ∈ range (r-l), g (l+i)) ≤ r-l := by
    simpa using (sum_le_sum (s:=range (r-l)) (fun i _ => hg (l+i)))
  have hr := sum_range_add g l (r-l)
  rw [Nat.add_sub_of_le h] at hr
  rw [hr]
  exact Nat.add_le_add_left hm _

lemma step_error {m t a p Q : ℝ} (ha : 0 ≤ a) (hb : a ≤ m) :
    |m*t+a-p*(m*Q)| ≤ m*(|t-p*Q|+1) := by
  rw [show m*t+a-p*(m*Q) = m*(t-p*Q)+a by ring,mul_add m _ 1,mul_one]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (ha.trans hb),abs_of_nonneg ha]
  exact add_le_add le_rfl hb

lemma edge_error {p Q a r t : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (ht : a ≤ t+1) (hq : r ≤ Q) : |a-p*r| ≤ t+1+p*Q := by
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg ha,abs_of_nonneg (mul_nonneg hp hr)]
  exact add_le_add ht (mul_le_mul_of_nonneg_left hq hp)

lemma whole_error {m n p Q g l r a b t : ℝ}
    (hp : 0 ≤ p) (hq : 0 < Q) (hg : 0 ≤ g) (hm : g ≤ m)
    (hl : 0 ≤ l) (hl' : l ≤ Q) (hr : 0 ≤ r) (hr' : r ≤ Q)
    (ha : 0 ≤ a) (ha' : a ≤ t+1) (hb : 0 ≤ b) (hb' : b ≤ t+1)
    (hu : m*Q+r-l ≤ n) :
    |m*t+g+b-a-p*(m*Q+r-l)| ≤ (n/Q+2)*(|t-p*Q|+1)+2*(t+1+p*Q) := by
  have hc : m ≤ n/Q+2 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hq];linarith
  have he := (step_error (t:=t) (p:=p) (Q:=Q) hg hm).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [show m*t+g+b-a-p*(m*Q+r-l)=(m*t+g-p*(m*Q))+((b-p*r)-(a-p*l)) by ring,two_mul]
  exact (abs_add_le _ _).trans (add_le_add he ((abs_sub _ _).trans (add_le_add
    (edge_error hp hb hr hb' hr') (edge_error hp ha hl ha' hl'))))

end Rank

end FlatGraphs.Strips
end

/-! ## Subtracting bounded prefix fragments, including prefixes in the same cell -/
noncomputable section
namespace FlatGraphs.Strips
open Rect Finset

namespace Rank

lemma split_error {Q z t x y : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hQ : 0 < Q) (hxy : x ≤ y) (hz : y-x ≤ z)
    {f g : ℕ → ℕ} (he : ∀ i, ∑ j ∈ range Q, f (i*Q+j) = t+g i)
    (hg : ∀ i, g i ≤ 1) :
    |(↑(∑ i ∈ range y, f i):ℝ)-↑(∑ i ∈ range x, f i)-p*(y-x:ℕ)| ≤
      (z/(Q:ℝ)+2)*(|(t:ℝ)-p*Q|+1)+2*(t+1+p*Q) := by
  obtain ⟨a, ha, hx⟩ := row_bounds hQ he x
  obtain ⟨b, hb, hy⟩ := row_bounds hQ he y
  have hm : x/Q ≤ y/Q := Nat.div_le_div_right hxy
  obtain ⟨h₁,h₂⟩ := bounded_change hg hm
  have hΔ : ((y/Q:ℕ):ℝ)*Q+↑(y%Q) - (↑(x/Q:ℕ)* (Q:ℝ)+↑(x%Q)) = ↑(y-x:ℕ) := by
    rw [← Nat.cast_mul,← Nat.cast_add,← Nat.cast_mul,← Nat.cast_add,
      Summaries.chop,Summaries.chop,Nat.cast_sub hxy]
  have hd : (↑(y/Q:ℕ)-↑(x/Q:ℕ))*(Q:ℝ)+↑(y%Q)-↑(x%Q) ≤ z :=
    by have : (↑(y-x:ℕ):ℝ) ≤ z := by exact_mod_cast hz
       linarith only [this,hΔ]
  have hs : (↑(∑ i ∈ range (y/Q), g i):ℝ) - ↑(∑ i ∈ range (x/Q), g i) ≤
      ↑(y/Q:ℕ) - (↑(x/Q:ℕ):ℝ) := by
    have h' : (↑(∑ i ∈ range (y/Q), g i):ℝ) ≤
        ↑(∑ i ∈ range (x/Q), g i)+(↑(y/Q:ℕ)-↑(x/Q:ℕ)) := by
      rw [← Nat.cast_sub hm]
      exact_mod_cast h₂
    linarith only [h']
  have h := whole_error (t:=t) (b:=b) (a:=a) hp (by exact_mod_cast hQ)
    (sub_nonneg.mpr (by exact_mod_cast h₁)) hs (Nat.cast_nonneg _)
    (by exact_mod_cast (Nat.mod_lt x hQ).le) (Nat.cast_nonneg _)
    (by exact_mod_cast (Nat.mod_lt y hQ).le) (Nat.cast_nonneg _)
    (by exact_mod_cast ha.trans (Nat.add_le_add_left (hg _) t)) (Nat.cast_nonneg _)
    (by exact_mod_cast hb.trans (Nat.add_le_add_left (hg _) t)) hd
  rw [hx,hy,← hΔ,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  convert h using 2
  all_goals ring

end Rank

end FlatGraphs.Strips
end

/-! ## A row meets at most one incomplete supercell, including the last activation -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

theorem brackets {n : ℕ} (a : Fin n) :
    let k := n/d.labels
    let h := k/d.cells
    k*s.t+h*d.quota ≤ ∑ j, d.matrix n a j ∧
      (∑ j, d.matrix n a j) ≤ k*s.t+(h+1)*d.quota+s.t := by
  let k := n/d.labels
  let h := k/d.cells
  let f := d.gifts (a.val/d.labels)
  have h₀ : h*d.cells ≤ k := Nat.div_mul_le_self _ _
  have h₁ : k+1 ≤ (h+1)*d.cells :=
    (Nat.div_lt_iff_lt_mul (show 0 < d.cells from Fintype.card_pos)).mp (Nat.lt_succ_self _)
  have ha : h*d.quota ≤ ∑ i ∈ range k, f i := by
    rw [← d.all_gifts.whole (a.val/d.labels) h]
    exact sum_le_sum_of_subset (range_mono h₀)
  have hb : ∑ i ∈ range (k+1), f i ≤ (h+1)*d.quota := by
    rw [← d.all_gifts.whole (a.val/d.labels) (h+1)]
    exact sum_le_sum_of_subset (range_mono h₁)
  rw [sum_range_succ] at hb
  obtain ⟨r,hr,he⟩ := Rank.row_bounds (show 0<d.labels from Fintype.card_pos) (d.at_cell a) n
  have hs := d.row_prefix a (le_refl n)
  rw [Rect.row_sum,Rect.full] at hs
  dsimp only
  rw [hs,he]
  change r ≤ s.t+f k at hr
  change k*s.t+h*d.quota ≤ k*s.t+(∑ i ∈ range k, f i)+r ∧
    k*s.t+(∑ i ∈ range k, f i)+r ≤ k*s.t+(h+1)*d.quota+s.t
  omega

theorem row_control {n : ℕ} (a : Fin n) :
    |(↑(∑ y, d.matrix n a y):ℝ) - ↑(n/d.labels:ℕ)*((s.t:ℝ)+d.average)| ≤
      s.t+(d.cells:ℝ) := by
  let k := n/d.labels
  let h := k/d.cells
  have hq : (d.quota:ℝ) ≤ d.cells := by exact_mod_cast d.below.le
  have hp : (0:ℝ) < d.cells := by exact_mod_cast Fintype.card_pos
  have hl : (h:ℝ) ≤ k/(d.cells:ℝ) := (le_div_iff₀ hp).mpr
    (by exact_mod_cast Nat.div_mul_le_self _ _)
  have hu : (k:ℝ)/d.cells < h+1 := (div_lt_iff₀ hp).mpr
    (by exact_mod_cast (Nat.div_lt_iff_lt_mul (show 0 < d.cells from Fintype.card_pos)).mp (Nat.lt_succ_self h))
  have h₁ : (k:ℝ)*s.t+h*d.quota ≤ ↑(∑ y, d.matrix n a y) := by
    exact_mod_cast (d.brackets a).1
  have h₂ : (↑(∑ y, d.matrix n a y):ℝ) ≤ (k:ℝ)*s.t+(h+1:ℝ)*d.quota+s.t := by
    exact_mod_cast (d.brackets a).2
  have hm := mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α:=ℝ) d.quota)
  have hx := mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α:=ℝ) d.quota)
  change |(↑(∑ y, d.matrix n a y):ℝ) - k*((s.t:ℝ)+d.quota/d.cells)| ≤ _
  rw [mul_add,← mul_div_assoc,← div_mul_eq_mul_div,abs_le]
  constructor <;> linarith only [hq,h₁,h₂,hm,hx,Nat.cast_nonneg (α:=ℝ) s.t]

end Deck

end FlatGraphs.Strips
end

/-! ## Both finite row tests give the actual repair preconditions -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Coarse Quad Deck

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option exponentiation.threshold 9000
open scoped Matrix.Norms.L2Operator

namespace Trial
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {i : Input} (r : Trial E L i)

lemma row (a : Fin i.n) :
    |(↑(∑ y, r.raw a y):ℝ)-((i.d:ℝ)-i.R)| ≤ i.R/20 := by
  have hh := r.d.row_control a
  rw [r.labels,r.density,r.cells] at hh
  change |(↑(∑ y, r.raw a y):ℝ)-i.M*i.load| ≤ i.t+(i.S:ℝ) at hh
  apply (abs_sub_le _ (i.M*i.load) _).trans
  apply le_trans _ r.p.row_check
  refine add_le_add hh ?_
  rw [abs_sub_comm,abs_of_nonneg r.p.load_range.1]
  exact r.p.load_range.2.le

lemma band (a : Fin i.n) (x y : ℕ) (hxy : x ≤ y) (hy : y ≤ i.n) (hz : y-x ≤ 60*i.R) :
    |(↑(Rect.edges r.raw a (a.val+1) x y):ℝ)-i.p*(y-x:ℕ)| ≤ i.R/20 := by
  rw [r.d.project a hy hxy]
  have h := Rank.split_error i.p_pos.le (show 0 < r.d.labels from Fintype.card_pos)
    hxy hz (r.d.at_cell a) (r.d.one _)
  rw [r.labels,Nat.cast_mul,Nat.cast_ofNat] at h
  exact h.trans r.p.band_check

theorem ready (he : Even (i.n*i.d)) : Triangle.Valid r.raw i.d i.R i.p :=
  ⟨r.p.minR,r.p.span,he,i.p_pos.le,i.p_half,⟨r.d.binary _,r.row,r.band⟩⟩

end Trial

end FlatGraphs.Strips
end

/-! ## Compression and change of center on the actual truncated graph -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Coarse Quad Deck

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option exponentiation.threshold 9000
open scoped Matrix.Norms.L2Operator

namespace Trial
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {i : Input} (r : Trial E L i)

abbrev estimate := budget r.p.sheet E i.precede (i.b-i.ell) + r.p.sheet.T * quotaBound r.d.ord
def out (he : Even (i.n*i.d)) := (r.ready he).output

theorem compressed :
    ‖Rect.realBoard r.raw - flat (i.load/i.Q)‖ ≤ r.estimate := by
  apply (r.d.compress i.n r.fits i.npos (i.load/i.Q)).trans
  rw [← r.total]
  exact r.d.both_bound r.p.ceiling_bound

theorem finite_loss (he : Even (i.n*i.d)) :
    radius (r.out he).oracle.graph i.d ≤
      r.estimate + i.centerCost + 60*i.R + 2 := by
  rw [radius,centered,Fintype.card_fin]
  have h₁ := (r.ready he).regularize.2.1
  have h₂ := r.compressed
  have h₃ := r.p.move
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Rect.realBoard r.raw) _).trans
  refine (add_le_add (show ‖(r.out he).oracle.graph.adjMatrix ℝ-Rect.realBoard r.raw‖ ≤ _ from h₁)
    (norm_sub_le_norm_sub_add_norm_sub _ (flat (i.load/i.Q)) _)).trans ?_
  exact (add_le_add le_rfl (add_le_add h₂ h₃)).trans (by linarith)

end Trial

end FlatGraphs.Strips
end
