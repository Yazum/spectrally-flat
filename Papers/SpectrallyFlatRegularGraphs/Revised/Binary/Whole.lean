import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Lanes

/-! ## Effect of each changed first word on a nonprincipal response -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

def tone (μ : Letter E j) : Square (Site s E) := Matrix.of fun x y =>
  ∑ z, if d.b.uses x.1 y.1 z then sign (pairing μ (d.actual x y z)) else 0

def slab (μ : Letter E j) := d.K.nominal d.b.code d.b.diff d.tail μ

def piece (μ : Letter E j) (p q : Label s.m) (z : E) :=
  d.K.restricted (d.tail.freq μ) (d.b.code p q) (d.b.code q p) z

def newSign (μ : Letter E j) (p q : Label s.m) (z : E) :=
  sign (tr (μ.1*d.f.point ((d.b.roster p q).rank z)))

lemma original (μ : Letter E j) (x y : Site s E) (z : E) :
    pairing μ (d.origin x y z) = tr (d.K.phase (d.tail.freq μ) x.2 y.2
      (d.b.code x.1 y.1) (d.b.code y.1 x.1) z) := d.K.func_character _ _ _ _ _ _ _

lemma added {x y : Site s E} (h : lane x.2=lane y.2) (z : E) :
    d.actual x y z = d.origin x y z + (d.f.point ((d.b.roster x.1 y.1).rank z),0) := by
  rw [actual,if_pos h]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add,d.exception h z]
  rw [Prod.snd_add];simp

lemma newSign_at (μ : Letter E j) {x y : Site s E} (h : lane x.2=lane y.2) (z : E) :
    sign (pairing μ (d.actual x y z)) =
      d.newSign μ x.1 y.1 z * sign (pairing μ (d.origin x y z)) := by
  rw [d.added h,pair_sum,sign_add,mul_comm]
  simp [pairing,newSign]

lemma added_cost (μ : Letter E j) (x y : Site s E) (z : E) :
    sign (pairing μ (d.actual x y z)) - sign (pairing μ (d.origin x y z)) =
    (d.newSign μ x.1 y.1 z - 1)* d.piece μ x.1 y.1 z x.2 y.2 := by
  rw [piece,Constant.restricted,of_apply]
  split
  · next h => rw [d.newSign_at μ h,d.original];ring
  next h => rw [actual,if_neg h,sub_self,mul_zero]

def edits (μ : Letter E j) (p q : Label s.m) :=
  ∑ z, if d.b.uses p q z then (d.newSign μ p q z - 1) • (d.piece μ p q z) else 0

def entire (μ : Letter E j) (p q : Label s.m) :=
  d.K.allSlopes (d.tail.freq μ) (d.b.code p q) (d.b.code q p)

lemma account (μ : Letter E j) (p q : Label s.m) :
    cut (d.tone μ - d.slab μ) p q =
      d.edits μ p q + s.trueP e • d.entire μ p q := by
  ext x y
  simp only [cut,of_apply,Matrix.sub_apply,tone,slab,Constant.nominal,Board.diff,edits,
    Matrix.sum_apply,Matrix.add_apply,entire,Constant.allSlopes,smul_apply,smul_eq_mul,
    Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : d.b.uses p q z
  · rw [if_pos h,if_pos h,if_pos h,smul_apply,smul_eq_mul]
    have he := d.added_cost μ (p,x) (q,y) z
    rw [← d.K.func_character]
    simp only [origin] at he
    linear_combination he
  rw [if_neg h,if_neg h,if_neg h,Matrix.zero_apply,← d.K.func_character]
  ring

end Deck

end FlatGraphs.Strips
end

/-! ## The entire edited prefix on a corresponding pair of cosets -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

lemma rematch {μ : Letter E j} (h : μ.2=0) (p q : Label s.m) (z : E) :
    d.piece μ p q z = d.piece μ p q 0 := by
  rw [piece,piece,Portion.freq,h,map_zero]
  exact d.K.fixed_equal _ _ _ _

lemma repay {μ : Letter E j} (h : μ.2=0) (ha : μ.1≠0) (p q : Label s.m) :
    s.trueP e • d.entire μ p q = (s.t:ℝ) • d.piece μ p q 0 := by
  rw [piece,entire,Portion.freq,h,map_zero,d.K.all_equal ha,smul_smul,
    Sheet.trueP,← d.b.card,div_mul_cancel₀ _ (by positivity)]

def sumFan (a : E) := ∑ i ∈ range s.t, sign (tr (a*d.f.point i))

lemma partial_sum (μ : Letter E j) (p q : Label s.m) :
    (∑ z, if d.b.uses p q z then d.newSign μ p q z else 0) = d.sumFan μ.1 := by
  rw [← show (d.b.roster p q).keep = d.b.uses p q from rfl,(d.b.roster p q).evaluate]
  apply sum_congr rfl
  intro i hi
  rw [newSign,((d.b.roster p q).exact_at i (mem_range.mp hi)).2.1]

lemma combine {μ : Letter E j} (h : μ.2=0) (ha : μ.1≠0) (p q : Label s.m) :
    cut (d.tone μ - d.slab μ) p q = d.sumFan μ.1 • d.piece μ p q 0 := by
  rw [d.account,d.repay h ha,← d.partial_sum μ p q,edits]
  have hs : (∑ z, if d.b.uses p q z then (1:ℝ) else 0) = s.t := by
    exact_mod_cast d.b.uses_card p q
  rw [← hs, Finset.sum_smul,Finset.sum_smul,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [d.rematch h p q z]
  split <;> simp [sub_smul]

theorem tight {μ : Letter E j} (hμ : μ≠0) (h : μ.2=0) (p q : Label s.m) :
    ‖cut (d.tone μ - d.slab μ) p q‖ ≤ 2*(Fintype.card E:ℝ) := by
  have ha : μ.1≠0 := fun hx => hμ (Prod.ext hx h)
  have h₀ : dot E μ.1 ≠ 0 := fun hx => ha (dot_nd.1 _ fun x => by rw [hx]; rfl)
  have he : |d.sumFan μ.1| ≤ 2*Real.sqrt (Fintype.card E) := d.f.character h₀ d.b.half
  rw [d.combine h ha,norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul he (d.K.restriction (u:=d.tail.freq μ) ha _ _ _)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_assoc,← sq,Real.sq_sqrt (by positivity)]

end Deck

end FlatGraphs.Strips
end

/-! ## Restoring all slopes, including frequencies blind to the first-coordinate edits -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

lemma per_entry (μ : Letter E j) (p q : Label s.m) (z : E) :
    ‖(d.newSign μ p q z-1) • d.piece μ p q z‖ ≤ 2*Real.sqrt (Fintype.card E) := by
  by_cases h : μ.1=0
  · simp [newSign,h,tr]
  have ht := d.K.restriction (u:=d.tail.freq μ) h (d.b.code p q) (d.b.code q p) z
  rw [norm_smul,Real.norm_eq_abs]
  refine mul_le_mul ?_ ht (norm_nonneg _) (by positivity)
  have hs : |d.newSign μ p q z| = 1 := abs_sign _
  linarith only [hs,abs_sub (d.newSign μ p q z) 1,abs_one (α:=ℝ)]

lemma edit_bound (μ : Letter E j) (p q : Label s.m) :
    ‖d.edits μ p q‖ ≤ 2*s.t*Real.sqrt (Fintype.card E) := by
  rw [edits,← sum_filter]
  apply (norm_sum_le _ _).trans
  refine (sum_le_sum fun z _ => d.per_entry μ p q z).trans ?_
  have ht : (univ.filter fun z => d.b.uses p q z).card=s.t := by
    simpa using d.b.uses_card p q
  rw [sum_const,ht,nsmul_eq_mul];exact le_of_eq (by ring)

lemma return_bound {μ : Letter E j} (hμ : μ≠0) (p q : Label s.m) :
    ‖s.trueP e • d.entire μ p q‖ ≤ s.t*Real.sqrt (Fintype.card E) := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (s.p0_nonneg e)]
  refine (mul_le_mul_of_nonneg_left (d.K.complete_bound (d.tail.freq_ne hμ) _ _)
    (s.p0_nonneg e)).trans ?_
  rw [Sheet.trueP,← d.b.card,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

lemma wide {μ : Letter E j} (hμ : μ≠0) (p q : Label s.m) :
    ‖cut (d.tone μ - d.slab μ) p q‖ ≤ 3*s.t*Real.sqrt (Fintype.card E) := by
  rw [d.account]
  exact (norm_add_le _ _).trans ((add_le_add (d.edit_bound μ p q)
    (d.return_bound hμ p q)).trans (le_of_eq (by ring)))

end Deck

end FlatGraphs.Strips
end

/-! ## Entries and exact degree of the matrix of whole matchings -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

def whole (x y : Site s E) (v : Letter E j) : ℕ :=
  ∑ z, if d.b.uses x.1 y.1 z ∧ d.actual x y z=v then 1 else 0

lemma whole_sym (x y : Site s E) (v : Letter E j) : d.whole y x v=d.whole x y v := by
  apply sum_congr rfl
  intro z _
  rw [d.b.same y.1 x.1,d.transpose]

lemma whole_le (x y : Site s E) (v : Letter E j) : d.whole x y v ≤ 1 := by
  rw [whole,← sum_filter,sum_const,smul_eq_mul,mul_one]
  refine card_le_one.mpr fun z hz w hw => ?_
  obtain ⟨_,hz,hv⟩ := mem_filter.mp hz
  obtain ⟨_,hw,hv'⟩ := mem_filter.mp hw
  exact d.collision_free x y hz hw (by rw [hv,hv'])

lemma blank (x y : Site s E) (v : Letter E j) (h : v.1 = d.spare x y) :
    d.whole x y v=0 := by
  apply sum_eq_zero
  intro z _
  exact if_neg fun ht => d.clear _ _ ht.1 ((congrArg Prod.fst ht.2).trans h)

lemma whole_degree (x y : Site s E) : ∑ v, d.whole x y v = s.t := by
  unfold whole
  rw [sum_comm]
  refine Eq.trans (sum_congr rfl fun z _ => ?_) (d.b.uses_card x.1 y.1)
  by_cases h : d.b.uses x.1 y.1 z <;> simp [h]

lemma whole_character (x y : Site s E) (μ : Letter E j) :
    ∑ v, (d.whole x y v:ℝ)*sign (pairing μ v) =
      ∑ z, if d.b.uses x.1 y.1 z then sign (pairing μ (d.actual x y z)) else 0 := by
  simp only [whole,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases h : d.b.uses x.1 y.1 z <;> simp [h,ite_mul]

end Deck

end FlatGraphs.Strips
end

/-! ## The whole matchings with exact center and both error regimes -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

def costAt (s : Sheet) (E : Type*) [Fintype E] (j : ℕ) :=
  if j=0 then 2*(Fintype.card E:ℝ) else 3*s.t*Real.sqrt (Fintype.card E)

def budget (s : Sheet) (E : Type*) [Fintype E] (e j : ℕ) :=
  (Fintype.card E:ℝ)*(Real.sqrt (s.ceiling e)+3*s.T) + s.T*costAt s E j

lemma tone_bound {μ : Letter E j} (hμ : μ≠0) (hc : ∀ f, s.loadAt e f ≤ s.ceiling e) :
    ‖d.tone μ‖ ≤ budget s E e j := by
  have hb := d.b.nominal_norm d.K d.tail hμ hc
  have h : ‖d.tone μ - d.slab μ‖ ≤ s.T*costAt s E j := by
    rw [← s.types]
    apply via_cuts
    · unfold costAt;split <;> positivity
    intro p q
    rw [costAt]
    split
    · next hj =>
      have hz : μ.2=0 := by
        funext a
        have := a.isLt
        omega
      exact d.tight hμ hz p q
    exact d.wide hμ p q
  rw [← add_sub_cancel_left (d.slab μ) (d.tone μ),add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add hb h)

theorem whole_bound (hc : ∀ f, s.loadAt e f ≤ s.ceiling e) :
    ‖sheetGraph d.whole - flat ((s.t:ℝ)/Fintype.card (Letter E j))‖ ≤ budget s E e j := by
  apply by_letters (B:=d.tone) d.whole_character
  · unfold budget costAt;split <;> positivity
  intro μ
  split
  · next h =>
    subst μ
    have ht : d.tone 0 = flat s.t := by
      ext x y
      simp only [tone,of_apply,pair_zero,sign_zero,flat_apply]
      exact_mod_cast d.b.uses_card x.1 y.1
    rw [ht,sub_self,norm_zero]
    unfold budget costAt;split <;> positivity
  next h =>
    rw [show (flat 0 : Square (Site s E))=0 by ext;simp,sub_zero]
    exact d.tone_bound h hc

end Deck

end FlatGraphs.Strips
end

/-! ## Fourier coefficients of the additional matching -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

def boost (μ : Letter E j) : Square (Site s E) :=
  Matrix.of fun x y => if d.paid x.2 y.2 then
    sign (pairing μ (d.missing x y (slot x.2 y.2))) else 0

def side (p q : Label s.m) (a : E) (x : Cell E) :=
  sign (tr (a * enter (d.b.code p q) (d.b.reserved p q) x))

lemma factor (p q : Label s.m) (μ : Letter E j) (x y : Cell E) :
    d.boost μ (p,x) (q,y) = d.side p q μ.1 x *
      d.pure (μ.1^2) (d.tail.put μ.2) x y * d.side q p μ.1 y := by
  simp only [boost,pure,of_apply]
  split
  · simp only [side,missing,pairing,d.tail.adjoint,spare,origin,Constant.func,first,
      d.b.same_spare q p,mul_add,show ∀ a b : E, tr (a+b) = tr a+tr b from fun a b => map_add _ a b,
      linearize,← sign_add]
    congr 1
    abel
  simp

def average := (d.quota:ℝ)/Fintype.card E

lemma central (μ : Letter E j) :
    d.center (μ.1^2) (d.tail.put μ.2) = if μ=0 then d.average else 0 := by
  have he : μ.1^2=0 ∧ d.tail.put μ.2=0 ↔ μ=0 :=
    ⟨fun h => Prod.ext (sq_eq_zero_iff.mp h.1)
      (d.tail.mono (by rw [h.2,Prod.snd_zero,map_zero])),
      by rintro rfl;simp⟩
  simp only [center,he,average]

lemma factor_norm (μ : Letter E j) (p q : Label s.m) :
    ‖cut (d.boost μ-flat (if μ=0 then d.average else 0)) p q‖ ≤ quotaBound d.ord := by
  have h := Modes.signed (d.pure (μ.1^2) (d.tail.put μ.2) -
    flat (d.center (μ.1^2) (d.tail.put μ.2))) (d.side p q μ.1) (d.side q p μ.1)
    (fun _ => abs_sign _) (fun _ => abs_sign _)
  refine le_trans (le_of_eq (congrArg (fun M : Square (Cell E) => ‖M‖) ?_))
    (h.trans (d.pure_bound _ _))
  ext x y
  simp only [cut,of_apply,Matrix.sub_apply,flat_apply,d.factor,d.central]
  split
  · next he => subst μ;simp [side,tr]
  simp

theorem aux_bound :
    ‖sheetGraph d.auxiliary - flat (d.average/Fintype.card (Letter E j))‖ ≤
      s.T*quotaBound d.ord := by
  apply by_letters (B:=d.boost) d.aux_character
  · unfold quotaBound;positivity
  intro μ
  rw [← s.types]
  exact via_cuts (by unfold quotaBound;positivity) (d.factor_norm μ)

end Deck

end FlatGraphs.Strips
end

/-! ## The binary table on all positions before taking the principal submatrix -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Weyl.Frame Quad Coarse

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
open scoped Matrix.Norms.L2Operator

namespace Deck
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {s : Sheet} {e j : ℕ} (d : Deck E L s e j)

def cell (x y : Site s E) (v : Letter E j) := d.whole x y v+d.auxiliary x y v

lemma cell_sym (x y : Site s E) (v : Letter E j) :
    d.cell y x v = d.cell x y v := by rw [cell,cell,d.whole_sym,d.aux_sym]

lemma simple (x y : Site s E) (v : Letter E j) : d.cell x y v ≤ 1 := by
  unfold cell auxiliary
  split
  · next h =>
    rw [d.blank x y v (by rw [← h.2];rfl)]
  exact d.whole_le _ _ _

lemma degree (x y : Site s E) :
    ∑ v, d.cell x y v = s.t + if d.paid x.2 y.2 then 1 else 0 := by
  simp only [cell,sum_add_distrib,d.whole_degree,d.aux_sum]

def edge (x y : Place s E j) := d.cell x.1 y.1 (x.2+y.2)
lemma edge_sym (x y : Place s E j) : d.edge x y = d.edge y x := by
  rw [edge,edge,d.cell_sym,add_comm]

lemma per_cell (x : Place s E j) (y : Site s E) :
    ∑ v, d.edge x (y,v) = s.t + if d.paid x.1.2 y.2 then 1 else 0 :=
  (Equiv.sum_comp (Equiv.addLeft x.2) (d.cell x.1 y)).trans (d.degree x.1 y)

lemma per_supercell (x : Place s E j) (p : Label s.m) (u : E) :
    ∑ w, ∑ v, d.edge x ((p,u,w),v) = Fintype.card E*s.t+d.quota := by
  simp only [d.per_cell,sum_add_distrib,sum_const,card_univ,smul_eq_mul]
  rw [← d.one_strip x.1.2.1 u x.1.2.2]

theorem both_bound (hc : ∀ f, s.loadAt e f ≤ s.ceiling e) :
    ‖sheetGraph d.cell - flat (((s.t:ℝ)+d.average)/Fintype.card (Letter E j))‖ ≤
      budget s E e j + s.T*quotaBound d.ord := by
  have he : sheetGraph d.cell - flat (((s.t:ℝ)+d.average)/Fintype.card (Letter E j)) =
      sheetGraph d.whole - flat ((s.t:ℝ)/Fintype.card (Letter E j)) +
        (sheetGraph d.auxiliary - flat (d.average/Fintype.card (Letter E j))) := by
    ext x y
    simp only [sheetGraph,Matrix.sub_apply,Matrix.add_apply,of_apply,cell,Nat.cast_add,flat_apply,add_div]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (d.whole_bound hc) d.aux_bound)

end Deck

end FlatGraphs.Strips
end
