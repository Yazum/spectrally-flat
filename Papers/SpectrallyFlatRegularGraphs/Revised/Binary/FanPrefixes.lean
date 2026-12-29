import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Fan
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Affine

/-! ## The complete lexicographic fan including its unused vertical direction -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Coarse

namespace Fan
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E]
    [Field L] [Algebra Bit L] [Fintype L] (f : Fan E L)

def stop := Fintype.card L*f.width
def vertical (a : L) := f.split.symm (0,a)
def plane (i : ℕ) := if i < f.stop then f.point i
  else f.vertical (f.order.read (i-f.stop+1))

def number (x : E) :=
  if f.order.no (f.split x).1 = 0 then f.stop+(f.order.no (f.split x).2 - 1)
  else f.rank x

lemma end_eq : Fintype.card E-1 = f.stop+f.width := by
  rw [f.area,stop,width,Nat.mul_sub,Nat.mul_one]
  have hp : 0 < Fintype.card L := Fintype.card_pos
  have := Nat.le_mul_of_pos_right (Fintype.card L) hp
  omega

omit [Fintype E] in
lemma plane_first (i : ℕ) (h : i < f.stop) : f.plane i = f.point i := if_pos h

omit [Fintype E] in
lemma plane_last (i : ℕ) : f.plane (f.stop+i) = f.vertical (f.order.read (i+1)) := by
  rw [plane,if_neg (by omega),Nat.add_sub_cancel_left]

theorem numbered {i : ℕ} (hi : i < Fintype.card E - 1) :
    f.plane i ≠ 0 ∧ f.number (f.plane i) = i := by
  rw [f.end_eq] at hi
  by_cases h : i < f.stop
  · rw [f.plane_first i h,number,if_neg (fun e => f.first i (f.order.injective (e.trans f.order.no_zero.symm)))]
    exact ⟨f.nonzero i,f.roundtrip h⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [f.plane_last]
  have hs : a < f.width := by omega
  rw [number,vertical,f.split.apply_symm_apply]
  simp only [f.order.no_read (show a+1 < 2^f.order.width by rw [← f.cap];omega),
    Tape.no_zero,if_true,Nat.add_sub_cancel,and_true]
  intro e
  have hz := congrArg f.split e
  rw [f.split.apply_symm_apply,map_zero] at hz
  exact f.scalar hs (congrArg Prod.snd hz)

def allPoints : Fin (Fintype.card E - 1) ≃ {x : E // x ≠ 0} := by
  classical
  let g : Fin (Fintype.card E - 1) → {x : E // x ≠ 0} :=
    fun i => ⟨f.plane i.val,(f.numbered i.isLt).1⟩
  refine Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro i j he
    have h := congrArg (fun x : {z : E // z ≠ 0} => f.number x.val) he
    exact Fin.ext (((f.numbered i.isLt).2.symm.trans h).trans (f.numbered j.isLt).2)
  rw [Fintype.card_fin,Fintype.card_subtype_compl (fun x : E => x = 0),Fintype.card_subtype_eq]

omit [Fintype E] in
lemma whole_fan {Y : Type*} [AddCommMonoid Y] (g : E → Y) (t : ℕ) :
    (∑ i ∈ range t, g (f.plane i)) =
      (∑ i ∈ range (min t f.stop), g (f.point i)) +
        ∑ i ∈ range (t-f.stop), g (f.vertical (f.order.read (i+1))) := by
  rw [show t-f.stop = t-min t f.stop by omega]
  conv_lhs => rw [← Nat.add_sub_of_le (min_le_left t f.stop),sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => congrArg g
      (f.plane_first i ((mem_range.mp hi).trans_le (min_le_right _ _)))
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [min_eq_right (show f.stop ≤ t by omega),f.plane_last]

theorem every_prefix {l : Labels E} (hl : l ≠ 0) {t : ℕ} (ht : t ≤ Fintype.card E-1) :
    |∑ i ∈ range t, sign (l (f.plane i))| ≤ 3*Real.sqrt (Fintype.card E) := by
  rw [f.end_eq] at ht
  let b := min t f.stop
  have hb : b/f.width ≤ Fintype.card L := Nat.div_le_of_le_mul
    (by rw [mul_comm];exact min_le_right _ _)
  have hv : Real.sqrt (Fintype.card E) = Fintype.card L := by
    rw [f.area,Nat.cast_mul,← sq,Real.sqrt_sq (by positivity)]
  rw [f.whole_fan (fun x => sign (l x)),f.pieces (fun x => sign (l x)) b,hv]
  refine (abs_add_le _ _).trans ?_
  apply le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add (f.total hl hb)
    (abs_sum_le_sum_abs _ _))) (abs_sum_le_sum_abs _ _))
  simp only [abs_sign,sum_const,card_range,nsmul_eq_mul,mul_one]
  have hw : f.width ≤ Fintype.card L := Nat.sub_le _ _
  have hx := Nat.mod_lt b f.pos
  exact_mod_cast (show Fintype.card L + b%f.width + (t-f.stop) ≤ 3*Fintype.card L by omega)

end Fan

end FlatGraphs.Strips
end

/-! ## A sum cylinder on the replacement plane requires at most two affine tests -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Coarse

open BinaryCount Guard.Tree
set_option maxHeartbeats 550000

namespace Fan
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [Field L] [Algebra Bit L] [Fintype L] (f : Fan E L)

def tape := Tape.pull f.split (f.order.join f.order)

def constrain (p : E) (r : ℕ) : Guard.Tree (L × L) :=
  let a := (f.split p).1
  let b := (f.split p).2
  if f.order.width ≤ r then
    (before f.order (2^(r-f.order.width))).along (fun x : L × L => x.2+a)
      (by intro x y;simp;abel)
  else
    (equal f.order a).right.meet ((before f.order (2^r)).along (fun x : L × L => a*x.1+b)
      (by intro x y;simp [mul_add];abel))

omit [Fintype E] [Fintype L] in
lemma test_ray (p : E) (r : ℕ) (z x : L) :
    (f.constrain p r).check (z,x) ↔ f.tape.no (f.line z x+p) < 2^r := by
  rw [tape,Tape.no_pull,map_add,line,LinearEquiv.apply_symm_apply]
  change _ ↔ (f.order.join f.order).no (x+(f.split p).1,x*z+(f.split p).2)<2^r
  dsimp only [constrain]
  split
  · next h => rw [check_along,before_ok,Tape.split_cap _ _ _ _ h]
  next h =>
    have hx : x+(f.split p).1=0 ↔ x=(f.split p).1 :=
      ⟨fun he => add_right_cancel (he.trans (Twisted.twice _).symm),
        by rintro rfl;exact Twisted.twice _⟩
    simp only [check,Guard.Tree.right,check_along,Bool.and_eq_true,equal_ok,before_ok,
      Tape.narrow_cap _ _ _ _ (le_of_not_ge h),hx]
    exact and_congr_right fun h => by rw [h]

omit [Fintype E] [Fintype L] in
lemma constrain_fits (p : E) (r : ℕ) :
    (f.constrain p r).Fits f.order.width 2 := by
  dsimp only [constrain]
  split
  · exact ((prefix_size _ _).along _ _).relax le_rfl (by decide)
  exact (point_size _ _).right.combine ((prefix_size _ _).along _ _)

end Fan

end FlatGraphs.Strips
end

/-! ## Complete nonvertical directions and the one possible partial direction -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Coarse

open BinaryCount Guard.Tree
set_option maxHeartbeats 550000

namespace Fan
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [Field L] [Algebra Bit L] [Fintype L] (f : Fan E L)

def active (p : E) (r : ℕ) : Guard.Tree (L × L) :=
  (equal f.order 0).flip.right.meet (f.constrain p r)

omit [Fintype E] in
theorem scalar_hit (p : E) (r : ℕ) (z : L) {m : ℕ} (hm : m ≤ Fintype.card L-1) :
    (∑ j ∈ range (m+1), if (f.active p r).check (z,f.order.read j) then 1 else 0) =
      ∑ j ∈ range m, f.tape.hit r (f.line z (f.order.read (j+1))+p) := by
  have hz : f.order.read 0=0 := by rw [← f.order.no_zero,f.order.read_no]
  rw [sum_range_succ',hz]
  have hx : ¬ (f.active p r).check (z,0) := by
    simp [active,Guard.Tree.right,check,← Bool.not_eq_true]
  rw [if_neg hx,add_zero]
  refine sum_congr rfl fun j hj => ?_
  have he : f.order.read (j+1) ≠ 0 := f.scalar ((mem_range.mp hj).trans_le hm)
  simp [active,Guard.Tree.right,check,← Bool.not_eq_true,he,f.test_ray,Tape.hit]

def initialBlocks (p : E) (r m : ℕ) :=
  (f.active p r).box f.order f.order m (Fintype.card L)

def residual (p : E) (r : ℕ) (z : L) (b : ℕ) :=
  ((before f.order (b+1)).meet
    ((f.active p r).along (fun a => (z,a)) (by
      intro x y;apply Prod.ext <;> simp))).run f.order

omit [Fintype E] in
lemma full_rays (p : E) (r : ℕ) {m : ℕ} (hm : m ≤ Fintype.card L) :
    (f.initialBlocks p r m).1 =
      ∑ j ∈ range m, ∑ i ∈ range f.width,
        f.tape.hit r (f.line (f.order.read j) (f.order.read (i+1))+p) := by
  rw [initialBlocks,box_sum _ _ _ hm le_rfl]
  apply sum_congr rfl
  intro j _
  have he := f.scalar_hit p r (f.order.read j) (show f.width ≤ Fintype.card L-1 from le_rfl)
  rw [f.cap,← f.order.card] at he
  exact he

omit [Fintype E] in
lemma last_ray (p : E) (r : ℕ) (z : L) {m : ℕ} (hm : m ≤ f.width) :
    (f.residual p r z m).1 =
      ∑ i ∈ range m, f.tape.hit r (f.line z (f.order.read (i+1))+p) := by
  have hc : m+1 ≤ Fintype.card L := (Nat.succ_le_succ hm).trans_eq
    (f.cap.trans f.order.card.symm)
  rw [residual,run_eq,← f.scalar_hit p r z hm,
    f.order.read_sum hc (fun a => if (f.active p r).check (z,a) then 1 else 0)]
  simp only [check,Bool.and_eq_true,check_along,before_ok,ite_and]

end Fan

end FlatGraphs.Strips
end

/-! ## Every ordered plane prefix is covered by two small elimination requests -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Coarse

open BinaryCount Guard.Tree
set_option maxHeartbeats 550000

namespace Fan
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [Field L] [Algebra Bit L] [Fintype L] (f : Fan E L)

def charge (p : E) (r t : ℕ) :=
  f.initialBlocks p r (t/f.width) +
    f.residual p r (f.order.read (t/f.width)) (t%f.width)

theorem charge_eq (p : E) (r : ℕ) {t : ℕ} (ht : 2*t ≤ Fintype.card E) :
    (f.charge p r t).1 = ∑ i ∈ range t, f.tape.hit r (f.point i+p) := by
  have hu : t/f.width ≤ Fintype.card L := Nat.div_le_of_le_mul
    (by rw [mul_comm];exact f.enough ht)
  rw [charge,Prod.fst_add,f.full_rays _ _ hu,f.last_ray _ _ _ (Nat.mod_lt t f.pos).le,
    f.pieces (fun x => f.tape.hit r (x+p)) t]

omit [Fintype E] [Fintype L] in
lemma active_fits (p : E) (r : ℕ) :
    (f.active p r).Fits f.order.width 4 :=
  (point_size f.order 0).neg.right.combine (f.constrain_fits _ _)

omit [Fintype E] in
lemma cost (p : E) (r t : ℕ) :
    (f.charge p r t).2 ≤ 2*(2*f.order.width+2)^6 := by
  rw [charge,Prod.snd_add,two_mul]
  apply Nat.add_le_add
  · exact box_work _ _ _ (f.active_fits p r) le_rfl le_rfl _ _
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < 2*f.order.width+2) (by decide : 5 ≤ 6))
  exact ((prefix_size f.order _).combine ((f.active_fits p r).along _ _)).work _

end Fan

end FlatGraphs.Strips
end

/-! ## Translated cylinder counts up to and including the last vertical point -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Coarse

open BinaryCount Guard.Tree

namespace Fan
variable {E L : Type*} [Field E] [Algebra Bit E]
    [Field L] [Algebra Bit L] [Fintype L] (f : Fan E L)

def atVertical (p : E) (r : ℕ) : Guard.Tree L :=
  (before f.tape (2^r)).along (fun a => f.vertical a+p) (by
    intro x y
    have hv : f.vertical (x+y) = f.vertical x + f.vertical y := by
      rw [vertical,vertical,vertical,← map_add]
      simp only [Prod.mk_add_mk,zero_add]
    have hz : f.vertical 0 = 0 := map_zero _
    dsimp only
    rw [hv,hz];abel)

def tailQuery (p : E) (r b : ℕ) :=
  ((before f.order (b+1)).meet (f.atVertical p r)).run f.order

lemma tail_eval (p : E) (r : ℕ) {b : ℕ} (hb : b ≤ f.width) :
    (f.tailQuery p r b).1 - f.tape.hit r p =
    ∑ j ∈ range b, f.tape.hit r (f.vertical (f.order.read (j+1))+p) := by
  have hc : b+1 ≤ Fintype.card L := (Nat.succ_le_succ hb).trans_eq (f.cap.trans f.order.card.symm)
  have hh : (f.tailQuery p r b).1 =
      ∑ j ∈ range (b+1), f.tape.hit r (f.vertical (f.order.read j)+p) := by
    rw [tailQuery,run_eq,f.order.read_sum hc (fun x => f.tape.hit r (f.vertical x+p))]
    simp only [check,Bool.and_eq_true,atVertical,check_along,before_ok,Tape.hit,ite_and]
  have hz : f.order.read 0 = 0 := by rw [← f.order.no_zero,f.order.read_no]
  have hv : f.vertical 0 = 0 := map_zero _
  rw [hh,sum_range_succ',hz,hv,zero_add,Nat.add_sub_cancel]

omit [Fintype L] in
lemma tail_cost (p : E) (r b : ℕ) :
    (f.tailQuery p r b).2 ≤ (2*f.tape.width+2)^2 := by
  have hu : f.order.width ≤ f.tape.width := Nat.le_add_left _ _
  exact (((prefix_size f.order _).relax hu le_rfl).combine
    ((prefix_size f.tape (2^r)).along _ _)).work _

theorem full_count [Fintype E] (p : E) (r : ℕ) {t : ℕ} (ht : t ≤ Fintype.card E - 1) :
    let b := min t f.stop
    (f.charge p r b).1 + ((f.tailQuery p r (t-f.stop)).1 - f.tape.hit r p) =
      ∑ i ∈ range t, f.tape.hit r (f.plane i+p) := by
  rw [f.end_eq] at ht
  intro b
  have hu : b/f.width ≤ Fintype.card L := Nat.div_le_of_le_mul
    (by rw [mul_comm];exact min_le_right _ _)
  rw [f.whole_fan (fun x => f.tape.hit r (x+p)),f.tail_eval _ _ (by omega),
    charge,Prod.fst_add,f.full_rays _ _ hu,f.last_ray _ _ _ (Nat.mod_lt b f.pos).le,
    f.pieces (fun x => f.tape.hit r (x+p)) b]

end Fan

end FlatGraphs.Strips
end
