import Papers.SpectrallyFlatRegularGraphs.Revised.Cayley.Layout

/-! ## §3.4. Centered differences on the same ordering of positions -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Matrix Finset Character Rect

open scoped Matrix.Norms.L2Operator

variable {A I : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] [Nonempty I]

def table (V : Finset A) (w : I → A) : Matrix I I ℕ :=
  .of fun i j => if w j - w i ∈ V then 1 else 0

omit [Fintype I] [DecidableEq I] [Nonempty I] [Fintype A] in
lemma table_entry (V : Finset A) (w : I → A) (x y : I) :
    table V w x y = 1 ↔ w y - w x ∈ V := by simp [table]

/- Negate the row index only. Compression applies before changing the center. -/
omit [Fintype I] [DecidableEq I] [Nonempty I] in
theorem table_norm {n : ℕ} [NeZero n] (V : Finset A) (w : Fin n → A) (hw : Function.Injective w)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ χ : AddChar A ℂ, χ ≠ 0 → ‖∑ v ∈ V, χ v‖ ≤ B) :
    ‖realBoard (table V w) - flat (V.card / (Fintype.card A:ℝ))‖ ≤ B := by
  let S : Matrix A A ℝ := .of fun i j =>
    (if i+j ∈ V then 1 else 0) - V.card / (Fintype.card A:ℝ)
  have hs : ‖S‖ ≤ B := by
    refine (real_le_complex _).trans ?_
    have he : Fourier.liftReal S = reflected (Layer.centered V 0) := by
      ext i j : 1
      simp only [S,Fourier.liftReal_entry,of_apply,reflected,Layer.centered,sub_zero,
        Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,apply_ite
        Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero]
    rw [he]
    apply reflected_bound _ hb
    intro χ
    by_cases ht : χ = 0
    · rwa [ht,Layer.no_dc,norm_zero]
    rw [Layer.frequency,AddChar.sum_eq_zero_iff_ne_zero.mpr ht,zero_mul,sub_zero,
      AddChar.map_zero_eq_one,one_mul]
    exact h χ ht
  let e : Fin n ↪ A := ⟨w,hw⟩
  let f : Fin n ↪ A := ⟨fun i => -w i,neg_injective.comp hw⟩
  have eq : realBoard (table V w) - flat (V.card / (Fintype.card A:ℝ)) =
      selectRows f * S * (selectRows e)ᴴ := by
    ext i j
    simp [realBoard_apply,table,selectRows,Matrix.mul_apply,S,f,e,sub_eq_add_neg,
      add_comm (-w i) (w j)]
  rw [eq]
  refine (l2_opNorm_mul _ _).trans ?_
  rw [l2_opNorm_conjTranspose]
  calc
    _ ≤ (‖selectRows f‖ * ‖S‖) * ‖selectRows e‖ :=
      mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (1 * B) * 1 := by gcongr <;> exact norm_selectRows _
    _ = B := by ring

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## The two projected matrices and principal restriction of §3.4 -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Digit Words Rect Stage

open scoped Matrix.Norms.L2Operator
namespace Scheme
variable (s : Scheme)

abbrev moves := Curve.set s.kWords s.len_le s.h
abbrev upperMoves := Curve.set s.kWords (s.small_le.trans s.len_le) s.h
abbrev original (x y : ℕ) : ℕ := if s.loc y - s.loc x ∈ s.moves then 1 else 0
def full : Board s.vol := table s.moves (fun x => s.loc x)
def start₂ : Board s.n := table s.moves (fun x => s.loc x)
def quotient : Board s.fibers := table s.upperMoves (fun x => s.group x)

theorem real_inj : Function.Injective fun x : Fin s.n => s.loc x :=
  fun x y h => Fin.ext (s.site_inj ((x.isLt.trans_le s.fit).trans_eq s.volume_eq.symm)
    ((y.isLt.trans_le s.fit).trans_eq s.volume_eq.symm) h)

theorem group_inj : Function.Injective fun x : Fin s.fibers => s.group x :=
  fun x y h => Fin.ext (s.site_inj x.isLt y.isLt h)

theorem label_size (j : ℕ) : Fintype.card (Label s.K (W j)) = s.P^2*base^j :=
  (Words.card (s.fullModel j)).trans (s.site_size _)

theorem projected_bound {j u : ℕ} [NeZero u] (hj : j ≤ 3*s.m)
    (hu : u ≤ s.P^2*base^j) :
    ‖realBoard (table (Curve.set s.kWords hj s.h) (fun x : Fin u => s.site j x)) -
      flat ((s.t:ℝ)/(s.P^2*base^j))‖ ≤ 5*s.P := by
  have hi : Function.Injective fun x : Fin u => s.site j x :=
    fun x y h => Fin.ext (s.site_inj (x.isLt.trans_le hu) (y.isLt.trans_le hu) h)
  have ht := table_norm _ _ hi (by positivity) (Curve.sum_bound s.kWords hj s.h)
  rw [Curve.size _ _ s.g.width,s.label_size] at ht
  simp only [Stage.t,Stage.P,Nat.cast_mul,Nat.cast_pow] at ht ⊢
  exact ht

theorem projected_norm :
    ‖realBoard s.quotient - flat ((s.t:ℝ)/(s.fibers:ℝ))‖ ≤ 5*s.P := by
  have ht := s.projected_bound (s.small_le.trans s.len_le) le_rfl
  simpa only [quotient,fibers,highQ,Nat.cast_mul,Nat.cast_pow] using ht

theorem board_norm :
    ‖realBoard s.start₂ - flat ((s.t:ℝ)/(s.vol:ℝ))‖ ≤ 5*s.P := by
  have ht := s.projected_bound s.len_le (s.fit.trans_eq s.volume_eq.symm)
  have hv := congrArg (fun n : ℕ => (n:ℝ)) s.volume_eq
  dsimp only at hv
  rw [Nat.cast_mul,Nat.cast_pow] at hv
  rw [← hv]
  unfold Stage.Q
  rw [Nat.cast_pow]
  exact ht

theorem full_board_norm :
    ‖realBoard s.full - flat ((s.t:ℝ)/(s.vol:ℝ))‖ ≤ 5*s.P := by
  have ht := s.projected_bound s.len_le s.volume_eq.symm.le
  have hv := congrArg (fun n : ℕ => (n:ℝ)) s.volume_eq
  dsimp only at hv
  rw [Nat.cast_mul,Nat.cast_pow] at hv
  rw [← hv]
  unfold Stage.Q
  rw [Nat.cast_pow]
  exact ht

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Decoding the displacement on the last digits -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Words

namespace Scheme
variable (s : Scheme)

def rawJump (u v : Fin s.fibers) : Option (W s.len) :=
  Curve.jump s.kWords s.len_le s.h ((s.group u).1-(s.group v).1)

def diff (u v : Fin s.fibers) := (s.group u).2 - (s.group v).2

def disp (u v : Fin s.fibers) : Option (W s.ell) :=
  (s.rawJump u v).bind fun z =>
    if high s.small_le z = s.diff u v then some (low s.ell_le z) else none

theorem disp_iff (u v : Fin s.fibers) (x : W s.ell) :
    s.disp u v = some x ↔ ∃ z, s.rawJump u v = some z ∧
      high s.small_le z = s.diff u v ∧ low s.ell_le z = x := by
  rw [disp,Option.bind_eq_some_iff]
  apply exists_congr
  intro z
  split <;> simp_all

theorem disp_some (u v : Fin s.fibers) :
    (s.disp u v).isSome ↔ s.quotient u v = 1 := by
  rw [Option.isSome_iff_exists,quotient,upperMoves,table_entry,Curve.minus_iff,
    Curve.jump_high _ s.len_le _ s.small_le,Option.map_eq_some_iff]
  change _ ↔ ∃ z, s.rawJump u v = some z ∧ high s.small_le z = s.diff u v
  simp only [disp_iff]
  constructor
  · rintro ⟨_,z,hz,hh,_⟩
    exact ⟨z,hz,hh⟩
  · rintro ⟨z,hz,hh⟩
    exact ⟨_,z,hz,hh,rfl⟩

theorem disp_reverse {u v : Fin s.fibers} {x : W s.ell} (hx : s.disp u v = some x) :
    s.disp v u = some (-x) := by
  rw [disp_iff] at hx ⊢
  obtain ⟨z,hz,hh,rfl⟩ := hx
  refine ⟨-z,?_,?_,map_neg _ _⟩
  · unfold rawJump at *
    simpa only [neg_sub] using Curve.jump_reverse s.kWords s.len_le s.h hz
  · rw [map_neg,hh,diff,diff,neg_sub]

theorem diag (u : Fin s.fibers) : s.disp u u = none := by
  simp [disp,rawJump,Curve.jump]

theorem original_iff (x y : ℕ) :
    s.original x y = 1 ↔ Curve.jump s.kWords s.len_le s.h
      ((s.loc x).1-(s.loc y).1) = some ((s.loc x).2-(s.loc y).2) := by
  simp [original,moves,Curve.minus_iff]

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Complete fiber pair selected by the actual quotient, including the clipped last pair -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Digit Words Reflection

namespace Scheme
variable (s : Scheme)

def slot (a : Fin s.fibers) (i : Fin s.D) := s.D*a.val+i.val

theorem slot_top (a : Fin s.fibers) (i : Fin s.D) :
    s.group a = ((s.loc (s.slot a i)).1,
      high s.small_le (s.loc (s.slot a i)).2) := by
  rw [← s.drop,slot,Nat.mul_add_div (NeZero.pos _),Nat.div_eq_of_lt i.isLt,add_zero]

theorem slot_bottom (a : Fin s.fibers) (i : Fin s.D) :
    low s.ell_le (s.loc (s.slot a i)).2 = decode base s.ell i := by
  change low s.ell_le (digits base s.len (s.slot a i)) = _
  rw [low_digits,← digits_fin,← show digits base s.ell (s.slot a i % s.D) =
    digits base s.ell (s.slot a i) from get_mod (idWord _) _]
  rw [slot,Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]

theorem match_slot (a b : Fin s.fibers) (i j : Fin s.D) :
    s.disp a b = some (decode base s.ell i - decode base s.ell j) ↔
      s.original (s.slot a i) (s.slot b j) = 1 := by
  rw [s.disp_iff,s.original_iff]
  unfold rawJump diff
  rw [s.slot_top a i,s.slot_top b j]
  simp only [← map_sub,← s.slot_bottom a i,← s.slot_bottom b j]
  constructor
  · rintro ⟨z,hz,h₁,h₂⟩
    exact hz.trans (congrArg some (by_parts s.ell_le h₁ h₂))
  · intro he
    exact ⟨_,he,rfl,rfl⟩

lemma some_back {a b : Fin s.fibers} (h : (s.disp a b).isSome) :
    (s.disp b a).isSome := by
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp h
  rw [s.disp_reverse hz]; rfl

def layer : Layer (Fin s.fibers) s.D where
  onPair a b := decide (a ≠ b) && (s.disp a b).isSome
  off _ := by simp
  symm a b := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact and_congr ne_comm ⟨s.some_back,s.some_back⟩
  next a b := translate ((s.disp a b).getD 0)
  inverse a b h := by
    obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true _ _ |>.mp h).2
    rw [hz,s.disp_reverse hz]
    exact translate_symm _

lemma layer_iff (a b : Fin s.fibers) (i j : Fin s.D) :
    s.layer.old a b i j ↔ a ≠ b ∧ s.original (s.slot a i) (s.slot b j) = 1 := by
  rw [Layer.old_iff,← s.match_slot]
  simp only [layer,Bool.and_eq_true,decide_eq_true_eq]
  cases s.disp a b <;> simp
  exact fun _ => translate_iff _ _ _

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Full-fiber reflection on live overlap only, with no zero shift -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Rect Reflection

open scoped Matrix.Norms.L2Operator
namespace Scheme
variable (s : Scheme)
abbrev watcher := s.toStage.frontTest s.gWords s.fibers
abbrev old := clipped s.layer s.fit_slots
abbrev newLayer := s.layer.switched s.watcher
abbrev fresh := clipped s.newLayer s.fit_slots
def mix := s.raw₁ + s.fresh

lemma bit (x y : ℕ) : s.original x y ≤ 1 := by unfold original;split <;> decide

lemma link (a b : Fin s.fibers) (i j : Fin s.D) :
    s.layer.old a b i j ↔ s.original (s.slot a i) (s.slot b j) = 1 := by
  rw [s.layer_iff,and_iff_right_of_imp]
  intro h he
  subst b
  rw [← s.match_slot,s.diag] at h
  contradiction

lemma linked (x y : Fin s.n) :
    s.old x y = 1 ↔ s.original x y = 1 := by
  change (if s.layer.old (slots s.fit_slots x).1 (slots s.fit_slots y).1
    (slots s.fit_slots x).2 (slots s.fit_slots y).2 then 1 else 0) = (1:ℕ) ↔ _
  simp only [s.link,slot,slot_val]
  simp

theorem original_eq : s.old = s.start₂ := by
  ext x y
  have hb := s.bit x y
  change _ = s.original x y
  have hl : s.old x y ≤ 1 := by
    change (if s.layer.old _ _ _ _ then 1 else 0) ≤ 1
    split <;> decide
  have := s.linked x y
  omega

def ρ := (s.t:ℝ)/(s.fibers:ℝ)

theorem incidence_eq : realBoard s.quotient = s.layer.incidence := by
  ext a b
  have hq : s.quotient a b ≤ 1 := by
    simp only [quotient,table,Matrix.of_apply]
    split <;> decide
  have he : s.quotient a b = if s.quotient a b = 1 then 1 else 0 := by split <;> omega
  rw [realBoard_apply,he]
  simp only [← s.disp_some]
  simp only [layer,Layer.incidence,Matrix.of_apply,indicator,Bool.and_eq_true,decide_eq_true_eq]
  by_cases hab : a = b
  · subst b;simp [s.diag]
  · simp [hab,apply_ite (Nat.cast (R := ℝ))]

theorem incidence_cost : ‖s.layer.incidence - flat s.ρ‖ ≤ 5*s.P := by
  rw [← s.incidence_eq];exact s.projected_norm

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end
