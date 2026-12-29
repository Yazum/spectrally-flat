import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Differences
import Papers.SpectrallyFlatRegularGraphs.Revised.Cayley.Matching

/-! ## §3.5. Coefficients for the exponents 9/4 and 5/12 -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology

namespace Stage

def extras (i : Stage) := 2*(i.a*i.p)^2*(2^i.a)^2
def over (i : Stage) := base*i.extras
def coeff (i : Stage) := i.k^2*i.over*(1+i.over)
def budget9 (i : Stage) := i.coeff^4*(2*base)
def qSlack (i : Stage) := base*(9*i.N^64)*i.D
def budget5 (i : Stage) := (16*i.qSlack*i.D^2)^4*i.budget9

theorem slow_over : Slow large r over :=
  (Slow.const large_r base).mul
    (((Slow.const large_r 2).mul ((aslow.mul cap_small).pow 2)).mul (carries.pow 2))

theorem slow9 : Slow large r budget9 :=
  ((((kslow.pow 2).mul slow_over).mul
    ((Slow.const large_r 1).plus slow_over large_r)).pow 4).mul (Slow.const large_r _)

theorem slow_q : Slow large r qSlack :=
  ((Slow.const large_r base).mul nslow).mul Dslow

theorem slow5 : Slow large r budget5 :=
  ((((Slow.const large_r 16).mul slow_q).mul (Dslow.pow 2)).pow 4).mul slow9

variable (i : Stage)
theorem binary_choices : (2^i.b)^8 ≤ 2*base*i.r := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm _ (8*2),pow_mul,mul_pow (2*base)]
  apply (Nat.pow_le_pow_left (show 2^(8*2) ≤ base by decide) _).trans
  exact (i.vol_lt.le.trans (Nat.mul_le_mul_left base i.n_le)).trans
    ((le_of_eq (by ring : base*(2*i.r^2) = 2*base*i.r^2)).trans
      (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)))

/-- This condition is used only for estimating the norm. -/
def absorbs : Prop := i.budget5*i.r^5 ≤ i.P^12

theorem eventually_absorbs : ∀ᶠ j in large, j.absorbs := by
  filter_upwards [(slow5.mul (hslow.pow 6)).eliminate large_r 1] with j ht
  rw [pow_one] at ht
  have hp : 0 < 3*(j.N^2+1) := by positivity
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp 6)
  calc
    _ = j.budget5*(3*(j.N^2+1))^6*j.r^5 := by ac_rfl
    _ ≤ j.r*j.r^5 := Nat.mul_le_mul_right _ ht.le
    _ = j.r^6 := (pow_succ' j.r 5).symm
    _ ≤ _ := (Nat.pow_le_pow_left j.below_P 6).trans_eq (by rw [mul_pow,← pow_mul];rfl)

end Stage

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## From ordinary displacement to the two first-field differences -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Digit

namespace Stage
variable (s : Stage) {G : Type*} [Field G] [Algebra (ZMod s.p) G]
    (e : Digit.Basis s.p s.a G)

abbrev BitRow := Fin s.a → Bool
abbrev Region := Fin s.a × Fin s.p
abbrev Gap := Bool × s.Region × s.Region × s.BitRow × s.BitRow

def gap (x y : Fin s.n) : s.Gap :=
  (decide (x.val%s.r < y.val%s.r),s.cylinder x,s.cylinder y,
    borrow s.p s.a (s.packed x) (s.packed y),
    borrow s.p s.a (s.label x) (s.label y))

theorem gap_size : Fintype.card s.Gap = 2*(s.a*s.p)^2*(2^s.a)^2 := by
  simp only [Gap,Region,BitRow,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin]
  ring

theorem decode_gap {x y u v : Fin s.n} (hh : x.val+v.val = y.val+u.val)
    (hg : s.gap x y = s.gap u v) :
    s.Z e x - s.Z e y = s.Z e u - s.Z e v ∧
    s.Y e x - s.Y e y = s.Y e u - s.Y e v := by
  simp only [gap,Prod.mk.injEq,decide_eq_decide] at hg
  obtain ⟨hp,hx,hy,hz,hd⟩ := hg
  have he : (s.cell x).val+(s.cell v).val = (s.cell y).val+(s.cell u).val :=
    divide_eq s.rpos hh hp
  constructor
  · have hu := s.pieces hx
    have hv := s.pieces hy
    apply e.injective
    rw [map_sub,map_sub,s.Z_word,s.Z_word,s.Z_word,s.Z_word]
    exact difference (by omega) hz
  · have ha := congrArg (· * s.r) he
    simp only [add_mul] at ha
    have := s.rank_decomp x
    have := s.rank_decomp y
    have := s.rank_decomp u
    have := s.rank_decomp v
    apply e.injective
    rw [map_sub,map_sub,s.Y_word,s.Y_word,s.Y_word,s.Y_word]
    exact difference (by omega) hd

theorem char_odd (G : Type*) [Field G] [Algebra (ZMod s.p) G] : (2:G) ≠ 0 := by
  letI : CharP G s.p := charP_of_injective_ringHom (algebraMap (ZMod s.p) G).injective s.p
  have hz : ((2:ℕ) : G) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff _ s.p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) s.odd
  exact_mod_cast hz

end Stage

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## §3.5. A displacement code with one bit per digit in the second order -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Digit Words Finset

namespace Scheme
variable (s : Scheme)

abbrev length := s.len+(s.m+s.m)
abbrev Displacement := ↥s.moves × (Fin s.length → Bool) × s.toStage.Gap
def Bstar := 2^(s.b+1)*(s.a*s.p)^2*2^(2*s.a)
def weight := s.t*s.Bstar

theorem card_code : Fintype.card s.Displacement = s.weight := by
  unfold Displacement
  rw [Fintype.card_prod,Fintype.card_coe,moves,Curve.size _ _ s.g.width,
    Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Stage.gap_size,
    length,s.len_eq,weight,Bstar,Stage.t,Stage.P]
  rw [pow_succ,mul_comm 2 s.a,pow_mul]
  ring

abbrev Case := s.Gamma
def firstHit (c : s.Case) (x y : Fin s.n) :=
  s.Y x + s.Y y = s.toStage.value s.gWords (s.cell x) (s.cell y) c

def Contact (c : s.Case) (x y : Fin s.n) :=
  s.firstHit c x y ∧ s.loc y - s.loc x ∈ s.moves

lemma contact_eq {c : s.Case} {x y : Fin s.n} (hx : s.Contact c x y) :
    2*s.Y x + (s.Y y-s.Y x) =
      s.toStage.scale s.G c * s.Z x * (s.Z x + (s.Z y - s.Z x)) := by
  have hh := hx.1
  rw [firstHit,Stage.equation] at hh
  rw [add_sub_cancel,show 2*s.Y x+(s.Y y-s.Y x) = s.Y x+s.Y y by ring]
  exact hh

lemma same_partner {c : s.Case} {x y z : Fin s.n} (hy : s.Contact c x y)
    (hz : s.Contact c x z) (he : s.Z y = s.Z z) : y = z :=
  s.toStage.partner s.gWords hy.1 hz.1 he

variable (alt : ↥s.moves)

def edgeCode (x y : Fin s.n) : s.Displacement :=
  (if h : s.loc y - s.loc x ∈ s.moves then ⟨_,h⟩ else alt,
   signs base s.length y x,s.toStage.gap y x)

lemma in_bits (x : Fin s.n) : x.val < base ^ s.length :=
  (x.isLt.trans_le s.fit).trans_eq (by rw [length,s.len_eq];rfl)

lemma decode_edge {x y u v : Fin s.n} {c : s.Case} (hy : s.Contact c x y) (hv : s.Contact c u v)
    (he : s.edgeCode alt x y = s.edgeCode alt u v) :
    s.Z y - s.Z x = s.Z v - s.Z u ∧ s.Y y - s.Y x = s.Y v - s.Y u := by
  simp only [edgeCode,dif_pos hy.2,dif_pos hv.2,Prod.mk.injEq,Subtype.mk.injEq] at he
  have hf := congrArg (s.fullModel s.len) he.1
  simp only [map_sub, loc,site,Words.repr] at hf
  exact s.toStage.decode_gap s.gWords (difference_back (s.in_bits y) (s.in_bits x)
    (s.in_bits v) (s.in_bits u) hf he.2.1) he.2.2

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## §3.5. Same multiplier and two distinct targets determine the source -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage

namespace Scheme
variable (s : Scheme) (alt : ↥s.moves)
abbrev PairRecord := s.Displacement × (s.G ⊕ s.Displacement)

def encodePair (x y z : Fin s.n) : s.PairRecord :=
  (s.edgeCode alt x y,if y = z then .inl (s.Z x) else .inr (s.edgeCode alt x z))

variable {c : s.Case} {x y z u v w : Fin s.n}

lemma one (hy : s.Contact c x y) (hv : s.Contact c u v)
    (he : s.edgeCode alt x y = s.edgeCode alt u v) (hz : s.Z x = s.Z u) :
    x = u ∧ y = v := by
  obtain ⟨hh,hk⟩ := s.decode_edge alt hy hv he
  have hi := s.contact_eq hy
  rw [hh,hk,hz,← s.contact_eq hv] at hi
  have ht : s.Y x = s.Y u :=
    mul_left_cancel₀ (s.toStage.char_odd s.G) (add_right_cancel hi)
  exact ⟨s.toStage.distinguish s.gWords hz ht,s.toStage.distinguish s.gWords
    (sub_left_inj.mp (by rw [hz] at hh;exact hh))
    (sub_left_inj.mp (by rw [ht] at hk;exact hk))⟩

lemma two (hy : s.Contact c x y) (hz : s.Contact c x z)
    (hv : s.Contact c u v) (hw : s.Contact c u w) (hne : v ≠ w)
    (he : s.edgeCode alt x y = s.edgeCode alt u v)
    (he' : s.edgeCode alt x z = s.edgeCode alt u w) : s.Z x = s.Z u := by
  obtain ⟨hh,hk⟩ := s.decode_edge alt hy hv he
  obtain ⟨hh',hk'⟩ := s.decode_edge alt hz hw he'
  have hi := s.contact_eq hy
  have hj := s.contact_eq hz
  rw [hh,hk] at hi
  rw [hh',hk'] at hj
  have hd : (s.Z v-s.Z u)-(s.Z w-s.Z u) ≠ 0 :=
    sub_ne_zero.mpr fun h => hne (s.same_partner hv hw (sub_left_inj.mp h))
  have hc : s.toStage.scale s.G c ≠ 0 :=
    (map_ne_zero (algebraMap (ZMod s.p) s.G)).mpr (s.letters.unit c)
  apply mul_left_cancel₀ hc
  apply mul_right_cancel₀ hd
  linear_combination -hi + hj + s.contact_eq hv - s.contact_eq hw

theorem decodePair (c : s.Case) (x y z u v w : Fin s.n)
    (hy : s.Contact c x y) (hz : s.Contact c x z)
    (hv : s.Contact c u v) (hw : s.Contact c u w)
    (he : s.encodePair alt x y z = s.encodePair alt u v w) :
    x = u ∧ y = v ∧ z = w := by
  rw [encodePair,encodePair,Prod.mk.injEq] at he
  obtain ⟨h,g⟩ := he
  by_cases h₁ : y = z <;> by_cases h₂ : v = w <;>
    simp [h₁,h₂] at g
  · obtain ⟨rfl,rfl⟩ := s.one alt hy hv h g
    exact ⟨rfl,rfl,h₁.symm.trans h₂⟩
  · have hh := g
    have hg := s.two alt hy hz hv hw h₂ h hh
    exact ⟨(s.one alt hy hv h hg).1,(s.one alt hy hv h hg).2,(s.one alt hz hw hh hg).2⟩

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## All actual repeated edges, including the empty list of shifts -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Rect Finset Reflection

namespace Scheme
variable (s : Scheme)
def overlaps := overlap s.layer s.watcher s.fit_slots
def squareCount := ∑ x, s.overlaps x ^ 2

theorem contact {x y : Fin s.n} (ha : s.raw₁ x y = 1) (hb : s.old x y = 1) :
    ∃ c, s.Contact c x y := by
  obtain ⟨g,hg⟩ := (s.toStage.first_one s.gWords x y).mp ha
  exact ⟨g,hg,(table_entry s.moves (fun x : Fin s.n => s.loc x) x y).mp
    (by rw [s.original_eq] at hb;exact hb)⟩

open scoped Classical in
theorem cover_pairs (x : Fin s.n) :
    s.overlaps x ≤ ∑ c, Witnesses.weight s.Contact c x := by
  have hf : front s.watcher s.fit_slots = s.raw₁ := s.toStage.front_eq s.gWords _
  simp only [overlaps,overlap,hf,Witnesses.weight]
  rw [sum_comm (s := (univ : Finset s.Case))]
  apply sum_le_sum
  intro y _
  have he : s.old x y ≤ 1 := by rw [s.original_eq];exact s.bit x y
  have hg : s.raw₁ x y ≤ 1 := (s.toStage.first_binary s.gWords).bit x y
  by_cases h : s.raw₁ x y = 1 ∧ s.old x y = 1
  · obtain ⟨c,hc⟩ := s.contact h.1 h.2
    apply le_trans _ (single_le_sum (f := fun j => if s.Contact j x y then 1 else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ c))
    simp only [h.1,if_pos hc,one_mul]
    exact he
  · have h₀ : s.raw₁ x y = 0 ∨ s.old x y = 0 := by omega
    change s.raw₁ x y * s.old x y ≤ _
    rcases h₀ with h₀|h₀ <;> simp [h₀]

theorem count_pairs :
    s.squareCount ≤ s.k^2 * (s.weight * (s.r + s.weight)) := by
  rcases s.moves.eq_empty_or_nonempty with h|⟨z,hz⟩
  · have hz (x : Fin s.n) : s.overlaps x = 0 := by
      apply Nat.eq_zero_of_le_zero
      apply (s.cover_pairs x).trans
      simp [Witnesses.weight,Contact,h]
    simp [squareCount,hz]
  · let v : ↥s.moves := ⟨z,hz⟩
    have h := Witnesses.moment s.Contact s.overlaps s.cover_pairs
      (fun _ => s.encodePair v) (s.decodePair v)
    unfold Case PairRecord at h
    rwa [Stage.order,Fintype.card_prod,Fintype.card_sum,s.cardG,s.card_code] at h

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## The 9/4 exponent in (3.9), uniformly even at the written search cap -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Filter Topology

namespace Scheme
variable (s : Scheme)

theorem gaps_le : s.weight ≤ s.over*2^s.b*s.r := by
  have ht := s.t_le.trans (Nat.mul_le_mul_left _ (s.hle.trans s.ok.small))
  rw [weight]
  apply (Nat.mul_le_mul_right _ ht).trans_eq
  unfold Bstar over extras
  rw [pow_succ,mul_comm 2 s.a,pow_mul]
  ring

theorem coarse_count :
    s.squareCount ≤ s.coeff*(2^s.b)^2*s.r^2 := by
  have ht := Nat.le_mul_of_pos_left s.r (pow_pos (by decide : 0 < 2) s.b)
  apply s.count_pairs.trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul s.gaps_le (Nat.add_le_add ht s.gaps_le))).trans_eq
  unfold coeff
  ring

theorem power9 : s.squareCount^4 ≤ s.budget9*s.r^9 := by
  apply (Nat.pow_le_pow_left s.coarse_count 4).trans
  rw [mul_pow,mul_pow,← pow_mul (2^s.b)]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ s.binary_choices)).trans_eq
  unfold budget9
  ring

theorem rate9 {ε : ℝ} (hs : (s.budget9:ℝ) ≤ (s.r:ℝ)^ε) :
    ∑ x, (s.overlaps x:ℝ)^2 ≤ (s.r:ℝ)^(((9:ℝ)+ε)/4) := by
  have hr : (0:ℝ) < s.r := by exact_mod_cast s.rpos
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast hr.le,show ((9:ℝ)+ε)/4*(↑(4:ℕ)) = ε+9 by norm_num;ring,
    Real.rpow_add hr,show (s.r:ℝ)^(9:ℝ) = (s.r:ℝ)^9 by norm_cast]
  apply le_trans _ (mul_le_mul_of_nonneg_right hs (by positivity))
  exact_mod_cast s.power9

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end
