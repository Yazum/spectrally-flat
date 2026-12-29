import Papers.SpectrallyFlatRegularGraphs.Revised.Intervals.Lengths
import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Tests

/-! ## The exact number and the order of interval records -/
noncomputable section
namespace FlatGraphs.Strips
open Finset

namespace Chain

def used (m e : ℕ) := ∑ j ∈ range e, repetitions m j
def records (m : ℕ) := used m (height m)
def intervals (m : ℕ) := records m * 512
abbrev Band (m : ℕ) := Piece m × Fin 256 × Fin 2

lemma used_succ (m e : ℕ) : used m (e+1) = used m e + repetitions m e := sum_range_succ _ _
lemma monotone_used (m : ℕ) : Monotone (used m) := fun _ _ h =>
  sum_le_sum_of_subset (range_mono h)

lemma card (m : ℕ) : Fintype.card (Piece m) = records m := by
  rw [Fintype.card_sigma,records,used,← Fin.sum_univ_eq_sum_range]
  simp

lemma count (m : ℕ) : intervals m ≤ 1024 * height m := by
  have h := piece_sum m
  rw [card] at h
  unfold intervals
  omega

variable {m : ℕ}
namespace Piece
variable (i : Piece m)
def idx := records m - used m (i.bit+1)+i.copy
lemma upto : used m (i.bit+1) ≤ records m := monotone_used m i.index
lemma idx_lt : i.idx < records m := by
  have := i.upto
  have := used_succ m i.bit
  have := i.here
  unfold idx
  omega

lemma after (j : Piece m) (h : j.bit < i.bit) : i.idx < j.idx := by
  have hx : used m (j.bit+1) ≤ used m i.bit := monotone_used m h
  have := used_succ m i.bit
  have := i.upto
  have := i.here
  unfold idx
  omega

theorem idx_inj : Function.Injective (@idx m) := by
  intro i j h
  have he : i.bit = j.bit := by
    rcases lt_trichotomy i.bit j.bit with hl|hl|hl
    · exact ((j.after i hl).ne h.symm).elim
    · exact hl
    exact ((i.after j hl).ne h).elim
  have hh : i.1 = j.1 := Fin.ext he
  obtain ⟨e,u⟩ := i
  obtain ⟨f,v⟩ := j
  change e = f at hh
  subst f
  exact congrArg (fun w => Sigma.mk e w) (Fin.ext (Nat.add_left_cancel h))

end Piece

namespace Band
variable (j : Band m)
def localNo := j.2.1.val*2 + j.2.2.val
def idx := j.1.idx*512+j.localNo
def beginAt := 1+j.1.atRank*512+j.localNo*j.1.len
abbrev len := j.1.len
lemma short : j.localNo < 512 := by unfold localNo;omega
lemma bound : j.idx < intervals m := by
  have := j.short;have := j.1.idx_lt
  unfold idx intervals; omega

lemma local_inj (i : Band m) (h : j.localNo = i.localNo) : j.2 = i.2 := by
  unfold localNo at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem inj : Function.Injective (@idx m) := by
  intro i j h
  have := i.short;have := j.short
  unfold idx at h
  exact Prod.ext (Piece.idx_inj (by omega)) (i.local_inj j (by omega))

end Band

end Chain

end FlatGraphs.Strips
end

/-! ## Positive differences form a disjoint consecutive interval, in precisely the declared order -/
noncomputable section
namespace FlatGraphs.Strips
open Finset

namespace Chain

abbrev Offset (m : ℕ) := Σ j : Band m, Fin j.len
def size (m : ℕ) := 512*m
variable {m : ℕ}

namespace Band
variable (j : Band m)

lemma after_start : 1+j.1.atRank*512 ≤ j.beginAt := Nat.le_add_right _ _
lemma packed : j.beginAt+j.len ≤ 1+(j.1.atRank+j.len)*512 := by
  have h := Nat.mul_le_mul_right j.len (show j.localNo+1 ≤ 512 from j.short)
  rw [Nat.succ_mul,mul_comm 512] at h
  rw [beginAt,add_mul]
  unfold len at h ⊢
  omega

lemma disjoint (i : Band m) (he : j ≠ i) :
    j.beginAt+j.len ≤ i.beginAt ∨ i.beginAt+i.len ≤ j.beginAt := by
  by_cases h : j.1 = i.1
  · have hn : j.localNo ≠ i.localNo := fun e => he (Prod.ext h (j.local_inj i e))
    unfold beginAt len
    rw [h]
    rcases lt_or_gt_of_ne hn with hl|hl
    · left
      rw [add_assoc,← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _
    · right
      rw [add_assoc,← Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _
  rcases j.1.diff i.1 h with h'|h'
  · exact .inl (j.packed.trans ((Nat.add_le_add_left
      (Nat.mul_le_mul_right _ h') _).trans i.after_start))
  · exact .inr (i.packed.trans ((Nat.add_le_add_left
      (Nat.mul_le_mul_right _ h') _).trans j.after_start))

lemma end_le : j.beginAt+j.len ≤ 1+size m :=
  j.packed.trans (Nat.add_le_add_left
    ((Nat.mul_le_mul_right 512 j.1.fits).trans_eq (mul_comm _ _)) _)
end Band

def idAt (v : Offset m) := v.1.beginAt+v.2.val

lemma idAt_range (v : Offset m) : 1 ≤ idAt v ∧ idAt v ≤ size m := by
  have := v.1.after_start;have := v.1.end_le;have := v.2.isLt
  unfold idAt;omega

theorem idAt_inj : Function.Injective (@idAt m) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change i.beginAt+x.val = j.beginAt+y.val at h
  by_cases he : i = j
  · subst j
    exact congrArg (Sigma.mk i) (Fin.ext (Nat.add_left_cancel h))
  rcases i.disjoint j he with hh|hh <;> omega

theorem offset_card (m : ℕ) : Fintype.card (Offset m) = size m := by
  rw [Fintype.card_sigma,Fintype.sum_prod_type]
  have h (i : Piece m) :
      ∑ w : Fin 256 × Fin 2, Fintype.card (Fin (Band.len (i,w))) = 512*i.len := by
    simp [Band.len,smul_eq_mul]
  simp_rw [h]
  rw [← mul_sum,length_sum]
  rfl

def address (v : Offset m) : Fin (size m) :=
  ⟨idAt v-1,by have := idAt_range v;omega⟩

theorem address_bij : Function.Bijective (@address m) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun a b h => idAt_inj ?_,by rw [offset_card,Fintype.card_fin]⟩
  have ha := idAt_range a
  have hb := idAt_range b
  have he : idAt a-1 = idAt b-1 := congrArg Fin.val h
  omega

theorem read_positive {d : ℕ} (hd : 1 ≤ d) (hm : d ≤ size m) :
    ∃! v : Offset m, idAt v = d := by
  obtain ⟨v,h⟩ := address_bij.2 ⟨d-1,show d-1 < size m by omega⟩
  have he : idAt v-1 = d-1 := congrArg Fin.val h
  have := idAt_range v
  have hv : idAt v = d := by omega
  exact ⟨v,hv,fun z hz => idAt_inj (hz.trans hv.symm)⟩

end Chain

end FlatGraphs.Strips
end

/-! ## Locate a positive difference by its interval without expanding offsets -/
noncomputable section
namespace FlatGraphs.Strips
open Finset

namespace Chain

def pieces (m : ℕ) : List (Piece m) :=
  (List.finRange (height m)).reverse.flatMap fun (e : Fin (height m)) =>
    (List.finRange (repetitions m e)).map fun c => ⟨e,c⟩
def bands (m : ℕ) : List (Band m) :=
  (pieces m).flatMap fun i => (List.finRange 256).flatMap fun σ =>
    [(i,σ,0),(i,σ,1)]

variable {m : ℕ}

theorem mem_pieces (i : Piece m) : i ∈ pieces m := by
  obtain ⟨e,c⟩ := i
  exact List.mem_flatMap.mpr ⟨e,by simp,List.mem_map.mpr ⟨c,by simp,rfl⟩⟩

theorem mem_bands (j : Band m) : j ∈ bands m := by
  obtain ⟨i,σ,ε⟩ := j
  refine List.mem_flatMap.mpr ⟨i,mem_pieces i,List.mem_flatMap.mpr ⟨σ,by simp,?_⟩⟩
  fin_cases ε <;> simp

theorem list_bound (m : ℕ) : (bands m).length ≤ 1024*height m := by
  have h₁ (l : List (Fin (height m))) :
      (l.flatMap fun (e : Fin (height m)) => (List.finRange (repetitions m e)).map
        fun c => (⟨e,c⟩ : Piece m)).length ≤ 2*l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_finRange,List.length_cons]
      have := rep m a
      omega
  have hp : (pieces m).length ≤ 2*height m := by
    simpa only [List.length_reverse,List.length_finRange,pieces] using
      h₁ (List.finRange (height m)).reverse
  have h₂ (i : Piece m) (l : List (Fin 256)) :
      (l.flatMap fun σ => ([(i,σ,0),(i,σ,1)] : List (Band m))).length = 2*l.length := by
    induction l with
    | nil => simp
    | cons a l ih => rw [List.flatMap_cons,List.length_append,ih];simp;omega
  have h₃ (l : List (Piece m)) :
      (l.flatMap fun i => (List.finRange 256).flatMap fun σ =>
        ([(i,σ,0),(i,σ,1)] : List (Band m))).length = 512*l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.flatMap_cons,List.length_append,h₂,ih,List.length_cons,List.length_finRange]
      omega
  rw [bands,h₃]
  omega

def covers (d : ℕ) (j : Band m) : Bool := decide (j.beginAt ≤ d ∧ d < j.beginAt+j.len)
def readPos (m d : ℕ) : Option (Offset m) :=
  match (bands m).find? (covers d) with
  | none => none
  | some j => if h : d-j.beginAt < j.len then some ⟨j,⟨d-j.beginAt,h⟩⟩ else none

lemma covers_at (v : Offset m) : covers (idAt v) v.1 := by
  rw [covers,decide_eq_true_eq,idAt]
  exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left v.2.isLt _⟩

theorem readPos_at (v : Offset m) : readPos m (idAt v) = some v := by
  unfold readPos
  cases h : (bands m).find? (covers (idAt v)) with
  | none =>
    exact ((List.find?_eq_none.mp h) v.1 (mem_bands v.1) (covers_at v)).elim
  | some j =>
    have hu := List.find?_some h
    rw [covers,decide_eq_true_eq] at hu
    dsimp
    rw [dif_pos (show idAt v-j.beginAt < j.len by omega)]
    apply congrArg some
    apply idAt_inj
    exact Nat.add_sub_of_le hu.1

end Chain

end FlatGraphs.Strips
end

/-! ## No offset reversal on negative differences and a deterministic decoder -/
noncomputable section
namespace FlatGraphs.Strips
open Finset

namespace Chain

abbrev Period (m : ℕ) := Fin (2*size m+1)
abbrev Read (m : ℕ) := Option (Bool × Offset m)

variable {m : ℕ}
def pos (v : Offset m) : Period m :=
  ⟨idAt v, by have := idAt_range v;omega⟩

def encode : Read m → Period m
  | none => 0
  | some (false,v) => pos v
  | some (true,v) => -pos v

def decode (d : Period m) : Read m :=
  if d.val = 0 then none else if d.val ≤ size m then
    (readPos m d.val).map (Prod.mk false)
  else (readPos m (2*size m+1-d.val)).map (Prod.mk true)

lemma neg_val (v : Offset m) : (-pos v).val = 2*size m+1-idAt v := by
  rw [Fin.val_neg',Nat.mod_eq_of_lt]
  · rfl
  change 2*size m+1-idAt v < _
  have := idAt_range v
  omega

lemma decode_encode : Function.LeftInverse (@decode m) encode := by
  rintro (_|⟨b,v⟩)
  · simp [encode,decode]
  have h := idAt_range v
  cases b
  · rw [encode,decode,if_neg (show (pos v).val ≠ 0 from Nat.ne_of_gt h.1),if_pos (show (pos v).val ≤ size m from h.2)]
    change (readPos m (idAt v)).map _ = _
    rw [readPos_at];rfl
  rw [encode,decode,neg_val,if_neg (by omega),if_neg (by omega),
    Nat.sub_sub_self (by omega : idAt v ≤ 2*size m+1),readPos_at]
  rfl

lemma encode_bij : Function.Bijective (@encode m) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨decode_encode.injective,?_⟩
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_bool,offset_card,Fintype.card_fin]

def cyclic (m : ℕ) : Read m ≃ Period m :=
  ⟨encode,decode,decode_encode,decode_encode.rightInverse_of_surjective encode_bij.surjective⟩

theorem flip (d : Period m) :
    decode (-d) = (decode d).map (fun p => (!p.1,p.2)) := by
  obtain ⟨r,rfl⟩ := encode_bij.surjective d
  rw [decode_encode]
  rcases r with _|⟨b,v⟩
  · simp [encode,decode]
  cases b
  · exact decode_encode (some (true,v))
  rw [encode,neg_neg]; exact decode_encode (some (false,v))

lemma sum_cyclic {A : Type*} [AddCommMonoid A] (f : Period m → A) :
    (∑ d, f d) = f 0 + ∑ j : Band m, ∑ z : Fin j.len,
      (f (pos ⟨j,z⟩)+f (-pos ⟨j,z⟩)) := by
  rw [← Equiv.sum_comp (cyclic m),Fintype.sum_option,Fintype.sum_prod_type,
    Fintype.sum_bool,add_comm (∑ v : Offset m, f (cyclic m (some (true,v)))),
    ← sum_add_distrib,Fintype.sum_sigma]
  rfl

end Chain

end FlatGraphs.Strips
end

/-! ## A fixed linear bound for all records and the path-coordinate test of §5.2 -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

def directions := Chain.intervals i.m + 3 + Chain.height i.m + 1

lemma w_bound : i.w*8192 ≤ i.N := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  exact i.U_le.trans (bits_power _)

lemma height_le : Chain.height i.m ≤ i.w+4 := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add]
  have hh := i.m_le
  have := i.Upos
  apply (Chain.lower i.m).trans
  change i.m+1 ≤ i.U*16
  omega

lemma records_bound : i.directions ≤ 1025*(i.w+4)+4 := by
  unfold directions
  have := Chain.count i.m
  have := i.height_le
  omega

theorem word_room : ∀ᶠ j in large, j.directions ≤ j.ell := by
  filter_upwards [pass_eventually,large_N.eventually (eventually_ge_atTop 65536)] with j hp hn
  have := hp.depth
  have := j.records_bound
  have := j.w_bound
  omega

theorem enumeration :
    Chain.height i.m ≤ i.N+4 ∧ Fintype.card (Chain.Piece i.m) ≤ 2*(i.N+4) ∧
      (Chain.bands i.m).length ≤ 1024*(i.N+4) := by
  have h : Chain.height i.m ≤ i.N+4 := by have := i.height_le;have := i.w_bound; omega
  exact ⟨h,(Chain.piece_sum _).trans (Nat.mul_le_mul_left _ h),
    (Chain.list_bound _).trans (Nat.mul_le_mul_left _ h)⟩

end Input

end FlatGraphs.Strips
end
