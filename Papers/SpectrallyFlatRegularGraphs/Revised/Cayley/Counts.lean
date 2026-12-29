import Papers.SpectrallyFlatRegularGraphs.Revised.Cayley.Matching

/-! ## Label translations, with no zero direction and no identity flag -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Words Digit Rect Finset Reflection

namespace Scheme
variable (s : Scheme)

def block (i j : ℕ) : Board s.Q :=
  Matrix.of fun u v =>
    if s.offset i j = some (decode base s.len u - decode base s.len v) then 1 else 0

def readLabel (i j x y : ℕ) :=
  match s.offset i j with
  | none => 0
  | some z => transCount (idWord _) z x y

theorem label_count (i j : ℕ) {x y : ℕ} (hx : x ≤ s.Q) (hy : y ≤ s.Q) :
    s.readLabel i j x y = headCount (s.block i j) x y := by
  rw [readLabel]
  cases h : s.offset i j with
  | none => simp [headCount,edges,block,h]
  | some z =>
    apply (pair_sum (idWord _) z hx hy).trans
    symm
    refine board_range _ _ ?_ hx hy
    intro u v
    rw [block,Matrix.of_apply,h]
    apply if_congr _ rfl rfl
    rw [Option.some.injEq,Words.get_eq,Words.get_eq]
    exact eq_comm

theorem code (i j : ℕ) : s.line i j = if (s.offset i j).isSome then 1 else 0 := rfl

theorem label_rows (i j : ℕ) (u : Fin s.Q) :
    ∑ v, s.block i j u v = s.line i j := by
  rw [s.code]
  simp only [block,Matrix.of_apply]
  cases h : s.offset i j with
  | none => simp
  | some z =>
    have he (v : Fin s.Q) : (some z = some (decode base s.len u - decode base s.len v)) ↔
        translate z u = v := by rw [Option.some.injEq,translate_iff]
    let r : Fin s.Q := translate z u
    rw [sum_eq_single r]
    · simp [he,r]
    · intro v _ hv
      rw [if_neg (fun heq => hv ((he v).mp heq).symm)]
    · simp

lemma point_address (x y : ℕ) :
    s.original x y = s.block (x/s.Q) (y/s.Q) (Rect.within s.Qpos x) (Rect.within s.Qpos y) := by
  have hd (z : ℕ) : decode base s.len (Rect.within s.Qpos z) = digits base s.len z :=
    (digits_eq (a := s.len) z s.Qpos).symm
  erw [block,Matrix.of_apply,hd x,hd y]
  have he := s.original_iff x y
  rw [loc,loc,s.at_rank,s.at_rank] at he
  have hb := s.bit x y
  split
  · exact he.mpr ‹_›
  · have h : s.original x y ≠ 1 := mt he.mp ‹_›
    omega

lemma grid_labels : s.start₂ = grid s.n s.Qpos s.block := by
  ext i j
  exact s.point_address _ _

lemma start_symm : s.start₂.IsSymm := by
  rw [← s.original_eq]
  exact clipped_symm s.layer s.watcher _ (s.toStage.clips s.gWords s.fibers)

theorem start_rows : CellRows s.start₂ s.Q s.line := by
  rw [s.grid_labels]
  apply Grid.rows s.Qpos (s.grid_labels ▸ s.start_symm)
  exact fun i j _ _ => s.label_rows i j

theorem start_bound : CellBound s.start₂ s.Q 1 := by
  rw [s.grid_labels]
  apply Grid.bound s.Qpos (H := s.line) (fun i j _ _ => s.label_rows i j)
  intro i j _ _
  rw [s.code]
  split <;> decide

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Exact complete rows and comparison with the full universe before and after reflection -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Rect Reflection Finset

namespace Scheme
variable (s : Scheme)

def deck (change : Bool) := if change then s.newLayer else s.layer
abbrev renewed (change : Bool) (n : ℕ) (hn : n ≤ s.fibers*s.D) :=
  clipped (s.deck change) hn

lemma original_grid {n : ℕ} (hn : n ≤ s.fibers*s.D) :
    clipped s.layer hn = grid n s.Qpos s.block := by
  ext x y
  have h := s.link (slots hn x).1 (slots hn y).1 (slots hn x).2 (slots hn y).2
  simp only [slot,slot_val] at h
  rw [grid,← s.point_address]
  change (if s.layer.old (slots hn x).1 (slots hn y).1 (slots hn x).2 (slots hn y).2 then 1 else 0) = _
  have := s.bit x y
  rw [if_congr h rfl rfl]
  split <;> omega

variable (b : Bool)

lemma renewed_row {n : ℕ} (hn : n ≤ s.fibers*s.D) (v : Fin n)
    (j : ℕ) (hj : (j+1)*s.Q ≤ n) :
    edges (s.renewed b n hn) v (v.val+1) (j*s.Q) ((j+1)*s.Q) = s.line (v.val/s.Q) j := by
  have he (p : ℕ) (hp : p*s.Q ≤ n) :
      edges (s.renewed b n hn) v (v.val+1) 0 (p*s.Q) =
      edges (grid n s.Qpos s.block) v (v.val+1) 0 (p*s.Q) := by
    rw [← s.original_grid hn]
    cases b
    · rfl
    have ht := row_aligned s.layer s.watcher hn v (p*s.highQ)
      (by rw [mul_assoc,s.packQ];exact hp) false
    rw [mul_assoc,s.packQ] at ht
    simpa only [identityPart,Bool.false_eq_true,if_false,add_zero] using ht
  have hl := Nat.mul_le_mul_right s.Q (show j ≤ j+1 from Nat.le_succ j)
  have hh := he _ hj
  rw [right_split _ (Nat.zero_le _) hl,right_split (grid n s.Qpos s.block) (Nat.zero_le _) hl,
    he _ (hl.trans hj)] at hh
  rw [Nat.add_left_cancel hh]
  rw [add_mul,one_mul] at hj ⊢
  rw [Grid.row s.Qpos _ _ le_rfl hj,Rect.full]
  exact s.label_rows _ _ _

abbrev top := s.renewed b s.n s.fit_slots

lemma compare_full (i : Fin s.n) (x y : ℕ) :
    edges (s.top b) i (i.val+1) x y ≤
    edges (s.renewed b s.vol s.group_eq.ge) (i.castLE s.fit) (i.val+1) x y := by
  erw [row_sum,row_sum _ (i.castLE s.fit)]
  let e : Fin s.n → Fin s.vol := Fin.castLE s.fit
  have h : (slice s.n x y).image e ⊆ slice s.vol x y := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    rw [mem_slice] at hv ⊢
    exact hv
  apply le_trans _ (sum_le_sum_of_subset h)
  have hei : Function.Injective e := fun _ _ he => Fin.ext (congrArg (fun z : Fin s.vol => z.val) he)
  rw [sum_image hei.injOn]
  refine sum_le_sum fun j _ => le_of_eq ?_
  rfl

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Two nested prefix readers, first-orbit count and the single reflection packet -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Rect Reflection Finset
set_option exponentiation.threshold 1024

namespace Scheme
variable (s : Scheme)

def linkSum (i j : ℕ) := s.cellsCount (i+1) j - s.cellsCount i j
def rawHead := cellHead s.Q s.cellsCount s.linkSum s.readLabel

lemma inside {x : ℕ} (hx : x*s.Q < s.n) : x < s.P^2 :=
  Nat.lt_of_mul_lt_mul_right (hx.trans_le (s.fit.trans_eq s.volume_eq.symm))

lemma inside_le {x : ℕ} (hx : x*s.Q ≤ s.n) : x ≤ s.P^2 :=
  Nat.le_of_mul_le_mul_right (hx.trans (s.fit.trans_eq s.volume_eq.symm)) s.Qpos

theorem doublePrefix (x y : ℕ) (hx : x ≤ s.n) (hy : y ≤ s.n) :
    s.rawHead x y = headCount (s.old + identityPart s.n false) x y := by
  rw [s.original_eq,show identityPart s.n false = 0 from rfl,add_zero]
  apply Summaries.cellHead_eq _ s.start_rows hx hy
  rw [s.grid_labels]
  apply Grid.summaries
  · intro u v hu hv
    rw [s.cells_exact (s.inside_le hu) (s.inside_le hv)]
    exact board_range _ _ s.cells_at (s.inside_le hu) (s.inside_le hv)
  · exact fun _ _ hu hv => diff_prefix _ _ s.cells_at _ (fun _ _ => s.cells_exact)
      (s.inside hu) (s.inside_le hv)
  · exact fun i j _ _ _ ha _ hb _ _ => s.label_count i j ha.le hb.le

abbrev frontCount := s.toStage.boxes₁ s.gWords
def bundle := packet s.layer s.watcher s.n s.frontCount s.rawHead
def readMix : Counter := fun a b x y => (s.bundle a b x y).decode s.n false a b x y

lemma front_count (a b x y : ℕ) :
    s.frontCount a b x y = edges (front s.watcher s.fit_slots) a b x y := by
  rw [watcher,s.toStage.front_eq]
  exact s.toStage.boxes₁_eq s.gWords a b x y

theorem read_eq (a b x y : ℕ) : s.readMix a b x y = edges s.mix a b x y := by
  have he := (local_rectangle s.layer s.watcher s.fit_slots s.front_count
    false s.doublePrefix a b x y).2
  rw [show front s.watcher s.fit_slots = s.raw₁ from s.toStage.front_eq s.gWords _] at he
  exact he

theorem read_cost (a b x y : ℕ) :
    let L := 16*base*(s.N^64+1)
    (s.bundle a b x y).cost ≤ 5+4*(1+3*L+L^2*s.N^64) :=
  s.toStage.packet_bound _

theorem mix_binary : Binary s.mix := by
  have hf : s.watcher.Good := s.watcher.good_of_digits
    (s.toStage.forbiddenInput s.gWords s.fibers) s.room_fiber.1 s.room_fiber.2
  unfold mix
  rw [show s.raw₁ = front s.watcher s.fit_slots from (s.toStage.front_eq s.gWords _).symm]
  exact combined s.layer s.watcher _ (s.toStage.clips _ _) hf

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Rows at the last incomplete first-coordinate block -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Rect Reflection Finset Uniform

namespace Scheme
variable (s : Scheme)

abbrev M := s.n/s.Q
abbrev cover := ceilQuot s.n s.Q
lemma cover_sq : s.cover ≤ s.P^2 :=
  (ceilQuot_le _ s.Qpos _).mpr (s.fit.trans_eq s.volume_eq.symm)
lemma M_sq : s.M ≤ s.P^2 := s.inside_le (Nat.div_mul_le_self _ _)

variable (z : Bool)
lemma top_bound : CellBound (s.top z) s.Q 1 := by
  intro i j
  by_cases hj : j*s.Q < s.n
  · apply (s.compare_full z i _ _).trans
    have hs : (j+1)*s.Q ≤ s.vol := (Nat.mul_le_mul_right _ (s.inside hj)).trans_eq s.volume_eq
    erw [s.renewed_row z _ (i.castLE s.fit) _ hs]
    rw [s.code]
    split <;> decide
  · have h : slice s.n (j*s.Q) ((j+1)*s.Q) = ∅ := by
      ext v
      have := v.isLt
      simp only [mem_slice,notMem_empty,iff_false]
      omega
    simp [edges,h]

lemma to_cells {n : ℕ} (hn : n ≤ s.fibers*s.D) (i : Fin n)
    (u : Fin (s.P^2)) (hu : i.val/s.Q = u) {w : ℕ} (hw : w ≤ s.P^2)
    (hp : w*s.Q ≤ n) :
    edges (s.renewed z n hn) i (i.val+1) 0 (w*s.Q) =
      edges s.cellsBoard u (u.val+1) 0 w := by
  rw [row_sum s.cellsBoard,prefix_range _ _ (s.cells_at u) hw,← hu]
  clear hu u
  induction w with
  | zero => simp [edges]
  | succ w ih =>
    have hl := Nat.mul_le_mul_right s.Q (show w ≤ w+1 from Nat.le_succ w)
    rw [right_split _ (Nat.zero_le _) hl,ih (by omega) (hl.trans hp),
      s.renewed_row z hn i w hp,sum_range_succ]

abbrev blocks := s.M/s.P
abbrev covered := s.blocks*s.P

lemma covered_fit : s.covered ≤ s.M := Nat.div_mul_le_self _ _
lemma end_cell : s.cover ≤ (s.blocks+1)*s.P := by
  have h : s.M < (s.blocks+1)*s.P := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ s.Ppos
  apply (ceilQuot_le _ s.Qpos _).mpr
  exact ((Nat.div_lt_iff_lt_mul s.Qpos).mp h).le

theorem complete_degree (i : Fin s.n) :
    s.blocks*s.h ≤ (∑ j, (s.top z) i j) + s.h ∧ ∑ j, (s.top z) i j ≤ s.blocks*s.h + s.h := by
  let u : Fin (s.P^2) := ⟨i.val/s.Q,s.inside ((Nat.div_mul_le_self _ _).trans_lt i.isLt)⟩
  have hc := s.covered_fit.trans s.M_sq
  have hp : s.covered*s.Q ≤ s.n := (Nat.le_div_iff_mul_le s.Qpos).mp s.covered_fit
  have he := s.cells_rows.to_prefix u hc
  rw [← Across.row_eq,Across.row] at he
  have hl : s.blocks*s.h ≤ edges s.cellsBoard u (u.val+1) 0 s.covered + s.h := by
    rw [he]
    split <;> omega
  have hh : edges s.cellsBoard u (u.val+1) 0 s.covered ≤ s.blocks*s.h := by
    rw [he]
    exact Nat.sub_le _ _
  rw [← Rect.full (n := s.n),← row_sum]
  constructor
  · apply le_trans _ (Nat.add_le_add_right (row_mono (s.top z) i le_rfl hp) s.h)
    rw [top,s.to_cells z _ i u rfl hc hp]
    exact hl
  · apply (s.compare_full z i _ _).trans
    have ha := ceilQuot_mul s.n s.Qpos
    have hv : s.cover*s.Q ≤ s.vol := (Nat.mul_le_mul_right _ s.cover_sq).trans_eq s.volume_eq
    refine (row_mono _ (i.castLE s.fit) le_rfl ha).trans ?_
    erw [s.to_cells z s.group_eq.ge (i.castLE s.fit) u rfl s.cover_sq hv]
    apply (row_mono _ _ le_rfl s.end_cell).trans
    have hw := Nat.mul_le_mul_right s.P (show s.blocks ≤ s.blocks+1 from Nat.le_succ _)
    rw [right_split _ (Nat.zero_le _) hw]
    exact Nat.add_le_add hh (s.cells_bound u s.blocks)

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end
