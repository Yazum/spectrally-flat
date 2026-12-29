import Papers.SpectrallyFlatRegularGraphs.Revised.Cayley.Sizes
import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Cells
import Papers.SpectrallyFlatRegularGraphs.Revised.Cayley.Directions

/-! ## §3.4. Final checks for the direction construction -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Filter Topology

namespace Stage
variable (i : Stage)

def gate := decide (i.R < i.H ∧ 500 ≤ i.R ∧ 30*i.R ≤ i.n ∧
  60*i.R < i.r ∧ 60*i.R < i.Q ∧ i.D < i.r ∧ 2*i.m+i.ell ≤ i.b ∧ i.b ≤ 5*i.m ∧
  i.h ≤ i.P ∧ 20*(2*i.k+2) ≤ i.R ∧ 20*(i.k+3*i.P+1) ≤ i.R)

structure Guard : Prop where
  reserve : i.R < i.H
  big : 500 ≤ i.R
  span : 30*i.R ≤ i.n
  rwide : 60*i.R < i.r
  Qwide : 60*i.R < i.Q
  fiber : i.D < i.r
  project : 2*i.m+i.ell ≤ i.b
  ambient : i.b ≤ 5*i.m
  width : i.h ≤ i.P
  band : 20*(2*i.k+2) ≤ i.R
  budget : 20*(i.k+3*i.P+1) ≤ i.R

lemma checked : i.gate ↔ i.Guard := by
  rw [gate,decide_eq_true_eq]
  exact ⟨fun ⟨a,b,c,d,e,f,g,j,k,t,u⟩ => ⟨a,b,c,d,e,f,g,j,k,t,u⟩,
    fun h => ⟨h.reserve,h.big,h.span,h.rwide,h.Qwide,h.fiber,h.project,h.ambient,h.width,
      h.band,h.budget⟩⟩

theorem all_curve : ∀ᶠ j in large, j.Guard := by
  filter_upwards [windows,dimensions,under_P kslow] with j h hv hk
  obtain ⟨ha,hb,hn,hr,hq⟩ := h
  exact ⟨ha,hb,hn,hr,hq,j.short_fiber,hv.1,hv.2,j.h_le,by unfold R;omega,
    by unfold R;omega⟩

end Stage

structure Plan extends Stage where
  g : toStage.Guard

namespace Plan

def large : Filter Plan := comap (fun j : Plan => j.n) atTop
theorem large_stage : Tendsto toStage large Stage.large :=
  tendsto_comap_iff.mpr tendsto_comap

end Plan

variable {T : ℕ → ℕ → Type*}

/-- This last domain test has no access to any continuation of the search. -/
def routeCurve (j : Stage) (back : T j.n j.d) (next : ∀ s : Plan, T s.n s.d) : T j.n j.d :=
  if h : j.gate then next ⟨j,j.checked.mp h⟩ else back

theorem final_fallback (j : Stage) (back : T j.n j.d)
    (next : ∀ s : Plan, T s.n s.d) (hf : ¬j.Guard) : routeCurve j back next = back :=
  dif_neg (fun h => hf (j.checked.mp h))

namespace Plan

theorem route (s : Plan) (back : T s.n s.d) (next : ∀ j : Plan, T j.n j.d) :
    routeCurve s.toStage back next = next s := by
  rw [routeCurve,dif_pos (s.toStage.checked.mpr s.g)]

theorem transfer {P : Stage → Prop} (h : ∀ᶠ j in large, P j.toStage) :
    ∀ᶠ i in Stage.large, P i := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_comap.mp h)
  filter_upwards [Stage.all_curve,Stage.large_n.eventually (eventually_ge_atTop N)]
    with i hg hn
  exact hN _ hn ⟨i,hg⟩ rfl

theorem selected (tz : ThornerZaman) :
    ∀ᶠ j in Input.large, ∃ s : Plan, s.toInput = j :=
  Stage.transfer tz (Stage.all_curve.mono fun i h => ⟨⟨i,h⟩,rfl⟩)

end Plan

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## §3.4. Ordinary integer ranks in the orbit and Cayley orders -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Digit Words Stage

structure Scheme extends Plan where
  G : Type
  K : Type
  [Gfield : Field G]
  [Kfield : Field K]
  [Gfinite : Fintype G]
  [Kfinite : Fintype K]
  [Gdec : DecidableEq G]
  [Kdec : DecidableEq K]
  [Galg : Algebra (ZMod toPlan.p) G]
  [Kalg : Algebra (ZMod base) K]
  gWords : @Digit.Basis toPlan.p toPlan.a G ⟨toPlan.prime⟩ _ _
  kWords : Basis base toPlan.m K

namespace Scheme
attribute [instance] Gfield Kfield Gfinite Kfinite Gdec Kdec Galg Kalg

variable (s : Scheme)
abbrev len := s.b-2*s.m
abbrev small := s.len-s.ell
abbrev highQ := base^s.small
abbrev fibers := s.P^2*s.highQ
abbrev Z := s.toStage.Z s.gWords
abbrev Y := s.toStage.Y s.gWords
abbrev raw₁ := s.toStage.first s.gWords

theorem cardG : Fintype.card s.G = s.r := Digit.card_eq s.gWords
theorem cardK : Fintype.card s.K = s.P := Digit.card_eq s.kWords
theorem len_le : s.len ≤ 3*s.m := by have := s.g.ambient;unfold len;omega
theorem len_eq : s.len+(s.m+s.m) = s.b := by have := s.g.project;unfold len;omega
theorem ell_le : s.ell ≤ s.len := by have := s.g.project;unfold len;omega
theorem small_eq : s.small+s.ell = s.len := Nat.sub_add_cancel s.ell_le
theorem small_le : s.small ≤ s.len := Nat.sub_le _ _
theorem packQ : s.highQ * s.D = s.Q := by
  change base^s.small * base^s.ell = base^s.len
  rw [← pow_add,s.small_eq]
theorem volume_eq : s.P^2*s.Q = s.vol :=
  s.toStage.vol_eq ((Nat.le_add_right _ _).trans s.g.project)
theorem group_eq : s.fibers*s.D = s.vol := by
  rw [fibers,mul_assoc,s.packQ,s.volume_eq]
theorem fit_slots : s.n ≤ s.fibers*s.D := s.group_eq.symm ▸ s.fit
theorem hi_pos : 0 < s.highQ := pow_pos base_pos _
theorem group_pos : 0 < s.fibers := Nat.mul_pos (pow_pos s.Ppos _) s.hi_pos

scoped instance nonzeroFibers (s : Scheme) : NeZero s.fibers := ⟨s.group_pos.ne'⟩
scoped instance nonzeroVolume (s : Scheme) : NeZero s.vol := ⟨s.vol_pos.ne'⟩

abbrev W (j : ℕ) := Word base j
abbrev vModel := product s.kWords s.kWords
abbrev fullModel (j : ℕ) := product s.vModel (idWord j)

def site (j z : ℕ) : Label s.K (W j) := get (s.fullModel j) z
abbrev loc (z : ℕ) := s.site s.len z
abbrev group (z : ℕ) := s.site s.small z

lemma at_rank (j z : ℕ) :
    s.site j z = (get s.vModel (z/base^j),digits base j z) := by
  rw [site,fullModel,product_get];rfl

lemma site_size (j : ℕ) : base^(j+(s.m+s.m)) = s.P^2*base^j := by
  rw [pow_add,pow_add,sq,mul_comm]; rfl

theorem site_inj {j x y : ℕ} (hx : x < s.P^2*base^j) (hy : y < s.P^2*base^j)
    (h : s.site j x = s.site j y) : x = y := by
  have he := congrArg (key (s.fullModel j)) h
  rwa [site,site,key_get _ (hx.trans_eq (s.site_size j).symm),
    key_get _ (hy.trans_eq (s.site_size j).symm)] at he

theorem drop (z : ℕ) : s.group (z/s.D) =
    ((s.loc z).1,high s.small_le (s.loc z).2) := by
  have hd : s.len-s.small = s.ell := by have := s.small_eq;omega
  rw [group,loc,s.at_rank,s.at_rank,Nat.div_div_eq_div_mul,mul_comm s.D]
  change (get s.vModel (z/(s.highQ*s.D)),_) = (_,high _ (digits base s.len z))
  rw [s.packQ,high_digits,hd]
  rfl

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Full and cut pairs of direction blocks, including the missing diagonal -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Stage Words Digit Rect Finset

namespace Across

def degree (h i j : ℕ) := if i = j then 0 else h
def row (h i y : ℕ) := y*h - if i < y then h else 0
def total (h x y : ℕ) := x*(y*h) - min x y*h

lemma degree_le (h i j : ℕ) : degree h i j ≤ h := by unfold degree;split <;> omega

lemma one (h i y : ℕ) :
    (∑ j ∈ range y, degree h i j) + (if i < y then h else 0) = y*h := by
  have e (j : ℕ) : degree h i j + (if i=j then h else 0) = h := by
    simp only [degree];split <;> simp
  simpa [sum_add_distrib] using sum_congr (s₁ := range y) rfl (fun j _ => e j)

lemma row_eq (h i y : ℕ) : row h i y = ∑ j ∈ range y, degree h i j := by
  rw [row,← one h i y,Nat.add_sub_cancel]

lemma total_eq (h x y : ℕ) : total h x y = ∑ i ∈ range x, ∑ j ∈ range y, degree h i j := by
  have he := sum_congr (s₁ := range x) rfl (fun i _ => one h i y)
  have ht : (range x).filter (fun i => i < y) = range (min x y) := by
    ext; simp
  rw [sum_add_distrib,← sum_filter,ht,sum_const,sum_const,card_range,card_range,
    smul_eq_mul,smul_eq_mul] at he
  rw [total,← he,Nat.add_sub_cancel]

end Across

namespace Scheme
variable (s : Scheme)

def push (i j : ℕ) := get s.kWords i - get s.kWords j

def tile (i j : ℕ) : Board s.P := Matrix.of fun u v =>
  Curve.hit s.kWords s.h (s.push i j) (get s.kWords u) (get s.kWords v)

def cellsBoard := grid (s.P^2) s.Ppos s.tile

def offset (i j : ℕ) := Curve.jump s.kWords s.len_le s.h (get s.vModel i-get s.vModel j)
def line (i j : ℕ) := if (s.offset i j).isSome then 1 else 0

theorem line_eq (i j : ℕ) : s.line i j =
    Curve.hit s.kWords s.h (s.push (i/s.P) (j/s.P)) (get s.kWords i) (get s.kWords j) := by
  rw [line,offset,vModel,product_get,product_get]
  exact Curve.active _ _ _ _ _ _

lemma cells_at (i j : Fin (s.P^2)) : s.cellsBoard i j = s.line i j := by
  rw [s.line_eq,cellsBoard,grid,tile,Matrix.of_apply]
  simp only [Rect.within]
  exact congrArg₂ (Curve.hit s.kWords s.h (s.push (i.val/s.P) (j.val/s.P)))
    (get_mod _ _) (get_mod _ _)

lemma line_symm (i j : ℕ) : s.line j i = s.line i j := by
  rw [s.line_eq,s.line_eq,push,push,← neg_sub,Curve.hit_reverse]

theorem cells_symm : s.cellsBoard.IsSymm := by
  ext i j
  rw [Matrix.transpose_apply,s.cells_at,s.cells_at,s.line_symm]

lemma cut_lt {i : ℕ} (hi : i*s.P < s.P^2) : i < s.P :=
  lt_of_mul_lt_mul_right (by rwa [sq] at hi) (Nat.zero_le _)

theorem regularTiles : Grid.RegularTiles (s.P^2) s.tile (Across.degree s.h) := by
  intro i j hi hj u
  simp only [tile,Matrix.of_apply]
  have es (f : s.K → ℕ) : ∑ v : Fin s.P, f (get s.kWords v) = ∑ v, f v := by
    simp_rw [get_eq s.kWords]
    exact Equiv.sum_comp (order s.kWords) f
  have ez : s.push i j = 0 ↔ i = j := by
    rw [push,sub_eq_zero]
    constructor
    · intro e
      have he := congrArg (key s.kWords) e
      rwa [key_get _ (s.cut_lt hi), key_get _ (s.cut_lt hj)] at he
    · intro e; rw [e]
  rw [es (Curve.hit s.kWords s.h (s.push i j) (get s.kWords u)), Curve.degree _ _ _ _ s.h_le,
    if_congr ez rfl rfl]
  rfl

theorem cells_rows : CellRows s.cellsBoard s.P (Across.degree s.h) :=
  Grid.rows _ s.cells_symm s.regularTiles

theorem cells_bound : CellBound s.cellsBoard s.P s.h :=
  Grid.bound _ s.regularTiles fun _ _ _ _ => Across.degree_le _ _ _

def readDirections (i j x y : ℕ) := Curve.read s.kWords s.h (s.push i j) x y
def cellsCount := cellHead s.P (Across.total s.h) (Across.row s.h) s.readDirections

lemma cells_exact {x y : ℕ} (hx : x ≤ s.P^2) (hy : y ≤ s.P^2) :
    s.cellsCount x y = headCount s.cellsBoard x y := by
  apply Summaries.cellHead_eq _ s.cells_rows hx hy
  apply Grid.summaries
  · exact fun i j _ _ => Across.total_eq s.h i j
  · exact fun i j _ _ => Across.row_eq s.h i j
  · intro i j a b _ ha _ hb _ _
    apply (Curve.read_eq s.kWords s.h (s.push i j) s.h_le ha.le hb.le).trans
    exact (board_range (s.tile i j) (fun u v =>
      Curve.hit s.kWords s.h (s.push i j) (get s.kWords u) (get s.kWords v))
      (fun _ _ => rfl) ha.le hb.le).symm

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end
