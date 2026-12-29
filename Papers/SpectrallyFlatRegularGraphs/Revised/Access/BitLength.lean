import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Order
import Papers.SpectrallyFlatRegularGraphs.Revised.Intervals.Differences
import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Coordinates
import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Rows
import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Ceiling

/-! ## Finite search for the basis directions and pairs, with unsuccessful scans charged in full -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module

namespace Ordered
variable {X : Type*} [AddCommGroup X] [Module Bit X]

variable (B : Form X)

/-- Each scan is billed for its complete candidate list and for the
resulting nullspace equations. A successful pair also reserves two
equations for the terminal plane or one triple replacement. -/
def pairCost : ℕ → List X → ℕ
  | 0, _ => 0
  | n+1, l => (l.product l).length +
    match first B l with
    | none => 0
    | some p => 4 + pairCost n (perp B p l)

def frameCost : ℕ → List X → ℕ
  | 0, _ => 0
  | n+1, l => l.length +
    match l.find? (fun v => decide (B v v = 1)) with
    | none => pairCost B (n+1) l
    | some u => 1 + frameCost n (cut (B u) l)

theorem pairs_le (n N : ℕ) (l : List X) (hl : l.length ≤ N) :
    pairCost B n l ≤ n*(N*N+4) := by
  induction n generalizing l with
  | zero => simp [pairCost]
  | succ n ih =>
    rw [pairCost,show (l.product l).length=l.length*l.length from List.length_product ..,Nat.succ_mul]
    have := Nat.mul_le_mul hl hl
    split
    · omega
    next p _ =>
      have hp : (perp B p l).length ≤ N := (shrink _ _).trans ((shrink _ _).trans hl)
      change l.length*l.length+(4+pairCost B n (perp B p l)) ≤ _
      have := ih (perp B p l) hp
      omega

theorem frame_le (n N : ℕ) (l : List X) (hl : l.length ≤ N) :
    frameCost B n l ≤ n*(N*N+N+5) := by
  induction n generalizing l with
  | zero => simp [frameCost]
  | succ n ih =>
    rw [frameCost]
    split
    · have hp := pairs_le B (n+1) N l hl
      rw [Nat.succ_mul] at hp ⊢
      have := Nat.mul_le_mul_left n (by omega : N*N+4 ≤ N*N+N+5)
      omega
    next u _ =>
      change l.length+(1+frameCost B n (cut (B u) l)) ≤ _
      have := ih _ ((shrink (B u) l).trans hl)
      rw [Nat.succ_mul]
      omega

end Ordered

end FlatGraphs.Strips
end

/-! ## A single cubic budget for every basis scan, independent of the moduli -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module Quad

namespace Ordered
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E]

variable {k : ℕ} (b : E ≃ₗ[Bit] Coarse.Word k) (K : Constant E)

def amount :=
  frameCost (dot E) (polynomial ((rescale K).trans b)).length
    (polynomial ((rescale K).trans b)) + 1 + pairCost (dot E) k (middle b)

def basisBudget (N : ℕ) := N*(N*N+N+5)+1+N*(N*N+4)

omit [Fintype E] in
lemma amount_le {N : ℕ} (h : k ≤ N) : amount b K ≤ basisBudget N := by
  let l := polynomial ((rescale K).trans b)
  have hl : l.length ≤ N := (number _).le.trans h
  have hm : (middle b).length ≤ N := by
    rw [middle,List.length_tail]
    exact (Nat.sub_le _ _).trans ((shrink _ _).trans ((number b).le.trans h))
  exact Nat.add_le_add (Nat.add_le_add_right
    ((frame_le (dot E) l.length N l hl).trans (Nat.mul_le_mul_right _ hl)) _)
    ((pairs_le (dot E) k N (middle b) hm).trans (Nat.mul_le_mul_right _ h))

end Ordered

end FlatGraphs.Strips
end

/-! ## Bounds on binary dimensions even when the construction fails -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

open FlatGraphs.Trial
lemma v_size : fits i.N i.V := by
  have hu : i.U ≤ i.n := (Nat.le_self_pow (by decide : (8192:ℕ) ≠ 0) _).trans i.U_le
  exact max_le Nat.lt_two_pow_self.le (hu.trans (bits_power _))

lemma b₀_size : i.b₀ ≤ i.N := by
  rcases le_or_gt i.B i.n with h|h
  · apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact ((Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) _).trans
      ((Nat.le_mul_of_pos_left _ i.Bpos).trans (i.b₀_valid h))).trans (bits_power i.n)
  simp [b₀,Nat.div_eq_of_lt h]

lemma b₁_size : i.b₁ ≤ 2*i.N := by
  apply i.b₁_min (Nat.mul_pos (by decide) i.Npos) (even_two_mul _)
  apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right i.Vpos (by decide : 12 ≤ 64))).trans
  apply i.V64.trans
  rw [sq]
  exact Nat.mul_le_mul_right _ (i.dlt.le.trans ((bits_power i.n).trans
    (Nat.pow_le_pow_right (by decide) (show i.N ≤ 2*i.N by omega))))

lemma b_size : i.b ≤ 2*i.N := max_le (by have := i.b₀_size;omega) i.b₁_size
lemma b_fit : fits (2*i.N) i.Q := Nat.pow_le_pow_right (by decide) i.b_size
lemma e_fit : fits (2*i.N) i.S := i.b_fit.le i.SQ
lemma v12 : fits (i.N*12) (i.V^12) := i.v_size.power le_rfl
lemma t_fit : fits i.N i.t := (((fit_input i.n).le i.dlt.le).difference i.R).divisor i.M

theorem dimension_operands :
    fits (i.N+i.N*12) (i.n*i.V^12) ∧ fits (8+i.N) i.B ∧ fits (6*i.N) i.L ∧
    fits (5*i.N) i.R ∧ fits (i.N+15) i.T ∧ fits (i.N+4) (i.m+1) ∧
    fits (3*i.N) (i.S*((i.d-i.R)%i.M)) := by
  have h : fits i.N i.U := i.v_size.le i.UV
  refine ⟨(fit_input i.n).product i.v12,(show fits 8 256 from le_rfl).product h,
    ((i.e_fit.power (le_refl 2)).product i.b_fit).inc (by omega),
    ((i.v_size.power (le_refl 3)).product i.e_fit).inc (by omega),?_,?_,?_⟩
  · rw [add_comm]
    exact ((show fits 15 20000 by unfold fits;decide).product h).le i.typeBound
  · unfold fits
    rw [pow_add]
    have hx : i.U ≤ 2^i.N := h
    have := i.m_le; have := i.Upos;omega
  · have hm : fits i.N ((i.d-i.R)%i.M) := ((fit_input i.n).le i.dlt.le).le
      ((Nat.mod_le _ _).trans (Nat.sub_le _ _))
    exact (i.e_fit.product hm).inc (by omega)

end Input

end FlatGraphs.Strips
end

/-! ## Linear scans for all extreme dimensions, with empty ranges recognized exactly -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

open FlatGraphs.Trial Finset
def probes := range (2*i.N+1)

lemma trial_count : i.probes.card = 2*i.N+1 := card_range _

lemma size_at {j : ℕ} (hj : j ∈ i.probes) :
    fits (16385*i.N) (2^(8192*j)*i.n) ∧
    fits (8+7*i.N) (i.B*(2^j)^3) ∧ fits (3*i.N) (2^j*i.d) ∧
    fits (8+7*i.N) (i.B*(2^j)^2*i.Q) ∧ fits (4+4*i.N) (12*4^j) ∧
    fits (8+5*i.N) (256*i.t*4^j) := by
  have he : j ≤ 2*i.N := Nat.le_of_lt_succ (mem_range.mp hj)
  have ht : fits (2*i.N) (2^j) := Nat.pow_le_pow_right (by decide) he
  have h₁ : fits (16384*i.N) (2^(8192*j)) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : fits (4*i.N) (4^j) := by
    unfold fits;rw [show 4 = 2^2 from rfl,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hn : fits i.N i.n := fit_input _
  have hb := i.dimension_operands.2.1
  exact ⟨(h₁.product hn).inc (by omega),
    (hb.product (ht.power (le_refl 3))).inc (by omega),
    (ht.product (hn.le i.dlt.le)).inc (by omega),
    ((hb.product (ht.power (le_refl 2))).product i.b_fit).inc (by omega),
    (show fits 4 12 by unfold fits;decide).product h₂,
    (((show fits 8 256 from le_rfl).product i.t_fit).product h₂).inc (by omega)⟩

theorem first_range :
    2 ≤ i.b₀ ↔ ∃ k ∈ i.probes, 0 < k ∧ Even k ∧ i.B*(2^k)^3 ≤ i.n := by
  refine ⟨fun h => ⟨i.b₀,mem_range.mpr (by have := i.b₀_size;omega),
    by omega,i.b₀even,i.b₀_valid ?_⟩,?_⟩
  · by_contra! he
    simp [b₀,Nat.div_eq_of_lt he] at h
  rintro ⟨k,_,hk,he,hc⟩
  have := i.b₀_max he hc
  obtain ⟨t,ht⟩ := he
  omega

theorem last_range :
    0 < i.ell ↔ ∃ k ∈ i.probes, 0 < k ∧ Even k ∧ k ≤ i.b ∧ i.B*(2^k)^2*i.Q ≤ i.n := by
  refine ⟨fun h => ⟨i.ell,mem_range.mpr (Nat.lt_succ_of_le (i.ell_le.trans i.b_size)),
    h,i.even,i.ell_le,?_⟩,?_⟩
  · rw [mul_assoc];apply i.ell_valid
    by_contra! he
    simp [ell,Nat.div_eq_of_lt he] at h
  rintro ⟨k,_,hk,he,hm,hc⟩
  exact hk.trans_le (i.ell_max he hm hc)

theorem bounds : i.w ∈ i.probes ∧ i.b₀ ∈ i.probes ∧ i.b₁ ∈ i.probes ∧
    i.ell ∈ i.probes ∧ i.spanLevel ∈ i.probes ∧ Chain.height i.m ≤ i.N+4 := by
  have := i.w_bound;have := i.b₀_size;have := i.b₁_size;have := i.ell_le
  have := i.b_size; have := i.planes_exact;have := i.level_le
  simp only [probes,mem_range]
  exact ⟨by omega,by omega,by omega,by omega,by omega,i.enumeration.1⟩

theorem Pass.within {i : Input} (p : i.Pass) : i.depth ∈ i.probes :=
  mem_range.mpr ((Nat.lt_succ_of_le p.depth_le).trans_le
    (by have := i.w_bound;omega))

end Input

end FlatGraphs.Strips
end

/-! ## Operands of both density checks on the failing as well as the successful path -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

open FlatGraphs.Trial
lemma r_fit : fits (5*i.N) i.R := i.dimension_operands.2.2.2.1
lemma m_fit : fits (i.N+4) i.m := i.dimension_operands.2.2.2.2.2.1.le (Nat.le_succ _)
lemma M_fit : fits i.N i.M := (fit_input i.n).divisor i.Q

theorem guard_words :
    fits (4*i.N+7) (20*((i.t+i.S)*i.S+i.M)) ∧ fits (7*i.N) (i.R*i.S) ∧
    fits (8*i.N+15) (20*((60*i.R+2*i.Q)*(i.d*i.Q-i.t*i.n+i.n)+
        2*((i.t+1)*i.n+i.d*i.Q)*i.Q)) ∧ fits (8*i.N) (i.R*i.Q*i.n) := by
  have hn : fits i.N i.n := fit_input _
  have hd := hn.le i.dlt.le
  have h₂ : fits 1 2 := le_rfl
  have h₁ : fits i.N 1 := pow_pos (by decide : 0 < (2:ℕ)) _
  have h₃ : fits 5 20 := by unfold fits;decide
  have h₄ : fits 6 60 := by unfold fits;decide
  have a : fits (4*i.N+1) ((i.t+i.S)*i.S) :=
    (((i.t_fit.inc (by omega)).max i.e_fit).product i.e_fit).inc (by omega)
  have b : fits (5*i.N+7) (60*i.R+2*i.Q) :=
    (((h₄.product i.r_fit).max ((h₂.product i.b_fit).inc (by omega)))).inc (by omega)
  have c : fits (3*i.N+1) (i.d*i.Q-i.t*i.n+i.n) :=
    (((hd.product i.b_fit).difference _).max (hn.inc (by omega))).inc (by omega)
  have d : fits (3*i.N+2) ((i.t+1)*i.n+i.d*i.Q) :=
    ((((i.t_fit.max h₁).product hn).inc (A:=3*i.N+1) (by omega)).max
      ((hd.product i.b_fit).inc (by omega)))
  have e : fits (8*i.N+8) (2*((i.t+1)*i.n+i.d*i.Q)*i.Q) :=
    ((h₂.product d).product i.b_fit).inc (by omega)
  exact ⟨(h₃.product (a.max (i.M_fit.inc (by omega)))).inc (by omega),
    (i.r_fit.product i.e_fit).inc (by omega),
    (h₃.product (((b.product c).inc (by omega)).max e)).inc (by omega),
    ((i.r_fit.product i.b_fit).product hn).inc (by omega)⟩

end Input

end FlatGraphs.Strips
end

/-! ## Offsets, exponent recursion and path word lengths without enumerating a cyclic group -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

open FlatGraphs.Trial Chain

theorem offsets (j : Band i.m) :
    fits (i.N+15) (j.beginAt+j.len) ∧ fits (i.N+4) j.1.k ∧
    j.1.bit < i.N+4 ∧ j.idx < 1024*(i.N+4) := by
  have hy : j.localNo+1 ≤ 512 := j.short
  have hv : j.beginAt+j.len ≤ i.T := by
    calc
      _ = 1+j.1.atRank*512+(j.localNo+1)*j.1.len := by unfold Band.beginAt Band.len;ring
      _ ≤ 1+j.1.atRank*512+512*j.1.len := by gcongr
      _ ≤ _ := by have := j.1.fits;unfold T;omega
  exact ⟨i.dimension_operands.2.2.2.2.1.le hv,i.m_fit.le j.1.k_le,
    j.1.index.trans_le i.enumeration.1,j.bound.trans_le
      ((Chain.count _).trans (Nat.mul_le_mul_left _ i.enumeration.1))⟩

theorem walk_size (a : Period i.m) :
    (bands i.m).length ≤ 1024*(i.N+4) ∧
    ∀ s v, decode a = some (s,v) →
      v.2.val < 2^v.1.1.bit ∧
      (Finset.range v.1.1.bit).card + (Finset.range v.1.idx).card ≤ 1025*(i.N+4) := by
  refine ⟨i.enumeration.2.2,?_⟩
  intro s v _
  have he := (i.offsets v.1).2.2
  rw [Finset.card_range,Finset.card_range]
  exact ⟨v.2.isLt,by omega⟩

end Input

end FlatGraphs.Strips
end

/-! ## Word bounds for the two rational target weights, the exact ceilings and the greedy residuals -/
noncomputable section
namespace FlatGraphs.Strips
open FlatGraphs.Trial

namespace Sheet
variable (s : Sheet)
lemma g_le : s.g ≤ s.t := Nat.div_le_self _ _
lemma a_le : s.a ≤ s.t := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
lemma activation : s.u ≤ s.S := by
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 256)).trans
    (Nat.le_mul_of_pos_right _ s.c_pos)
lemma runs : s.D₀ ≤ s.S := by
  have h : s.D₀ ≤ s.cap := (Nat.le_mul_of_pos_left _ s.piece_pos).trans_eq s.cap_eq
  exact h.trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) s.u_pos))
end Sheet

def Stored (N : ℕ) {m h : ℕ} (r : Strip.Rate m h) :=
  fits (3*N) r.a ∧ fits (2*N) r.b ∧ fits (4*N+4) (m*r.a) ∧
  fits (3*N+4) (Strip.base m h*r.b) ∧
  fits (4*N+5) (r.repeatCount*Strip.base m h*r.b) ∧
  fits (4*N+5) r.repeatCount ∧ r.last ≤ m ∧
  ∀ e ≤ Chain.height m, Chain.left m r.last e ≤ m

lemma store_rate {m h N : ℕ} (r : Strip.Rate m h) (hf : fits (N+4) m)
    (ha : fits (3*N) r.a) (hb : fits (2*N) r.b) : Stored N r := by
  have hm : fits (4*N+4) (m*r.a) := (hf.product ha).inc (by omega)
  have hc : fits (3*N+4) (Strip.base m h*r.b) :=
    ((hf.le (Strip.span_bounds _ _).1).product hb).inc (by omega)
  have he : fits (4*N+5) (r.repeatCount*Strip.base m h*r.b) :=
    (hm.max (hc.inc (by omega))).le r.quantized.2.le
  have hu := Nat.le_mul_of_pos_right r.repeatCount r.positive
  refine ⟨ha,hb,hm,hc,he,he.le (hu.trans (Nat.le_mul_of_pos_right _ r.hb)),r.last_le,?_⟩
  intro e he
  exact (Nat.le_add_right _ _).trans (Chain.fits_left r.last_le he)

namespace Input.Pass
variable {i : Input} (p : i.Pass)

lemma small_sheet : fits i.N p.sheet.S :=
  (show fits i.N i.S from Nat.pow_le_pow_right (by decide) p.ei).le (p.size.le.trans i.S₀_le)
lemma part_size : fits i.N p.sheet.D₀ := p.small_sheet.le p.sheet.runs
lemma fraction (x : ℕ) (hx : x ≤ p.sheet.t) : fits (3*i.N) (p.sheet.u*p.sheet.t*x) :=
  (((p.small_sheet.le p.sheet.activation).product i.t_fit).product (i.t_fit.le hx)).inc (by omega)

theorem both : Stored i.N p.sheet.firstRate ∧ Stored i.N p.sheet.secondRate := by
  refine ⟨store_rate _ i.m_fit (p.fraction _ p.sheet.g_le) (p.small_sheet.inc (by omega)),
    store_rate _ i.m_fit (p.fraction _ p.sheet.a_le)
      ((p.small_sheet.product p.part_size).inc (by omega))⟩
end Input.Pass

end FlatGraphs.Strips
end

/-! ## Integer numerators of the two prefix tests, including the copied lengths -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

open FlatGraphs.Trial Chain Carry
namespace Pass
variable {i} (p : i.Pass)

theorem prefix_terms (j : Chain.Piece i.m) :
    fits (i.N+4) (prev i.m j.bit j.copy) ∧ fits (2*i.N+4) (j.k*p.sheet.a) ∧
    fits (2*i.N+4) (prev i.m j.bit j.copy*p.sheet.a) ∧
    fits (i.N+2) (p.sheet.a + ratio j.copy * residue p.sheet.a p.sheet.D₀
      (prev i.m j.bit j.copy)) ∧
    fits i.N p.sheet.D₀ ∧ fits i.N (residue p.sheet.a p.sheet.D₀ j.k) := by
  have hx := step_eq j
  have hu : 1 ≤ ratio j.copy ∧ ratio j.copy ≤ 2 := by unfold ratio;split <;> omega
  have hm : fits (i.N+4) (prev i.m j.bit j.copy) :=
    i.m_fit.le ((Nat.le_mul_of_pos_left _ hu.1).trans (by have := j.k_le;omega))
  have ha := i.t_fit.le p.sheet.a_le
  have h₁ (l : ℕ) : fits i.N (residue p.sheet.a p.sheet.D₀ l) :=
    p.part_size.le (Nat.mod_lt _ p.sheet.D_pos).le
  have h₂ : fits 1 (ratio j.copy) := hu.2
  have ht := (h₂.product (h₁ (prev i.m j.bit j.copy))).inc (A:=i.N+1) (by omega)
  exact ⟨hm,((i.m_fit.le j.k_le).product ha).inc (by omega),
    (hm.product ha).inc (by omega),(ha.inc (Nat.le_succ _) |>.max ht),
    p.part_size,h₁ _⟩

theorem controls (j : Chain.Piece i.m) (x : ℕ) :
    1 ≤ slots p.sheet.a p.sheet.D₀ j x ∧ slots p.sheet.a p.sheet.D₀ j x ≤ 130 ∧
    p.sheet.rows < 256 ∧ p.sheet.firstRate.need ≤ 128 ∧ p.sheet.secondRate.need ≤ 128 := by
  have h := p.certified
  have hm := count_bounds p.sheet.a p.sheet.D₀ j x p.sheet.D_pos (by
    have hh := h.f6
    unfold Sheet.f at hh;omega)
  have h₁ := h.first_ok
  have h₂ := h.second_ok
  have h₃ := h.layers
  have h₄ := h.f6
  unfold Sheet.f at *
  exact ⟨by omega,by omega,h.row_limit,by omega,by omega⟩
end Pass

end Input

end FlatGraphs.Strips
end
