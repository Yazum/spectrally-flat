import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Select
import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Polynomials

/-! ## The normalized binary quadratic polynomial and multiplication on the two cell words -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E]

/-- In the normalized field basis (α,1) the polynomial is X²+X+κ.
The second Shoup call supplies the unnormalized polynomial. -/
structure Constant (E : Type*) [Field E] where
  κ : E
  ok : ∀ x : E, x^2+x+κ ≠ 0

namespace Constant
variable (K : Constant E)
lemma ne : K.κ ≠ 0 := by simpa using K.ok 0

def times (z X : E × E) : E × E :=
  (z.1*X.1 + z.1*X.2 + z.2*X.1, K.κ*z.1*X.1 + z.2*X.2)

lemma assoc (x y z : E × E) :
    K.times (K.times x y) z = K.times x (K.times y z) := by
  ext <;> simp only [times] <;> ring

lemma exchange (x y : E × E) : K.times x y = K.times y x := by
  ext <;> simp only [times] <;> ring

def norm (z : E × E) := K.κ*z.1^2 + z.2^2 + z.1*z.2

lemma norm_nonzero (z : E × E) (hz : z ≠ 0) : K.norm z ≠ 0 := by
  intro he
  rcases z with ⟨c,a⟩
  change K.κ*c^2 + a^2 + c*a = 0 at he
  by_cases hc : c=0
  · simp [hc] at he
    exact hz (Prod.ext hc he)
  apply K.ok (a/c)
  field_simp
  linear_combination he

def inverse (z : E × E) : E × E := (z.1/K.norm z,(z.2+z.1)/K.norm z)

variable [Algebra Bit E]
lemma undo (z : E × E) (hz : z ≠ 0) : K.times (K.inverse z) z = (0,1) := by
  have h := K.norm_nonzero z hz
  ext <;> simp only [times,inverse]
  · field_simp
    rw [add_comm z.2 z.1,Twisted.twice,mul_zero,mul_zero]
  field_simp
  unfold norm;ring

def permute (z : E × E) (hz : z ≠ 0) : (E × E) ≃ (E × E) where
  toFun := K.times z
  invFun := K.times (K.inverse z)
  left_inv x := by rw [← K.assoc,K.undo _ hz];simp [times]
  right_inv x := by rw [← K.assoc,K.exchange z,K.undo _ hz];simp [times]

end Constant

end Quad

end FlatGraphs.Strips
end

/-! ## Two orthogonal factors and the characteristic-two cell phase -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Finset Matrix

namespace Quad
variable {E : Type*} [Field E] [Algebra Bit E]

abbrev Cell (E : Type*) := E × E
def base (x y : Cell E) := x.1*y.1+x.1*y.2+x.2*y.1
def lane (x : Cell E) := x.1+x.2
def twist (r z : E) : Cell E := (r+z,r)
def enter (r z : E) (x : Cell E) := r*x.2 + z*lane x

def decompose : Cell E ≃ Cell E where
  toFun x := (x.2,x.1+x.2)
  invFun y := (y.2+y.1,y.1)
  left_inv x := by simp only [add_assoc,Twisted.twice,add_zero]
  right_inv y := by simp only [add_assoc,Twisted.twice,add_zero]

lemma remove (x y : Cell E) :
    base x y = (decompose x).1*(decompose y).1 + (decompose x).2*(decompose y).2 := by
  change base x y = x.2*y.2 + (x.1+x.2)*(y.1+y.2)
  unfold base
  linear_combination -(Twisted.twice (x.2*y.2))

lemma enters (r z : E) (x : Cell E) : base (twist r z) x = enter r z x := by
  simp only [base,enter,twist,lane]
  linear_combination Twisted.twice (r*x.1)

omit [Algebra Bit E] in
lemma same (x y : Cell E) : base x y = base y x := by unfold base;ring

omit [Algebra Bit E] in
lemma base_add (x y z : Cell E) : base (x+y) z = base x z + base y z := by
  simp only [base,Prod.fst_add,Prod.snd_add];ring

namespace Constant
variable (K : Constant E)

omit [Algebra Bit E] in
lemma head (x y : Cell E) : (K.times x y).1 = base x y := rfl

lemma dual (u : E) :
    K.times (1,0) (twist (u/K.κ) 0) = (0,u) := by
  ext
  · change (1:E)*(u/K.κ+0)+1*(u/K.κ)+0*(u/K.κ+0)=0
    simp only [one_mul,zero_mul,add_zero,Twisted.twice]
  change K.κ*1*(u/K.κ+0)+0*(u/K.κ)=u
  rw [mul_one,add_zero,zero_mul,add_zero,mul_div_cancel₀ _ K.ne]

omit [Algebra Bit E] in
lemma slide (y x z : Cell E) : base (K.times y x) z = base y (K.times x z) :=
  congrArg Prod.fst (K.assoc y x z)

omit [Algebra Bit E] in
lemma muladd (u x y : Cell E) : K.times u (x+y) = K.times u x + K.times u y := by
  ext <;> simp only [times,Prod.fst_add,Prod.snd_add] <;> ring

omit [Algebra Bit E] in
lemma twist_both (u x y : Cell E) :
    base (K.times u x) (K.times u y) =
      base (K.times u u) (K.times x y) := by
  rw [K.slide,← K.assoc x u y,K.exchange x u,K.assoc u x y,← K.slide]

end Constant

end Quad

end FlatGraphs.Strips
end

/-! ## Use the polynomial axes, rescaled by the factor from the quadratic extension -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module Quad Coarse

namespace Ordered
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E]

variable {k : ℕ} (b : E ≃ₗ[Bit] Coarse.Word k)
def polynomial := List.ofFn (Basis.ofEquivFun b)
omit [Fintype E] in
lemma number : (polynomial b).length = k := List.length_ofFn
omit [Fintype E] in
lemma complete : hull (polynomial b) = ⊤ := by
  have he : {z | z ∈ polynomial b} = Set.range (Basis.ofEquivFun b) := by
    ext z; exact List.mem_ofFn
  rw [hull,he,Basis.span_eq]

include b in
omit [Fintype E] in
lemma rankDim : finrank Bit E = k :=
  (finrank_eq_card_basis (Basis.ofEquivFun b)).trans (Fintype.card_fin _)

omit [Fintype E] in
lemma tight : Tight (polynomial b) := by
  rw [Tight,number,complete,finrank_top,rankDim b]

lemma strong : Strong (dot E) (polynomial b) := by
  intro x _ h
  exact dot_nd.1 x fun y => h y (by rw [complete];trivial)

lemma ordinary_plane : ¬ Alternating (dot E) (polynomial b) := by
  obtain ⟨u,hu⟩ := detects (one_ne_zero : (1:E) ≠ 0)
  intro he
  have h := he u (by rw [complete];trivial)
  rw [dot_at,← sq,tr_sq] at h
  rw [one_mul,h] at hu
  exact zero_ne_one hu

variable (K : Constant E)
def rescale : E ≃ₗ[Bit] E where
  toFun x := x*K.κ
  invFun x := x/K.κ
  left_inv x := mul_div_cancel_right₀ x K.ne
  right_inv x := div_mul_cancel₀ x K.ne
  map_add' _ _ := add_mul ..
  map_smul' _ _ := smul_mul_assoc ..

omit [Fintype E] in
lemma rescaled (i : Fin k) :
    K.times (1,0) (twist (Basis.ofEquivFun ((rescale K).trans b) i) 0) =
      (0,Basis.ofEquivFun b i) := by
  rw [Basis.coe_ofEquivFun,Basis.coe_ofEquivFun]
  exact K.dual _

def axes {r h : ℕ} (hk : r+h+4 ≤ k) : Weyl.Frame (dot E) r h :=
  frame dot_sym (strong ((rescale K).trans b)) (tight _) (ordinary_plane _)
    (by rw [number];exact hk)

end Ordered

end FlatGraphs.Strips
end

/-! ## The constant polynomial is the first free direction of the trace kernel -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module Quad Coarse

namespace Ordered
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E]

open OrbitPlane Polynomial
variable {k : ℕ} (b : E ≃ₗ[Bit] Coarse.Word k)

def Starts (b : E ≃ₗ[Bit] Coarse.Word k) : Prop := ∃ t, polynomial b = 1::t

lemma starts (M : Modulus 2 (k+1)) : Starts M.digits := by
  rw [Starts,polynomial,List.ofFn_succ]
  refine ⟨List.ofFn (fun i : Fin k => Basis.ofEquivFun M.digits i.succ),?_⟩
  have h : Modulus.encode (Pi.single (0:Fin (k+1)) (1:Bit)) = 1 := by
    rw [Modulus.encode,Finset.sum_eq_single (0:Fin (k+1))]
    · simp
    · intro j _ hj;rw [Pi.single_eq_of_ne hj,map_zero]
    simp
  rw [Basis.coe_ofEquivFun]
  dsimp only
  rw [M.write,h]
  simp [Modulus.read]

lemma start_at {m : ℕ} (M : Modulus 2 m) (hm : 0 < m) : Starts M.digits := by
  cases m with
  | zero => contradiction
  | succ k => exact starts M

include b in
omit [Fintype E] in
lemma even_trace (hk : Even k) : dot E 1 1 = 0 := by
  obtain ⟨j,hj⟩ := hk
  have he := Algebra.trace_algebraMap (S:=E) (1:Bit)
  rw [map_one,rankDim b,hj,add_smul,Twisted.twice] at he
  rw [dot_at,one_mul];exact he

def extra := cut (dot E 1) (polynomial b)
def middle := (extra b).tail

omit [Fintype E] in
theorem front_one (hs : Starts b) (hk : Even k) : extra b = 1 :: middle b := by
  obtain ⟨l,he⟩ := hs
  simp only [middle,extra,he,cut,if_pos (even_trace b hk),List.tail_cons]

theorem remaining (hs : Starts b) (hk : Even k) :
    (middle b).length + 2 = k ∧ Tight (middle b) ∧
      Alternating (dot E) (middle b) ∧ Strong (dot E) (middle b) := by
  obtain ⟨u,hu⟩ := ordinary (E:=E)
  have hm : u ∈ hull (polynomial b) := by rw [complete];trivial
  have hc : Tight (1 :: middle b) := by rw [← front_one b hs hk]; exact (tight b).step (dot E 1) hm hu
  refine ⟨?_,hc.tail,trace_closed hc ?_⟩
  · have h := active (dot E 1) hm hu
    rw [number,← extra,front_one b hs hk,List.length_cons] at h
    exact h
  intro x
  rw [← front_one b hs hk,extra,cut_mem,complete]
  exact and_iff_right (by trivial)

end Ordered

end FlatGraphs.Strips
end

/-! ## Recovering the terminal plane by solving in the original polynomial basis -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module Quad

namespace Ordered
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E]

variable {k : ℕ} (b : E ≃ₗ[Bit] Coarse.Word k)

def extracted := pairs (dot E) k (middle b)
def terminalRows := ends (dot E) (extracted b) (polynomial b)

lemma recovered (hs : Starts b) (hk : Even k) :
    Chain (dot E) (extracted b) (polynomial b) ∧
    2*(extracted b).length+2 = k ∧ (terminalRows b).length = 2 ∧
    Tight (terminalRows b) ∧ Strong (dot E) (terminalRows b) := by
  obtain ⟨hm,ht,ha,hn⟩ := remaining b hs hk
  obtain ⟨hc,he⟩ := paired dot_sym (by omega : (middle b).length ≤ k) ha hn ht
  have hr : Chain (dot E) (extracted b) (polynomial b) :=
    hc.change (by rw [complete];exact le_top)
  have hd : 2*(extracted b).length+2 = k := by rw [extracted,he,hm]
  have hp := hr.size dot_sym
  rw [number] at hp
  exact ⟨hr,hd,by unfold terminalRows;omega,hr.tight dot_sym (tight b),hr.strong dot_sym (strong b)⟩

end Ordered

end FlatGraphs.Strips
end
