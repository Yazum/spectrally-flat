import Papers.SpectrallyFlatRegularGraphs.Revised.Fields.Pairs
import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Labels
import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Fan
import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Coordinates

/-! ## The actual alternating basis followed by the terminal space, in plane order -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier LinearMap Module Quad

namespace Ordered
variable {E : Type*} [Field E] [Algebra Bit E] [Fintype E]

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 700000

variable {k : ℕ} (b : E ≃ₗ[Bit] Coarse.Word k)
variable (s : Sheet) (e : ℕ)

lemma depth_eq (hc : s.size e = 2^k) : 2*s.depth e+2 = k := by
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  dsimp only
  rw [pow_add,pow_mul]
  exact (s.total e).trans hc

theorem length_eq (hs : Starts b) (hk : Even k) (hc : s.size e = 2^k) :
    (extracted b).length = s.depth e := by
  have hd := depth_eq s e hc
  have hv := (recovered b hs hk).2.1
  omega

def endPlane (hs : Starts b) (hk : Even k) := terminal dot_sym
    (recovered b hs hk).2.2.1 (recovered b hs hk).2.2.2.1 (recovered b hs hk).2.2.2.2

def combine : s.Space e →ₗ[Bit] E :=
  ((layout E s e).emit (extracted b)).coprod (lastTwo (terminalRows b))

theorem respects (hs : Starts b) (hk : Even k) (hc : s.size e = 2^k) (x y : s.Space e) :
    dot E (combine b s e x) (combine b s e y) = s.slope e (endPlane b hs hk) x y := by
  obtain ⟨hr,_,hl,_,_⟩ := recovered b hs hk
  have ht := packed s e dot_sym hr (length_eq b s e hs hk hc)
  exact ht.complete (x:=x) (y:=y) dot_sym rfl hl

theorem bijective (hs : Starts b) (hk : Even k) (hc : s.size e = 2^k) :
    Function.Bijective (combine b s e) := by
  obtain ⟨hr,_,hl,ht,_⟩ := recovered b hs hk
  have hp := packed s e dot_sym hr (length_eq b s e hs hk hc)
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨hp.inj dot_sym rfl hl ht,
    ((s.cardinal e).trans hc).trans ((Tape.mk k b).card.symm)⟩

def board (K : Constant E) (hs : Starts b) (hk : Even k) (hc : s.size e = 2^k)
    (hv : s.Valid) (hr : Strips.Chain.intervals s.m+Strips.Chain.height s.m+4 ≤ k) :
    Board E s e where
  ok := hv
  axes := axes b K hr
  coord := (LinearEquiv.ofBijective _ (bijective b s e hs hk hc)).symm
  lastPlane := endPlane b hs hk
  split x y := by
    let a := LinearEquiv.ofBijective _ (bijective b s e hs hk hc)
    have h := respects b s e hs hk hc (a.symm x) (a.symm y)
    change dot E (a (a.symm x)) (a (a.symm y)) = _ at h
    rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at h
    exact h

end Ordered

end FlatGraphs.Strips
end

/-! ## First coefficients for the endpoint characters and consecutive words for the fan -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse Quad

namespace Coordinate
variable {E L : Type*} [Field E] [Algebra Bit E] [Field L] [Algebra Bit L] {k j r : ℕ}

def extension (_h : j ≤ k) : Word j →ₗ[Bit] Word k where
  toFun x a := if t : a.val < j then x ⟨a.val,t⟩ else 0
  map_add' x y := by funext a; by_cases ha : a.val < j <;> simp [ha]
  map_smul' c x := by funext a; by_cases ha : a.val < j <;> simp [ha]

lemma starts (h : j ≤ k) (x : Word j) (i : Fin j) :
    extension h x (i.castLE h) = x i := dif_pos i.isLt

def leading (b : E ≃ₗ[Bit] Word k) (h : j ≤ k) : Portion E j where
  put := b.symm.toLinearMap.comp (extension h)
  mono := by
    intro x y hx
    have he := b.symm.injective hx
    funext i
    exact (starts h x i).symm.trans ((congrFun he (i.castLE h)).trans (starts h y i))

lemma selected (b : E ≃ₗ[Bit] Word k) (h : j ≤ k) (i : Fin j) :
    (leading b h).put (Pi.single i 1) = b.symm (Pi.single (i.castLE h) 1) := by
  apply congrArg b.symm
  funext a
  change (if t : a.val < j then (Pi.single i 1 : Word j) ⟨a.val,t⟩ else 0) = _
  split
  · simp [Pi.single_apply,Fin.ext_iff]
  next ha =>
    have hn : a ≠ i.castLE h := by intro he;apply ha;rw [he];exact i.isLt
    simp [hn]

def halves (r : ℕ) : Word (r+r) ≃ₗ[Bit] Word r × Word r :=
  (Tape.pack r r).symm.trans (LinearEquiv.prodComm Bit (Word r) (Word r))

lemma left (x : Word (r+r)) (i : Fin r) : (halves r x).1 i = x (Fin.castAdd r i) := rfl
lemma right (x : Word (r+r)) (i : Fin r) : (halves r x).2 i = x (Fin.natAdd r i) := rfl

def fan (b : E ≃ₗ[Bit] Word k) (a : L ≃ₗ[Bit] Word r) (h : k = r+r) : Fan E L :=
  ⟨b.trans ((LinearEquiv.funCongrLeft Bit Bit (finCongr h.symm)).trans
    ((halves r).trans (a.symm.prodCongr a.symm))),Tape.pull a (Tape.word r)⟩

end Coordinate

end FlatGraphs.Strips
end

/-! ## Agreement of the two-word exception order with the polynomial digit order -/
noncomputable section
namespace FlatGraphs.Strips
open Fourier Coarse OrbitPlane OrbitPlane.Cayley

namespace Coordinate
variable {E L : Type*} [Field E] [Algebra Bit E] [Field L] [Algebra Bit L] {k r : ℕ}

lemma binary_word (M : Modulus 2 k) (x : Fin (2^k)) :
    (Tape.pull M.digits (Tape.word k)).read x.val =
      Digit.listEquiv (orderedBasis M) x := by
  apply M.digits.injective
  rw [Tape.read,Tape.pull]
  simp only [LinearEquiv.trans_symm,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  funext i
  change ((x.val / 2^i.rev.val % 2 : ℕ) : Bit) = _
  rw [← ordered_digits,Digit.normal,Digit.read (Digit.decode 2 k x) (Fin.revPerm i)]
  rw [Digit.encode,Equiv.symm_apply_apply]
  rfl

lemma split_number (x : Word (r+r)) :
    (Tape.word (r+r)).no x =
      (Tape.word r).no (halves r x).1*2^r+(Tape.word r).no (halves r x).2 := by
  apply Eq.trans _ (Tape.pack_number ((Tape.word r).link (halves r x).1)
    ((Tape.word r).link (halves r x).2))
  rw [Tape.no]
  apply congrArg Coarse.index
  have he : x = Fin.append (halves r x).1 (halves r x).2 := by
    funext i
    cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,left,right]
  funext i
  change x i.rev = Fin.append ((halves r x).2 ∘ Fin.rev) ((halves r x).1 ∘ Fin.rev) i
  exact (congrFun he _).trans (Fin.append_rev _ _ i)

theorem plane_number (b : E ≃ₗ[Bit] Word k) (a : L ≃ₗ[Bit] Word r) (h : k = r+r) (z : E) :
    let f := fan b a h
    (f.order.join f.order).no (f.split z) = (Tape.pull b (Tape.word k)).no z := by
  subst k
  dsimp only
  rw [← Prod.eta ((fan b a rfl).split z),Tape.no_join,Tape.no_pull,split_number]
  change (Tape.word r).no (a (a.symm (halves r (b z)).1))*2^r+
    (Tape.word r).no (a (a.symm (halves r (b z)).2)) = _
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

end Coordinate

end FlatGraphs.Strips
end
