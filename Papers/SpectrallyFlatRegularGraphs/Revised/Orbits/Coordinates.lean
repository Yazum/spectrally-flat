import Papers.SpectrallyFlatRegularGraphs.Revised.Orbits.Output

/-! ## Polynomial word bounds for all trials of the last low guard -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Uniform Trial

namespace Stage
variable (i : Stage)

lemma b_le : i.b ≤ i.N :=
  i.b_min ((bits_power i.n).trans (Nat.pow_le_pow_left base_large _))

lemma m_le : i.m ≤ i.N+1 := by
  apply i.m_min
  have h : i.H ≤ i.n := (Nat.sub_le _ _).trans i.valid.lt.le
  have hx : 2*base*i.H ≤ base^2*(base^i.N)^2 := by
    rw [sq base]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ base_large)
      ((h.trans ((bits_power i.n).trans (Nat.pow_le_pow_left base_large _))).trans
      (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _))
  rw [pow_succ' base i.N,mul_pow]
  exact hx

theorem stored : fits (17*(i.N+1)) i.P ∧ fits (17*i.N) i.vol ∧
    fits (17*i.N) i.Q ∧ fits (8+17*(i.N+1)) i.R ∧
    fits (i.N+17*i.N) ((i.H-i.R)*i.vol) ∧
    fits (17*(i.N+1)+i.N) ((i.P-1)*i.n) := by
  have hb : fits 17 base := by unfold fits;decide
  have hp := hb.power i.m_le
  have hv := hb.power i.b_le
  have hi := fit_input i.n
  have hr : fits 8 200 := by unfold fits;decide
  refine ⟨hp,hv,hb.power ((Nat.sub_le _ _).trans i.b_le),hr.product hp,?_,
    (hp.le (Nat.sub_le _ _)).product hi⟩
  exact (hi.le ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans i.valid.lt.le))).product hv

end Stage

namespace Scheme
variable (s : Scheme)

lemma k_length : s.m ≤ s.N := by
  have := s.g.project
  have := s.b_le
  omega

lemma l_length : s.len ≤ s.N := (Nat.sub_le _ _).trans s.b_le

end Scheme

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## The two irreducible polynomials determine every bit of the low graph -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Rect Uniform Stage Trial

namespace Init

def models (s : Plan) : List (ℕ × ℕ) :=
  [(s.p,s.a), (base,s.m)]

def fields (n d : ℕ) : List (ℕ × ℕ) :=
  match (cold n d).1 with
  | none => []
  | some s => models s

def AgreeOn (f g : FieldWords) (l : List (ℕ × ℕ)) : Prop :=
  ∀ p a, (p,a) ∈ l → ∀ (hp : Fact p.Prime) (ha : 0 < a),
    @FieldWords.digits f p hp a ha = @FieldWords.digits g p hp a ha

theorem same_assembly {f g : FieldWords} (s : Plan) (h : AgreeOn f g (models s)) :
    s.assemble f = s.assemble g := by
  have h₁ := h s.p s.a (by simp [models]) ⟨s.prime⟩ s.pos
  have h₂ := h base s.m (by simp [models]) ⟨base_prime⟩ s.m_pos
  unfold Plan.assemble
  rw [h₁,h₂]

def over (s : Scheme) : Procedure s.n s.d := fun _ he => s.output he

lemma over_eq {v w : Scheme} (h : v = w) : HEq (over v) (over w) := by cases h; rfl

theorem same (f g : FieldWords) (n d : ℕ) (h : AgreeOn f g (fields n d)) :
    low f n d = low g n d := by
  rw [fields,cold_eq] at h
  cases hw : choose n d with
  | none => rw [fallback_eq _ hw,fallback_eq g hw]
  | some s =>
    have hs : s.assemble f = s.assemble g := by
      apply same_assembly
      simp only [hw] at h
      exact h
    obtain ⟨rfl,rfl⟩ := identity hw
    rw [plan_output,plan_output]
    exact eq_of_heq (over_eq hs)

theorem sizes (tz : ThornerZaman) :
    ∃ c : ℕ, ∀ n d : ℕ, (fields n d).length ≤ 2 ∧
      ∀ x ∈ fields n d, x.1.Prime ∧ x.1 ≤ base+(bits n)^c ∧
        0 < x.2 ∧ x.2 ≤ 2*bits n+2 := by
  obtain ⟨c,hc⟩ := bound tz
  refine ⟨c,fun n d => ?_⟩
  unfold fields
  cases h : (cold n d).1 with
  | none => simp
  | some s =>
    have hp := (hc n d).2 _ h
    rw [cold_eq] at h
    have hn := (identity h).1
    refine ⟨by simp [models],?_⟩
    rintro x hx
    simp only [models,List.mem_cons,List.not_mem_nil,or_false] at hx
    rw [← hn]
    have h₁ := s.toStage.exponent_le
    have h₂ := s.toStage.m_le
    rcases hx with rfl|rfl
    · exact ⟨s.prime,hp.trans (Nat.le_add_left _ _),s.pos,
        h₁.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) _)⟩
    · exact ⟨base_prime,Nat.le_add_right _ _,s.m_pos,h₂.trans (by change s.N+1 ≤ 2*s.N+2; omega)⟩

end Init

namespace Services
lemma same_modulus {p a : ℕ} [Fact p.Prime] {u v : Modulus p a}
    (h : u.poly = v.poly) : u = v := by
  cases u; cases v
  congr

def slots (r : ℕ × ℕ) := (2*r.2+1)*bits r.1

/-- Each coefficient fits in ceil(log₂ p) bits. Allow the degree of an
unreduced product of two words as well as the entire monic modulus. -/
theorem lengths (tz : ThornerZaman) :
    ∃ c : ℕ, ∀ n d, ((Init.fields n d).map slots).sum ≤
      2*(2*(2*bits n+2)+1)*(17+bits n*c+1) := by
  obtain ⟨c,hc⟩ := Init.sizes tz
  refine ⟨c,fun n d => ?_⟩
  obtain ⟨hl,hs⟩ := hc n d
  let B := (2*(2*bits n+2)+1)*(17+bits n*c+1)
  have hv (x : ℕ × ℕ) (hx : x ∈ Init.fields n d) : slots x ≤ B := by
    obtain ⟨_,hp,_,hm⟩ := hs x hx
    have hq := (show fits 17 base by unfold fits base;decide).inc (Nat.le_add_right 17 (bits n*c))
    have ht := (fit_polynomial (le_refl ((bits n)^c))).inc (Nat.le_add_left (bits n*c) 17)
    exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) 1)
      ((hq.max ht).le hp).bits_le
  have step (l : List (ℕ × ℕ)) (h : ∀ x ∈ l, slots x ≤ B) :
      (l.map slots).sum ≤ l.length*B := by
    induction l with
    | nil => simp
    | cons x l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))
        (h x List.mem_cons_self)
  rw [Nat.mul_assoc]
  exact (step _ hv).trans (Nat.mul_le_mul_right B hl)
end Services

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## Increasing polynomial powers, highest prefix digit first in the integer encoding -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Polynomial

variable {p a : ℕ} [Fact p.Prime]

/-- Internal digit number zero is the units place. The paper assigns
that place to the last coefficient in the ordered polynomial basis. -/
def unitsLast (p a : ℕ) [Fact p.Prime] : Digit.Word p a ≃ₗ[ZMod p] Digit.Word p a where
  toFun v i := v (Fin.revPerm i)
  invFun v i := v (Fin.revPerm.symm i)
  left_inv v := by funext i; simp
  right_inv v := by funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def orderedBasis (M : Modulus p a) : Digit.Basis p a (GaloisField p a) :=
  M.digits.trans (unitsLast p a)

def polyOrder (r : FieldRoutine) : FieldWords :=
  ⟨fun p _ _ h => orderedBasis (r.get p h)⟩

theorem ordered_digits (M : Modulus p a) (x : GaloisField p a) (i : Fin a) :
    orderedBasis M x (Fin.revPerm i) = M.digits x i := by
  change M.digits x (Fin.revPerm (Fin.revPerm i)) = _
  simp

theorem ordered_word (M : Modulus p a) (x : Fin (p^a)) (i : Fin a) :
    (M.digits (Digit.listEquiv (orderedBasis M) x) i).val =
      x.val / p^(a-1-i.val) % p := by
  rw [← ordered_digits,Digit.normal,Digit.digit]
  have hr : (Fin.revPerm i).val = a-1-i.val := by
    change a-(i.val+1) = _
    omega
  rw [hr]

theorem ordered_product (M : Modulus p a) (u v : Polynomial (ZMod p)) (i : Fin a) :
    orderedBasis M (M.read u * M.read v) (Fin.revPerm i) =
      ((u*v) %ₘ M.poly).coeff i := (ordered_digits _ _ _).trans (M.product _ _ _)

theorem poly_reader {u v : FieldRoutine} {n d : ℕ}
    (h : ∀ p a, (p,a) ∈ Init.fields n d → ∀ (hp : Fact p.Prime) (ha : 0 < a),
      (@FieldRoutine.get u p hp a ha).poly = (@FieldRoutine.get v p hp a ha).poly) :
    low (polyOrder u) n d = low (polyOrder v) n d := by
  apply Init.same
  intro p a hx hp ha
  exact congrArg orderedBasis (Services.same_modulus (h p a hx hp ha))

end FlatGraphs.OrbitPlane.Cayley
end

/-! ## The last three projected coordinates in coefficient order -/
noncomputable section
namespace FlatGraphs.OrbitPlane.Cayley
open Digit Words

variable {h a l : ℕ}

lemma reverse_slot (i : Fin a) (j : Fin h) :
    Fin.revPerm (finProdFinEquiv (i,j)) = finProdFinEquiv (Fin.revPerm i,Fin.revPerm j) := by
  apply Fin.ext
  change a*h-(j.val+h*i.val+1) = (h-(j.val+1)) + h*(a-(i.val+1))
  rw [Nat.mul_sub,Nat.mul_succ,Nat.mul_comm a h]
  have hi := Nat.mul_le_mul_left h i.isLt
  rw [Nat.mul_succ] at hi
  omega

lemma high_prefix (hl : l ≤ h) (v : Word base h) (j : Fin l) :
    high hl v (Fin.revPerm j) = v (Fin.revPerm (j.castLE hl)) := by
  rw [high_apply]
  have he : (⟨h-l+(Fin.revPerm j).val,by omega⟩ : Fin h) =
      Fin.revPerm (j.castLE hl) := by
    apply Fin.ext
    change h-l+(l-(j.val+1)) = h-(j.val+1)
    omega
  rw [he]

theorem leading_coefficient (M : Modulus base h) (hl : l ≤ a*h)
    (v : Fin a → GaloisField base h) (r : Fin l) :
    leading (orderedBasis M) hl v (Fin.revPerm r) =
      M.digits (v (finProdFinEquiv.symm (r.castLE hl)).1)
        (finProdFinEquiv.symm (r.castLE hl)).2 := by
  change high hl (pack a (orderedBasis M) (Words.reverse a _ v)) (Fin.revPerm r) = _
  rw [high_prefix]
  generalize r.castLE hl = w
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective w
  rw [reverse_slot]
  change orderedBasis M (v (Fin.revPerm (finProdFinEquiv.symm _).1))
    (finProdFinEquiv.symm _).2 = _
  simp only [Equiv.symm_apply_apply,Fin.revPerm_apply,Fin.rev_rev]
  exact ordered_digits M _ j

end FlatGraphs.OrbitPlane.Cayley
end
