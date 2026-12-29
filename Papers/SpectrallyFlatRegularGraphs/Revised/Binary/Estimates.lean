import Papers.SpectrallyFlatRegularGraphs.Revised.Binary.Repair

/-! ## Absorbing the editing errors on the common scale -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

def rootCost := Real.sqrt (i.T*i.t*(1-i.p₀ + 2700/(i.U:ℝ)))

namespace Long
variable {i} (g : i.Long)
include g

lemma types_width :
    ((4*(i.ell:ℝ)+12)*i.T*i.S) ≤ 16*i.R := by
  have he : i.ell ≤ i.V := ((all_gates g).ei).trans i.NU
  have hv : 4*i.ell+12 ≤ 16*i.V := by have := i.Vpos;omega
  have h := Nat.mul_le_mul_right i.S (Nat.mul_le_mul hv g.T_le)
  rw [mul_assoc 16,← pow_succ',mul_assoc 16] at h
  exact_mod_cast h

lemma t_small (h : i.b-i.ell ≠ 0) : (i.t:ℝ)*Real.sqrt i.S ≤ i.S := by
  have ht : i.t ≤ i.V^13 := by
    rw [pow_succ]
    have := g.bigV
    exact (g.extra_few (by omega)).le.trans
      ((Nat.mul_le_mul_right (i.V^12) (by omega : 4 ≤ i.V)).trans (Nat.mul_comm _ _).le)
  have he : i.t^2 ≤ i.S := (Nat.pow_le_pow_left ht _).trans (by
    rw [← pow_mul];exact g.scale (by decide))
  apply le_trans (mul_le_mul_of_nonneg_right ((Real.le_sqrt (Nat.cast_nonneg i.t)
    (Nat.cast_nonneg i.S)).mpr (by exact_mod_cast he)) (Real.sqrt_nonneg _))
  rw [← sq,Real.sq_sqrt (by positivity)]

lemma reserve_squared : 2*(i.R*i.U)^2 ≤ i.d := by
  have hc : i.R*i.U ≤ i.V^4*i.S := by
    rw [show (4:ℕ)=3+1 by decide,pow_succ,mul_right_comm (i.V^3)]
    exact Nat.mul_le_mul_left _ i.UV
  have hx : 2*i.V^8 ≤ i.V^12 := by
    rw [show (12:ℕ)=4+8 by decide,pow_add]
    apply Nat.mul_le_mul_right
    exact (show 2 ≤ i.V by have := g.bigV;omega).trans (Nat.le_self_pow (by decide) _)
  apply le_trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hc 2))
  rw [mul_pow,← pow_mul,← Nat.mul_assoc]
  apply le_trans (Nat.mul_le_mul_right _ hx)
  refine le_trans ?_ (paid (i:=i))
  exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ i.Bpos).trans (i.Mlo g.lower))

lemma editing_scale : (i.R:ℝ)*i.U ≤ FlatGraphs.scale i.n i.d := by
  apply le_of_sq_le_sq _ (by unfold FlatGraphs.scale;positivity)
  rw [i.exactScale]
  have hh : (2:ℝ)*(i.R*(i.U:ℝ))^2 ≤ i.d := by exact_mod_cast g.reserve_squared
  linarith only [hh,mul_le_mul_of_nonneg_left i.p_half i.dR.le]

end Long

end Input

end FlatGraphs.Strips
end

/-! ## The restored center and principal term on the requested normalization -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

lemma ambient {x u : ℝ} (hu : 16 ≤ u) (hx : x ≤ 1/2) :
    (1+8/u)*(1-x+2702/u) ≤ (1+5000/u)^2*(1-x) := by
  have hv : 0 < u := by linarith
  field_simp
  nlinarith only [hu, hx,mul_le_mul_of_nonneg_left hx hv.le]

namespace Long
variable {i} (g : i.Long)
include g

lemma true_mass : (i.S:ℝ)^2*(i.T*(i.t:ℝ)) ≤ i.d*(1+8/(i.U:ℝ)) := by
  have hu := i.UR
  have h₁ : (i.T:ℝ)*(i.S^2*i.Q)*i.U ≤ (i.U+8:ℝ)*i.n := by
    exact_mod_cast (all_gates g).near_size.2.2.le
  have h₂ : (i.t:ℝ)*i.n ≤ i.d*(i.Q:ℝ) := by exact_mod_cast g.t_upper
  have h := mul_le_mul h₂ h₁ (by positivity) (by positivity)
  apply le_of_mul_le_mul_right _ (mul_pos (mul_pos i.QR i.nR) hu)
  field_simp
  linarith only [h]

lemma saved : i.p-i.p₀ ≤ 2/i.U := by
  apply le_trans _ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) i.UR
    (by exact_mod_cast i.UV.trans g.Slarge : (i.U:ℝ) ≤ i.S))
  rw [le_div_iff₀ i.SR,p₀,sub_mul,div_mul_cancel₀ _ i.SR.ne']
  have h : (i.p*i.S) ≤ i.pQ :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast i.SQ) i.p_pos.le
  linarith only [h,g.floor_error.2]

lemma rate : (i.S:ℝ)*i.rootCost ≤ (1+5000/i.U)*FlatGraphs.scale i.n i.d := by
  have hv := i.UR
  have he := ambient (u:=i.U) (by exact_mod_cast (all_gates g).u) i.p_half
  have hp : i.p₀ ≤ 1/2 := by
    rw [p₀,div_le_div_iff₀ i.SR (by norm_num),one_mul,mul_comm]
    exact_mod_cast g.few
  have hk : 0 ≤ 1-i.p₀+2700/i.U := by
    exact add_nonneg (by linarith only [hp]) (by positivity)
  have hc : 1-i.p₀+2700/i.U ≤ 1-i.p+2702/i.U :=
    by linarith only [g.saved,show 2702/(i.U:ℝ)=2700/i.U+2/i.U by ring]
  apply le_of_sq_le_sq _ (show (0:ℝ) ≤ (1+5000/i.U)*FlatGraphs.scale i.n i.d from mul_nonneg (by positivity) (Real.sqrt_nonneg _))
  rw [mul_pow,rootCost,Real.sq_sqrt (mul_nonneg (by positivity) hk),← mul_assoc,
    mul_pow (1+5000/(i.U:ℝ)),i.exactScale]
  refine (mul_le_mul g.true_mass hc hk (by positivity)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left he i.dR.le).trans (by exact le_of_eq (by ring))

end Long

end Input

end FlatGraphs.Strips
end

/-! ## The upper-branch error bound for any accepted deterministic realization -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Coarse Quad Deck

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option exponentiation.threshold 9000
open scoped Matrix.Norms.L2Operator

namespace Trial
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {i : Input} (r : Trial E L i)

lemma principal :
    Real.sqrt (r.p.sheet.ceiling i.precede) = i.rootCost := by
  rw [Sheet.ceiling,r.p.actual_density,r.p.degree,Input.rootCost,Input.U,Nat.cast_pow,Nat.cast_ofNat]
  rfl

lemma term (g : i.Long) :
    costAt r.p.sheet E (i.b-i.ell) ≤ 3*(i.S:ℝ) := by
  rw [costAt,r.base]
  split
  · linarith only [i.SR]
  · next h =>
    change 3*(i.t:ℝ)*_ ≤ _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (g.t_small h) (by norm_num)

lemma combined (g : i.Long) :
    r.estimate ≤ i.S*i.rootCost + 16*i.R := by
  unfold estimate budget quotaBound
  rw [r.principal,r.base,r.p.degree,r.width]
  have h := mul_le_mul_of_nonneg_left (r.term g) (Nat.cast_nonneg (α:=ℝ) i.T)
  linarith only [g.types_width,h]

theorem improved (g : i.Long) (he : Even (i.n*i.d)) :
    radius (r.out he).oracle.graph i.d + 1 ≤ (1+5100/i.U)*scale i.n i.d := by
  have hp := i.UR
  have hs : (i.R:ℝ) ≤ scale i.n i.d / i.U := (le_div_iff₀ hp).mpr g.editing_scale
  have hr : 500 ≤ (i.R:ℝ) := by exact_mod_cast r.p.minR
  have hh : (1+5100/i.U)*scale i.n i.d =
      (1+5000/i.U)*scale i.n i.d+100*(scale i.n i.d/i.U) := by ring
  rw [hh]
  linarith only [r.finite_loss he,r.p.tiny,r.combined g,g.rate,hr,hs]

end Trial

end FlatGraphs.Strips
end

/-! ## Absorb the restored center and the last three slopes in the nominal normalization -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

def ideal := Real.sqrt ((i.T:ℝ)*i.t*(1-i.p₀))

namespace Pass
variable {i} (p : i.Pass)
include p

lemma slope_half : i.p₀ ≤ 1/2 := by
  rw [p₀,div_le_div_iff₀ i.SR (by norm_num),one_mul,mul_comm]
  exact_mod_cast p.half

lemma part_rate :
    i.rootCost ≤ (1+2700/(i.U:ℝ))*i.ideal := by
  have hv := i.UR
  have hy := p.slope_half
  have hm : 0 ≤ 1-i.p₀ := by linarith
  let x := 2700/(i.U:ℝ)
  have hx : 0 ≤ x := by unfold x;positivity
  have hz : 1-i.p₀+x ≤ (1+x)^2*(1-i.p₀) := by
    nlinarith only [mul_nonneg (sq_nonneg x) hm,
      mul_nonneg hx (sub_nonneg.mpr hy)]
  have hq : 0 ≤ (i.T:ℝ)*i.t := by positivity
  rw [rootCost,ideal,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hq hm)]
  exact (mul_le_mul_of_nonneg_left hz hq).trans_eq (mul_left_comm _ _ _)

lemma layers : 18*i.T*i.U^2 ≤ i.t := by
  have h : 36 ≤ i.V^8 := by
    have hu := p.u.trans i.UV
    exact (show 36 ≤ (16:ℕ)^8 by decide).trans (Nat.pow_le_pow_left hu _)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  apply le_trans _ p.tmin
  calc
    _ = 36*(i.T*i.U^2) := by ring
    _ ≤ i.V^8*(i.V^2*i.V^2) :=
      Nat.mul_le_mul h (Nat.mul_le_mul p.manyTypes (Nat.pow_le_pow_left i.UV 2))
    _ = _ := by ring

lemma omission : 3*(i.T:ℝ) ≤ i.ideal / i.U := by
  have h₁ := mul_le_mul_of_nonneg_left (show 18*(i.T:ℝ)*i.U^2 ≤ i.t by exact_mod_cast p.layers) i.TR.le
  have h₂ := mul_le_mul_of_nonneg_left p.slope_half (show 0 ≤ (i.T:ℝ)*i.t by positivity)
  rw [le_div_iff₀ i.UR,ideal]
  apply Real.le_sqrt_of_sq_le
  linarith only [h₁,h₂]

theorem list_rate :
    i.rootCost + 3*i.T ≤ (1+2701/i.U)*i.ideal := by
  apply (add_le_add p.part_rate p.omission).trans_eq
  ring

end Pass

end Input

end FlatGraphs.Strips
end

/-! ## The separate norms for the nominal list, the whole table, and the reserved matching -/
noncomputable section
namespace FlatGraphs.Strips
open Finset Matrix Fourier Coarse Quad Deck

set_option synthInstance.maxSize 16384
set_option maxHeartbeats 750000
set_option exponentiation.threshold 9000
open scoped Matrix.Norms.L2Operator

namespace Trial
variable {E L : Type*} [Field E] [Algebra Bit E] [Fintype E] [DecidableEq E]
    [Field L] [Algebra Bit L] [Fintype L] {i : Input} (r : Trial E L i)

theorem lists_price :
    ‖r.p.sheet.transform r.d.b.axes i.precede r.d.b.lastPlane
      (r.p.sheet.wholeList i.precede)‖ ≤ (1+2701/i.U)*i.ideal := by
  apply (r.p.sheet.lists _ _ _ r.d.b.ok r.p.ceiling_bound).trans
  rw [r.principal,r.p.degree]
  exact r.p.list_rate

theorem whole_price (g : i.Long) :
    ‖sheetGraph r.d.whole - flat ((i.t:ℝ)/i.Q)‖ ≤
      (1+5016/i.U)*scale i.n i.d := by
  have h : ‖sheetGraph r.d.whole - flat ((i.t:ℝ)/i.Q)‖ ≤ r.estimate := by
    rw [← r.labels]
    apply (r.d.whole_bound r.p.ceiling_bound).trans
    exact le_add_of_nonneg_right (by unfold quotaBound; positivity)
  have hs : (i.R:ℝ) ≤ scale i.n i.d / i.U := (le_div_iff₀ i.UR).mpr g.editing_scale
  have hx : (1+5016/(i.U:ℝ))*scale i.n i.d =
      (1+5000/i.U)*scale i.n i.d+16*(scale i.n i.d/i.U) := by ring
  rw [hx]
  exact (h.trans (r.combined g)).trans
    (add_le_add g.rate (mul_le_mul_of_nonneg_left hs (by norm_num)))

theorem extra_price :
    ‖sheetGraph r.d.auxiliary - flat ((i.quota:ℝ)/(i.S*(i.Q:ℝ)))‖ ≤
      (4*(i.ell:ℝ)+6)*i.T*i.S := by
  rw [← div_div,← r.density,← r.labels]
  apply r.d.aux_bound.trans
  rw [quotaBound,r.base,r.width,r.p.degree]
  exact le_of_eq (by ring)

end Trial

end FlatGraphs.Strips
end

/-! ## The three error bounds in the scale V of Lemma 12 -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

namespace Pass
variable {i} (p : i.Pass)
include p

lemma square_room : i.V^12*(i.B*i.S^2) ≤ i.d :=
  (Nat.mul_le_mul_left _ (i.Mlo p.mass)).trans Long.paid

theorem reserve_ratio :
    (i.R:ℝ)/Real.sqrt i.d ≤ 1/(i.V:ℝ)^3 := by
  have h : (i.R*i.V^3)^2 ≤ i.d := calc
    _ = i.V^12*i.S^2 := by unfold R; ring
    _ ≤ _ := (Nat.mul_le_mul_left (i.V^12) (Nat.le_mul_of_pos_left _ i.Bpos)).trans p.square_room
  have hd := i.dR
  have hv := i.VR
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact Real.le_sqrt_of_sq_le (by exact_mod_cast h)

theorem count_work : (i.N*i.T*i.S*i.V^4)^2 ≤ 81*i.d := by
  have hh : i.T ≤ 81*i.B := by have := i.typeBound; unfold B;omega
  calc
    _ = i.N^2*i.T*i.T*i.S^2*i.V^8 := by ring
    _ ≤ i.V^2*(81*i.B)*i.V^2*i.S^2*i.V^8 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left i.NU 2) hh) p.manyTypes))
    _ = 81*(i.V^12*(i.B*i.S^2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ p.square_room

theorem records_ratio :
    (i.N:ℝ)*i.T*i.S/Real.sqrt i.d ≤ 9/(i.V:ℝ)^4 := by
  have hd := i.dR
  have hv := i.VR
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow (9:ℝ),Real.sq_sqrt hd.le,show (9:ℝ)^2 = 81 by norm_num]
  exact_mod_cast p.count_work

lemma U_le_t : i.U ≤ i.t := by
  have h₁ : 2 ≤ i.V^11 :=
    ((by decide : 2 ≤ 16).trans (p.u.trans i.UV)).trans (Nat.le_self_pow (by decide) _)
  have h := Nat.mul_le_mul h₁ i.UV
  rw [← pow_succ] at h
  exact Nat.le_of_mul_le_mul_left (h.trans p.tmin) (by decide)

end Pass
namespace Long
variable {i} (g : i.Long)
include g

theorem extra_ratio (h : i.ell < i.b) :
    Real.sqrt ((i.T:ℝ)*i.t/i.S) ≤ 1/(i.V:ℝ)^4 := by
  have hz : i.T*i.t*i.V^8 ≤ i.S := calc
    _ ≤ i.V^2*(4*i.V^12)*i.V^8 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul g.T_le (g.extra_few h).le)
    _ = 4*i.V^22 := by ring
    _ ≤ i.V^23 := by
      rw [pow_succ' i.V 22]
      exact Nat.mul_le_mul_right _ (by have := g.bigV;omega : 4 ≤ i.V)
    _ ≤ i.S := g.scale (by decide)
  have hv := i.VR
  have hs := i.SR
  rw [Real.sqrt_le_iff, div_pow,one_pow,← pow_mul,div_le_div_iff₀ hs
    (pow_pos hv _),one_mul]
  exact ⟨by positivity,by exact_mod_cast hz⟩
end Long

end Input

end FlatGraphs.Strips
end

/-! ## Uniform lower estimate and normalization for the mass of the whole matchings -/
noncomputable section
namespace FlatGraphs.Strips
open Uniform OrbitPlane Filter Topology
set_option exponentiation.threshold 9000

namespace Input
variable (i : Input)

def massRatio : ℝ := (i.S:ℝ)^2*(i.T*(i.t:ℝ))/i.d

namespace Long
variable {i} (g : i.Long)
include g

lemma whole_below : i.d*i.U ≤ (i.U+2)*(i.S^2*(i.T*i.t)) := by
  have ha := g.t_lower.trans (Nat.mul_le_mul_left _ i.cover)
  have hb : i.d ≤ i.S^2*(i.T*(i.t+2)) := by
    apply Nat.le_of_mul_le_mul_right _ i.Qpos
    exact ha.trans_eq (by unfold L; ring)
  have hc := (all_gates g).U_le_t
  calc
    _ ≤ i.S^2*(i.T*(i.t+2))*i.U := Nat.mul_le_mul_right _ hb
    _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left (2*i.S^2*i.T) hc]

theorem price_brackets : 1/(1+2/(i.U:ℝ)) ≤ i.massRatio ∧
    i.massRatio ≤ 1+8/(i.U:ℝ) := by
  have hu := i.UR
  have hd := i.dR
  refine ⟨?_,(div_le_iff₀ hd).mpr (g.true_mass.trans_eq (mul_comm _ _))⟩
  have h : (i.d:ℝ)*i.U ≤ (i.U+2:ℝ)*(i.S^2*(i.T*(i.t:ℝ))) :=
    by exact_mod_cast g.whole_below
  unfold massRatio
  field_simp
  linarith only [h]

end Long

theorem mass_limit : Tendsto massRatio large (𝓝 1) := by
  have hu : Tendsto (fun j : Input => (j.U:ℝ)) large atTop :=
    tendsto_natCast_atTop_atTop.comp large_U
  have h (a : ℝ) : Tendsto (fun j : Input => 1 + a/(j.U:ℝ)) large (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add
      ((tendsto_const_nhds (x:=a)).div_atTop hu)
  have hl : Tendsto (fun j : Input => 1/(1+2/(j.U:ℝ))) large (𝓝 1) :=
    by simpa only [div_one] using (tendsto_const_nhds (x:=(1:ℝ))).div (h 2) one_ne_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (h 8)
    (eventually_long.mono fun _ g => g.price_brackets.1)
    (eventually_long.mono fun _ g => g.price_brackets.2)

end Input

end FlatGraphs.Strips
end
