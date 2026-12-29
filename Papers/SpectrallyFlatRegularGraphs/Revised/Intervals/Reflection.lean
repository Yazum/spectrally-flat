import Papers.SpectrallyFlatRegularGraphs.Revised.Intervals.Recursion

/-! ## The two orientations at the same index and at distinct indices -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Fourier Finset

namespace Weyl

variable {W : Type*} [AddCommGroup W] [Module Bit W]

namespace Frame
variable {B : Form W} {r k : ℕ} (a : Frame B r k)

def side (j : ℕ) (b : Bool) := a.prefixWord j + if b then a.v j else 0

lemma cross {i j : ℕ} (hi : i < r) (hj : j < r) (h : i < j) (b d : Bool) :
    B (a.side i (!b)) (a.side j d) + B (a.side j (!d)) (a.side i b) = 1 := by
  have hv := a.v_pre (i:=i) (j:=j) (by omega) hj.le (by omega)
  have hu := a.v_pre (i:=j) (j:=i) (by omega) hi.le (by omega)
  have hx : B (a.v i) (a.v j) = 0 := a.zero_of_ne (by omega) (by omega) (by omega)
  have hy : B (a.v j) (a.v i) = 0 := a.zero_of_ne (by omega) (by omega) (by omega)
  cases b <;> cases d <;>
    simp [side,map_add,hv,hu,h,h.not_gt,a.pre_e hi hj,a.pre_e hj hi,hx,hy,
      a.flip (a.prefixWord j) (a.prefixWord i),add_comm,add_left_comm,Twisted.twice]

lemma orth_sides {i : ℕ} (hi : i < r) (b : Bool) :
    B (a.side i (!b)) (a.side i b) = 0 := by
  have hx : B (a.v i) (a.prefixWord i) = 0 := (a.flip _ _).trans (a.pre_zero hi)
  cases b <;> simp [side,map_add,hx,a.pre_zero hi,a.even_pre hi]

lemma cross_pair {i j : ℕ} (hi : i < r) (hj : j < r) (b d : Bool)
    (hne : i ≠ j ∨ b ≠ d) :
    B (a.side i (!b)) (a.side j d) + B (a.side j (!d)) (a.side i b) = 1 := by
  rcases lt_trichotomy i j with h|h|h
  · exact a.cross hi hj h b d
  · subst j
    have hh : B (a.v i) (a.v i) = 1 := a.self (by omega)
    have ht := a.self_sum (a.prefixWord i) (a.v i)
    rw [a.even_pre hi,hh,zero_add] at ht
    cases b <;> cases d <;> simp_all [side,a.even_pre hi]
  rw [add_comm]
  exact a.cross hj hi h d b

lemma apart {u i : ℕ} (hu : r ≤ u) (hj : u ≤ r+2) (hf : u ≠ r+1)
    (hi : i < r) (b : Bool) : B (a.v u) (a.side i b) = 0 := by
  have he : B (a.v u) (a.v i) = 0 := a.zero_of_ne (by omega) (by omega) (by omega)
  rw [side,map_add,a.v_pre (by omega) hi.le hf,if_neg (by omega),zero_add]
  split
  · exact he
  simp

lemma side_late {z : W} (h : a.Late z) {i : ℕ} (hi : i < r) (b : Bool) :
    B (a.side i b) z = 0 := by
  have ho (x y : W) (hx : B x z = 0) (hy : B y z = 0) : B (x+y) z = 0 := by
    rw [map_add,LinearMap.add_apply,hx,hy,add_zero]
  apply ho
  · apply ho
    · rw [init,map_sum,LinearMap.sum_apply]
      exact sum_eq_zero fun j hj => h _ (by have := mem_range.mp hj;omega)
    · split
      · exact h _ (by omega)
      simp
  · split
    · exact h _ (by omega)
    simp
end Frame

end Weyl

end FlatGraphs.Strips
end

/-! ## Both orientations of a packet, including the unchanged displacement of its path -/
noncomputable section
namespace FlatGraphs.Strips
open Matrix Fourier Finset

namespace Weyl

variable {W : Type*} [AddCommGroup W] [Module Bit W]

namespace Frame
variable {B : Form W} {r k : ℕ} (a : Frame B r k)
variable {D : Type*} [AddCommGroup D] [Fintype D] [Fintype W]
    [DecidableEq D] [DecidableEq W]

def mirror (A : Mat D W) (u : Bool) : Mat D W := if u then Aᵀ else A

omit [AddCommGroup W] [Module Bit W] [AddCommGroup D] [Fintype D] [Fintype W]
    [DecidableEq D] [DecidableEq W] in
lemma mirror_tr (A : Mat D W) (u : Bool) : (mirror A u)ᵀ = mirror A (!u) := by
  cases u <;> simp [mirror]

lemma direction {b : ℕ} (hb : b < k) (τ : D) (ε : Fin 2) (d : D) (u : Bool) :
    mirror (a.packet τ b ε d) u = ∑ x ∈ range (2^b),
      unit B (if u then -(d+x • τ) else d+x • τ) 0 (a.offset b x ε) (a.offset b x ε) := by
  cases u
  · exact a.packet_sum τ b ε d
  simp only [mirror,if_true,a.packet_sum,Matrix.transpose_sum,tr,a.even_offset hb,
    sign_zero,one_smul]

lemma packets {b f : ℕ} (hb : b < k) (hf : f < k) (τ : D) (ε η : Fin 2)
    (d e : D) (u t : Bool) :
    Commute (mirror (a.packet τ b ε d) u) (mirror (a.packet τ f η e) t) := by
  rw [a.direction hb,a.direction hf]
  refine Commute.sum_left _ _ _ fun x _ => Commute.sum_right _ _ _ fun y _ => ?_
  exact compatible _ _ _ _ _ _ _ _ _ (a.flip _ _)

def ray (D : Type*) [AddCommGroup D] [DecidableEq D] (j : ℕ) (u : Bool) : Mat D W :=
  unit B 0 0 (a.side j u) (a.side j (!u))

omit [Fintype W] [Fintype D] in
lemma ray_tr {j : ℕ} (hj : j < r) (u : Bool) :
    (a.ray D j u)ᵀ = a.ray D j u := by
  rw [ray,tr,a.orth_sides hj,sign_zero,one_smul,neg_zero]

lemma ray_sq {j : ℕ} (hj : j < r) (u : Bool) :
    a.ray D j u * a.ray D j u = 1 := by
  conv => lhs;rhs;rw [← a.ray_tr hj]
  exact orth _ _ _ _ _

lemma ray_cross {i j : ℕ} (hi : i < r) (hj : j < r) {u t : Bool}
    (hn : i ≠ j ∨ u ≠ t) :
    a.ray D i u * a.ray D j t = -(a.ray D j t * a.ray D i u) :=
  opposite _ _ _ _ _ _ _ _ _ (a.cross_pair hi hj _ _ hn)

lemma packet_ray {b j : ℕ} (hb : b < k) (hj : j < r) (τ : D) (ε : Fin 2)
    (d : D) (u t : Bool) :
    Commute (mirror (a.packet τ b ε d) u) (a.ray D j t) := by
  rw [a.direction hb]
  refine Commute.sum_left _ _ _ fun x _ => compatible _ _ _ _ _ _ _ _ _ ?_
  rw [a.flip, a.side_late (a.late hb x ε) hj,a.side_late (a.late hb x ε) hj]

def polar (D : Type*) [AddCommGroup D] [DecidableEq D] (s : Bit) (l : ℕ) : Mat D W :=
  unit B 0 s (a.v l) (a.v l)

omit [Fintype W] [Fintype D] in
lemma skew (s : Bit) {l : ℕ} (hl : l ≤ r+2) :
    (a.polar D s l)ᵀ = -a.polar D s l := by
  rw [polar,tr,a.self (by omega),sign_one,neg_smul,one_smul,neg_zero]

lemma polar_packet {b : ℕ} (hb : b < k) (τ : D) (ε : Fin 2) (d : D) (u : Bool)
    (s : Bit) (l : ℕ) :
    Commute (a.polar D s l) (mirror (a.packet τ b ε d) u) := by
  rw [a.direction hb]
  exact Commute.sum_right _ _ _ fun x _ => compatible _ _ _ _ _ _ _ _ _ (a.flip _ _)

lemma polar_ray {j l : ℕ} (hj : j < r) (hu : r ≤ l) (hv : l ≤ r+2) (hn : l ≠ r+1)
    (s : Bit) (u : Bool) :
    Commute (a.polar D s l) (a.ray D j u) := by
  refine compatible _ _ _ _ _ _ _ _ _ ?_
  rw [a.apart hu hv hn hj,a.flip,a.apart hu hv hn hj]

end Frame

end Weyl

end FlatGraphs.Strips
end
