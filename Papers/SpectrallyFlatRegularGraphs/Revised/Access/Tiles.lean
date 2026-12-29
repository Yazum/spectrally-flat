import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Simple

/-! ## From ordered cells to global coordinates by consecutive labels -/
namespace FlatGraphs.Rect
open Finset

variable {g Q : ℕ}

def tiled (A : Fin g → Fin g → Board Q) : Board (g*Q) := fun u v =>
  let x := finProdFinEquiv.symm u
  let y := finProdFinEquiv.symm v
  A x.1 y.1 x.2 y.2

lemma tile_apply (A : Fin g → Fin g → Board Q) (i j : Fin g) (x y : Fin Q) :
    tiled A (finProdFinEquiv (i,x)) (finProdFinEquiv (j,y)) = A i j x y := by
  simp only [tiled,Equiv.symm_apply_apply]

lemma cell_sum (f : Fin (g*Q) → ℕ) (a b : ℕ) :
    ∑ t ∈ slice (g*Q) a b, f t =
      ∑ i : Fin g, ∑ x ∈ slice Q (a-Q*i.val) (b-Q*i.val), f (finProdFinEquiv (i,x)) := by
  rw [slice,sum_filter,← Equiv.sum_comp (finProdFinEquiv (m := g) (n := Q)),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [slice,sum_filter]
  apply sum_congr rfl
  intro x _
  have he : (finProdFinEquiv (i,x)).val = x.val + Q*i.val := rfl
  simp only [he]
  split_ifs <;> omega

def tileCount (Q : ℕ) (C : Fin g → Fin g → Counter) : Counter :=
  fun a b x y => ∑ i : Fin g, ∑ j : Fin g,
    C i j (a-Q*i.val) (b-Q*i.val) (x-Q*j.val) (y-Q*j.val)

theorem tile_count {A : Fin g → Fin g → Board Q} {C : Fin g → Fin g → Counter}
    (hc : ∀ i j a b x y, C i j a b x y = edges (A i j) a b x y)
    (a b x y : ℕ) : tileCount Q C a b x y = edges (tiled A) a b x y := by
  rw [tileCount,edges,cell_sum]
  apply sum_congr rfl
  intro i _
  simp_rw [cell_sum (g := g) (Q := Q) (a := x) (b := y)]
  rw [sum_comm (s := slice Q (a-Q*i.val) (b-Q*i.val))]
  simp only [tile_apply,hc,edges]

end FlatGraphs.Rect

/-! ## Switching between finite boards and ordinary rank prefix sums -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Rect Finset

variable {n : ℕ}

theorem prefix_range (f : Fin n → ℕ) (g : ℕ → ℕ)
    (he : ∀ i, f i = g i.val) {x : ℕ} (hx : x ≤ n) :
    ∑ i ∈ slice n 0 x, f i = ∑ i ∈ range x, g i := by
  apply sum_bij (fun i _ => i.val)
  · exact fun _ hi => mem_range.mpr (mem_slice.mp hi).2
  · exact fun _ _ _ _ hh => Fin.ext hh
  · exact fun j hj => ⟨⟨_,(mem_range.mp hj).trans_le hx⟩,mem_slice.mpr
      ⟨Nat.zero_le _,mem_range.mp hj⟩,rfl⟩
  · exact fun i _ => he i

theorem board_range (B : Board n) (g : ℕ → ℕ → ℕ)
    (he : ∀ i j, B i j = g i.val j.val) {x y : ℕ} (hx : x ≤ n) (hy : y ≤ n) :
    headCount B x y = ∑ i ∈ range x, ∑ j ∈ range y, g i j :=
  prefix_range _ _ (fun i => prefix_range _ _ (he i) hy) hx

theorem diff_prefix (B : Board n) (g : ℕ → ℕ → ℕ)
    (he : ∀ i j, B i j = g i.val j.val) (h : ℕ → ℕ → ℕ)
    (hh : ∀ x y, x ≤ n → y ≤ n → h x y = headCount B x y)
    {x y : ℕ} (hx : x < n) (hy : y ≤ n) :
    h (x+1) y - h x y = ∑ j ∈ range y, g x j := by
  rw [hh _ _ hx hy,hh _ _ hx.le hy,board_range B g he hx hy,
    board_range B g he hx.le hy,sum_range_succ,Nat.add_sub_cancel_left]

end FlatGraphs.OrbitPlane
end

/-! ## Constant-size formulas for untranslated arithmetic ramps -/
namespace FlatGraphs.Rect
open Finset
variable {n : ℕ}

def tri (x : ℕ) := x * (x-1) / 2

lemma tri_step (x : ℕ) : tri (x+1) = x + tri x := by
  simp only [tri,← Nat.choose_two_right]
  simpa using Nat.choose_succ_succ x 1

lemma tri_diff (x y : ℕ) : tri (x+1-y) = tri (x-y) + (x-y) := by
  rcases le_or_gt y x with h|h
  · rw [show x+1-y = x-y+1 by omega,tri_step,add_comm]
  · rw [show x+1-y = 0 by omega,show x-y = 0 by omega,add_zero]

def ramp (a b u v : ℕ) := tri (b+u-v) - tri (a+u-v)

lemma sum_ramp (u v : ℕ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    tri (a+u-v) + ∑ i ∈ slice n a b, (i.val+u-v) = tri (b+u-v) := by
  induction b,hab using Nat.le_induction with
  | base => rw [empty le_rfl,sum_empty,add_zero]
  | succ b h ih =>
    have hb' : b < n := hb
    rw [sum_split _ h (Nat.le_succ b),single (⟨b,hb'⟩ : Fin n),
      sum_singleton,← add_assoc,ih hb'.le,show b+1+u=b+u+1 by omega,tri_diff]

def tilted (n u v : ℕ) : Board n :=
  fun i j => if j.val+v < i.val+u then 1 else 0

lemma tilted_row (u v : ℕ) (i : Fin n) {y : ℕ} (hy : y ≤ n) :
    ∑ j ∈ slice n 0 y, tilted n u v i j =
      (i.val+u-v) - (i.val+u-(v+y)) := by
  unfold tilted
  rw [← sum_filter]
  have he : (slice n 0 y).filter (fun j => j.val+v < i.val+u) =
      slice n 0 (min y (i.val+u-v)) := by
    ext j
    simp only [mem_filter,mem_slice]
    omega
  rw [he,sum_const,smul_eq_mul,mul_one,slice_card ((min_le_left _ _).trans hy)]
  omega

def tiltedHead (u v b y : ℕ) :=
  ramp 0 b u v - ramp 0 b u (v+y)

theorem tilted_prefix (u v : ℕ) {b y : ℕ} (hb : b ≤ n) (hy : y ≤ n) :
    headCount (tilted n u v) b y = tiltedHead u v b y := by
  have he : headCount (tilted n u v) b y +
      ∑ i ∈ slice n 0 b, (i.val+u-(v+y)) = ∑ i ∈ slice n 0 b, (i.val+u-v) := by
    rw [headCount,edges,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by rw [tilted_row _ _ _ hy]; omega)
  have h₁ := sum_ramp u v (Nat.zero_le _) hb
  have h₂ := sum_ramp u (v+y) (Nat.zero_le _) hb
  unfold tiltedHead ramp
  omega

end FlatGraphs.Rect

/-! ## Inclusion and exclusion at the four corners of a rectangle -/
namespace FlatGraphs.Rect
open Finset
variable {n : ℕ}

def corners (n : ℕ) (p : ℕ → ℕ → ℕ) : Counter :=
  fun a b x y =>
    let f := fun r s => p (min n r) (min n s)
    if a ≤ b ∧ x ≤ y then f b y + f a x - (f a y + f b x) else 0

lemma corners_eq {B : Board n} {p : ℕ → ℕ → ℕ}
    (h : ∀ b y, b ≤ n → y ≤ n → headCount B b y = p b y)
    (a b x y : ℕ) : corners n p a b x y = edges B a b x y := by
  unfold corners
  dsimp only
  split
  · next he =>
    rw [clipped B a b x y,four_corners B (min_le_min_left _ he.1) (min_le_min_left _ he.2)]
    simp only [h _ _ (min_le_left _ _) (min_le_left _ _)]
  · next he =>
    by_cases ha : a ≤ b
    · have hy : y ≤ x := by omega
      simp [edges,empty hy]
    simp [edges,empty (le_of_not_ge ha)]

def band (n l r t : ℕ) : Board n :=
  fun i j => if i.val+l ≤ j.val+t ∧ j.val+t < i.val+r then 1 else 0

lemma edges_add (A B : Board n) (a b x y : ℕ) :
    edges (A+B) a b x y = edges A a b x y + edges B a b x y := by
  simp only [edges,Matrix.add_apply,sum_add_distrib]

def bandCount (n l r t : ℕ) : Counter := fun a b x y =>
  corners n (tiltedHead r t) a b x y - corners n (tiltedHead l t) a b x y

theorem band_count {l r : ℕ} (h : l ≤ r) (n t a b x y : ℕ) :
    bandCount n l r t a b x y = edges (band n l r t) a b x y := by
  have he : tilted n r t = band n l r t + tilted n l t := by
    ext i j
    simp only [tilted,band,Matrix.add_apply]
    split_ifs <;> omega
  have hc (u : ℕ) := corners_eq (B := tilted n u t)
    (fun _ _ hb hy => tilted_prefix u t hb hy) a b x y
  rw [bandCount,hc,hc,he,edges_add,Nat.add_sub_cancel]

def delta (i j : Fin n) := if i.val ≤ j.val then j.val-i.val else j.val+n-i.val

lemma wrap_iff {i j : Fin n} {t : ℕ} (ht : t < n) :
    Oracle.wrap n i t = j.val ↔ delta i j = t := by
  unfold Oracle.wrap delta
  split_ifs <;> omega

def shifts (n l r : ℕ) : Board n := fun i j => if l ≤ delta i j ∧ delta i j < r then 1 else 0

theorem shifts_bands {l r : ℕ} (hr : r ≤ n) :
    shifts n l r = band n l r 0 + band n l r n := by
  ext i j
  simp only [shifts,delta,Matrix.add_apply,band]
  split_ifs <;> omega

def shiftCount (n l r : ℕ) : Counter :=
  fun a b x y => bandCount n l r 0 a b x y + bandCount n l r n a b x y

theorem shift_count {l r : ℕ} (hl : l ≤ r) (hr : r ≤ n) (a b x y : ℕ) :
    shiftCount n l r a b x y = edges (shifts n l r) a b x y := by
  rw [shiftCount,band_count hl,band_count hl,shifts_bands hr,edges_add]

end FlatGraphs.Rect
