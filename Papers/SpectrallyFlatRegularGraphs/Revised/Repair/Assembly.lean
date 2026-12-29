import Papers.SpectrallyFlatRegularGraphs.Revised.Access.Fallback
import Papers.SpectrallyFlatRegularGraphs.Revised.Repair.External

/-! ## Substituting a local board of prescribed degrees in every group -/
namespace FlatGraphs.Rect
open Finset
variable {n g d : ℕ} {B : Board n}

/-- The certificate concerns one counter and its values on singletons. -/
structure Fills (u : Fin n → ℕ) (c : Counter) : Prop where
  bin : Binary (entries n c)
  zero : ∀ i, entries n c i i = 0
  degree : ∀ i, ∑ j, entries n c i j = u i
  count : ∀ a b x y, c a b x y = edges (entries n c) a b x y

lemma fills_of_edges {u : Fin n → ℕ} (hB : Binary B) (hz : ∀ i, B i i = 0)
    (hd : ∀ i, ∑ j, B i j = u i) {c : Counter}
    (hc : ∀ a b x y, c a b x y = edges B a b x y) : Fills u c := by
  have he : entries n c = B := by ext i j; exact (hc _ _ _ _).trans (offset B i j)
  constructor <;> rw [he] <;> assumption

namespace Partition
variable (P : Partition n g) (c : Fin g → Counter)

def insertBoard : Board n := fun i j =>
  if P.locate i = P.locate j then
    let k := P.locate i
    let x := i.val-P.left k
    let y := j.val-P.left k
    c k x (x+1) y (y+1)
  else 0

def joined (B : Board n) (d : ℕ) : Board n :=
  P.external B d + P.insertBoard c

lemma insert_eq (k : Fin g) (u v : Fin (P.size k)) :
    P.insertBoard c (P.place k u) (P.place k v) = entries _ (c k) u v := by
  unfold insertBoard
  rw [P.locate_place,P.locate_place,if_pos rfl]
  simp only [place,Nat.add_sub_cancel_left,entries]

lemma same_part {i j : Fin n} (he : P.locate i = P.locate j) :
    ∃ k, ∃ u v : Fin (P.size k), P.place k u = i ∧ P.place k v = j := by
  have h₁ := (P.within_iff _ i).mpr he
  have h₂ := (P.within_iff _ j).mpr rfl
  rw [← P.image_part,mem_image] at h₁ h₂
  obtain ⟨u,_,hu⟩ := h₁
  obtain ⟨v,_,hv⟩ := h₂
  exact ⟨_,u,v,hu,hv⟩

lemma joined_eq (B : Board n) (d : ℕ) (k : Fin g) (u v : Fin (P.size k)) :
    P.joined c B d (P.place k u) (P.place k v) = entries (P.size k) (c k) u v := by
  rw [joined,Matrix.add_apply,P.insert_eq,P.erase _ _ _ _
    (by rw [P.locate_place,P.locate_place]),zero_add]

lemma joined_ext (B : Board n) (d : ℕ) {i j : Fin n} (h : P.locate i ≠ P.locate j) :
    P.joined c B d i j = P.external B d i j := by
  simp [joined,insertBoard,h]

lemma insert_sum (k : Fin g) (u : Fin (P.size k)) :
    ∑ j, P.insertBoard c (P.place k u) j = ∑ v, entries (P.size k) (c k) u v := by
  rw [← sum_subset (subset_univ (slice n (P.left k) (P.right k))) (by
    intro j _ hj
    apply if_neg
    rw [P.locate_place]
    exact fun h => hj ((P.within_iff _ _).mpr h.symm)),P.sum_part]
  exact sum_congr rfl fun _ _ => P.insert_eq _ _ _ _

theorem joined_simple (hB : Binary B) (hd : ∀ i, ∑ j, P.external B d i j ≤ d)
    (hc : ∀ k, Fills (fun u => P.need B d (P.place k u)) (c k)) :
    Simple (P.joined c B d) d := by
  have he := P.external_binary B d hB
  constructor
  · ext i j
    rw [Matrix.transpose_apply]
    by_cases h : P.locate i = P.locate j
    · obtain ⟨k,u,v,rfl,rfl⟩ := P.same_part h
      rw [P.joined_eq,P.joined_eq]
      exact (hc k).bin.eq _ _
    rw [P.joined_ext _ _ _ (Ne.symm h),P.joined_ext _ _ _ h]
    exact he.eq _ _
  · intro i j
    by_cases h : P.locate i = P.locate j
    · obtain ⟨k,u,v,rfl,rfl⟩ := P.same_part h
      rw [P.joined_eq]
      exact (hc k).bin.bit _ _
    rw [P.joined_ext _ _ _ h]
    exact he.bit _ _
  · intro i
    obtain ⟨k,u,_,rfl,_⟩ := P.same_part (i := i) rfl
    rw [P.joined_eq]
    exact (hc k).zero u
  · intro i
    obtain ⟨k,u,_,rfl,_⟩ := P.same_part (i := i) rfl
    simp only [joined,Matrix.add_apply,sum_add_distrib,P.insert_sum,(hc k).degree]
    exact Nat.add_sub_of_le (hd _)

end Partition
end FlatGraphs.Rect

/-! ## Complete reconstruction from counters of the original board and its groups -/
namespace FlatGraphs.Rect.Partition
open Finset
open scoped Matrix.Norms.L2Operator

variable {n g d : ℕ} {B : Board n} (P : Partition n g) (c : Fin g → Counter)

lemma joined_local (B : Board n) (d : ℕ) : P.LocalEdit (P.joined c B d) B := by
  intro i j hi he hl
  rw [P.joined_ext c B d he]
  exact P.external_local B d i j hi he hl

lemma joined_switched (B : Board n) (d : ℕ) (k : Fin g) :
    switched n d (edges B) (P.left k) (P.right k) =
      edges (P.joined c B d) (P.left k) (P.left k+1) (P.right k) (P.right k+1) := by
  rw [P.external_switched]
  by_cases hu : P.right k < n
  · have he (M : Board n) : edges M (P.left k) (P.left k+1) (P.right k) (P.right k+1) =
        M (P.base k) ⟨P.right k,hu⟩ := offset M (P.base k) ⟨P.right k,hu⟩
    rw [he,he,P.joined_ext c B d (P.link_ne (P.link_location k hu))]
  · have hem : slice n (P.right k) (P.right k+1) = ∅ := by
      ext i
      simp only [mem_slice,notMem_empty,iff_false]
      omega
    simp [edges,hem]

def patched (d : ℕ) (raw : Counter) : Counter :=
  fromSeparated n d (P.updated raw c (switched n d raw))

theorem patched_eq (hB : Binary B) (hd : ∀ i, ∑ j, P.external B d i j ≤ d)
    (hc : ∀ k, Fills (fun u => P.need B d (P.place k u)) (c k))
    {raw : Counter} (hr : ∀ a b x y, raw a b x y = edges B a b x y)
    (a b x y : ℕ) : P.patched c d raw a b x y = edges (P.joined c B d) a b x y := by
  have he : raw = edges B := by funext; apply hr
  subst raw
  have he' (k : Fin g) : P.block (P.joined c B d) k = entries (P.size k) (c k) := by
    ext i j
    exact P.joined_eq c B d k i j
  refine recover (P.joined_simple c hB hd hc)
    (P.updated_eq (P.joined_local c B d) _ _ _ (fun _ _ _ _ => rfl) ?_
      (P.joined_switched c B d)) a b x y
  intro k l r s t
  rw [he']
  exact (hc k).count _ _ _ _

def fill (d : ℕ) (raw : Counter) (hr : ∀ a b x y, raw a b x y = edges B a b x y)
    (hB : Binary B) (hd : ∀ i, ∑ j, P.external B d i j ≤ d)
    (hc : ∀ k, Fills (fun u => P.need B d (P.place k u)) (c k)) : Sorted n d :=
  checked (P.joined_simple c hB hd hc) _ (P.patched_eq c hB hd hc hr)

theorem fill_matrix (raw : Counter) (hr : ∀ a b x y, raw a b x y = edges B a b x y)
    (hB : Binary B) (hd : ∀ i, ∑ j, P.external B d i j ≤ d)
    (hc : ∀ k, Fills (fun u => P.need B d (P.place k u)) (c k)) :
    (P.fill c d raw hr hB hd hc).oracle.graph.adjMatrix ℕ = P.joined c B d := by
  rw [Sorted.matrix]
  ext i j
  exact (P.patched_eq c hB hd hc hr i (i.val+1) j (j.val+1)).trans (offset _ i j)

theorem fill_cost (raw : Counter) (hr : ∀ a b x y, raw a b x y = edges B a b x y)
    (hB : Binary B) (hd : ∀ i, ∑ j, P.external B d i j ≤ d)
    (hc : ∀ k, Fills (fun u => P.need B d (P.place k u)) (c k))
    {L : ℕ} (hL : ∀ k, P.size k ≤ L) :
    ‖(P.fill c d raw hr hB hd hc).oracle.graph.adjMatrix ℝ - realBoard B‖ ≤ (L:ℝ)+2 := by
  have hh := P.joined_simple c hB hd hc
  rw [Sorted.matrix_real,← Sorted.matrix,P.fill_matrix]
  exact P.edit_cost ⟨hh.symm,hh.bit⟩ hB (P.joined_local c B d) hL

end FlatGraphs.Rect.Partition

/-! ## Recombining counters on unequal consecutive parts -/
noncomputable section
namespace FlatGraphs.Triangle
open Finset Rect

variable {g n : ℕ} (P : Partition n g)

theorem parts_sum (f : Fin n → ℕ) :
    ∑ i, f i = ∑ k, ∑ y, f (P.place k y) := by
  rw [← sum_fiberwise _ P.locate f]
  apply sum_congr rfl
  intro k _
  have he : univ.filter (fun i => P.locate i = k) = slice n (P.left k) (P.right k) := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_slice]
    constructor
    · rintro rfl
      exact P.location i
    · exact P.locate_eq
  rw [he,P.sum_part]

theorem parts_slice (f : Fin n → ℕ) (a b : ℕ) :
    ∑ i ∈ slice n a b, f i = ∑ k, ∑ y ∈ slice (P.size k) (a-P.left k) (b-P.left k),
      f (P.place k y) := by
  rw [slice,sum_filter,parts_sum P]
  apply sum_congr rfl
  intro k _
  rw [slice,sum_filter]
  apply sum_congr rfl
  intro y _
  simp only [Partition.place]
  split_ifs <;> omega

theorem represented (x : Fin n) : ∃ k, ∃ y, P.place k y = x := by
  obtain ⟨a,b⟩ := P.location x
  refine ⟨P.locate x,⟨x.val-P.left (P.locate x),by unfold Partition.size; omega⟩,
    Fin.ext (Nat.add_sub_of_le a)⟩

abbrev Patch (P : Partition n g) := ∀ i j, Fin (P.size i) → Fin (P.size j) → ℕ

def tiled (c : Fin g → Fin g → Counter) : Board n := fun x y =>
  let i := P.locate x
  let j := P.locate y
  let a := x.val-P.left i
  let b := y.val-P.left j
  c i j a (a+1) b (b+1)

def tiledCount (c : Fin g → Fin g → Counter) : Counter := fun a b x y =>
  ∑ i, ∑ j, c i j (a-P.left i) (b-P.left i) (x-P.left j) (y-P.left j)

variable {c : Fin g → Fin g → Counter}

def Reads (A : Patch P) (c : Fin g → Fin g → Counter) : Prop :=
  ∀ i j a b x y, c i j a b x y =
    ∑ u ∈ slice (P.size i) a b, ∑ v ∈ slice (P.size j) x y, A i j u v

theorem tiled_apply {A : Patch P} (hc : Reads P A c) (i j : Fin g)
    (u : Fin (P.size i)) (v : Fin (P.size j)) :
    tiled P c (P.place i u) (P.place j v) = A i j u v := by
  simp only [tiled,P.locate_place]
  simp only [Partition.place,Nat.add_sub_cancel_left,hc i j,single,sum_singleton]

theorem sliced {A : Patch P} (hc : Reads P A c) (a b x y : ℕ) :
    tiledCount P c a b x y = edges (tiled P c) a b x y := by
  rw [tiledCount,edges,parts_slice P]
  apply sum_congr rfl
  intro i _
  simp_rw [parts_slice P (fun j => tiled P c (P.place i _) j) x y]
  rw [sum_comm (s := slice _ _ _)]
  simp only [tiled_apply P hc,hc i]

theorem paste {A : Patch P} {w : Fin n → ℕ} (hc : Reads P A c)
    (hs : ∀ i j u v, A i j u v = A j i v u)
    (hb : ∀ i j u v, A i j u v ≤ 1)
    (hz : ∀ i u, A i i u u = 0)
    (hd : ∀ i u, ∑ j, ∑ v, A i j u v = w (P.place i u)) :
    Fills w (tiledCount P c) := by
  apply fills_of_edges _ _ _ (sliced P hc)
  · constructor
    · ext x y
      obtain ⟨i,u,rfl⟩ := represented P x
      obtain ⟨j,v,rfl⟩ := represented P y
      rw [Matrix.transpose_apply,tiled_apply P hc,tiled_apply P hc,hs]
    · intro x y
      obtain ⟨i,u,rfl⟩ := represented P x
      obtain ⟨j,v,rfl⟩ := represented P y
      rw [tiled_apply P hc]
      exact hb i j u v
  · intro x
    obtain ⟨i,u,rfl⟩ := represented P x
    rw [tiled_apply P hc,hz]
  · intro x
    obtain ⟨i,u,rfl⟩ := represented P x
    rw [parts_sum P]
    simp only [tiled_apply P hc,hd]

def subtotals (f : ℕ → ℕ) (i : Fin g) (t : ℕ) :=
  f (P.left i + t) - f (P.left i)

theorem subtotal_eq {w : Fin n → ℕ} {f : ℕ → ℕ}
    (hf : ∀ t, t ≤ n → f t = ∑ j ∈ slice n 0 t, w j) (i : Fin g) (t : ℕ)
    (ht : t ≤ P.size i) :
    subtotals P f i t = ∑ y ∈ slice (P.size i) 0 t, w (P.place i y) := by
  have hu := P.upper i
  have hp := P.part i
  unfold Partition.size at ht
  have ht' : P.left i + t ≤ P.right i := by omega
  rw [subtotals,hf _ (ht'.trans hu),hf _ (hp.le.trans hu),
    sum_split _ (Nat.zero_le (P.left i)) (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    P.sum_inside i _ le_rfl ht',Nat.sub_self,Nat.add_sub_cancel_left]

end FlatGraphs.Triangle
end
