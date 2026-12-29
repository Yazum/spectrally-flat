import Papers.SpectrallyFlatRegularGraphs.Revised.Repair.Cells

/-! ## Rectangle queries at a boundary or for a residual prefix -/
namespace FlatGraphs.Rect

abbrev Request := ℕ × ℕ × ℕ × ℕ

def Request.ask (q : Request) (c : Counter) : ℕ := c q.1 q.2.1 q.2.2.1 q.2.2.2

def Agree (c e : Counter) (s : List Request) := ∀ q ∈ s, Request.ask q c = Request.ask q e

lemma agree_append {c e : Counter} {s t : List Request} :
    Agree c e (s ++ t) ↔ Agree c e s ∧ Agree c e t := by
  simp only [Agree,List.mem_append]
  exact ⟨fun h => ⟨fun q hq => h q (.inl hq),fun q hq => h q (.inr hq)⟩,
    fun h q hq => hq.elim (h.1 q) (h.2 q)⟩

namespace Partition
variable {n g : ℕ} (P : Partition n g) {c e : Counter}

def boundaryCalls (x y : ℕ) : List Request :=
  if h : 0 < x ∧ x ≤ n then
    let k := P.locate ⟨x-1,by omega⟩
    let l := P.left k
    let u := P.right k
    [(0,x,y,n),(l,x,y,u),(l,l+1,u,u+1),(0,u,u,n)]
  else []

theorem boundary_length (x y : ℕ) : (P.boundaryCalls x y).length ≤ 4 := by
  unfold boundaryCalls; split <;> simp

lemma update_agrees {d x y : ℕ} {A B : Fin g → Counter}
    (h : Agree c e (P.boundaryCalls x y))
    (ht : ∀ hx : 0 < x ∧ x ≤ n,
      let k := P.locate ⟨x-1,by omega⟩
      A k 0 (x-P.left k) (y-P.left k) (P.right k-P.left k) =
      B k 0 (x-P.left k) (y-P.left k) (P.right k-P.left k)) :
    P.updated c A (switched n d c) x y = P.updated e B (switched n d e) x y := by
  by_cases hx : 0 < x ∧ x ≤ n
  · simp [boundaryCalls,hx,Agree,Request.ask] at h
    simp only [updated,dif_pos hx,switched,active,decide_eq_true_eq,h.1,h.2.1,h.2.2.1,h.2.2.2,ht hx]
  · simp only [updated,dif_neg hx]

theorem cut_agrees {d x y : ℕ} (h : Agree c e (P.boundaryCalls x y)) :
    P.externalCut d c x y = P.externalCut d e x y :=
  P.update_agrees h (fun _ => rfl)

def demandCalls (k : Fin g) (t : ℕ) : List Request :=
  let l := P.left k
  let u := P.right k
  let z := l+t
  P.boundaryCalls l l ++ P.boundaryCalls l z ++ P.boundaryCalls z u ++ P.boundaryCalls l u

theorem demand_length (k : Fin g) (t : ℕ) : (P.demandCalls k t).length ≤ 16 := by
  simp only [demandCalls,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (P.boundary_length _ _)
    (P.boundary_length _ _)) (P.boundary_length _ _)) (P.boundary_length _ _)

theorem demand_agrees {d t : ℕ} {k : Fin g} (h : Agree c e (P.demandCalls k t)) :
    P.demandSum d c k t = P.demandSum d e k t := by
  simp only [demandCalls,agree_append] at h
  simp only [demandSum,externalSum,P.cut_agrees h.1.1.1,P.cut_agrees h.1.1.2,
    P.cut_agrees h.1.2,P.cut_agrees h.2]

end Partition
end FlatGraphs.Rect

/-! ## Lengths of lists of raw rectangle queries -/
namespace FlatGraphs.Rect

lemma flat_length {α β : Type} (s : List α) (f : α → List β) (m : ℕ)
    (h : ∀ i, (f i).length ≤ m) : (s.flatMap f).length ≤ s.length*m := by
  induction s with
  | nil => simp
  | cons j l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add ih (h j)

lemma agree_part {α : Type} {s : List α} {f : α → List Request}
    {c e : Counter} (h : Agree c e (s.flatMap f)) {i : α} (hi : i ∈ s) :
    Agree c e (f i) := fun q hq => h q (List.mem_flatMap.mpr ⟨i,hi,hq⟩)

end FlatGraphs.Rect

/-! ## Range bounds on clipped interval queries -/
namespace FlatGraphs.Rect
open Finset
variable {n g : ℕ} {P : Partition n g} {q : Request}

def Request.ShortAddress (q : Request) (n : ℕ) :=
  q.1 ≤ n+1 ∧ q.2.1 ≤ n+1 ∧ q.2.2.1 ≤ n+1 ∧ q.2.2.2 ≤ n+1

lemma boundary_addr {x y : ℕ} (hy : y ≤ n) (hq : q ∈ P.boundaryCalls x y) :
    q.ShortAddress n := by
  unfold Partition.boundaryCalls at hq
  split at hq
  · next hx =>
    let k := P.locate ⟨x-1,by omega⟩
    have hu := P.upper k
    have hl := P.part k
    dsimp only [k] at hu hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl <;> simp only [Request.ShortAddress] <;> omega
  · contradiction

lemma demand_addr {k : Fin g} {t : ℕ} (ht : t ≤ P.size k) (hq : q ∈ P.demandCalls k t) :
    q.ShortAddress n := by
  have hu := P.upper k
  have hl := P.part k
  have hz : P.left k+t ≤ n := by unfold Partition.size at ht; omega
  simp only [Partition.demandCalls,List.mem_append] at hq
  rcases hq with ((h|h)|h)|h
  · exact boundary_addr (hl.le.trans hu) h
  · exact boundary_addr hz h
  · exact boundary_addr hu h
  · exact boundary_addr hu h

theorem raw_le {B : Board n} (hb : Binary B) (x y i j : ℕ) :
    edges B x y i j ≤ n*n := by
  have hs (u v : ℕ) : #(slice n u v) ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
  refine (sum_le_card_nsmul _ _ n (fun a _ => ?_)).trans (Nat.mul_le_mul_right n (hs _ _))
  apply (sum_le_card_nsmul _ _ 1 (fun b _ => hb.bit a b)).trans
  simpa using hs i j

end FlatGraphs.Rect

/-! ## Access bounds for three unequal cells -/
noncomputable section
namespace FlatGraphs.Triangle
open Rect Finset

variable {n h g : ℕ} (P : Partition h 3)
  {d U a b x y : ℕ} {f e : ℕ → ℕ}

def cutsAt (a b x y : ℕ) (i : Cell) :=
  let l := P.left i
  let q := P.size i
  [l,l+q,l+min (a-l) q,l+min (b-l) q,l+min (x-l) q,l+min (y-l) q]

def points (a b x y : ℕ) := (List.finRange 3).flatMap (cutsAt P a b x y)

lemma points_length (a b x y : ℕ) : (points P a b x y).length ≤ 18 := by
  refine (flat_length _ _ 6 (fun _ => by simp [cutsAt])).trans ?_
  simp

lemma points_le {z : ℕ} (hz : z ∈ points P a b x y) : z ≤ h := by
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hz
  have hl := P.part i
  have hu := P.upper i
  simp only [cutsAt,List.mem_cons,List.not_mem_nil,or_false,Partition.size] at hi
  omega

private lemma hit_agrees {m q : ℕ} (ha : f (min a m) = e (min a m))
    (hb : f (min b m) = e (min b m)) :
    hits m q f a b x y = hits m q e a b x y := by
  simp only [hits,ha,hb]

theorem local_agrees (he : ∀ z ∈ points P a b x y, f z = e z) :
    localCount P U f a b x y = localCount P U e a b x y := by
  let s := subtotals P f
  let t := subtotals P e
  have hp (i : Cell) (z : ℕ) (hz : z = P.size i ∨ z = min (a-P.left i) (P.size i) ∨
      z = min (b-P.left i) (P.size i) ∨ z = min (x-P.left i) (P.size i) ∨
      z = min (y-P.left i) (P.size i)) : s i z = t i z := by
    have ha := he (P.left i) (List.mem_flatMap.mpr ⟨i,by simp,by simp [cutsAt]⟩)
    have hb := he (P.left i+z) (List.mem_flatMap.mpr ⟨i,by simp,by
      rcases hz with rfl|rfl|rfl|rfl|rfl <;> simp [cutsAt]⟩)
    simp only [s,t,subtotals,ha,hb]
  have hq (i : Cell) : s i (P.size i) = t i (P.size i) := hp i _ (.inl rfl)
  have ht : edgeTotal P.size U s = edgeTotal P.size U t := by
    funext i; simp only [edgeTotal,residual,hq]
  have hh (i : Cell) (z : ℕ) (hz : s i (min z (P.size i)) = t i (min z (P.size i))) :
      sent P.size U s i (min z (P.size i)) = sent P.size U t i (min z (P.size i)) := by
    simp only [sent,min_eq_left (min_le_right _ _),hz,ht]
  simp only [localCount,tiledCount]
  refine sum_congr rfl (fun i _ => sum_congr rfl fun j _ => ?_)
  change piece P.size U s i j _ _ _ _ = piece P.size U t i j _ _ _ _
  simp only [piece]
  split_ifs
  · rfl
  · exact hit_agrees (hh i _ (hp i _ (.inr (.inl rfl))))
      (hh i _ (hp i _ (.inr (.inr (.inl rfl)))))
  · exact hit_agrees (hh j _ (hp j _ (.inr (.inr (.inr (.inl rfl))))))
      (hh j _ (hp j _ (.inr (.inr (.inr (.inr rfl))))))

variable {G : Partition n g} (hw : Wide G) {c l : Counter}

def boxCalls (k : Fin g) (a b x y : ℕ) :=
  (points (cells (hw k)) a b x y).flatMap (G.demandCalls k)

theorem box_length (k : Fin g) (a b x y : ℕ) :
    (boxCalls hw k a b x y).length ≤ 288 :=
  (flat_length _ _ 16 (G.demand_length k)).trans
    (Nat.mul_le_mul_right _ (points_length _ _ _ _ _))

theorem box_agrees {k : Fin g} {u : ℕ → ℕ} (ha : Agree c l (boxCalls hw k a b x y)) :
    boxes hw d u c k a b x y = boxes hw d u l k a b x y := by
  apply local_agrees
  intro z hz
  exact G.demand_agrees (agree_part ha hz)

theorem box_addr {k : Fin g} {q : Request} (hq : q ∈ boxCalls hw k a b x y) :
    q.ShortAddress n := by
  obtain ⟨_,hi,hq⟩ := List.mem_flatMap.mp hq
  exact demand_addr (points_le _ hi) hq

end FlatGraphs.Triangle
end
