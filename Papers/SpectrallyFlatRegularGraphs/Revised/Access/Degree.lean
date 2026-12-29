import Papers.SpectrallyFlatRegularGraphs.Revised.Repair.Theorem
import Mathlib.Tactic.NormNum.Prime

/-! ## Exact local replay after the three-cell repair, also for complemented neighbor searches -/
noncomputable section
namespace FlatGraphs.OrbitPlane
open Rect Uniform Triangle

namespace Access
variable {n g : ℕ} {P : Partition n g} (hw : Wide P) (d j : ℕ) (u : ℕ → ℕ)
    (raw : Counter) (qs : List Request)

def expand := qs.flatMap (expansion hw)
def table := record raw (expand hw qs)
def read := readSmall n j (run hw d u raw)

theorem length : (table hw raw qs).length ≤ qs.length*1168 := by
  rw [table,record_length]
  exact flat_length _ _ 1168 (fun _ => requests_length _ _ _ _ _)

theorem entries {B : Board n} (hb : Binary B)
    (hr : ∀ a b x y, raw a b x y = edges B a b x y)
    {q : Request} {z : ℕ} (h : (q,z) ∈ table hw raw qs) :
    q.ShortAddress n ∧ bits z ≤ 2*bits n := by
  obtain ⟨t,ht,he⟩ := List.mem_map.mp h
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ht
  apply replay_words hw hb hr (a:=i.1) (b:=i.2.1) (x:=i.2.2.1) (y:=i.2.2.2)
  exact List.mem_map.mpr ⟨t,hi,he⟩

theorem recorded :
    Agree (read hw d j u raw) (read hw d j u (replay (table hw raw qs))) qs := by
  apply small_agree
  intro q hq
  rw [Request.ask,Request.ask,run_eq,run_eq]
  exact reader_agrees hw (agree_part (replay_agrees raw (expand hw qs)) hq)

theorem bisect (x : Fin n) (i : Fin j) :
    let c := read hw d j u raw
    let t := table hw raw (lookups c x i)
    t.length ≤ (bits n+1)*1168 ∧ traceRow (read hw d j u (replay t)) x i = traceRow c x i :=
  ⟨(length hw raw _).trans (Nat.mul_le_mul_right _ (lookups_le _ x i)),
    (trace_agree _ _ x i (recorded hw d j u raw _)).symm⟩

end Access

end FlatGraphs.OrbitPlane
end
