import Papers.SpectrallyFlatRegularGraphs.Revised.Lists.Schedule
import Papers.SpectrallyFlatRegularGraphs.Revised.Intervals.Differences

/-! # The length and axis-correction examples at m = 13 -/
noncomputable section
namespace FlatGraphs.Appendix
open Matrix Finset

namespace Examples
open Strips Strips.Chain Strips.Strip

theorem thirteen :
    (Strips.Chain.pieces 13).map (fun i : Strips.Chain.Piece 13 => (i.len,Strips.Strip.single 13 3 0 i,Strips.Strip.single 13 3 1 i)) =
      [(4,.axis,.split 2),(4,.free,.free),(2,.axis,.split 1),
       (2,.free,.free),(1,.axis,.split 0)] := by decide

theorem desired :
    (List.range 3).map (fun j => 4 * Strips.Chain.total 13 * 2^(j+1) / 2^(2*3)) = [1,2,4] := by
  decide

end Examples

end FlatGraphs.Appendix
