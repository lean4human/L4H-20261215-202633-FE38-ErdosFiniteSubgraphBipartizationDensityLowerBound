import Erdos111.Coloring
import Erdos111.Reduction

/-
Adapted from Erdos111/FinalAssembly.lean in plasma-ai/erdos-111,
commit a65c9f85709061da48af73dd3d4d1ed93c79d2aa.
Licensed under the Apache License, Version 2.0.
A copy of the License is at https://www.apache.org/licenses/LICENSE-2.0
Changes: module headers removed, cardinality written without the prefix symbol, and a few words in
comments replaced.
-/

/-!
# Assembly of Erdős Problem 111: bipartizing finite subgraphs of uncountably chromatic graphs

The hypothesis of `countably_colorable_of_linear_proved` is `C`-linearity
(`linear_of_bipartizationNumber_le`), so the theorem is `nonempty_coloring_of_linear`.
The reduction (`tendsto_of_isEmpty_coloring`) turns it into the limit for every graph
that is not countably colorable, and a graph of chromatic number `ℵ₁` is one of them.
-/

open Filter
open scoped Cardinal

universe u

namespace Erdos111

/-- A graph in which every finite subgraph on `m` vertices can be made bipartite by
deleting at most `C m` edges has countable chromatic number. -/
theorem countably_colorable_of_linear_proved {V : Type u} (G : SimpleGraph V) (C : ℝ)
    (hC : ∀ H : G.Subgraph, H.verts.Finite →
      (bipartizationNumber H : ℝ) ≤ C * H.verts.ncard) :
    Nonempty (G.Coloring ℕ) :=
  nonempty_coloring_of_linear G (linear_of_bipartizationNumber_le hC)

/-- `h G n / n → ∞` for every graph `G` that is not countably colorable. -/
theorem tendsto_of_not_countably_colorable_proved {V : Type u} (G : SimpleGraph V)
    (hG : IsEmpty (G.Coloring ℕ)) :
    Tendsto (fun n : ℕ => (h G n : ℝ) / n) atTop atTop :=
  tendsto_of_isEmpty_coloring (fun _ H _ hH => nonempty_coloring_of_linear H hH) G hG

/-- Erdős Problem 111: `h G n / n → ∞` for every graph `G` of chromatic number `ℵ₁`. -/
theorem erdos_111_proved {V : Type u} (G : SimpleGraph V) (hG : chromaticCardinal G = ℵ₁) :
    Tendsto (fun n : ℕ => (h G n : ℝ) / n) atTop atTop :=
  tendsto_of_not_countably_colorable_proved G (isEmpty_coloring_of_chromaticCardinal hG)

end Erdos111
