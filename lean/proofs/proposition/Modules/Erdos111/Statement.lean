import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Set.Card
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.SetTheory.Cardinal.Aleph

/-
Adapted from Erdos111/Statement.lean in plasma-ai/erdos-111,
commit a65c9f85709061da48af73dd3d4d1ed93c79d2aa.
Licensed under the Apache License, Version 2.0.
A copy of the License is at https://www.apache.org/licenses/LICENSE-2.0
Changes: module headers removed, cardinality written without the prefix symbol, and a few words in
comments replaced.
-/

/-!
# Statement of Erdős Problem 111: bipartizing finite subgraphs of uncountably chromatic graphs

The definitions here repeat those of `Challenge.lean` for the proof
development; Comparator requires them to agree exactly.
-/

universe u

namespace Erdos111

/-- The least number of edges whose deletion leaves the subgraph `H` bipartite, for `H`
with finitely many vertices (the only case used below). -/
noncomputable def bipartizationNumber {V : Type*} {G : SimpleGraph V} (H : G.Subgraph) : ℕ :=
  sInf {k : ℕ | ∃ D ⊆ H.edgeSet, D.ncard = k ∧ (H.deleteEdges D).coe.IsBipartite}

/-- `h G n` is the least bound such that every subgraph of `G` on `n` vertices can be
made bipartite by deleting at most `h G n` edges. -/
noncomputable def h {V : Type*} (G : SimpleGraph V) (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ H : G.Subgraph, H.verts.Finite ∧ H.verts.ncard = n ∧
    bipartizationNumber H = k}

/-- The chromatic number of `G` as a cardinal: the least cardinality of a set of colors
that properly colors `G`. -/
noncomputable def chromaticCardinal {V : Type u} (G : SimpleGraph V) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∃ α : Type u, Cardinal.mk α = κ ∧ Nonempty (G.Coloring α)}

end Erdos111
