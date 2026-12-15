import Target
import Erdos111.FinalAssembly

/-
The main step is the public proof of Plasma AI, plasma-ai/erdos-111,
commit a65c9f85709061da48af73dd3d4d1ed93c79d2aa, licensed under the Apache License, Version 2.0:
a linear deletion budget for all finite subgraphs gives a countable coloring.
The helper modules are adapted from that project. This file derives the contrapositive.
-/

open scoped Cardinal

universe u_1

/-- A subgraph without vertices needs no deletion. -/
theorem no_deletion {V : Type u_1} {G : SimpleGraph V} (H : G.Subgraph) (h : H.verts = ∅) :
    erdos111BipartizationNumber H = 0 := by
  refine Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨∅, Set.empty_subset _, Set.ncard_empty _, ?_⟩)
  have : IsEmpty (H.deleteEdges ∅).verts := by
    rw [SimpleGraph.Subgraph.deleteEdges_verts, h]
    exact Set.isEmpty_coe_sort.2 rfl
  exact ⟨SimpleGraph.Coloring.mk (fun v => isEmptyElim v) fun {v} => isEmptyElim v⟩

/-- A countable coloring bounds the chromatic cardinal. -/
theorem chromatic_le {V : Type u_1} {G : SimpleGraph V} (C : G.Coloring ℕ) :
    erdos111ChromaticCardinal G ≤ ℵ₀ := by
  refine csInf_le' ⟨ULift.{u_1} ℕ, by simp, ?_⟩
  exact ⟨SimpleGraph.Coloring.mk (fun v => ULift.up (C v)) fun {v w} h e =>
    C.valid h (congrArg ULift.down e)⟩

theorem wishpool_solution : wishpool_target_prop.{u_1} := by
  intro V G hG c
  by_contra hc
  push Not at hc
  have key : ∀ H : G.Subgraph, H.verts.Finite →
      (Erdos111.bipartizationNumber H : ℝ) ≤ c * H.verts.ncard := by
    intro H hH
    change (erdos111BipartizationNumber H : ℝ) ≤ _
    rcases Nat.eq_zero_or_pos H.verts.ncard with h0 | h0
    · rw [no_deletion H ((Set.ncard_eq_zero hH).1 h0), h0]
      simp
    · exact hc _ h0 H hH rfl
  obtain ⟨C⟩ := Erdos111.countably_colorable_of_linear_proved G c key
  exact absurd (hG.trans (chromatic_le C)) (not_le.2 Cardinal.aleph0_lt_aleph_one)
