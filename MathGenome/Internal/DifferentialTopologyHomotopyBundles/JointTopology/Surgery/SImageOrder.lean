import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SImageOrder

namespace JointTopology.Surgery.SImageOrder
open JointTopology.Whitney SmoothManifolds SmoothManifolds.ModelData
universe u v w z

/-- The weak frontier order in the introduction to Thom's second isotopy lemma.
The assignment of target strata need not be injective. -/
theorem imageOrder
    {m n : ℕ} {k l : ModelKind}
    {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : Manifold m k M} {T : Manifold n l N}
    {X : Set M} {Y : Set N} {ι : Type w} {κ : Type z}
    (src : Stratification S X ι) (tgt : Stratification T Y κ)
    (g : M → N) (star : ι → κ) (hg : Continuous g)
    (hmap : ∀ i, Set.MapsTo g (src.piece i).carrier (tgt.piece (star i)).carrier)
    (a d : ι) (had : Incident X (src.piece a) (src.piece d)) :
      star a = star d ∨ Incident Y (tgt.piece (star a)) (tgt.piece (star d)) := by
  by_cases he : star a = star d
  · exact Or.inl he
  obtain ⟨x, hxa, _, hxd⟩ := had.2
  have ha := hmap a hxa
  have hy : g x ∈ Y := by
    rw [← tgt.cover]
    exact Set.mem_iUnion.mpr ⟨star a, ha⟩
  refine Or.inr ⟨?_, g x, ha, hy, (hmap d).closure hg hxd⟩
  intro hsame
  exact Set.disjoint_left.mp (tgt.disjoint he) ha (hsame ▸ ha)

end JointTopology.Surgery.SImageOrder
