import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G4_6
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G1_4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G4_3

open Filter UniformSpace
open scoped Topology Uniformity
universe u v
namespace PC2D1.TOP01

theorem compactNecessity {X : Type u} [TopologicalSpace X] [T2Space X]
    {Y : Type v} [UniformSpace Y] [T2Space Y] {H : Set C(X, Y)}
    (hH : IsCompact H) :
    IsClosed (J '' H) ∧
    (∀ x : X, IsCompact ((fun f : C(X, Y) => f x) '' H)) ∧
    EqOnCompacts (J '' H) := by
  refine ⟨closedOfCompact (compactImage hH continuous_coeFun),
    fun x => compactImage hH (continuous_eval_const x), ?_⟩
  intro K hK x hx E hE
  obtain ⟨D, hD, hsym, hcube⟩ := comp_comp_symm_mem_uniformity_sets hE
  -- Cover H directly by neighborhoods controlling the restrictions to K.
  let B (f : C(X, Y)) := {g : C(X, Y) | ∀ t ∈ K, (f t, g t) ∈ D}
  have hB (f : C(X, Y)) : B f ∈ 𝓝 f :=
    (compactOpenBallBasis f).mem_of_mem (i := (K, D)) ⟨hK, hD⟩
  obtain ⟨A, _, hcover⟩ := hH.elim_nhds_subcover B (fun f _ => hB f)
  have hcenters : ∀ᶠ t in 𝓝[K] x, ∀ f ∈ A, (f x, f t) ∈ D := by
    rw [A.eventually_all]
    intro f _
    exact f.continuous.continuousWithinAt (ball_mem_nhds _ hD)
  filter_upwards [hcenters, self_mem_nhdsWithin] with t ht htK
  rintro ⟨_, g, hg, rfl⟩
  obtain ⟨f, hf, hfg⟩ := Set.mem_iUnion₂.mp (hcover hg)
  exact hcube ⟨f t, ⟨f x, SetRel.symm D (hfg x hx), ht f hf⟩, hfg t htK⟩

end PC2D1.TOP01
