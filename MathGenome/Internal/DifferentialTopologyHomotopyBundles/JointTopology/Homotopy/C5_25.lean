import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_25
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HOrbitFactor
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSimWeak

open CategoryTheory Limits
universe u
namespace JointTopology.Homotopy.Equivariant.Simplicial

/-- Regard each diagram as the target of its unique arrow from the empty diagram. -/
private noncomputable def fromEmpty (G : Type u) [Group G] :
    Diagram G ⥤ CategoryTheory.Arrow (Diagram G) where
  obj F := Arrow.mk (initial.to F)
  map f := Arrow.homMk (𝟙 _) f (initial.hom_ext _ _)
  map_id _ := Arrow.hom_ext _ _ rfl rfl
  map_comp _ _ := Arrow.hom_ext _ _ (initial.hom_ext _ _) rfl

theorem cellReplacement : Spec.cellReplacement.{u} := by
  intro G _ _
  obtain ⟨⟨d⟩, liftTest⟩ := (Factor.orbitFactorization G).1.1
  let E := fromEmpty G
  let q : E ⋙ d.Z ⟶ 𝟭 (Diagram G) := {
    app F := d.p.app (E.obj F)
    naturality _ _ f := d.p.naturality (E.map f) }
  refine ⟨E ⋙ d.Z, q, fun F => ⟨?_, ?_⟩⟩
  · have h := d.hi (E.obj F)
    have e : d.i.app (E.obj F) = initial.to (d.Z.obj (E.obj F)) :=
      initial.hom_ext _ _
    rw [e] at h
    exact h
  · have h : ∀ (A : (Orbit G)ᵒᵖ) (n : ℕ),
        HasLiftingProperty (SSet.boundary n).ι ((q.app F).app A) :=
      fun A n => (liftTest _).mp (d.hp (E.obj F)) A.unop n
    exact ⟨h, objectwiseWeakOfBoundary (q.app F) h⟩

end JointTopology.Homotopy.Equivariant.Simplicial
