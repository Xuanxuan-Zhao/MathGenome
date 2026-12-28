import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi

noncomputable section
universe u v

namespace JointTopology.Homotopy.HPi

abbrev components := @Spec.components.{u}
abbrev componentPoint := @Spec.componentPoint.{u}

/-- Index r denotes dimension r + 1, with multiplication in traversal order. -/
abbrev positivePi := @Spec.positivePi.{u}
abbrev additivePi := @Spec.additivePi.{u}

@[instance_reducible] def additivePiGroup := @Spec.additivePiGroup.{u}

abbrev induced := @Spec.induced.{u,v}
abbrev oneEquiv := @Spec.oneEquiv.{u}
abbrev weakEquivalence := @Spec.weakEquivalence.{u,v}

/-- Multiplication on components is induced by pointwise multiplication in G. -/
instance componentGroup (G : Type u) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] : Group (components G) :=
  Spec.componentGroup G

theorem componentLaws : Spec.componentLawsType.{u} := by
  intro G _ _ _
  exact ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

end JointTopology.Homotopy.HPi
