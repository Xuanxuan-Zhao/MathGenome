import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Configurations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_CoordinatePlane

namespace JointGeometry.DesarguesSpec

universe u v p l

/-- The converse in any incidence plane coordinatized by a right division-ring space. -/
def converse : Prop :=
  ∀ {D : Type u} {V : Type v} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V],
    Module.finrank Dᵐᵒᵖ V = 3 →
    ∀ {P : ProjectivePlane.{p, l}},
      IncidenceIso P.toIncidenceStructure (CoordinatePlaneSpec.incidence Dᵐᵒᵖ V) →
      ∀ C : DesarguesConfiguration P, ConfigurationSpec.converseHypothesesValue C →
        ∃ o : P.Point, C.PerspectiveFrom o

/-- Any existing intersection of corresponding sides lies on the line where
the two distinct planes meet. A side is the sum of its two endpoint subspaces. -/
def spatial : Prop :=
  ∀ {D : Type u} {V : Type v} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V],
    Module.finrank Dᵐᵒᵖ V = 4 →
    ∀ {A B : Submodule Dᵐᵒᵖ V}, ProjectiveSpec.IsPlane A → ProjectiveSpec.IsPlane B → A ≠ B →
      ∀ (a b : Fin 3 → Projectivization Dᵐᵒᵖ V),
        (CoordinatePlaneSpec.incidence Dᵐᵒᵖ V).Triangle (a 0) (a 1) (a 2) →
        (CoordinatePlaneSpec.incidence Dᵐᵒᵖ V).Triangle (b 0) (b 1) (b 2) →
        (∀ i, ProjectiveSpec.pointSet A (a i) ∧ ProjectiveSpec.pointSet B (b i)) →
        (∀ i, a i ≠ b i) →
        (∃ o : Projectivization Dᵐᵒᵖ V, ∀ i,
          ProjectiveSpec.pointSet ((a i).submodule ⊔ (b i).submodule) o) →
        ProjectiveSpec.IsLine (A ⊓ B) ∧
          ∀ (i j : Fin 3), i ≠ j → ∀ x : Projectivization Dᵐᵒᵖ V,
            ProjectiveSpec.pointSet ((a i).submodule ⊔ (a j).submodule) x →
            ProjectiveSpec.pointSet ((b i).submodule ⊔ (b j).submodule) x →
            ProjectiveSpec.pointSet (A ⊓ B) x

end JointGeometry.DesarguesSpec
