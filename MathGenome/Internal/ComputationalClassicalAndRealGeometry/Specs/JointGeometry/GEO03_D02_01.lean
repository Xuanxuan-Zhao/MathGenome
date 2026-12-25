import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C02_05
import Mathlib.Algebra.CharP.Basic

namespace JointGeometry.HarmonicSpec

/-- The four intersection equalities specify the points uniquely. Cross-ratio
is evaluated in the projectivization of the vector subspace representing AB,
with the four points identified by its inclusion into the ambient plane. -/
def quadrangleConclusion {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (A B C D : Projectivization F M) : Prop :=
  let join := fun (x y : Projectivization F M) => x.submodule ⊔ y.submodule
  let AB := join A B
  ∃ E U V H : Projectivization F M,
    E.submodule = AB ⊓ join C D ∧
    U.submodule = join A C ⊓ join B D ∧
    V.submodule = join A D ⊓ join B C ∧
    H.submodule = AB ⊓ join U V ∧
    ((∃ L : Submodule F M, ProjectiveSpec.IsLine L ∧
        E ∈ ProjectiveSpec.pointSet L ∧ U ∈ ProjectiveSpec.pointSet L ∧
        V ∈ ProjectiveSpec.pointSet L) ↔ CharP F 2) ∧
    (CharP F 2 → H = E) ∧
    (¬ CharP F 2 →
      Function.Injective (![A, B, E, H] : Fin 4 → Projectivization F M) ∧
      ∃ q : Fin 4 → Projectivization F AB,
        (∀ i, Projectivization.map AB.subtype AB.subtype_injective (q i) =
          (![A, B, E, H] : Fin 4 → Projectivization F M) i) ∧
        CrossRatioSpec.crossRatio (q ∘ Fin.castSucc) (q (Fin.last 3)) = some (-1))

def harmonicQuadrangle : Prop :=
  ∀ {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (p : Fin 4 → Projectivization F M), FrameSpec.IsFrame (n := 2) p →
    quadrangleConclusion (p 0) (p 1) (p 2) (p 3)

end JointGeometry.HarmonicSpec
