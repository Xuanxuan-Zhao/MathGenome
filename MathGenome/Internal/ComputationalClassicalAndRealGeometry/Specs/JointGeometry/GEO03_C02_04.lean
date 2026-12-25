import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Frame

namespace JointGeometry.FrameSpec

/-- Two ordered frames of the same dimension determine a unique point map
induced by an invertible linear map carrying corresponding frame points to each other. -/
def uniqueFrameProjectivity : Prop :=
  ∀ {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {n : ℕ}
    {p : Fin (n + 2) → Projectivization F V} {q : Fin (n + 2) → Projectivization F W},
    IsFrame p → IsFrame q →
    ∃! f : Projectivization F V → Projectivization F W,
      ProjectiveSpec.IsProjectivity f ∧ ∀ i, f (p i) = q i

/-- Two invertible linear maps carrying the same ordered frame to another
differ by a single nonzero scalar on all vectors. -/
def frameLinearEquivUniqueUpToScalar : Prop :=
  ∀ {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] {n : ℕ}
    {p : Fin (n + 2) → Projectivization F V} {q : Fin (n + 2) → Projectivization F W},
    IsFrame p → IsFrame q →
    ∀ e f : V ≃ₗ[F] W,
      (∀ i, ProjectiveSpec.projectivity e (p i) = q i) →
      (∀ i, ProjectiveSpec.projectivity f (p i) = q i) →
      ∃ a : F, a ≠ 0 ∧ ∀ v, e v = a • f v

end JointGeometry.FrameSpec
