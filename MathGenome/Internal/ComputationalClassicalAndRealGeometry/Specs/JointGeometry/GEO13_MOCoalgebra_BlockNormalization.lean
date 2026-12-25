import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra

noncomputable section

namespace JointGeometry.MOCoalgebra.Specs

open Spectra.Specs
open EMSpaces.Specs (F₂)

def NormalizedDiagonal {W : StableModel} (r : Restrictions W) (e : ExteriorProducts)
    (β : BlockStages W r) (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q) : Prop :=
  ∀ q x n m N L, comparison r e q n m N L (Δ q x) = blockPullback r β.β q n m N L x

namespace Expected

def normalizedBlockDiagonal : Prop :=
  ∀ (W : StableModel) (r : Restrictions W) (e : ExteriorProducts),
    InStableRange r e →
      ∃ (β : BlockStages W r) (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q),
        NormalizedDiagonal r e β Δ

def smashBasedCW : Prop :=
  ∀ n m N L, ∃ C : BasedCW.{0}, C.toBasedSpace = StagePair n m N L

end Expected
end JointGeometry.MOCoalgebra.Specs
