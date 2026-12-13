import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTorsor
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace

open AlgebraicGeometry CategoryTheory GeoVolumeTwo.Etale GeoVolumeTwo.EtaTorsor
open Specs.SchemeFoundations.RelativeProjectiveSpace
universe u

namespace Specs.GeoVolumeTwo.EtaPatch

/-- Extension on the closed fibre in ETA-A09. The isomorphism identifies
the restricted right action with the prescribed one on the closed subscheme. -/
def extend : Prop :=
  ∀ (k : Type u) [Field k] [IsSepClosed k] {Y Z : Scheme.{u}}
    (p : Z ⟶ (projectiveSpace (Spec (.of k)) 1).left) [IsFinite p]
    (i : Y ⟶ Z) [IsClosedImmersion i] (M : Type u) [Group M] [Finite M]
    (T : Y.Etale) (r : M → (T ⟶ T)), SchemeTorsor T r →
    ∃ (U : Z.Etale) (s : M → (U ⟶ U)), SchemeTorsor U s ∧
      ∃ e : (change i).obj U ≅ T, ∀ m, (change i).map (s m) ≫ e.hom = e.hom ≫ r m

end Specs.GeoVolumeTwo.EtaPatch
