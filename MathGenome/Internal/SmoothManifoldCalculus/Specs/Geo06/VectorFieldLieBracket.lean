import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.VectorFieldsAsDerivations
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.LieBracket

/-! GEO-06 C03.02. The bracket acts on sections of the germ tangent bundle.
Finite regularity is measured in the given smooth charts, using local
ambient extensions at the boundary. -/
namespace Specs.Geo06.VectorFieldLieBracket

open _root_.SmoothManifolds (ModelKind SmoothManifold)
open _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.VectorFieldData _root_.SmoothManifolds.LieBracketData

universe u

abbrev bracket_existsType :=
  Specs.SmoothManifolds.Ch06.LieBracket.bracket_existsType.{u}

abbrev bracket_algebraType :=
  Specs.SmoothManifolds.Ch06.LieBracket.bracket_algebraType.{u}

abbrev bracket_coordinatesType :=
  Specs.SmoothManifolds.Ch06.LieBracket.bracket_coordinatesType.{u}

/-- The brackets of two pairs of related fields are related by the
canonical differential of the smooth map. -/
def bracket_relatedType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (B : TangentBundleStructure S) (C : TangentBundleStructure T)
    (br : SmoothField B → SmoothField B → SmoothField B)
    (br' : SmoothField C → SmoothField C → SmoothField C),
    BracketOperation br → BracketOperation br' →
    ∀ (f : M → N) (hf : IsSmoothMap S T f)
      (X Y : SmoothField B) (X' Y' : SmoothField C),
      let df := Specs.Geo06.TangentDifferential.differentialValue S T f hf
      (∀ p, df p (X.val p) = X'.val (f p)) →
      (∀ p, df p (Y.val p) = Y'.val (f p)) →
      ∀ p, df p ((br X Y).val p) = (br' X' Y').val (f p)

abbrev bracket_finiteRegularityType :=
  Specs.SmoothManifolds.Ch06.LieBracket.bracket_finiteRegularityType.{u}

end Specs.Geo06.VectorFieldLieBracket
