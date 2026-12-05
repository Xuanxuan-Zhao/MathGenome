import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldOrientations
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ProductTangentSpaces
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Orientations.ProductsAndSigns

/-! Ordered product orientations and the sign of a smooth local diffeomorphism
in C05.01. The fibers, rays and differential are the intrinsic ones. -/

set_option autoImplicit false

namespace Specs.Geo06.ProductOrientations

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.OrientationData
  _root_.SmoothManifolds.OrientationProductData
open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)

universe u

/-- The map `det V ⊗ det W → det (V × W)` wedges the first summand before
the second. In particular the map works for a zero-dimensional summand. -/
abbrev determinant_directSumType : Prop :=
  _root_.Specs.SmoothManifolds.Orientations.ProductsAndSigns.determinant_directSumType.{u}

/-- All positive factor vectors give the same positive product ray under the
splitting by the two projection derivatives. This ray field is continuous. -/
abbrev product_orientationType : Prop :=
  _root_.Specs.SmoothManifolds.Orientations.ProductsAndSigns.product_orientationType.{u}

/-- The product orientation for the ordinary product in the original factor
structures, which may differ from the presentations used to generate charts. -/
def ordinary_product_orientationType : Prop :=
  ∀ {m n : ℕ} {a b k : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N)
    (P : SmoothManifold (m + n) k (M × N)), IsOrdinaryProduct S T P →
    ∀ (o : Orientation S) (q : Orientation T),
      ∃! r : Orientation P, IsProductOrientation o q r

/-- Existence also covers either order of the factors when only one has
ordinary boundary. The first listed factor supplies the first wedge slots. -/
abbrev ordinary_productType : Prop :=
  _root_.Specs.SmoothManifolds.Orientations.ProductsAndSigns.ordinary_productType.{u}

/-- A local diffeomorphism has a unique family of derivative isomorphisms.
The hypothesis is smooth local invertibility on relative open neighborhoods. -/
abbrev local_differentialType : Prop :=
  _root_.Specs.SmoothManifolds.Orientations.ProductsAndSigns.local_differentialType.{u}

/-- The sign compares the image of the source ray by the top exterior power
of the differential with the target ray and is locally constant. -/
abbrev local_signType : Prop :=
  _root_.Specs.SmoothManifolds.Orientations.ProductsAndSigns.local_signType.{u}

/-- Signs in `{1, -1}` multiply under composition with the second map's sign
evaluated at the image point. -/
abbrev sign_compType : Prop :=
  _root_.Specs.SmoothManifolds.Orientations.ProductsAndSigns.sign_compType.{u}

end Specs.Geo06.ProductOrientations
