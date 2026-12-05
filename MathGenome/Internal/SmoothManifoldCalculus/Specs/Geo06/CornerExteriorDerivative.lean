import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerForms
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ExteriorDerivative

/-! Exterior differentiation in the maximal corner atlas (GEO-06 C04.02). -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.CornerExteriorDerivative

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.CovectorData _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.CornerData _root_.SmoothManifolds.CornerStokesData _root_.SmoothManifolds.CornerProductData
open Specs.Geo06.CornerForms
open Set Filter Module
open scoped Topology ContDiff

universe u

variable {n m k l : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : CornerManifold n M} {T : CornerManifold m N}

/-- The coordinate derivative glues, is continuous on C¹ inputs, and preserves
smoothness. Its support lies in the original closed support. -/
abbrev calculusType := Specs.Geo06.ExteriorDerivative.corner_calculusType.{u}

/-- In each chart, every ambient coefficient extension gives the same
determinant-normalized coordinate formula. -/
abbrev formulaType := Specs.Geo06.ExteriorDerivative.corner_formulaType.{u}

/-- Two C¹ ambient extensions agreeing on the relative domain have the same derivative. -/
abbrev extension_independenceType := Specs.Geo06.ExteriorDerivative.orthant_extensionType

/-- Locality is stated on germs in the source of any chart. -/
def localityType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M] {S : CornerManifold n M}
    (α₀ α : Form S k) (η β : Form S (k+1)),
    HasDerivative α₀ η → HasDerivative α β →
    ∀ c hc (p : c.2.source),
      α₀.field c hc =ᶠ[𝓝 p] α.field c hc → η.field c hc p = β.field c hc p

/-- Naturality uses the differential of the map on the full model tangent
spaces. This includes restriction along a smooth inclusion. -/
def naturalityType : Prop :=
  ∀ {n m k : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : CornerManifold n M} {T : CornerManifold m N}
    (f : M → N), CornerMapContDiff ⊤ S T f →
    ∀ (α₀ : Form T k) (η : Form T (k+1)) (α : Form S k) (β : Form S (k+1)),
      IsRegularForm 1 α₀ → HasDerivative α₀ η →
      IsPullback f α₀ α → IsPullback f η β →
      IsRegularForm 1 α ∧ HasDerivative α β ∧
        (IsRegularForm ⊤ α₀ → IsRegularForm ⊤ α ∧ IsRegularForm ⊤ β)

def ordinary_agreementType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M] {a : ModelKind}
    (A : SmoothManifold n a M) (C : CotangentBundle A) (E : ModelOrthantCoordinates n a)
    (S : CornerManifold n M), IsOrdinaryRealization A E S →
    ∀ (α₀ : Field A k) (α : Form S k) (β : Form S (k+1)),
      AgreesWithOrdinary A C E α₀ α → IsRegularForm 1 α → HasDerivative α β →
      AgreesWithOrdinary A C E (Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue C k α₀) β

/-- A smooth map into an ordinary manifold can be tested using genuine
ordinary target charts. Its differential pullbacks obey the same law. -/
def ordinary_targetType : Prop :=
  ∀ {n m k : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {b : ModelKind} {S : CornerManifold n M}
    (B : SmoothManifold m b N) (C : CotangentBundle B) (E : ModelOrthantCoordinates m b)
    (T : CornerManifold m N), IsOrdinaryRealization B E T →
    ∀ (f : M → N), CornerToOrdinaryContDiff ⊤ S B f →
    ∀ (α₀ : Field B k), _root_.SmoothManifolds.ExteriorDerivativeData.IsRegularField C 1 k α₀ →
      ∃ (α : Form T k) (β : Form T (k+1)) (γ : Form S k) (δ : Form S (k+1)),
        AgreesWithOrdinary B C E α₀ α ∧
        AgreesWithOrdinary B C E (Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue C k α₀) β ∧
        IsPullback f α γ ∧ IsPullback f β δ ∧ IsRegularForm 1 γ ∧ HasDerivative γ δ ∧
        (_root_.SmoothManifolds.ExteriorDerivativeData.IsRegularField C ⊤ k α₀ →
          IsRegularForm ⊤ γ ∧ IsRegularForm ⊤ δ)

/-- On the resolved boundary, restriction is pullback along the projection,
with its standard atlas obtained by deleting the resolved coordinate. -/
def boundary_restrictionType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : CornerManifold (n+1) M} {T : CornerManifold n (ResolvedFaceSpace S)},
    T.atlas = cornerMaximalExtension {e | IsResolvedFaceChart S e} →
    ∀ (α₀ : Form S k) (η : Form S (k+1)), IsRegularForm 1 α₀ → HasDerivative α₀ η →
      ∃ (α : Form T k) (β : Form T (k+1)),
        IsPullback (faceProjection S) α₀ α ∧ IsPullback (faceProjection S) η β ∧
        IsRegularForm 1 α ∧ HasDerivative α β

/-- Restrict each chart to the open subspace before taking the maximal atlas. -/
def openSubsetAtlasValue (S : CornerManifold n M) (s : Set M) (hs : IsOpen s) :
    Set (CornerChart n s) :=
  {e | ∃ (hne : Nonempty s) (c : CornerChart n M), c ∈ S.atlas ∧
    e = ⟨c.1, c.2.subtypeRestr (s := ⟨s, hs⟩) hne⟩}

abbrev openSubsetAtlasType := type_of% @openSubsetAtlasValue

def open_restrictionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : CornerManifold n M)
    (s : Set M) (hs : IsOpen s),
    ∃ R : CornerManifold n s,
      R.atlas = cornerMaximalExtension (openSubsetAtlasValue S s hs) ∧
      CornerMapContDiff ⊤ R S Subtype.val ∧
      ∀ {k : ℕ} (α₀ : Form S k) (η : Form S (k+1)), IsRegularForm 1 α₀ →
        HasDerivative α₀ η →
        ∃ (β : Form R k) (δ : Form R (k+1)),
          IsPullback Subtype.val α₀ β ∧ IsPullback Subtype.val η δ ∧
          IsRegularForm 1 β ∧ HasDerivative β δ

def zero_dimensionType : Prop :=
  ∀ {k : ℕ} {M : Type u} [TopologicalSpace M] {S : CornerManifold 0 M}
    (α₀ : Form S k) (η : Form S (k+1)), HasDerivative α₀ η →
    ∀ c hc p, η.field c hc p = 0

/-- On scalar-valued degree-zero forms the rule is the ordinary coordinate
differential of the scalar function, even at a face. -/
def degree_zeroType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : CornerManifold n M}
    (α₀ : Form S 0) (η : Form S 1), HasDerivative α₀ η →
    ∀ (c : CornerChart n M) (hc : c ∈ S.atlas) (p : c.2.source)
      (v : Fin 1 → Euclidean n),
      η.field c hc p v =
        fderivWithin ℝ (fun x => ambientForm α₀ c hc x Fin.elim0)
          (Subtype.val '' c.2.target) (c.2 p.val).val (v 0)

def linearityType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M] {S : CornerManifold n M}
    (α₀ α γ : Form S k) (η β δ : Form S (k+1)) (t : ℝ),
    IsRegularForm 1 α₀ → IsRegularForm 1 α →
    HasDerivative α₀ η → HasDerivative α β → HasDerivative γ δ →
    (∀ c hc p, γ.field c hc p = α₀.field c hc p + t • α.field c hc p) →
    ∀ c hc p, δ.field c hc p = η.field c hc p + t • β.field c hc p

/-- Linear combinations exist in the common chart representation, preserve
regularity, and have the corresponding linear combination of derivatives. -/
def linear_combinationType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M] {S : CornerManifold n M}
    (r : ℕ∞) (α₀ α : Form S k) (η β : Form S (k+1)) (t : ℝ),
    1 ≤ r → IsRegularForm r α₀ → IsRegularForm r α →
    HasDerivative α₀ η → HasDerivative α β →
    ∃ (γ : Form S k) (δ : Form S (k+1)),
      IsRegularForm r γ ∧ HasDerivative γ δ ∧
      ∀ c hc p, γ.field c hc p = α₀.field c hc p + t • α.field c hc p ∧
        δ.field c hc p = η.field c hc p + t • β.field c hc p

def squareType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M] {S : CornerManifold n M}
    (α₀ : Form S k) (η : Form S (k+1)) (β : Form S (k+1+1)),
    IsRegularForm ⊤ α₀ → HasDerivative α₀ η → HasDerivative η β →
    ∀ c hc p, β.field c hc p = 0

/-- Represent coordinate covectors in the exterior algebra on the coordinate
index space, sending dx^j to the j-th standard basis vector. The increasing
coordinate coefficients are evaluations on the corresponding coordinate frame. -/
def coordinateExteriorValue (a : (Euclidean n) [⋀^Fin k]→L[ℝ] ℝ) : ⋀[ℝ]^k (Euclidean n) :=
  ((Pi.basisFun ℝ (Fin n)).exteriorPower k).equivFun.symm
    (fun I : Index n k => a (fun j => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I j) 1))

abbrev coordinateExteriorType := type_of% @coordinateExteriorValue

/-- The common exterior algebra identifies the degrees of the three terms. -/
def leibnizType : Prop :=
  ∀ {n k l : ℕ} {M : Type u} [TopologicalSpace M] {S : CornerManifold n M}
    (α₀ : Form S k) (α : Form S l) (γ : Form S (k+l))
    (η : Form S (k+1)) (β : Form S (l+1)) (δ : Form S (k+l+1)),
    IsRegularForm ⊤ α₀ → IsRegularForm ⊤ α → IsWedge α₀ α γ →
    HasDerivative α₀ η → HasDerivative α β → HasDerivative γ δ →
    ∀ c hc p,
      (coordinateExteriorValue (δ.field c hc p) : ExteriorAlgebra ℝ (Euclidean n)) =
      (coordinateExteriorValue (η.field c hc p) : ExteriorAlgebra ℝ (Euclidean n)) *
        (coordinateExteriorValue (α.field c hc p) : ExteriorAlgebra ℝ (Euclidean n)) +
      (-1 : ℝ)^k •
        ((coordinateExteriorValue (α₀.field c hc p) : ExteriorAlgebra ℝ (Euclidean n)) *
          (coordinateExteriorValue (β.field c hc p) : ExteriorAlgebra ℝ (Euclidean n)))

end Specs.Geo06.CornerExteriorDerivative
