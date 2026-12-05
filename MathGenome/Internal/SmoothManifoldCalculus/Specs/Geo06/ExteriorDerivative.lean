import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FormPullback
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Corners.Stokes

/-! Exterior differentiation on the intrinsic cotangent exterior powers (GEO-06 C04.02). -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.ExteriorDerivative

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.ExteriorDerivativeData _root_.SmoothManifolds.CornerData
  Set Filter
open scoped Topology

universe u

section Ordinary

variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N}

/-- The coordinate operator at a point, computed in a covering chart. -/
def exteriorDerivativeValue (C : CotangentBundle S) (k : ℕ) (ω : Field S k) :
    Field S (k+1) := fun p =>
  let h := S.smoothStructure.property.1.1 p
  coordinateDerivative C k (Classical.choose h) (Classical.choose_spec h).1
    ω p (Classical.choose_spec h).2

abbrev exteriorDerivativeType := type_of% @exteriorDerivativeValue

end Ordinary

/-- On C¹ fields the same coordinate sum computes the operator in every chart. -/
def chart_formulaType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}
    (C : CotangentBundle S) (k : ℕ) (ω : Field S k),
    IsRegularField C 1 k ω → HasExteriorDerivative C ω (exteriorDerivativeValue C k ω)

/-- C¹ input gives a continuous section of the actual exterior cotangent bundle. -/
def c1_continuousType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}
    (C : CotangentBundle S) (k : ℕ) (B : FormBundle C (k+1)) (ω : Field S k),
    IsRegularField C 1 k ω →
    letI := (_root_.SmoothManifolds.CovectorData.cotangentSpace C).topology
    letI := B.space.topology
    Continuous (DifferentialForms.sectionMap (exteriorDerivativeValue C k ω))

/-- The smooth operator is real-linear, preserves smoothness, agrees with df,
squares to zero, and satisfies graded Leibniz. These laws determine it on smooth forms. -/
def smooth_characterizationType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}
    (C : CotangentBundle S) (B : ∀ k, FormBundle C k),
    DerivativeAxioms C B (exteriorDerivativeValue C) ∧
    ∀ D, DerivativeAxioms C B D → ∀ k ω, IsForm (B k) ω →
      exteriorDerivativeValue C k ω = D k ω

/-- Every ordinary smooth manifold has the required exterior bundles and operator. -/
def exists_smooth_calculusType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M),
    ∃ (C : CotangentBundle S) (B : ∀ k, FormBundle C k),
      DerivativeAxioms C B (exteriorDerivativeValue C)

def localityType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}
    (C : CotangentBundle S) (k : ℕ) (ω η : Field S k),
    IsRegularField C 1 k ω → IsRegularField C 1 k η →
    ∀ p, (∀ᶠ q in 𝓝 p, ω q = η q) →
      exteriorDerivativeValue C k ω p = exteriorDerivativeValue C k η p

def supportType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}
    (C : CotangentBundle S) (k : ℕ) (ω : Field S k),
    IsRegularField C 1 k ω →
    DifferentialForms.supportValue (exteriorDerivativeValue C k ω) ⊆
      DifferentialForms.supportValue ω

def c1_naturalityType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    (C : CotangentBundle S) (A : CotangentBundle T)
    (f : M → N) (hf : IsSmoothMap S T f) (k : ℕ) (ω : Field T k),
    IsRegularField A 1 k ω →
    IsRegularField C 1 k (FormPullback.smoothPullbackValue S T f hf ω) ∧
    FormPullback.smoothPullbackValue S T f hf (exteriorDerivativeValue A k ω) =
      exteriorDerivativeValue C k (FormPullback.smoothPullbackValue S T f hf ω)

def smooth_naturalityType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    (C : CotangentBundle S) (A : CotangentBundle T)
    (f : M → N) (hf : IsSmoothMap S T f) (k : ℕ) (ω : Field T k)
    (B : FormBundle C k) (E : FormBundle A k),
    IsForm E ω →
    IsForm B (FormPullback.smoothPullbackValue S T f hf ω) ∧
    FormPullback.smoothPullbackValue S T f hf (exteriorDerivativeValue A k ω) =
      exteriorDerivativeValue C k (FormPullback.smoothPullbackValue S T f hf ω)

def open_restrictionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M}
    (C : CotangentBundle S) (s : Set M) (hs : IsOpen s),
    ∃ (R : SmoothManifold n a s) (hi : IsSmoothMap R S Subtype.val),
      R.topologicalManifold.atlas = openSubsetAtlas S.smoothStructure.val s hs ∧
      R.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (openSubsetAtlas S.smoothStructure.val s hs) ∧
      ∀ (A : CotangentBundle R) (k : ℕ) (ω : Field S k),
        IsRegularField C 1 k ω →
        let res : ∀ {j : ℕ}, Field S j → Field R j :=
          @FormPullback.smoothPullbackValue n n a a s M _ _ R S Subtype.val hi
        IsRegularField A 1 k (res ω) ∧
          res (exteriorDerivativeValue C k ω) = exteriorDerivativeValue A k (res ω)

def zero_dimensionType : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M] {S : SmoothManifold 0 a M}
    (C : CotangentBundle S) (k : ℕ) (ω : Field S k), exteriorDerivativeValue C k ω = 0

abbrev coordinate_extensionType :=
  Specs.SmoothManifolds.Ch07.ExteriorDerivative.coordinate_formula_extensionType.{u}

section Corners

open _root_.SmoothManifolds.CornerStokesData

abbrev orthant_extensionType :=
  Specs.SmoothManifolds.Ch07.ExteriorDerivative.orthant_extension_independenceType

abbrev orthant_naturalityType :=
  Specs.SmoothManifolds.Ch07.ExteriorDerivative.orthant_extDerivWithin_pullbackType

/-- The chartwise formula glues on the full corner atlas and differentiates
local ambient extensions of the expected regularity. -/
def corner_calculusType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M] {S : CornerManifold n M}
    (ω : Form S k), IsRegularForm 1 ω →
    ∃! η : Form S (k+1),
      HasDerivative ω η ∧ (∀ c hc, Continuous (η.field c hc)) ∧
      formSupport η ⊆ formSupport ω ∧
      ∀ r s : ℕ∞, r+1 ≤ s → IsRegularForm s ω → IsRegularForm r η

/-- The corner chart formula is the determinant-normalized coordinate sum
of first partials wedged on the left, computed from any coefficient extension. -/
def corner_formulaType : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M] {S : CornerManifold n M}
    (ω : Form S k) (η : Form S (k+1)), HasDerivative ω η →
    ∀ (c : CornerChart n M) (hc : c ∈ S.atlas) (p : c.2.source)
      (U : Set (Euclidean n)) (F : Euclidean n → Index n k → ℝ),
      IsOpen U → (c.2 p.val).val ∈ U → ContDiffOn ℝ 1 F U →
      (∀ q : c.2.source, (c.2 q.val).val ∈ U → ∀ v : Fin k → Euclidean n,
        ω.field c hc q v = evaluate (Euclidean n) k
          (((Pi.basisFun ℝ (Fin n)).dualBasis.exteriorPower k).equivFun.symm
            (F (c.2 q.val).val)) v) →
      ∀ v : Fin (k+1) → Euclidean n,
        η.field c hc p v = evaluate (Euclidean n) (k+1)
          (exteriorPower.map (k+1) (Pi.basisFun ℝ (Fin n)).dualBasis.equivFun.symm.toLinearMap
            (Specs.SmoothManifolds.Ch07.ExteriorDerivative.ambientDerivativeExpression n k
              (fun I => fderiv ℝ (fun x => F x I) (c.2 p.val).val))) v

/-- Corner pullback in the actual charts, using the derivative of the coordinate
map within its relative domain. The target chart need only cover the image point. -/
def IsCornerPullback {n m k : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : CornerManifold n M} {T : CornerManifold m N} (f : M → N)
    (ω : Form T k) (α : Form S k) : Prop := by
  classical
  exact ∀ (c : CornerChart n M) (hc : c ∈ S.atlas)
    (d : CornerChart m N) (hd : d ∈ T.atlas) (p : c.2.source) (hp : f p.val ∈ d.2.source),
    let s := {x : Orthant n c.1 | x ∈ c.2.target ∧ f (c.2.symm x) ∈ d.2.source}
    let G := fun x : Euclidean n =>
      if hx : x ∈ orthantSet n c.1 then (d.2 (f (c.2.symm ⟨x, hx⟩))).val else 0
    α.field c hc p = (ω.field d hd ⟨f p.val, hp⟩).compContinuousLinearMap
      (fderivWithin ℝ G (Subtype.val '' s) (c.2 p.val).val)

def corner_naturalityType : Prop :=
  ∀ {n m k : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : CornerManifold n M} {T : CornerManifold m N}
    (f : M → N), CornerMapContDiff (⊤ : ℕ∞) S T f →
    ∀ (ω : Form T k) (η : Form T (k+1)), IsRegularForm 1 ω → HasDerivative ω η →
      ∃ (α : Form S k) (β : Form S (k+1)),
        IsCornerPullback f ω α ∧ IsCornerPullback f η β ∧
        IsRegularForm 1 α ∧ HasDerivative α β

end Corners

end Specs.Geo06.ExteriorDerivative
