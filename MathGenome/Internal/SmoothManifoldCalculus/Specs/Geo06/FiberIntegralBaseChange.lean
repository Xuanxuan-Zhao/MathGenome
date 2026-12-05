import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothFiberIntegration
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerFiberProduct

/-! Base change for integration along oriented fibers, GEO-06 D04.05. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.FiberIntegralBaseChange

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.MapClassData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.CornerData
  _root_.SmoothManifolds.CornerProductData
open Specs.Geo06.CornerFiberProduct Specs.Geo06.OrientedFiberIntegral
  Specs.Geo06.VerticalBundle
open Specs.Geo06.CornerDepth (depth)
open Specs.Geo06.CornerTransverseInverseImage (EmbeddedCornerSubset)
open Specs.Geo06.FormPullback (smoothPullbackValue)
open Specs.Geo06.TangentDifferential (differentialValue)

universe u

/-- Transport a determinant ray along equality of two degree indices. -/
def castRayDegree {L : Type u} [AddCommGroup L] [Module ℝ L] {j k : ℕ}
    (h : j = k) (q : Module.Ray ℝ (⋀[ℝ]^j L)) : Module.Ray ℝ (⋀[ℝ]^k L) :=
  cast (congrArg (fun d => Module.Ray ℝ (⋀[ℝ]^d L)) h) q

/-- Transport a field along equality of its degree indices. -/
def castFieldDegree {m : ℕ} {a : ModelKind} {E : Type u} [TopologicalSpace E]
    {S : SmoothManifold m a E} {j k : ℕ} (h : j = k) (ω : Field S j) : Field S k :=
  cast (congrArg (Field S) h) ω

/-- The second ray is the image of the first under the determinant map. -/
def RaysMatch {L K : Type u} [AddCommGroup L] [Module ℝ L] [AddCommGroup K] [Module ℝ K]
    {j k : ℕ} (h : j = k) (e : L ≃ₗ[ℝ] K)
    (q : Module.Ray ℝ (⋀[ℝ]^j L)) (q' : Module.Ray ℝ (⋀[ℝ]^k K)) : Prop :=
  Module.Ray.map (exteriorEquiv k e) (castRayDegree (L := L) h q) = q'

private theorem pullback_rank (m n n' : ℕ) : (n' + m - n) - n' = m - n := by omega

section

variable {m n n' : ℕ} {a b b' : ModelKind}
  {E B B' : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {T' : SmoothManifold n' b' B'}
  {p : E → B}

/-- The two projections are the restrictions of the product projections. -/
abbrev pullbackFst {f : B' → B} {p : E → B} (z : fiberProduct f p) : B' := z.val.1

abbrev pullbackSnd {f : B' → B} {p : E → B} (z : fiberProduct f p) : E := z.val.2

/-- The universal property on the exact pullback set with its inherited topology. -/
def HasSmoothPullbackProperty (S : SmoothManifold m a E) (T' : SmoothManifold n' b' B')
    (f : B' → B) (p : E → B) {c : ModelKind}
    (R : SmoothManifold (n' + m - n) c (fiberProduct f p)) : Prop :=
  ∀ {j : ℕ} {k : ModelKind} {X : Type u} [TopologicalSpace X]
    (X₀ : SmoothManifold j k X) (h : X → (fiberProduct f p)),
    IsSmoothMap X₀ R h ↔ IsSmoothMap X₀ T' ((pullbackFst (f := f) (p := p)) ∘ h) ∧ IsSmoothMap X₀ S ((pullbackSnd (f := f) (p := p)) ∘ h)

/-- The realization of the stratumwise transverse corner pullback by the
ordinary smooth structure, including the case of empty boundary. -/
def IsSharedCornerPullback (S : SmoothManifold m a E) (T : SmoothManifold n b B)
    (T' : SmoothManifold n' b' B') (f : B' → B) (p : E → B)
    {c : ModelKind} (R : SmoothManifold (n' + m - n) c (fiberProduct f p)) : Prop :=
  ∃ (T₀ : SmoothManifold n .euclidean B),
    IsSmoothMap T T₀ id ∧ IsSmoothMap T₀ T id ∧
    ∃ (A : CornerManifold n' B') (C : CornerManifold m E)
      (e' : ModelOrthantCoordinates n' b') (e : ModelOrthantCoordinates m a)
      (eQ : ModelOrthantCoordinates (n' + m - n) c) (K : ProductCoordinateFamily n' m),
      A.atlas = cornerMaximalExtension (ordinaryCornerAtlas e' T'.smoothStructure.val) ∧
      C.atlas = cornerMaximalExtension (ordinaryCornerAtlas e S.smoothStructure.val) ∧
      StratumwiseMatching A.atlas C.atlas T₀.smoothStructure.val f p ∧
      ∃ R₀ : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas K A.atlas C.atlas)) (fiberProduct f p) (n' + m - n),
        R₀.manifold.atlas = cornerMaximalExtension (ordinaryCornerAtlas eQ R.smoothStructure.val) ∧
        ∀ z : (fiberProduct f p), depth R₀.manifold.atlas z = depth C.atlas z.val.2 ∧
          depth R₀.manifold.atlas z ≤ 1

/-- The canonical second projection on the vertical kernels. Its action on
underlying tangent vectors is specified by the full differential. -/
structure OrientedPullback (f : B' → B) {hp : IsSmoothMap S T p}
    {V : VerticalTangentBundle S T p hp} (o : VerticalOrientation V) where
  kind : ModelKind
  manifold : SmoothManifold (n' + m - n) kind (fiberProduct f p)
  smooth_pr : IsSmoothMap manifold T' (pullbackFst (f := f) (p := p))
  smooth_to_source : IsSmoothMap manifold S (pullbackSnd (f := f) (p := p))
  universal : HasSmoothPullbackProperty S T' f p manifold
  boundary : intrinsicBoundary manifold = (pullbackSnd (f := f) (p := p)) ⁻¹' intrinsicBoundary S
  surjective : Function.Surjective (pullbackFst (f := f) (p := p))
  submersion : IsFiberSubmersion manifold T' (pullbackFst (f := f) (p := p))
  vertical : VerticalTangentBundle manifold T' (pullbackFst (f := f) (p := p)) smooth_pr
  orientation : VerticalOrientation vertical
  verticalEquiv : ∀ z : (fiberProduct f p), verticalSpace manifold T' (pullbackFst (f := f) (p := p)) smooth_pr z ≃ₗ[ℝ]
    verticalSpace S T p hp ((pullbackSnd (f := f) (p := p)) z)
  verticalEquiv_apply : ∀ z w, (verticalEquiv z w).val =
    differentialValue manifold S (pullbackSnd (f := f) (p := p)) smooth_to_source z w.val
/-- The determinant map transports the chosen orientation on every vertical fiber. -/
def RespectsVerticalOrientation {f : B' → B} {hp : IsSmoothMap S T p}
    {V : VerticalTangentBundle S T p hp} {o : VerticalOrientation V}
    (P : OrientedPullback (S := S) (T := T) (T' := T') (p := p) (hp := hp) (V := V) f o) : Prop :=
  ∀ z : fiberProduct f p,
    @RaysMatch
      ↥(verticalSpace P.manifold T' (pullbackFst (f := f) (p := p)) P.smooth_pr z)
      ↥(verticalSpace S T p hp (pullbackSnd z))
      inferInstance inferInstance inferInstance inferInstance
      ((n' + m - n) - n') (m - n)
      (pullback_rank m n n') (P.verticalEquiv z)
      (Subtype.val P.orientation z) (Subtype.val o (pullbackSnd z))


/-- The pulled-back submersion satisfies the original hypotheses and has the
orientation transported by the second projection. -/
def pullback_fiber_submersionType : Prop :=
  ∀ {m n n' : ℕ} {a b b' : ModelKind} {E B B' : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} (T' : SmoothManifold n' b' B')
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    (o : VerticalOrientation V), IsFiberSubmersion S T p → Function.Surjective p →
    ∀ (f : B' → B), IsSmoothMap T' T f → intrinsicBoundary T' = ∅ →
      ∃ P : OrientedPullback (S := S) (T := T) (T' := T') (p := p) (hp := hp) (V := V) f o, IsSharedCornerPullback S T T' f p P.manifold ∧ RespectsVerticalOrientation (V := V) P

/-- Naturality in every nonnegative output degree. The inputs have no support
hypothesis. In a negative output degree both signed-degree values lie in the
one-element space by the definition of `DegreeField`. -/
def fiber_integral_base_changeType : Prop :=
  ∀ {m n n' : ℕ} {a b b' : ModelKind} {E B B' : Type u}
    [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {T' : SmoothManifold n' b' B'}
    {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    {o : VerticalOrientation V}, IsFiberSubmersion S T p →
    ∀ (f : B' → B) (hf : IsSmoothMap T' T f) (P : OrientedPullback (S := S) (T := T) (T' := T') (p := p) (hp := hp) (V := V) f o)
      (_ : RespectsVerticalOrientation (V := V) P)
      {l : ℕ} (ω : Field S (l + (m - n))), IsRegularField V.source ⊤ (l + (m - n)) ω →
      fiberIntegralInDegree (V := P.vertical) P.orientation (l := l)
        (castFieldDegree (S := P.manifold) (congrArg (l + ·) (pullback_rank m n n').symm)
          (smoothPullbackValue P.manifold S (k := l + (m - n)) (pullbackSnd (f := f) (p := p)) P.smooth_to_source ω)) =
        smoothPullbackValue T' T f hf (k := l) (fiberIntegralInDegree (V := V) o (l := l) ω)

end

end Specs.Geo06.FiberIntegralBaseChange
