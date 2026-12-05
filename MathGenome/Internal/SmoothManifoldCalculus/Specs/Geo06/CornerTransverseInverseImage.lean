import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerInverseFunction
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ResolvedCornerBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.EmbeddedSubmanifoldSlices

/-! Stratumwise transverse inverse images, the first part of GEO-06 D01.06. -/

namespace Specs.Geo06.CornerTransverseInverseImage

open Set Filter
open scoped Topology
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.CornerData
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.FiniteRegularityData
open Specs.Geo06.CornerManifolds
open Specs.Geo06.CornerDepth (depth Stratum IsStratumChart)
open Specs.Geo06.ResolvedCornerBoundary
open Specs.Geo06.EmbeddedSubmanifoldSlices (asMixed)
open Specs.Geo06.IntrinsicBoundary (mixedIntrinsicBoundaryValue)
open Specs.Geo06.ManifoldMapClasses (IsContDiffEmbeddedInclusionValue)

universe u v

section Coordinates

variable {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

/-- Source-coordinate domain of a map on the overlap with a target chart. -/
def cornerDomain (a : CornerChart n M) (V : Set N) (f : M → N) :
    Set (Orthant n a.1) :=
  {z | z ∈ a.2.target ∧ f (a.2.symm z) ∈ V}

noncomputable def cornerChartDerivative (a : CornerChart n M) (b : CornerChart m N)
    (f : M → N) (x : M) : Euclidean n →L[ℝ] Euclidean m :=
  orthantDerivative (cornerDomain a b.2.source f)
    (fun z => (b.2 (f (a.2.symm z))).val) (a.2 x)

/-- Smoothness from the corner atlas to the original ordinary target atlas. -/
def CornerOrdinaryContDiff (r : ℕ∞) {b : ModelKind}
    (A : Set (CornerChart n M)) (B : Set (ModelChart m b N)) (f : M → N) : Prop :=
  Continuous f ∧ ∀ a ∈ A, ∀ d ∈ B,
    OrthantContDiffOn r (cornerDomain a d.source f)
      (fun z => (d (f (a.2.symm z.val))).val)

noncomputable def ordinaryChartDerivative (a : CornerChart n M) {b : ModelKind}
    (d : ModelChart m b N) (f : M → N) (x : M) : Euclidean n →L[ℝ] Euclidean m :=
  orthantDerivative (cornerDomain a d.source f)
    (fun z => (d (f (a.2.symm z))).val) (a.2 x)

end Coordinates

/-- In a chart at a point of depth j, the tangent of the actual stratum is
represented by the subspace with zeros in all the active coordinates.
The target inclusion differential is the ordinary coordinate-tangent differential
in the indicated charts of S and P. -/
def StratumwiseTransverse {n k m : ℕ} {b q : ModelKind} {M : Type u} {P : Type v}
    [TopologicalSpace M] [TopologicalSpace P] {S : Set P}
    (A : Set (CornerChart n M)) (B : Set (ModelChart m b P))
    (C : Set (ModelChart k q S)) (f : M → P) : Prop :=
  ∀ (x : M) (hx : f x ∈ S), ∀ a ∈ A, x ∈ a.2.source →
    ∀ d ∈ B, f x ∈ d.source → ∀ e ∈ C, (⟨f x, hx⟩ : S) ∈ e.source →
      Submodule.map (ordinaryChartDerivative a d f x).toLinearMap
        (modelLineality (a.2 x)) ⊔
      LinearMap.range (chartDerivative e d (Subtype.val : S → P) ⟨f x, hx⟩).toLinearMap =
        ⊤

/-- The local coordinate description of an embedded corner slice. The common
constraint count retains the same boundary coordinates on both charts. -/
def IsCornerSlice {n d : ℕ} {M : Type u} [TopologicalSpace M]
    (Z : Set M) (a : CornerChart n M) (b : CornerChart d Z) : Prop :=
  ∃ hd : d ≤ n, a.1.val = b.1.val ∧
    b.2.source = Subtype.val ⁻¹' a.2.source ∧
    (∀ x ∈ a.2.source, x ∈ Z ↔ ∀ i : Fin n, d ≤ i.val → (a.2 x).val i = 0) ∧
    ∀ z ∈ b.2.source, ∀ i : Fin d, (b.2 z).val i = (a.2 z.val).val (Fin.castLE hd i)

/-- The class-r structure on the exact subset, with slice charts compatible
with the ambient atlas. This also models the induced structure in a boundary sheet. -/
structure EmbeddedCornerSubset (r : ℕ∞) {n : ℕ} {M : Type u} [TopologicalSpace M]
    (A : Set (CornerChart n M)) (Z : Set M) (d : ℕ) where
  manifold : CornerManifoldAt r d Z
  inclusion : CornerMapContDiffIn r manifold.atlas A (Subtype.val : Z → M)
  slices : ∀ z : Z, ∃ a : CornerChart n M, ∃ b ∈ manifold.atlas,
    z ∈ b.2.source ∧ (∀ e ∈ A, CornerCompatibleAt r a e) ∧ IsCornerSlice Z a b

/-- The atlas from the actual open face sheets, including the empty
zero-dimensional boundary. -/
def resolvedAtlas {M : Type u} [TopologicalSpace M] :
    {n : ℕ} → (r : ℕ∞) → (A : Set (CornerChart n M)) →
      Set (CornerChart (n - 1) (ResolvedFaceSpace A))
  | 0, r, _ => maximalExtensionAt r ∅
  | _ + 1, r, A => maximalExtensionAt r {e | IsResolvedFaceChart A e}

/-- A sheet of the resolved boundary maps locally diffeomorphically from its
stratum to the ambient stratum of one higher depth. This is expressed in
induced stratum charts with identical coordinates. -/
def resolved_projection_stratumType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {r : ℕ∞} (_hr : 1 ≤ r)
    {A : Set (CornerChart n M)} (_hA : IsCornerAtlas r A)
    (j : ℕ) (x : Stratum (resolvedAtlas r A) j),
    ∃ (p : Stratum A (j + 1)), p.val = faceProjection A x.val ∧
    ∃ (b : CornerChart (n - 1 - j) (Stratum (resolvedAtlas r A) j))
      (a : CornerChart (n - (j + 1)) (Stratum A (j + 1)))
      (U : Set (Stratum (resolvedAtlas r A) j))
      (V : Set (Stratum A (j + 1)))
      (H : OpenPartialHomeomorph (Stratum (resolvedAtlas r A) j)
        (Stratum A (j + 1))),
      IsStratumChart (resolvedAtlas r A) j b ∧ IsStratumChart A (j + 1) a ∧
      x ∈ U ∧ p ∈ V ∧ H.source = U ∧ H.target = V ∧
      U ⊆ b.2.source ∧ V ⊆ a.2.source ∧
      ∀ y ∈ U, (H y).val = faceProjection A y.val ∧
        ∀ (i : Fin (n - 1 - j)) (i' : Fin (n - (j + 1))), i.val = i'.val →
          (b.2 y).val i = (a.2 (H y)).val i'

def resolved_transverseType : Prop :=
  ∀ {n m k : ℕ} {b q : ModelKind} {M : Type u} {P : Type v}
    [TopologicalSpace M] [TopologicalSpace P] {S : Set P}
    {A : Set (CornerChart n M)} (_hA : IsCornerAtlas ⊤ A)
    {B : Set (ModelChart m b P)} {C : Set (ModelChart k q S)}
    (f : M → P), CornerOrdinaryContDiff ⊤ A B f →
    StratumwiseTransverse A B C f →
    CornerOrdinaryContDiff ⊤ (resolvedAtlas ⊤ A) B (f ∘ faceProjection A) ∧
    StratumwiseTransverse (resolvedAtlas ⊤ A) B C (f ∘ faceProjection A)

/-- Both tangent spaces are computed by the full chart differentials. For a
corner tangent vector the available coordinate identification is evaluation in
a chart of the upstream `tangentFiber` with its full Euclidean model. -/
def HasPreimageTangent {n m d k : ℕ} {b q : ModelKind} {M : Type u} {P : Type v}
    [TopologicalSpace M] [TopologicalSpace P] {S : Set P} (f : M → P)
    (A : Set (CornerChart n M)) (B : Set (ModelChart m b P))
    (C : Set (ModelChart k q S)) (D : Set (CornerChart d (f ⁻¹' S))) : Prop :=
  ∀ (z : f ⁻¹' S), ∀ e ∈ D, z ∈ e.2.source →
    ∀ a ∈ A, z.val ∈ a.2.source → ∀ b' ∈ B, f z.val ∈ b'.source →
      ∀ c' ∈ C, (⟨f z.val, z.property⟩ : S) ∈ c'.source →
        let I := cornerChartDerivative e a (Subtype.val : (f ⁻¹' S) → M) z
        let L := ordinaryChartDerivative a b' f z.val
        let J := chartDerivative c' b' (Subtype.val : S → P) ⟨f z.val, z.property⟩
        Function.Injective I ∧
          LinearMap.range I.toLinearMap = Submodule.comap L.toLinearMap
            (LinearMap.range J.toLinearMap)

/-- The correspondence preserves the base point and restricts the germ of the
actual ambient face to the exact inverse image. -/
def IsRestrictedFace {n d : ℕ} {M : Type u} [TopologicalSpace M] {Z : Set M}
    {A : Set (CornerChart n M)} {D : Set (CornerChart d Z)}
    (z : ResolvedFaceSpace D) (p : ResolvedFaceSpace A) : Prop :=
  ∃ h : z.1.val = p.1,
    z.2.val = p.2.val.compTendsto (Subtype.val : Z → M)
      (by rw [← h]; exact continuous_subtype_val.continuousAt)

/-- The boundary homeomorphism and its inverse are C^r for the resolved atlas
and the induced atlas on the exact preimage in the ambient resolved boundary. -/
def HasResolvedPreimage {n d : ℕ} {M : Type u} {P : Type v}
    [TopologicalSpace M] [TopologicalSpace P] (r : ℕ∞) {S : Set P}
    (f : M → P) (A : Set (CornerChart n M)) (D : Set (CornerChart d (f ⁻¹' S))) : Prop :=
  let W := (f ∘ faceProjection A) ⁻¹' S
  ∃ E : EmbeddedCornerSubset r (resolvedAtlas ⊤ A) W (d - 1),
    ∃ H : ResolvedFaceSpace D ≃ₜ W,
      CornerMapContDiffIn r (resolvedAtlas r D) E.manifold.atlas H ∧
      CornerMapContDiffIn r E.manifold.atlas (resolvedAtlas r D) H.symm ∧
      ∀ (z : ResolvedFaceSpace D) (p : W), H z = p ↔ IsRestrictedFace z p.val

/-- The full tangent image in the genuine corner and ordinary tangent fibers. -/
def HasIntrinsicPreimageTangent {n m d k : ℕ} {b q : ModelKind} {M : Type u} {P : Type v}
    [TopologicalSpace M] [TopologicalSpace P] {S : Set P} (f : M → P)
    (A : Set (CornerChart n M)) (B : Set (ModelChart m b P)) (C : Set (ModelChart k q S))
    (D : Set (CornerChart d (f ⁻¹' S))) (hB : IsAtlas B) (hC : IsAtlas C) : Prop :=
  ∀ (z : f ⁻¹' S) (F : FiberModel C (⟨f z.val, z.property⟩ : S))
    (G : FiberModel B (f z.val)),
    letI := F.group; letI := F.module; letI := G.group; letI := G.module
    ∃ (I : tangentFiber D z →ₗ[ℝ] tangentFiber A z.val)
      (L : tangentFiber A z.val →ₗ[ℝ] CoordinateTangent B (f z.val)),
      (∀ (e : CornerChartAt D z) (a : CornerChartAt A z.val) (v : tangentFiber D z),
        (I v).val a = cornerChartDerivative e.val a.val (Subtype.val : (f ⁻¹' S) → M) z
          (v.val e)) ∧
      (∀ (a : CornerChartAt A z.val) (b' : ModelChart m b P) (hb : b' ∈ B)
          (hp : f z.val ∈ b'.source) (v : tangentFiber A z.val),
        G.coordinates b' hb hp (L v) = ordinaryChartDerivative a.val b' f z.val (v.val a)) ∧
      Function.Injective I ∧
      LinearMap.range I = Submodule.comap L
        (LinearMap.range (Specs.Geo06.FiniteRegularityTangent.coordinateDifferential
          hC hB (Subtype.val : S → P) ⟨f z.val, z.property⟩ F G))

/-- Transfer the coordinate tangent assertion to the genuine corner fibers
and the ordinary coordinate-quotient fibers. -/
def intrinsic_preimage_tangentType : Prop :=
  ∀ {n m d k : ℕ} {b q : ModelKind} {M : Type u} {P : Type v}
    [TopologicalSpace M] [TopologicalSpace P] {S : Set P} (r : ℕ∞) (_hr : 1 ≤ r)
    {f : M → P} {A : Set (CornerChart n M)} {B : Set (ModelChart m b P)}
    {C : Set (ModelChart k q S)} {D : Set (CornerChart d (f ⁻¹' S))}
    (_hA : IsCornerAtlas r A) (hB : IsContDiffAtlas r B) (hC : IsContDiffAtlas r C)
    (_hD : IsCornerAtlas r D) (_hf : CornerOrdinaryContDiff r A B f)
    (_hI : CornerMapContDiffIn r D A (Subtype.val : (f ⁻¹' S) → M))
    (_hJ : IsContDiffEmbeddedInclusionValue C B r),
    HasPreimageTangent f A B C D →
    HasIntrinsicPreimageTangent f A B C D hB.1 hC.1

/-- The assigned inverse image theorem. The dimension inequality is required
only when a point of the inverse image exists. -/
def transverse_inverse_imageType : Prop :=
  ∀ {n m c : ℕ} {b q : ModelKind} {M : Type u} {P : Type v}
    [TopologicalSpace M] [TopologicalSpace P] [T2Space P] [SecondCountableTopology P]
    (r : ℕ∞), 1 ≤ r → c ≤ m →
    ∀ (M' : CornerManifoldAt ⊤ n M) (S : Set P)
      {B : Set (ModelChart m b P)} {C : Set (ModelChart (m - c) q S)},
    ∀ (hB : IsContDiffAtlas ⊤ B) (hC : IsContDiffAtlas r C),
    mixedIntrinsicBoundaryValue (asMixed B) = ∅ →
    mixedIntrinsicBoundaryValue (asMixed C) = ∅ →
    IsContDiffEmbeddedInclusionValue C B r →
    ∀ (f : M → P), CornerOrdinaryContDiff ⊤ M'.atlas B f →
    StratumwiseTransverse M'.atlas B C f →
    ∃ E : EmbeddedCornerSubset r M'.atlas (f ⁻¹' S) (n - c),
      (∀ _ : f ⁻¹' S, c ≤ n) ∧
      HasPreimageTangent f M'.atlas B C E.manifold.atlas ∧
      HasIntrinsicPreimageTangent f M'.atlas B C E.manifold.atlas hB.1 hC.1 ∧
      (∀ z : f ⁻¹' S, depth E.manifold.atlas z = depth M'.atlas z.val) ∧
      HasResolvedPreimage r f M'.atlas E.manifold.atlas

/-- The tangent of the induced stratum, in an ambient chart, is the
subspace vanishing exactly in the active directions. -/
def stratum_tangent_imageType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {r : ℕ∞} (_hr : 1 ≤ r)
    {A : Set (CornerChart n M)} (_hA : IsCornerAtlas r A) {j : ℕ}
    {p : Stratum A j} {a : CornerChart n M} (_ha : a ∈ A) (_hp : p.val ∈ a.2.source),
    ∃ e : CornerChart (n - j) (Stratum A j),
      IsStratumChart A j e ∧ p ∈ e.2.source ∧
      let D := cornerChartDerivative e a (Subtype.val : Stratum A j → M) p
      Function.Injective D ∧ LinearMap.range D.toLinearMap = modelLineality (a.2 p.val)

/-- Transversality using the differentials of the restrictions to the
actual induced depth strata. -/
def StratumRestrictionTransverse {n k m : ℕ} {b q : ModelKind} {M : Type u} {P : Type v}
    [TopologicalSpace M] [TopologicalSpace P] {S : Set P}
    (A : Set (CornerChart n M)) (B : Set (ModelChart m b P))
    (C : Set (ModelChart k q S)) (f : M → P) : Prop :=
  ∀ j (x : Stratum A j) (hx : f x.val ∈ S),
    ∀ e : CornerChart (n - j) (Stratum A j), IsStratumChart A j e → x ∈ e.2.source →
    ∀ d ∈ B, f x.val ∈ d.source → ∀ a ∈ C, (⟨f x.val, hx⟩ : S) ∈ a.source →
      LinearMap.range (ordinaryChartDerivative e d (f ∘ Subtype.val) x).toLinearMap ⊔
        LinearMap.range (chartDerivative a d (Subtype.val : S → P) ⟨f x.val, hx⟩).toLinearMap =
          ⊤

def stratum_transverse_iffType : Prop :=
  ∀ {n k m : ℕ} {b q : ModelKind} {M : Type u} {P : Type v}
    [TopologicalSpace M] [TopologicalSpace P] {S : Set P}
    {r : ℕ∞} (_hr : 1 ≤ r) {A : Set (CornerChart n M)} (_hA : IsCornerAtlas r A)
    {B : Set (ModelChart m b P)} {C : Set (ModelChart k q S)} {f : M → P}
    (_hf : CornerOrdinaryContDiff r A B f),
    StratumwiseTransverse A B C f ↔ StratumRestrictionTransverse A B C f

end Specs.Geo06.CornerTransverseInverseImage
