import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerFiberProduct
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerProductOrientation

namespace Specs.Geo06.CornerFiberProductBoundary

open Set
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.CornerData (CornerChart CornerManifold cornerMaximalExtension activeCoordinates modelLineality)
open _root_.SmoothManifolds.CornerProductData
open _root_.SmoothManifolds.FiniteRegularityData
open Specs.Geo06.CornerManifolds (CornerMapContDiffIn)
open Specs.Geo06.CornerTransverseInverseImage
open Specs.Geo06.CornerFiberProduct
open Specs.Geo06.ResolvedCornerBoundary (ResolvedFaceSpace faceProjection)

universe u v w

def resolvedMatchingType : Prop :=
  ∀ {m n p : ℕ} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (S : CornerManifold m M) (T : CornerManifold n N)
    {D : Set (ModelChart p .euclidean P)} (f : M → P) (g : N → P),
    CornerOrdinaryContDiff ⊤ S.atlas D f → CornerOrdinaryContDiff ⊤ T.atlas D g →
    StratumwiseMatching S.atlas T.atlas D f g →
    let f' := f ∘ faceProjection S.atlas
    let g' := g ∘ faceProjection T.atlas
    let A := resolvedAtlas ⊤ S.atlas
    let B := resolvedAtlas ⊤ T.atlas
    CornerOrdinaryContDiff ⊤ A D f' ∧ CornerOrdinaryContDiff ⊤ B D g' ∧
      StratumwiseMatching A T.atlas D f' g ∧ StratumwiseMatching S.atlas B D f g'


/-- The inverse image of the equality locus under the two ambient face
projections, on the two branches of the product boundary. -/
def boundaryMatchingPair {m n : ℕ} {M N : Type u} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : CornerManifold m M) (T : CornerManifold n N) {f : M → P} {g : N → P} :
    fiberProduct (f ∘ faceProjection S.atlas) g ⊕
        fiberProduct f (g ∘ faceProjection T.atlas) → fiberProduct f g
  | .inl x => ⟨(x.val.1.1, x.val.2), x.property⟩
  | .inr x => ⟨(x.val.1, x.val.2.1), x.property⟩

/-- The face germ on the embedded fiber product is the restriction of the
ambient product germ carrying the specified factor label. -/
def boundaryHomeomorphType : Prop :=
  ∀ {m n p : ℕ} {M N : Type u} {P : Type w} [TopologicalSpace M] [TopologicalSpace N]
    (S : CornerManifold m M) (T : CornerManifold n N)
    (C : ProductCoordinateFamily m n) (_hC : ∀ a b, Nonempty (ProductLabels (C a b)))
    (U : CornerManifold (m + n) (M × N)),
    productAtlas C S.atlas T.atlas ⊆ U.atlas →
    ∀ (f : M → P) (g : N → P)
      (E : EmbeddedCornerSubset ⊤ U.atlas (fiberProduct f g) (m + n - p)),
    ∃ (J : (ResolvedFaceSpace S.atlas × N) ⊕ (M × ResolvedFaceSpace T.atlas) ≃ₜ
          ResolvedFaceSpace U.atlas)
      (H : (fiberProduct (f ∘ faceProjection S.atlas) g ⊕
        fiberProduct f (g ∘ faceProjection T.atlas)) ≃ₜ ResolvedFaceSpace E.manifold.atlas),
      CornerProductOrientation.IsProductBoundaryIdentification S T U J ∧
      (∀ z, faceProjection E.manifold.atlas (H z) = boundaryMatchingPair S T z) ∧
      (∀ z, IsRestrictedFace (H z)
        (J (Sum.map Subtype.val Subtype.val z)))


/-- The chart restrictions defining the induced smooth structure on an
open subset. The use of a nonempty witness only constructs the chart's
total inverse away from its target. -/
def openRestrictionAtlas {d : ℕ} {X : Type u} [TopologicalSpace X]
    (A : Set (CornerChart d X)) {V : Set X} (hV : IsOpen V) : Set (CornerChart d V) :=
  {c | ∃ h : Nonempty V, ∃ a ∈ A,
    c = ⟨a.1, a.2.subtypeRestr (s := ⟨V, hV⟩) h⟩}

/-- Each branch of the disjoint union maps diffeomorphically onto an open
subset, with the inverse measured in the restricted charts on that subset. -/
def IsSmoothSheet {a b : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (A : Set (CornerChart a X)) (B : Set (CornerChart b Y)) (e : X → Y) : Prop :=
  CornerMapContDiffIn ⊤ A B e ∧
    ∃ (h : IsOpen (range e)) (K : X ≃ₜ range e), (∀ x, (K x).val = e x) ∧
      CornerMapContDiffIn ⊤ (openRestrictionAtlas B h) A K.symm

/-- The two embedded products are identified with the actual resolved
boundary of the embedded fiber product by the labeled face germs. -/
def HasBoundaryDiffeomorphism {m n q : ℕ} {M N : Type u} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] {f : M → P} {g : N → P}
    (S : CornerManifold m M) (T : CornerManifold n N)
    (U : CornerManifold (m+n) (M × N))
    (E : EmbeddedCornerSubset ⊤ U.atlas (fiberProduct f g) q)
    (Cₗ : ProductCoordinateFamily (m-1) n) (Cᵣ : ProductCoordinateFamily m (n-1))
    (dₗ dᵣ : ℕ) : Prop :=
    let A := resolvedAtlas ⊤ S.atlas
    let B := resolvedAtlas ⊤ T.atlas
    let Qₗ := fiberProduct (f ∘ faceProjection S.atlas) g
    let Qᵣ := fiberProduct f (g ∘ faceProjection T.atlas)
    ∃ (Eₗ : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas Cₗ A T.atlas))
          Qₗ dₗ)
      (Eᵣ : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas Cᵣ S.atlas B))
          Qᵣ dᵣ)
      (J : (ResolvedFaceSpace S.atlas × N) ⊕ (M × ResolvedFaceSpace T.atlas) ≃ₜ
          ResolvedFaceSpace U.atlas)
      (H : (Qₗ ⊕ Qᵣ) ≃ₜ ResolvedFaceSpace E.manifold.atlas),
      CornerProductOrientation.IsProductBoundaryIdentification S T U J ∧
      (∀ z, faceProjection E.manifold.atlas (H z) = boundaryMatchingPair S T z) ∧
      (∀ z, IsRestrictedFace (H z) (J (Sum.map Subtype.val Subtype.val z))) ∧
      IsSmoothSheet Eₗ.manifold.atlas (resolvedAtlas ⊤ E.manifold.atlas)
        (fun x => H (.inl x)) ∧
      IsSmoothSheet Eᵣ.manifold.atlas (resolvedAtlas ⊤ E.manifold.atlas)
        (fun x => H (.inr x))

/-- Smooth splitting for the actual embedded product and actual resolved
boundaries. The branch atlases are embedded fiber-product structures in the
products of the resolved and original factor manifolds. -/
def boundaryDiffeomorphismType : Prop :=
  ∀ {m n p : ℕ} {M N : Type u} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [T2Space P] [SecondCountableTopology P]
    (S : CornerManifold m M) (T : CornerManifold n N)
    {D : Set (ModelChart p .euclidean P)}, IsContDiffAtlas ⊤ D →
    ∀ (f : M → P) (g : N → P),
      CornerOrdinaryContDiff ⊤ S.atlas D f → CornerOrdinaryContDiff ⊤ T.atlas D g →
      StratumwiseMatching S.atlas T.atlas D f g →
    ∀ (C : ProductCoordinateFamily m n) (_hC : ∀ a b, Nonempty (ProductLabels (C a b)))
      (U : CornerManifold (m + n) (M × N)),
      productAtlas C S.atlas T.atlas ⊆ U.atlas →
    ∀ E : EmbeddedCornerSubset ⊤ U.atlas (fiberProduct f g) (m + n - p),
    ∀ (Cₗ : ProductCoordinateFamily (m - 1) n) (Cᵣ : ProductCoordinateFamily m (n - 1)),
      (∀ a b, Nonempty (ProductLabels (Cₗ a b))) →
      (∀ a b, Nonempty (ProductLabels (Cᵣ a b))) →
    HasBoundaryDiffeomorphism S T U E Cₗ Cᵣ (m-1+n-p) (m+(n-1)-p)

/-- The boundary diffeomorphism under the original stratumwise hypotheses,
with the embedded structure supplied by the fiber product theorem. -/
def fiberProductBoundaryType : Prop :=
  ∀ {m n p : ℕ} {M N : Type u} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [T2Space P] [SecondCountableTopology P]
    (S : CornerManifold m M) (T : CornerManifold n N)
    {D : Set (ModelChart p .euclidean P)}, IsContDiffAtlas ⊤ D →
    ∀ (f : M → P) (g : N → P),
      CornerOrdinaryContDiff ⊤ S.atlas D f → CornerOrdinaryContDiff ⊤ T.atlas D g →
      StratumwiseMatching S.atlas T.atlas D f g →
    ∃ (C : ProductCoordinateFamily m n) (U : CornerManifold (m+n) (M × N))
      (E : EmbeddedCornerSubset ⊤ U.atlas (fiberProduct f g) (m+n-p))
      (Cₗ : ProductCoordinateFamily (m-1) n) (Cᵣ : ProductCoordinateFamily m (n-1)),
      U.atlas = cornerMaximalExtension (productAtlas C S.atlas T.atlas) ∧
      HasFiberProductTangent S.atlas T.atlas D f g E.manifold.atlas ∧
      HasBoundaryDiffeomorphism S T U E Cₗ Cᵣ (m-1+n-p) (m+(n-1)-p)

/-- In product coordinates, the difference of the two full derivatives.
It is composed with the inverse product coordinate identification. -/
noncomputable def coordinateDifference {m n p : ℕ} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (C : ProductCoordinateFamily m n) (a : CornerChart m M) (b : CornerChart n N)
    (d : ModelChart p .euclidean P) (f : M → P) (g : N → P) (z : M × N) :
    Euclidean (m + n) →L[ℝ] Euclidean p :=
  ((ordinaryChartDerivative a d f z.1).comp (ContinuousLinearMap.fst ℝ _ _) -
    (ordinaryChartDerivative b d g z.2).comp (ContinuousLinearMap.snd ℝ _ _)).comp
    (C a.1 b.1).linearEquiv.symm.toContinuousLinearMap

/-- At each active ambient face, a right inverse with image tangent to the
whole stratum and a kernel representative pointing out of the selected face. -/
def outwardKernelLiftType : Prop :=
  ∀ {m n p : ℕ} {M N : Type u} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (S : CornerManifold m M) (T : CornerManifold n N)
    {D : Set (ModelChart p .euclidean P)} (f : M → P) (g : N → P),
    CornerOrdinaryContDiff ⊤ S.atlas D f → CornerOrdinaryContDiff ⊤ T.atlas D g →
    StratumwiseMatching S.atlas T.atlas D f g →
    ∀ (C : ProductCoordinateFamily m n)
      (z : fiberProduct f g) (a : CornerChart m M) (b : CornerChart n N),
      a ∈ S.atlas → z.val.1 ∈ a.2.source → b ∈ T.atlas → z.val.2 ∈ b.2.source →
      ProductLabels (C a.1 b.1) →
    ∀ d ∈ D, f z.val.1 ∈ d.source →
      let L := coordinateDifference C a b d f g z.val
      let x := (productChart C a b).2 z.val
      ∀ i : activeCoordinates x,
        ∃ (s : Euclidean p →ₗ[ℝ] Euclidean (m + n)) (v : Euclidean (m + n)),
          (∀ y, L (s y) = y ∧ s y ∈ modelLineality x) ∧ L v = 0 ∧ v i.val = -1


/-- A face of an embedded corner slice has an outward vector whose actual
inclusion derivative is also outward for the corresponding ambient face. -/
def sliceOutwardVectorType : Prop :=
  ∀ {n d : ℕ} {X : Type u} [TopologicalSpace X] {Z : Set X}
    {a : CornerChart n X} {b : CornerChart d Z}, IsCornerSlice Z a b →
    ∀ z ∈ b.2.source, ∀ i : activeCoordinates (b.2 z),
      ∃ j : activeCoordinates (a.2 z.val), j.val.val = i.val.val ∧
        ∃ v : Euclidean d, v i.val = -1 ∧
          cornerChartDerivative b a (Subtype.val : Z → X) z v j.val = -1

/-- The exact sequence in each actual product chart, with the inclusion
differential from the embedded fiber product structure. -/
def coordinateKernelExactType : Prop :=
  ∀ {m n p : ℕ} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (S : CornerManifold m M) (T : CornerManifold n N)
    {D : Set (ModelChart p .euclidean P)} (f : M → P) (g : N → P),
    CornerOrdinaryContDiff ⊤ S.atlas D f → CornerOrdinaryContDiff ⊤ T.atlas D g →
    StratumwiseMatching S.atlas T.atlas D f g →
    ∀ (C : ProductCoordinateFamily m n)
      (E : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas C S.atlas T.atlas))
        (fiberProduct f g) (m+n-p))
      (z : fiberProduct f g) (a : CornerChart m M) (b : CornerChart n N),
      a ∈ S.atlas → z.val.1 ∈ a.2.source → b ∈ T.atlas → z.val.2 ∈ b.2.source →
      ProductLabels (C a.1 b.1) →
    ∀ d ∈ D, f z.val.1 ∈ d.source →
    ∀ e ∈ E.manifold.atlas, z ∈ e.2.source →
      let c := productChart C a b
      let I := (cornerChartDerivative e c (Subtype.val : fiberProduct f g → M × N) z).toLinearMap
      let L := (coordinateDifference C a b d f g z.val).toLinearMap
      (m+n-p)+p = m+n ∧ Function.Injective I ∧ LinearMap.range I = LinearMap.ker L ∧
        (∀ y, ∃ v ∈ modelLineality (c.2 z.val), L v = y)

section Determinants

open _root_.SmoothManifolds.OrientationData (IsPositive)
open _root_.SmoothManifolds.BoundaryOrientationData (normalWedge castExterior)

/-- Send the kernel determinant into the middle term, then append the
determinant of the chosen target lift. -/
noncomputable def kernelFirstWedge {V K W : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup K] [Module ℝ K] [AddCommGroup W] [Module ℝ W]
    {k p : ℕ} (I : K →ₗ[ℝ] V) (s : W →ₗ[ℝ] V) :
    (⋀[ℝ]^k K) →ₗ[ℝ] (⋀[ℝ]^p W) →ₗ[ℝ] (⋀[ℝ]^(k+p) V) :=
  (exteriorPower.wedge ℝ V k p).compl₁₂ (exteriorPower.map k I) (exteriorPower.map p s)

/-- The exact-sequence orientation rule, tested on arbitrary positive
target determinants and on any linear section of the quotient. -/
def IsKernelFirstRay {V K W : Type u}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup K] [Module ℝ K]
    [AddCommGroup W] [Module ℝ W] {k p : ℕ}
    (I : K →ₗ[ℝ] V) (L : V →ₗ[ℝ] W)
    (r : Module.Ray ℝ (⋀[ℝ]^(k+p) V)) (t : Module.Ray ℝ (⋀[ℝ]^p W))
    (o : Module.Ray ℝ (⋀[ℝ]^k K)) : Prop :=
  ∀ (s : W →ₗ[ℝ] V), (∀ y, L (s y) = y) →
    ∀ (ξ : ⋀[ℝ]^k K) (η : ⋀[ℝ]^p W), IsPositive t η →
      (IsPositive o ξ ↔ IsPositive r (kernelFirstWedge I s ξ η))

def kernelFirstOrientationType : Prop :=
  ∀ {V K W : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup K] [Module ℝ K]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ K]
    [FiniteDimensional ℝ W] {k p : ℕ}, Module.finrank ℝ K = k → Module.finrank ℝ W = p →
    ∀ (I : K →ₗ[ℝ] V) (L : V →ₗ[ℝ] W), Function.Injective I →
      LinearMap.range I = LinearMap.ker L → Function.Surjective L →
    ∀ (r : Module.Ray ℝ (⋀[ℝ]^(k+p) V)) (t : Module.Ray ℝ (⋀[ℝ]^p W)),
      ∃! o : Module.Ray ℝ (⋀[ℝ]^k K), IsKernelFirstRay I L r t o

/-- The pointwise kernel-first orientation in a chart of the exact
fiber product. The ray of the middle term can in particular be the ordered
product ray transported from the factor charts. -/
def coordinateKernelOrientationType : Prop :=
  ∀ {m n p : ℕ} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (S : CornerManifold m M) (T : CornerManifold n N)
    {D : Set (ModelChart p .euclidean P)} (f : M → P) (g : N → P),
    CornerOrdinaryContDiff ⊤ S.atlas D f → CornerOrdinaryContDiff ⊤ T.atlas D g →
    StratumwiseMatching S.atlas T.atlas D f g →
    ∀ (C : ProductCoordinateFamily m n)
      (E : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas C S.atlas T.atlas))
        (fiberProduct f g) (m+n-p))
      (z : fiberProduct f g) (a : CornerChart m M) (b : CornerChart n N),
      a ∈ S.atlas → z.val.1 ∈ a.2.source → b ∈ T.atlas → z.val.2 ∈ b.2.source →
      ProductLabels (C a.1 b.1) →
    ∀ d ∈ D, f z.val.1 ∈ d.source →
    ∀ e ∈ E.manifold.atlas, z ∈ e.2.source →
      let c := productChart C a b
      let I := (cornerChartDerivative e c (Subtype.val : fiberProduct f g → M × N) z).toLinearMap
      let L := (coordinateDifference C a b d f g z.val).toLinearMap
      ∀ (r : Module.Ray ℝ (⋀[ℝ]^((m+n-p)+p) (Euclidean (m+n))))
        (t : Module.Ray ℝ (⋀[ℝ]^p (Euclidean p))),
        ∃! o : Module.Ray ℝ (⋀[ℝ]^(m+n-p) (Euclidean (m+n-p))),
          IsKernelFirstRay I L r t o

/-- On an actual common chart domain with fixed ambient and target rays, the
pointwise kernel-first orientation has locally constant chart sign. -/
def coordinateKernelOrientationLocallyConstantType : Prop :=
  ∀ {m n p : ℕ} {M : Type u} {N : Type v} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (S : CornerManifold m M) (T : CornerManifold n N)
    {D : Set (ModelChart p .euclidean P)} (f : M → P) (g : N → P),
    CornerOrdinaryContDiff ⊤ S.atlas D f → CornerOrdinaryContDiff ⊤ T.atlas D g →
    StratumwiseMatching S.atlas T.atlas D f g →
    ∀ (C : ProductCoordinateFamily m n)
      (E : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas C S.atlas T.atlas))
        (fiberProduct f g) (m+n-p))
      (a : CornerChart m M) (b : CornerChart n N),
      a ∈ S.atlas → b ∈ T.atlas → ProductLabels (C a.1 b.1) →
    ∀ d ∈ D, ∀ e ∈ E.manifold.atlas,
      let c := productChart C a b
      let X := {z : fiberProduct f g | z ∈ e.2.source ∧ z.val.1 ∈ a.2.source ∧
        z.val.2 ∈ b.2.source ∧ f z.val.1 ∈ d.source}
      ∀ (r : Module.Ray ℝ (⋀[ℝ]^((m+n-p)+p) (Euclidean (m+n))))
        (t : Module.Ray ℝ (⋀[ℝ]^p (Euclidean p))),
        ∃ o : X → Module.Ray ℝ (⋀[ℝ]^(m+n-p) (Euclidean (m+n-p))),
          (∀ z : X,
            let I := (cornerChartDerivative e c (Subtype.val : fiberProduct f g → M × N) z.val).toLinearMap
            let L := (coordinateDifference C a b d f g z.val.val).toLinearMap
            IsKernelFirstRay I L r t (o z)) ∧
          IsLocallyConstant (fun z => IsPositive (o z)
            (_root_.SmoothManifolds.CornerOrientationData.coordinateVolume (m+n-p)))

/-- Commuting the outward-first and kernel-first rules. The section is
taken in the ambient face and transported along its tangent inclusion. -/
def normalKernelWedgeType : Prop :=
  ∀ {V K W F B : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup K] [Module ℝ K]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup B] [Module ℝ B] {k p : ℕ}
    (I : K →ₗ[ℝ] V) (D : F →ₗ[ℝ] V) (J : B →ₗ[ℝ] K) (G : B →ₗ[ℝ] F)
    (s : W →ₗ[ℝ] F), I.comp J = D.comp G →
    ∀ (v : K) (η : ⋀[ℝ]^k B) (θ : ⋀[ℝ]^p W),
      castExterior (Nat.add_right_comm k p 1)
        (normalWedge D (I v) (kernelFirstWedge G s η θ)) =
      kernelFirstWedge I (D.comp s) (normalWedge J v η) θ


/-- For a face whose ambient outward-first comparison has sign ε, the
induced kernel orientation has the same comparison sign. -/
def kernelFirstFaceSignType : Prop :=
  ∀ {V K W F B : Type u} [AddCommGroup V] [Module ℝ V] [AddCommGroup K] [Module ℝ K]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup F] [Module ℝ F]
    [AddCommGroup B] [Module ℝ B] {k p : ℕ}
    (I : K →ₗ[ℝ] V) (D : F →ₗ[ℝ] V) (J : B →ₗ[ℝ] K) (G : B →ₗ[ℝ] F)
    (L : V →ₗ[ℝ] W) (s : W →ₗ[ℝ] F), I.comp J = D.comp G →
    (∀ y, L (D (s y)) = y) →
    ∀ (v : K) (ε : ℝ)
      (r : Module.Ray ℝ (⋀[ℝ]^((k+1)+p) V))
      (rF : Module.Ray ℝ (⋀[ℝ]^(k+p) F))
      (t : Module.Ray ℝ (⋀[ℝ]^p W))
      (q : Module.Ray ℝ (⋀[ℝ]^(k+1) K))
      (qB qF : Module.Ray ℝ (⋀[ℝ]^k B)),
    IsKernelFirstRay I L r t q →
    IsKernelFirstRay G (L.comp D) rF t qF →
    (∀ η, IsPositive qB η ↔ IsPositive q (normalWedge J v η)) →
    (∀ ζ, IsPositive rF (ε • ζ) ↔
      IsPositive r (castExterior (Nat.add_right_comm k p 1) (normalWedge D (I v) ζ))) →
    ∀ η, IsPositive qB η ↔ IsPositive qF (ε • η)

end Determinants

section OrientedManifolds

open _root_.SmoothManifolds.CornerOrientationData
  (CornerOrientation CoordinatePositive coordinateVolume faceSign)
open _root_.SmoothManifolds.OrientationData (SignedCharts signValue)
open _root_.SmoothManifolds.OrientationProductData (orderedWedge)
open _root_.SmoothManifolds.BoundaryOrientationData (castExterior)
open Specs.Geo06.CornerManifolds (CornerManifoldAt)
open Specs.Geo06.ResolvedCornerBoundary (faceSheet)

/-- View a maximal top-regularity corner structure as a smooth corner manifold. -/
def smoothCornerStructure {d : ℕ} {X : Type u} [TopologicalSpace X]
    (A : CornerManifoldAt ⊤ d X) : CornerManifold d X :=
  ⟨A.hausdorff, A.secondCountable, A.atlas, A.maximal⟩

/-- In the actual charts of the factors, the middle determinant has the
ordered factor orientation. The kernel inclusion is the derivative of the
two projections and the quotient is the derivative difference. -/
def IsKernelFirstChartOrientation {m n p q : ℕ} {M N : Type u} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    {S : CornerManifold m M} {T : CornerManifold n N}
    {P' : SmoothManifold p .euclidean P} {f : M → P} {g : N → P}
    {Q : CornerManifold q (fiberProduct f g)}
    (oS : CornerOrientation S) (oT : CornerOrientation T) (oP : SignedCharts P')
    (oQ : CornerOrientation Q) : Prop :=
  ∀ (z : fiberProduct f g) (e : CornerChart q (fiberProduct f g))
    (he : e ∈ Q.atlas) (hze : z ∈ e.2.source)
    (a : CornerChart m M) (ha : a ∈ S.atlas) (hza : z.val.1 ∈ a.2.source)
    (b : CornerChart n N) (hb : b ∈ T.atlas) (hzb : z.val.2 ∈ b.2.source)
    (d : ModelChart p .euclidean P) (hd : d ∈ P'.smoothStructure.val)
    (hzd : f z.val.1 ∈ d.source),
    ∃ hdim : q + p = m + n,
      let I := (cornerChartDerivative e a (fun x => x.val.1) z).toLinearMap.prod
        (cornerChartDerivative e b (fun x => x.val.2) z).toLinearMap
      let L := (ordinaryChartDerivative a d f z.val.1).toLinearMap.comp (LinearMap.fst ℝ _ _) -
        (ordinaryChartDerivative b d g z.val.2).toLinearMap.comp (LinearMap.snd ℝ _ _)
      ∀ (s : Euclidean p →ₗ[ℝ] (Euclidean m × Euclidean n)), (∀ y, L (s y) = y) →
        ∀ ξ : ⋀[ℝ]^q (Euclidean q),
          CoordinatePositive (oQ.sign e he ⟨z,hze⟩) ξ ↔
          ∃ t : ℝ, 0 < t ∧
            castExterior hdim (kernelFirstWedge I s ξ
              (signValue (oP.sign d hd ⟨f z.val.1,hzd⟩) • coordinateVolume p)) =
            t • orderedWedge m n _ _
              (signValue (oS.sign a ha ⟨z.val.1,hza⟩) • coordinateVolume m)
              (signValue (oT.sign b hb ⟨z.val.2,hzb⟩) • coordinateVolume n)

/-- The kernel-first rule defines a smooth orientation on the embedded fiber product. -/
def kernelFirstChartOrientationType : Prop :=
  ∀ {m n p : ℕ} {M N : Type u} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (S : CornerManifold m M) (T : CornerManifold n N) (R : SmoothManifold p .euclidean P)
    (oS : CornerOrientation S) (oT : CornerOrientation T) (oR : SignedCharts R)
    (f : M → P) (g : N → P),
    CornerOrdinaryContDiff ⊤ S.atlas R.smoothStructure.val f →
    CornerOrdinaryContDiff ⊤ T.atlas R.smoothStructure.val g →
    StratumwiseMatching S.atlas T.atlas R.smoothStructure.val f g →
    ∀ (C : ProductCoordinateFamily m n), (∀ a b, Nonempty (ProductLabels (C a b))) →
    ∀ (E : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas C S.atlas T.atlas))
      (fiberProduct f g) (m+n-p)),
    ∃ oQ : CornerOrientation (smoothCornerStructure E.manifold),
      IsKernelFirstChartOrientation oS oT oR oQ

/-- Outward-first in the canonical coordinate-deletion charts. The condition
is vacuous on the empty resolved boundary in dimension zero. -/
def IsOutwardFirstChartOrientation {d : ℕ} {X : Type u} [TopologicalSpace X]
    {S : CornerManifold d X}
    {B : CornerManifold (d-1) (ResolvedFaceSpace S.atlas)}
    (oS : CornerOrientation S) (oB : CornerOrientation B) : Prop :=
  ∀ (c : CornerChart d X) (hc : c ∈ S.atlas) (i : Fin d), i.val < c.1.val →
    ∀ (e : CornerChart (d-1) (ResolvedFaceSpace S.atlas)) (he : e ∈ B.atlas),
      e.1.val = c.1.val - 1 → e.2.source = faceSheet S.atlas c i univ →
      (∀ z ∈ e.2.source, (e.2 z).val = CornerProductOrientation.removeNormal i (c.2 z.1).val) →
      ∀ z (hz : z ∈ e.2.source) (hzc : z.1 ∈ c.2.source),
        signValue (oB.sign e he ⟨z,hz⟩) = faceSign (signValue (oS.sign c hc ⟨z.1,hzc⟩)) i

/-- The sign of the derivative in arbitrary source and target charts of a
sheet diffeomorphism. The dimension equality is pointwise so empty sheets
also permit the truncated dimension formula. -/
def HasSheetOrientationSign {a b : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {S : CornerManifold a X} {T : CornerManifold b Y}
    (oS : CornerOrientation S) (oT : CornerOrientation T) (h : X → Y) (ε : ℝ) : Prop :=
  ∀ (x : X) (c : CornerChart a X) (hc : c ∈ S.atlas) (hxc : x ∈ c.2.source)
    (d : CornerChart b Y) (hd : d ∈ T.atlas) (hxd : h x ∈ d.2.source),
    ∃ hdim : a = b, ∀ ξ : ⋀[ℝ]^a (Euclidean a),
      CoordinatePositive (oS.sign c hc ⟨x,hxc⟩) ξ ↔
        CoordinatePositive (oT.sign d hd ⟨h x,hxd⟩)
          (castExterior hdim (exteriorPower.map a (cornerChartDerivative c d h x).toLinearMap
            (ε • ξ)))

/-- The oriented comparison for the actual smooth identifications and
embedded structures of the three fiber products. -/
def orientedBoundaryDiffeomorphismType : Prop :=
  ∀ {m n p : ℕ} {M N : Type u} {P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    (S : CornerManifold m M) (T : CornerManifold n N) (P' : SmoothManifold p .euclidean P)
    (oS : CornerOrientation S) (oT : CornerOrientation T) (oP : SignedCharts P')
    (f : M → P) (g : N → P),
    CornerOrdinaryContDiff ⊤ S.atlas P'.smoothStructure.val f →
    CornerOrdinaryContDiff ⊤ T.atlas P'.smoothStructure.val g →
    StratumwiseMatching S.atlas T.atlas P'.smoothStructure.val f g →
    ∀ (C : ProductCoordinateFamily m n) (_hC : ∀ a b, Nonempty (ProductLabels (C a b)))
      (U : CornerManifold (m+n) (M × N)),
      productAtlas C S.atlas T.atlas ⊆ U.atlas →
    ∀ (E : EmbeddedCornerSubset ⊤ U.atlas (fiberProduct f g) (m+n-p))
      (S' : CornerManifold (m-1) (ResolvedFaceSpace S.atlas))
      (T' : CornerManifold (n-1) (ResolvedFaceSpace T.atlas)),
      S'.atlas = resolvedAtlas ⊤ S.atlas → T'.atlas = resolvedAtlas ⊤ T.atlas →
    ∀ (Cₗ : ProductCoordinateFamily (m-1) n) (Cᵣ : ProductCoordinateFamily m (n-1)),
      (∀ a b, Nonempty (ProductLabels (Cₗ a b))) →
      (∀ a b, Nonempty (ProductLabels (Cᵣ a b))) →
    let f' := f ∘ faceProjection S.atlas
    let g' := g ∘ faceProjection T.atlas
    ∀ (Eₗ : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas Cₗ S'.atlas T.atlas))
          (fiberProduct f' g) (m-1+n-p))
      (Eᵣ : EmbeddedCornerSubset ⊤ (cornerMaximalExtension (productAtlas Cᵣ S.atlas T'.atlas))
          (fiberProduct f g') (m+(n-1)-p))
      (J : (ResolvedFaceSpace S.atlas × N) ⊕ (M × ResolvedFaceSpace T.atlas) ≃ₜ
          ResolvedFaceSpace U.atlas)
      (H : (fiberProduct f' g ⊕ fiberProduct f g') ≃ₜ ResolvedFaceSpace E.manifold.atlas),
      CornerProductOrientation.IsProductBoundaryIdentification S T U J →
      (∀ z, IsRestrictedFace (H z) (J (Sum.map Subtype.val Subtype.val z))) →
      IsSmoothSheet Eₗ.manifold.atlas (resolvedAtlas ⊤ E.manifold.atlas) (fun x => H (.inl x)) →
      IsSmoothSheet Eᵣ.manifold.atlas (resolvedAtlas ⊤ E.manifold.atlas) (fun x => H (.inr x)) →
    ∃ (Q' : CornerManifold (m+n-p-1) (ResolvedFaceSpace E.manifold.atlas))
      (oQ : CornerOrientation (smoothCornerStructure E.manifold)) (oQ' : CornerOrientation Q')
      (oS' : CornerOrientation S') (oT' : CornerOrientation T')
      (oₗ : CornerOrientation (smoothCornerStructure Eₗ.manifold))
      (oᵣ : CornerOrientation (smoothCornerStructure Eᵣ.manifold)),
      Q'.atlas = resolvedAtlas ⊤ E.manifold.atlas ∧
      IsOutwardFirstChartOrientation oS oS' ∧ IsOutwardFirstChartOrientation oT oT' ∧
      IsOutwardFirstChartOrientation oQ oQ' ∧
      IsKernelFirstChartOrientation oS oT oP oQ ∧
      IsKernelFirstChartOrientation oS' oT oP oₗ ∧
      IsKernelFirstChartOrientation oS oT' oP oᵣ ∧
      HasSheetOrientationSign oₗ oQ' (fun x => H (.inl x)) 1 ∧
      HasSheetOrientationSign oᵣ oQ' (fun x => H (.inr x)) ((-1 : ℝ)^m)

end OrientedManifolds

end Specs.Geo06.CornerFiberProductBoundary
