import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.PrincipalGluing
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Bundles

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Core.AssociatedBundle

open Set Bundle
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.PrincipalGluing
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.LieBracketData

universe u w
variable {M N P G F : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace P] [TopologicalSpace G] [Group G]

/-- A finite dimensional representation with continuous evaluation. Using a
jointly continuous action gives the usual representation topology in finite dimension. -/
structure Representation (𝕜 : Type) (G F : Type u) [NontriviallyNormedField 𝕜]
    [Group G] [TopologicalSpace G] [NormedAddCommGroup F] [NormedSpace 𝕜 F] where
  linear : G →* (F ≃ₗ[𝕜] F)
  continuous_apply : Continuous (fun z : G × F => linear z.1 z.2)

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

def Representation.action (R : Representation 𝕜 G F) : ContinuousRepresentation G F :=
  { rep := {
      toFun := fun g => (R.linear g).toEquiv
      map_one' := by ext v; change R.linear 1 v = v; rw [map_one]; rfl
      map_mul' := by
        intro g h
        ext v
        change R.linear (g * h) v = R.linear g (R.linear h v)
        rw [map_mul, LinearEquiv.mul_apply] }
    continuous_apply := R.continuous_apply }

variable (B : PrincipalBundle G M P) (R : Representation 𝕜 G F)

abbrev Total := AssociatedTotal B R.action.rep
abbrev proj : Total B R → M := associatedProj B R.action.rep
abbrev mk (p : P) (v : F) : Total B R := associatedMk B R.action.rep p v

abbrev ChartIndex := {c // c ∈ B.charts}

def chartPoint (i : ChartIndex B) (x : i.val.baseSet) (v : F) : Total B R :=
  mk B R (i.val.section x) v

/-- A vector bundle realization of the original quotient. The identification
sends inverse linear chart coordinates to the classes of local section representatives. -/
structure VectorRealization where
  Fiber : M → Type u
  addCommGroup : ∀ x, AddCommGroup (Fiber x)
  module : ∀ x, @Module 𝕜 (Fiber x) _ (addCommGroup x).toAddCommMonoid
  topology : TopologicalSpace (TotalSpace F Fiber)
  fiberTopology : ∀ x, TopologicalSpace (Fiber x)
  fiberBundle :
    letI := topology
    letI := fiberTopology
    FiberBundle F Fiber
  vectorBundle :
    letI := topology
    letI := fiberTopology
    letI := addCommGroup
    letI := module
    letI := fiberBundle
    VectorBundle 𝕜 F Fiber
  toQuotient : @Homeomorph (TotalSpace F Fiber) (Total B R) topology inferInstance
  over_base : ∀ p, proj B R (toQuotient p) = p.proj
  chart :
    letI := topology
    ChartIndex B → Trivialization F (TotalSpace.proj (F := F) (E := Fiber))
  chart_domain : ∀ i, (chart i).baseSet = i.val.baseSet
  chart_linear :
    letI := topology
    letI := addCommGroup
    letI := module
    ∀ i, (chart i).IsLinear 𝕜
  chart_rep :
    letI := topology
    letI := addCommGroup
    ∀ i (x : i.val.baseSet) v,
      toQuotient ⟨x.val, (chart i).symm x.val v⟩ = chartPoint B R i x v

def vectorBundleType : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {M P G F : Type u} [TopologicalSpace M]
    [TopologicalSpace P] [TopologicalSpace G] [Group G] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (B : PrincipalBundle G M P) (R : Representation 𝕜 G F), Nonempty (VectorRealization B R)

/-- The transition from the i-frame to the j-frame is the image of g_ji. -/
def transitionType : Prop :=
  ∀ {𝕜 : Type} [NontriviallyNormedField 𝕜] {M P G F : Type u} [TopologicalSpace M]
    [TopologicalSpace P] [TopologicalSpace G] [Group G] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] (B : PrincipalBundle G M P) (R : Representation 𝕜 G F)
    (i j : ChartIndex B) (x : M) (hi : x ∈ i.val.baseSet) (hj : x ∈ j.val.baseSet) (v : F),
    chartPoint B R i ⟨x, hi⟩ v =
      chartPoint B R j ⟨x, hj⟩ (R.linear (j.val.transition i.val ⟨x, hj, hi⟩) v)

abbrev PullbackQuotient (f : N → M) :=
  {z : N × Total B R // f z.1 = proj B R z.2}

def pullbackType : Prop :=
  ∀ {𝕜 : Type} [NontriviallyNormedField 𝕜] {M N P G F : Type u} [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace P] [TopologicalSpace G] [Group G]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (B : PrincipalBundle G M P)
    (R : Representation 𝕜 G F) (f : N → M) (hf : Continuous f),
    ∃ e : Total (pullback B f hf) R ≃ₜ PullbackQuotient B R f,
      ∀ (p : PullbackTotal B f) v,
        (e (mk (pullback B f hf) R p v)).val = (p.val.1, mk B R p.val.2 v)

abbrev FiberPairs := {z : Total B R × Total B R // proj B R z.1 = proj B R z.2}

/-- A general descent statement, specializing to bilinear and Hermitian pairings.
In every linear trivialization the descended pairing has the original formula. -/
def pairingType : Prop :=
  ∀ {𝕜 : Type} [NontriviallyNormedField 𝕜] {M P G F : Type u} {W : Type w} [TopologicalSpace M]
    [TopologicalSpace P] [TopologicalSpace G] [Group G] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [TopologicalSpace W] (B : PrincipalBundle G M P)
    (R : Representation 𝕜 G F) (b : F → F → W),
    Continuous (fun v : F × F => b v.1 v.2) →
    (∀ g v w, b (R.linear g v) (R.linear g w) = b v w) →
    ∃ β : FiberPairs B R → W, Continuous β ∧
      ∀ p v w, β ⟨(mk B R p v, mk B R p w), rfl⟩ = b v w

/-- Coordinate-compatible realization by the intrinsic smooth real bundle.
The same representatives determine its fiber structure and the quotient topology. -/
structure SmoothRealization {n r : ℕ} {a : ModelKind} (S : SmoothManifold n a M)
    [NormedSpace ℝ F] (e : F ≃L[ℝ] Euclidean r) where
  Fiber : M → Type
  addCommGroup : ∀ x, AddCommGroup (Fiber x)
  module : ∀ x, @Module ℝ (Fiber x) _ (addCommGroup x).toAddCommMonoid
  topology : TopologicalSpace (TotalSpace (Euclidean r) Fiber)
  bundle : @SmoothVectorBundle n a M _ S r (ChartIndex B) Fiber addCommGroup module topology
  toQuotient : @Homeomorph (TotalSpace (Euclidean r) Fiber) (Total B R) topology inferInstance
  over_base : ∀ p, proj B R (toQuotient p) = p.proj
  chart_domain : ∀ i, bundle.baseSet i = i.val.baseSet
  chart_rep :
    letI := topology
    letI := addCommGroup
    ∀ i (x : i.val.baseSet) v,
      toQuotient ⟨x.val, (bundle.trivialization i).symm x.val (e v)⟩ =
        chartPoint B R i x v

/-- The identity chart on the Euclidean model specifies the standard atlas. -/
def StandardModel {r : ℕ} (T : SmoothManifold r .euclidean (Euclidean r)) : Prop :=
  fiberChart r ∈ T.smoothStructure.val

/-- Smoothness of the action in real linear model coordinates. This uses the
actual joint action after a change of linear coordinates on the representation. -/
def SmoothAction {d r : ℕ} (L : SmoothManifold d .euclidean G)
    (T : SmoothManifold r .euclidean (Euclidean r))
    [NormedSpace ℝ F] (e : F ≃L[ℝ] Euclidean r) (R : Representation 𝕜 G F) : Prop :=
  ∃ C : ProductCoordinates d .euclidean r .euclidean .euclidean,
    ∃ Z : SmoothManifold (d+r) .euclidean (G × Euclidean r),
      Z.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (productAtlas C L.smoothStructure.val T.smoothStructure.val) ∧
      IsSmoothMap Z T (fun z => e (R.linear z.1 (e.symm z.2)))

def smoothRealType : Prop :=
  ∀ {M P G F : Type u} [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G]
    [Group G] [NormedAddCommGroup F] [NormedSpace ℝ F] {n d r : ℕ} {a : ModelKind}
    {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    (D : SmoothPrincipalBundle S L H P) (R : Representation ℝ G F)
    (e : F ≃L[ℝ] Euclidean r) (T : SmoothManifold r .euclidean (Euclidean r)),
    StandardModel T → SmoothAction L T e R →
      Nonempty (SmoothRealization D.toPrincipalBundle R S e)

def SmoothRealization.chartPair {n r : ℕ} {a : ModelKind} {S : SmoothManifold n a M}
    [NormedSpace ℝ F] {e : F ≃L[ℝ] Euclidean r} (A : SmoothRealization B R S e)
    (i : ChartIndex B) (x : M) (v w : Euclidean r) : FiberPairs B R := by
  letI := A.addCommGroup
  letI := A.module
  letI := A.topology
  let q (z : Euclidean r) := A.toQuotient ⟨x, (A.bundle.trivialization i).symm x z⟩
  have hp (z : Euclidean r) : proj B R (q z) = x :=
    A.over_base ⟨x, (A.bundle.trivialization i).symm x z⟩
  exact ⟨(q v, q w), (hp v).trans (hp w).symm⟩

/-- The coefficients of an invariant pairing in the actual smooth atlas are
constant. This gives smoothness for the descended bilinear or Hermitian form. -/
def smoothPairingType : Prop :=
  ∀ {𝕜 : Type} [NontriviallyNormedField 𝕜] {M P G F : Type u} {W : Type w}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {n r : ℕ} {a : ModelKind}
    {S : SmoothManifold n a M} (B : PrincipalBundle G M P)
    (R : Representation 𝕜 G F) {e : F ≃L[ℝ] Euclidean r}
    (A : SmoothRealization B R S e) (b : F → F → W),
    Continuous (fun v : F × F => b v.1 v.2) →
    (∀ g v w, b (R.linear g v) (R.linear g w) = b v w) →
    ∃ β : FiberPairs B R → W, Continuous β ∧
      (∀ p v w, β ⟨(mk B R p v, mk B R p w), rfl⟩ = b v w) ∧
      letI := A.addCommGroup
      letI := A.module
      letI := A.topology
      ∀ i v w, SmoothOnBase S (fun x => β (A.chartPair B R i x v w)) (A.bundle.baseSet i)

/-- Fiberwise real bilinearity of the smooth descended pairing, including the
underlying real bilinear form of a Hermitian pairing. -/
def smoothBilinearPairingType : Prop :=
  ∀ {𝕜 : Type} [NontriviallyNormedField 𝕜] {M P G F : Type u} {W : Type w}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {n r : ℕ} {a : ModelKind}
    {S : SmoothManifold n a M} (B : PrincipalBundle G M P)
    (R : Representation 𝕜 G F) {e : F ≃L[ℝ] Euclidean r}
    (A : SmoothRealization B R S e) (b : F →ₗ[ℝ] F →ₗ[ℝ] W),
    Continuous (fun v : F × F => b v.1 v.2) →
    (∀ g v w, b (R.linear g v) (R.linear g w) = b v w) →
    letI := A.addCommGroup
    letI := A.module
    letI := A.topology
    ∃ β : (x : M) → A.Fiber x →ₗ[ℝ] A.Fiber x →ₗ[ℝ] W,
      (∀ i (x : i.val.baseSet) v w,
        β x.val ((A.bundle.trivialization i).symm x.val (e v))
          ((A.bundle.trivialization i).symm x.val (e w)) = b v w) ∧
      ∀ i v w, SmoothOnBase S (fun x =>
        β x ((A.bundle.trivialization i).symm x v)
          ((A.bundle.trivialization i).symm x w)) (A.bundle.baseSet i)

def standardModelType : Prop :=
  ∀ r : ℕ, ∃ T : SmoothManifold r .euclidean (Euclidean r), StandardModel T

def realCoordinatesType : Prop :=
  ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
    Nonempty (F ≃L[ℝ] Euclidean (Module.finrank ℝ F))

open _root_.Geo0702.BundleData (ComplexStructure modelI)

def complexCoordinatesType : Prop :=
  ∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F],
    ∃ e : F ≃L[ℝ] Euclidean (Module.finrank ℂ F + Module.finrank ℂ F),
      ∀ v, e (Complex.I • v) = modelI (Module.finrank ℂ F) (e v)

def smoothComplexType : Prop :=
  ∀ {M P G F : Type u} [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G]
    [Group G] [NormedAddCommGroup F] [NormedSpace ℂ F] {n d k : ℕ} {a : ModelKind}
    {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    (D : SmoothPrincipalBundle S L H P) (R : Representation ℂ G F)
    (e : F ≃L[ℝ] Euclidean (k+k)) (T : SmoothManifold (k+k) .euclidean (Euclidean (k+k))),
    (∀ v, e (Complex.I • v) = modelI k (e v)) →
    StandardModel T → SmoothAction L T e R →
    ∃ A : SmoothRealization D.toPrincipalBundle R S e,
      letI := A.addCommGroup
      letI := A.module
      letI := A.topology
      Nonempty (ComplexStructure A.bundle)

end Specs.Geo0702.Core.AssociatedBundle
