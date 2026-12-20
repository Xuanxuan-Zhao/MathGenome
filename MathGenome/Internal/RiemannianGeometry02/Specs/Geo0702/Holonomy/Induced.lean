import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.AssociatedBundle
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.ConnectionGluing
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.PrincipalDifferential

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Holonomy.Induced

open _root_.SmoothManifolds (ModelKind differential manifoldContDiff_comp)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.LieBracketData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.FrameData
  _root_.SmoothManifolds.SectionExtensionData
open _root_.Specs.Geo0702.Core.Principal _root_.Specs.Geo0702.Core.AssociatedBundle
open _root_.Specs.Geo0702.Holonomy.PrincipalDifferential
open _root_.P202.ConnectionData _root_.Geo0702.BundleData

universe u
variable {n d r : ℕ} {a : ModelKind} {M P G F : Type u}
  [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
  {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
  {𝕜 : Type} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {D : SmoothPrincipalBundle S L H P} {R : Representation 𝕜 G F}
  {e : F ≃L[ℝ] Euclidean r}

/-- The differential uses real coordinates, also for a complex representation.
The agreement condition identifies it with the very action defining the quotient. -/
def Represents (R : Representation 𝕜 G F) 
    (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)) : Prop :=
  ∀ g v, (ρ.hom g : Module.End ℝ F) v = R.linear g v

/-- The element represented by a principal point and a model vector. -/
def representative (A : SmoothRealization D.toPrincipalBundle R S e) (p : P)
    (v : F) : A.Fiber (D.proj p) :=
  letI := A.topology
  let z := A.toQuotient.symm (mk D.toPrincipalBundle R p v)
  have hz : z.proj = D.proj p := by
    have h := A.over_base z
    dsimp only [z] at h
    rw [Homeomorph.apply_symm_apply] at h
    exact h.symm
  hz ▸ z.snd

/-- The coefficient of the induced connection in a frame defined by a lift. -/
def coefficient {m : ℕ} {b : ModelKind} {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold m b N} (ω : PrincipalConnection D)
    (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F))
    (σ : N → P) (hσ : IsSmoothMap T D.totalManifold σ) (x : N)
    (w : TangentSpace T x) : Module.End ℝ F :=
  representationDifferential ρ (principalOneForm D ω.form (σ x)
    (differential T D.totalManifold σ hσ x w))

/-- A section over an arbitrary open domain, equipped with its frame of
associated-bundle representatives. The column convention is d + A. -/
def LocalExpression (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    Connection A.bundle → Prop := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  exact fun C => ∀ (U : Set M) (hU : IsOpen U) (σ : U → P)
    (hσ : IsSmoothMap (openManifold S U hU) D.totalManifold σ)
    (hσp : ∀ x : U, D.proj (σ x) = x.val)
    (hι : IsSmoothMap (openManifold S U hU) S (Subtype.val : U → M))
    (b : LocalFrame A.bundle U hU)
    (_ : ∀ x j, b.section_ j x =
      (hσp x ▸ representative A (σ x) (e.symm ((Pi.basisFun ℝ (Fin r)) j))))
    (x : U) (w : TangentSpace (openManifold S U hU) x) (v : Euclidean r),
    (connectionMatrix C b x (differential _ S Subtype.val hι x w)).mulVec v =
      e (coefficient ω ρ σ hσ x w (e.symm v))

/-- In the moving frame `[σ(x),v]`, constant coefficients have derivative
`dρ(ω(dσ(w)))v`. The formula uses the canonical pullback connection, so it
applies equally to sections, curves, and parameter families. -/
def MovingFrameExpression (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)) :
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    Connection A.bundle → Prop := by
  letI := A.topology
  letI := A.addCommGroup
  letI := A.module
  exact fun C => ∀ {m : ℕ} {b : ModelKind} {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold m b N} (σ : N → P) (hσ : IsSmoothMap T D.totalManifold σ)
    (hπσ : IsSmoothMap T S (D.proj ∘ σ))
    (Q : PullbackBundle A.bundle T (D.proj ∘ σ)),
    letI := Q.space.topology
    ∀ (C' : Connection Q.space.bundle),
      P202.PullbackData.IsPullback A.bundle C (D.proj ∘ σ) hπσ Q C' →
      ∀ v : F, SmoothSection Q.space.bundle (fun x => representative A (σ x) v) ∧
        ∀ x (w : TangentSpace T x),
          pointDerivative C' (fun y => representative A (σ y) v) x w =
            representative A (σ x) (coefficient ω ρ σ hσ x w v)

def existsUniqueType : Prop :=
  ∀ {n d r : ℕ} {a : ModelKind} {M P G F : Type u}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
    {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    {𝕜 : Type} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : SmoothPrincipalBundle S L H P} {R : Representation 𝕜 G F}
    {e : F ≃L[ℝ] Euclidean r} (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)),
    Represents R ρ →
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∃! C : Connection A.bundle, LocalExpression A ω ρ C ∧ MovingFrameExpression A ω ρ C

/-- A horizontal lift gives parallel sections with every constant model vector. -/
def horizontalType : Prop :=
  ∀ {n d r m : ℕ} {a b : ModelKind} {M P G F N : Type u}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G] [TopologicalSpace N]
    {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    {T : SmoothManifold m b N} {𝕜 : Type} [RCLike 𝕜] [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {D : SmoothPrincipalBundle S L H P}
    {R : Representation 𝕜 G F} {e : F ≃L[ℝ] Euclidean r}
    (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)),
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ (C : Connection A.bundle), MovingFrameExpression A ω ρ C →
    ∀ (σ : N → P) (hσ : IsSmoothMap T D.totalManifold σ)
      (hπσ : IsSmoothMap T S (D.proj ∘ σ))
      (_ : ∀ x w, differential T D.totalManifold σ hσ x w ∈ horizontalSpace D ω (σ x))
      (Q : PullbackBundle A.bundle T (D.proj ∘ σ)),
      letI := Q.space.topology
      ∀ (C' : Connection Q.space.bundle),
        P202.PullbackData.IsPullback A.bundle C (D.proj ∘ σ) hπσ Q C' →
        ∀ v : F, ∃ s : Section Q.space.bundle,
          (∀ x, s.val x = representative A (σ x) v) ∧ IsParallelSection C' s

/-- Compatibility with a metric obtained by descending a preserved inner
product on the representation space. -/
def metricType : Prop :=
  ∀ {n d r : ℕ} {a : ModelKind} {M P G F : Type u}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
    {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {D : SmoothPrincipalBundle S L H P} {R : Representation ℝ G F}
    {e : F ≃L[ℝ] Euclidean r} (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D) (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)),
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ (C : Connection A.bundle) (b : LinearMap.BilinForm ℝ F) (g : EuclideanMetric A.bundle),
    Represents R ρ → LocalExpression A ω ρ C →
    (∀ h v w, b (R.linear h v) (R.linear h w) = b v w) →
    (∀ p v w, g.form (D.proj p) (representative A p v) (representative A p w) = b v w) →
    IsMetricCompatible C g.form

/-- The complex case keeps the fiber complex structure and the Hermitian
pairing descending from the complex representation. -/
def hermitianType : Prop :=
  ∀ {n d k : ℕ} {a : ModelKind} {M P G F : Type u}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace G] [Group G]
    {S : SmoothManifold n a M} {L : SmoothManifold d .euclidean G} {H : LieGroupStructure L}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] [FiniteDimensional ℝ F]
    {D : SmoothPrincipalBundle S L H P} {R : Representation ℂ G F}
    {e : F ≃L[ℝ] Euclidean (k+k)} (A : SmoothRealization D.toPrincipalBundle R S e)
    (ω : PrincipalConnection D)
    (ρ : SmoothAlgebraRepresentation L (Module.End ℝ F)),
    letI := A.topology
    letI := A.addCommGroup
    letI := A.module
    ∀ (C : Connection A.bundle) (b : F →ₗ[ℝ] F →ₗ[ℝ] ℂ)
    (J : ComplexStructure A.bundle) (g : HermitianMetric J),
    Represents R ρ → LocalExpression A ω ρ C →
    (∀ h v w, b (R.linear h v) (R.linear h w) = b v w) →
    (∀ p v, J.mulI (D.proj p) (representative A p v) = representative A p (Complex.I • v)) →
    (∀ p v w, g.form (D.proj p) (representative A p v) (representative A p w) = b v w) →
    IsHermitianConnection J g C

end Specs.Geo0702.Holonomy.Induced
