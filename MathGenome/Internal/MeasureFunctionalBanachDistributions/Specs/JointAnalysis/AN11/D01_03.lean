import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.SectionGlue

noncomputable section
open TopologicalSpace MeasureTheory
open scoped ContDiff Distributions Matrix
namespace JointAnalysis.AN11.D01_03Spec
open ManifoldTestsSpec FrameChangeSpec SectionGlueSpec
universe u

def Coordinates : Prop :=
  Cocycle ∧ CoordinateChange ∧ Extension ∧ Representation.{u} ∧ Duality.{u} ∧
  Regular ∧ RegularAction ∧ BundleGlue.{u}

variable {A : Atlas} {R S : Type} [Fintype R] [Fintype S]

def Morphism (B : Transitions A R) (C : Transitions A S)
    (m : A.I → A.M → Matrix S R ℂ) : Prop :=
  (∀ i j p, p ∈ (A.chart i).source → p ∈ (A.chart j).source →
    m j p * B i j p = C i j p * m i p) ∧
  ∀ i p, p ∈ (A.chart i).source → ∀ s r,
    ContDiffAt ℝ ∞ (fun x => m i ((A.chart i).symm x) s r) (A.chart i p)

def TransposeAction : Prop :=
  ∀ {A : Atlas} {R S : Type} [Fintype R] [Fintype S] [DecidableEq R] [DecidableEq S]
    (B : Transitions A R) (C : Transitions A S), IsBundle B → IsBundle C →
    ∀ m, Morphism B C m →
    ∃ L : tests (dualDensity C) →L[ℂ] tests (dualDensity B),
      (∀ f i p, (L f).val i p = (m i p)ᵀ.mulVec (f.val i p)) ∧
      ∀ (E : Type u) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
        (T : Distribution B E), ∃ U : Distribution C E, ∀ f, U f = T (L f)

def Volume : Prop :=
  ∀ (A : Atlas) (v : A.I → A.M → ℝ),
    (∀ i p, p ∈ (A.chart i).source → 0 < v i p) →
    (∀ i p, p ∈ (A.chart i).source →
      ContDiffAt ℝ ∞ (v i ∘ (A.chart i).symm) (A.chart i p)) →
    (∀ i j p, p ∈ (A.chart i).source → p ∈ (A.chart j).source →
      (v j p : ℂ) = jac A j i p * v i p) →
    IsBundle (density A) ∧
    ∃ L : tests (dualDensity (density A)) ≃L[ℂ] tests (dualDensity (trivial A)),
      (∀ f i p, (L f).val i p = (v i p : ℂ) • f.val i p) ∧
      (∀ f i p, (L.symm f).val i p = (v i p : ℂ)⁻¹ • f.val i p) ∧
      ∀ (E : Type u) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E],
        ∃ e : Distribution (trivial A) E ≃ Distribution (density A) E,
          (∀ T f, e T f = T (L f)) ∧ (∀ T f, e.symm T f = T (L.symm f))

/-- Present both manifolds in the same coordinate model, e.g. ℝ^d. -/
structure Charts (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  M : Type
  [top : TopologicalSpace M]
  [haus : T2Space M]
  [countable : SecondCountableTopology M]
  I : Type
  chart : I → OpenPartialHomeomorph M X
  cover : ∀ p, ∃ i, p ∈ (chart i).source
  smooth : ∀ i j p, p ∈ (chart i).source → p ∈ (chart j).source →
    ContDiffAt ℝ ∞ ((chart j) ∘ (chart i).symm) (chart i p)

attribute [instance] Charts.top Charts.haus Charts.countable
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {B C D : Charts X}

abbrev atlas (B : Charts X) : Atlas where
  M := B.M
  X := X
  I := B.I
  chart := B.chart
  cover := B.cover
  smooth := B.smooth

abbrev Dens (B : Charts X) := tests (dualDensity (trivial (atlas B)))
instance (priority := high) densTopology (B : Charts X) : TopologicalSpace (Dens B) :=
  testTopology (dualDensity (trivial (atlas B)))

def coord (F : B.M ≃ₜ C.M) (i : B.I) (j : C.I) :=
  ((B.chart i).symm.transHomeomorph F).trans (C.chart j)

def Smooth (F : B.M ≃ₜ C.M) : Prop :=
  ∀ i j p, p ∈ (B.chart i).source → F p ∈ (C.chart j).source →
    ContDiffAt ℝ ∞ (coord F i j) (B.chart i p)

def J (F : B.M ≃ₜ C.M) (i : B.I) (j : C.I) (p : B.M) : ℂ :=
  ↑|LinearMap.det (fderiv ℝ (coord F i j) (B.chart i p)).toLinearMap|

/-- F denotes the inverse of the map along which distributions pull back. -/
def PullDensity (F : B.M ≃ₜ C.M) (L : Dens C →L[ℂ] Dens B) : Prop :=
  ∀ f i j p, p ∈ (B.chart i).source → F p ∈ (C.chart j).source →
    (L f).val i p = J F i j p • f.val j (F p)

def Pullback : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (B C D : Charts X) (F : B.M ≃ₜ C.M), Smooth F → Smooth F.symm →
    (∃! L, PullDensity F L) ∧
    (∀ L, PullDensity F L →
      ∀ (G : C.M ≃ₜ D.M), Smooth G → Smooth G.symm →
      ∀ N, PullDensity G N → Smooth (F.trans G) ∧ Smooth (F.trans G).symm ∧
        PullDensity (F.trans G) (L.comp N) ∧
        ∀ P, PullDensity (F.trans G) P →
          ∀ (E : Type u) [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
          (T : Distribution (trivial (atlas B)) E), T.comp P = (T.comp L).comp N) ∧
    PullDensity (Homeomorph.refl B.M) (ContinuousLinearMap.id ℂ (Dens B))

/-- Local regular action on a chart, using zero extension of the integrand. -/
def Acts [MeasurableSpace X] (μ : Measure X) (u : B.M → ℂ)
    (T : Dens B →L[ℂ] ℂ) : Prop :=
  ∀ i (f : Dens B), (∀ p, p ∉ (B.chart i).source → ∀ k, f.val k p = 0) →
    T f = ∫ x in (B.chart i).target,
      f.val i ((B.chart i).symm x) () * u ((B.chart i).symm x) ∂μ

def Composition : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [Measure.IsAddHaarMeasure μ]
    (B C : Charts X) (F : B.M ≃ₜ C.M), Smooth F → Smooth F.symm →
    ∀ L, PullDensity F L → ∀ u T, Acts μ (B := B) u T →
    ∀ i j (f : Dens C),
      (∀ q, q ∉ (C.chart j).source → ∀ k, f.val k q = 0) →
      (∀ p, p ∉ (B.chart i).source → ∀ k, f.val k (F p) = 0) →
      (T.comp L) f = ∫ y in (C.chart j).target,
        f.val j ((C.chart j).symm y) () * (u ∘ F.symm) ((C.chart j).symm y) ∂μ

end JointAnalysis.AN11.D01_03Spec
