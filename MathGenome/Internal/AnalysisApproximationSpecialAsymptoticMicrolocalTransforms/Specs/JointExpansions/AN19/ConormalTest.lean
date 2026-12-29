import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SupportPair
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ComplexForms

noncomputable section
open CategoryTheory TopologicalSpace Opposite Filter
open scoped Manifold ContDiff Topology
universe u
namespace JointExpansions.AN19.ConormalSpec
open SheafSpec MicroSpec

variable {X : TopCat.{u}}

/-- Sections on W inside U are locally constant functions on W ∩ Y.
With U = ⊤ this describes the direct image from the closed subset. -/
def constantOn (F : VectorSheaf X) (Y : Set X) (U : Opens X)
    (V : Type u) [AddCommGroup V] [Module ℂ V] : Prop :=
  ∃ val : ∀ (W : Opens X), W ≤ U →
      ↥(F.obj.obj (op W)) →ₗ[ℂ] (↥((W : Set X) ∩ Y) → V),
    (∀ W h, Function.Injective (val W h)) ∧
    (∀ W h f, f ∈ Set.range (val W h) ↔ IsLocallyConstant f) ∧
    ∀ (W D : Opens X) (h : W ≤ U) (i : D ≤ W) (a : ↥(F.obj.obj (op W)))
      (x : ↥((D : Set X) ∩ Y)),
      val D (i.trans h) (F.obj.map (homOfLE i).op a) x =
        val W h a ⟨x.val,i x.property.1,x.property.2⟩

def locallyConstant (F : VectorSheaf X) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V), constantOn F Set.univ U V

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]

def smoothSubset (Y : Set X) : Prop :=
  ∀ x ∈ Y, ∃ e : OpenPartialHomeomorph X E,
    e ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ X ∧ x ∈ e.source ∧
    ∃ P : Submodule ℝ E, ∀ z ∈ e.source, z ∈ Y ↔ e z - e x ∈ P

/-- Real conormal in the ideal description, by differentials of germs
vanishing on the submanifold. -/
def conormal (Y : Set X) : Set (Cotangent E X) :=
  {p | p.proj ∈ Y ∧ ∃ f : X → ℝ, ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ f p.proj ∧
    (∀ᶠ z in 𝓝 p.proj, z ∈ Y → f z = 0) ∧
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) f p.proj = p.snd}

def localSystemSS : Prop :=
  ∀ (X : TopCat.{u}) [EnoughInjectives (VectorSheaf X)]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] (F : VectorSheaf X),
    locallyConstant F →
    sheafMicrosupport E F = {p | p.proj ∈ vectorSupport F ∧ p.snd = 0}

def closedSS : Prop :=
  ∀ (X : TopCat.{u}) [EnoughInjectives (VectorSheaf X)]
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] (Y : Set X), IsClosed Y →
    smoothSubset E Y → ∀ F : VectorSheaf X,
    constantOn F Y ⊤ (ULift.{u} ℂ) → sheafMicrosupport E F = conormal E Y

end JointExpansions.AN19.ConormalSpec
