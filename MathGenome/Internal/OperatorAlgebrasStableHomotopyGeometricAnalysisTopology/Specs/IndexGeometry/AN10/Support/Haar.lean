import MathGenome.Internal.RealAnalysis.D11.Ch21.HaarExistence
import MathGenome.Internal.RealAnalysis.D11.Ch21.HaarPositiveOpen
import MathGenome.Internal.RealAnalysis.D11.Ch21.HaarTranslationIntegral
import MathGenome.Internal.RealAnalysis.D11.Ch21.ModularFunction
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.CompactlySupported

noncomputable section
namespace IndexGeometry.AN10.Haar.Spec
open MeasureTheory D11.Ch21
open scoped ENNReal
universe u v

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type u} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩

def LeftHaarType := ∀ {G : Type u} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G], Measure G → Prop
abbrev LeftHaar : LeftHaarType.{u} := isLeftHaarMeasure

def deltaType := ∀ {G : Type u} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G], Measure G → G → ℝ
abbrev delta : deltaType.{u} := ModularFunction.modularFunction

def CcType := ∀ (G : Type u) [TopologicalSpace G], Type u
abbrev Cc : CcType.{u} := fun G _ => CompactlySupportedContinuousMap G ℂ

def ScalarLpType := ∀ {G : Type u} [TopologicalSpace G], Measure G → ℝ≥0∞ → Type u
abbrev ScalarLp : ScalarLpType.{u} := fun μ p => Lp ℂ p μ

def leftTranslationType := ∀ {G : Type u} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (μ : Measure G), LeftHaar μ → ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)],
    G → ScalarLp μ p →ₗᵢ[ℂ] ScalarLp μ p
abbrev leftTranslation : leftTranslationType.{u} :=
  fun μ hμ _ _ t =>
    Lp.compMeasurePreservingₗᵢ ℂ (fun x => t⁻¹ * x)
      ⟨(continuous_const_mul _).measurable,
        HaarTranslationIntegral.map_left_translation_eq_self μ hμ _⟩

def rightTranslationType := ∀ {G : Type u} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (μ : Measure G), LeftHaar μ → G → ScalarLp μ 1 → ScalarLp μ 1
def rightTranslation : rightTranslationType.{u} :=
  fun μ hμ t f => by
    have hm : Integrable (⇑f) (μ.map (fun x => x * t⁻¹)) := by
      change Integrable _ (ModularFunction.rightTranslatedMeasure μ t)
      rw [((ModularFunction.factor_iff_measure_eq μ t _).mp
        (ModularFunction.modularFunction_spec μ hμ t)).2]
      exact (memLp_one_iff_integrable.mp (Lp.memLp f)).smul_measure ENNReal.ofReal_ne_top
    have hi := hm.comp_measurable (continuous_id.mul_const t⁻¹).measurable
    exact (memLp_one_iff_integrable.mpr (hi.smul (delta μ t)⁻¹)).toLp _

def UnitaryRepType := ∀ (G : Type u) [Group G] (H : Type v)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H], Type (max u v)
abbrev UnitaryRep : UnitaryRepType.{u,v} :=
  fun G _ H _ _ _ => G →* (H ≃ₗᵢ[ℂ] H)

def StronglyContinuousType := ∀ {G : Type u} [Group G] [TopologicalSpace G]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    UnitaryRep G H → Prop
def StronglyContinuous : StronglyContinuousType.{u,v} :=
  fun U => ∀ ξ, Continuous (fun s => U s ξ)

def RepresentationType := ∀ (G : Type u) [Group G] [TopologicalSpace G]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    Type (max u v)
abbrev Representation : RepresentationType.{u,v} :=
  fun G _ _ H _ _ _ => {U : UnitaryRep G H // StronglyContinuous U}

def CyclicType := ∀ {G : Type u} [Group G] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    UnitaryRep G H → H → Prop
def Cyclic : CyclicType.{u,v} :=
  fun {_} [_] {H} [_] [_] [_] U ξ =>
    Dense (Submodule.span ℂ (Set.range fun s => U s ξ) : Set H)

section
variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)

private theorem translate_one (f : ScalarLp μ 2) :
    leftTranslation μ hμ 2 1 f = f := by
  have h : (fun x : G => (1 : G)⁻¹ * x) = id := by ext; simp
  exact Lp.ext ((Lp.coeFn_compMeasurePreserving f _).trans
    (by rw [h]; exact Filter.EventuallyEq.rfl))

private theorem translate_mul (s t : G) (f : ScalarLp μ 2) :
    leftTranslation μ hμ 2 (s*t) f =
      leftTranslation μ hμ 2 s (leftTranslation μ hμ 2 t f) := by
  change Lp.compMeasurePreserving _ _ f =
    Lp.compMeasurePreserving (fun x => s⁻¹ * x) _
      (Lp.compMeasurePreserving (fun x => t⁻¹ * x) _ f)
  rw [← Lp.compMeasurePreserving_comp_apply]
  congr 2
  funext x
  simp [Function.comp, mul_assoc]
end

def leftRegularType := ∀ {G : Type u} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    (μ : Measure G), LeftHaar μ → UnitaryRep G (ScalarLp μ 2)
def leftRegular : leftRegularType.{u} :=
  fun μ hμ => {
    toFun := fun s => LinearIsometryEquiv.ofSurjective (leftTranslation μ hμ 2 s)
      (fun f => ⟨leftTranslation μ hμ 2 s⁻¹ f, by
        rw [← translate_mul, mul_inv_cancel, translate_one]⟩)
    map_one' := LinearIsometryEquiv.ext (translate_one μ hμ)
    map_mul' := fun s t => LinearIsometryEquiv.ext (translate_mul μ hμ s t)
  }

end IndexGeometry.AN10.Haar.Spec
