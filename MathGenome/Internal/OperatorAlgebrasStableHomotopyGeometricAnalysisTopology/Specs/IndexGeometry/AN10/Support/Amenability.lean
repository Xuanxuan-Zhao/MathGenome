import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Haar
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Complex.Order
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

noncomputable section
namespace IndexGeometry.AN10.Amenability.Spec
open MeasureTheory Haar.Spec
open scoped ComplexOrder ENNReal
universe u

section
variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]

/-- The orbit for the mean uses multiplication by s directly. -/
def orbit (f : BoundedContinuousFunction G ℂ) (s : G) : BoundedContinuousFunction G ℂ :=
  f.compContinuous ⟨fun x => s * x, continuous_const_mul s⟩

def XType := ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G],
  Submodule ℂ (BoundedContinuousFunction G ℂ)

def X : XType.{u} := fun G _ _ _ => {
  carrier := {f | Continuous (orbit f)}
  zero_mem' := show Continuous (orbit (0 : BoundedContinuousFunction G ℂ)) from
    continuous_const (y := (0 : BoundedContinuousFunction G ℂ))
  add_mem' := by
    intro f g hf hg
    exact Continuous.add (show Continuous (orbit f) from hf) (show Continuous (orbit g) from hg)
  smul_mem' := by
    intro c f hf
    exact (show Continuous (orbit f) from hf).const_smul c
}

def unitFunction (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] :
    X G := ⟨1, show Continuous (orbit (1 : BoundedContinuousFunction G ℂ)) from
      continuous_const (y := (1 : BoundedContinuousFunction G ℂ))⟩

def translate (s : G) (f : X G) : X G :=
  ⟨orbit f.val s, by
    have hf : Continuous (orbit f.val) := f.property
    change Continuous (orbit (orbit f.val s))
    have h : orbit (orbit f.val s) = fun t => orbit f.val (s * t) := by
      ext t x
      simp [orbit, mul_assoc]
    rw [h]
    exact hf.comp (continuous_const_mul s)⟩

def AmenableType := ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G], Prop

def Amenable : AmenableType.{u} := fun G _ _ _ =>
  ∃ m : X G →ₗ[ℂ] ℂ, (∀ f : X G, (∀ x, 0 ≤ f.val x) → 0 ≤ m f) ∧
    m (unitFunction G) = 1 ∧ ∀ (s : G) (f : X G), m (translate s f) = m f
end

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type u} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩

def ccToLp {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)
    (p : ℝ≥0∞) (f : Cc G) : ScalarLp μ p := by
  letI : IsFiniteMeasureOnCompacts μ := ⟨fun {K} => hμ.2.1.1 K⟩
  have hf : MemLp (⇑f) p μ := (map_continuous f).memLp_of_hasCompactSupport f.hasCompactSupport
  exact hf.toLp _

def ReiterType := ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G), LeftHaar μ → Prop

/-- A common upper bound strictly below ε expresses the strict supremum
inequality, with bound zero available for the empty compact set. -/
def ReiterOne : ReiterType.{u} := fun {G} _ _ _ _ _ μ hμ =>
  ∀ K : Set G, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ f : Cc G, (∀ x, 0 ≤ f x) ∧
      let p := ccToLp μ hμ 1 f
      ‖p‖ = 1 ∧ ∃ r : ℝ, r < ε ∧ ∀ s ∈ K, ‖leftTranslation μ hμ 1 s p - p‖ ≤ r

def ReiterTwo : ReiterType.{u} := fun {G} _ _ _ _ _ μ hμ =>
  ∀ K : Set G, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ f : Cc G,
      let ζ := ccToLp μ hμ 2 f
      ‖ζ‖ = 1 ∧ ∃ r : ℝ, r < ε ∧ ∀ s ∈ K, ‖leftRegular μ hμ s ζ - ζ‖ ≤ r

end IndexGeometry.AN10.Amenability.Spec
