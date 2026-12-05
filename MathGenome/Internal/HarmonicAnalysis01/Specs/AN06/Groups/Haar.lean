import MathGenome.Internal.RealAnalysis.Specs.D11.Ch21.ModularFunction
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! Theorem 4.1 of AN-06, with the Borel and Radon conventions of D11. -/
namespace Specs.AN06.Groups.Haar

open MeasureTheory Set TopologicalSpace
open Specs.D11.Ch21.HaarDefinition (leftHaarValue rightHaarValue)
open Specs.D11.Ch21.ModularFunction (IsModularFactor modularFunction_value)

universe u

section Borel

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G

def haar_exists : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G],
    ∃ μ : @Measure G (borel G), leftHaarValue μ

def haar_unique : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ ν : @Measure G (borel G)),
    leftHaarValue μ → leftHaarValue ν →
    ∃! c : ℝ, 0 < c ∧ ν = ENNReal.ofReal c • μ

def haar_positive_open : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : @Measure G (borel G)),
    leftHaarValue μ ∨ rightHaarValue μ →
    ∀ U : Set G, IsOpen U → U.Nonempty → 0 < μ U

def inversion_rightHaar : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : @Measure G (borel G)),
    leftHaarValue μ → rightHaarValue (μ.map fun x => x⁻¹)

/-- The released modular function is the infimum of the positive right-image factors. -/
def modularFunction_type :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G],
    @Measure G (borel G) → G → ℝ

noncomputable def modularFunction_expected : modularFunction_type.{u} := fun μ a =>
  sInf {c : ℝ | IsModularFactor μ a c}

def modularFunction_spec : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : @Measure G (borel G)),
    leftHaarValue μ → ∀ a : G,
    IsModularFactor μ a (modularFunction_value μ a) ∧
      ∀ c : ℝ, IsModularFactor μ a c → c = modularFunction_value μ a

def modularFunction_properties : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : @Measure G (borel G)),
    leftHaarValue μ →
    Continuous (modularFunction_value μ) ∧ modularFunction_value μ 1 = 1 ∧
      ∀ a b : G, modularFunction_value μ (a * b) =
        modularFunction_value μ a * modularFunction_value μ b

def modularFunction_independent : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ ν : @Measure G (borel G)),
    leftHaarValue μ → leftHaarValue ν →
    modularFunction_value μ = modularFunction_value ν

def abelian_haar_invariance : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : @Measure G (borel G)),
    leftHaarValue μ →
    (∀ a : G, modularFunction_value μ a = 1) ∧ rightHaarValue μ ∧
      MeasurePreserving (fun x : G => x⁻¹) μ μ

def compact_haar_invariance : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] (μ : @Measure G (borel G)),
    leftHaarValue μ →
    (∀ a : G, modularFunction_value μ a = 1) ∧ rightHaarValue μ ∧
      MeasurePreserving (fun x : G => x⁻¹) μ μ

def unique_haar_probability : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G],
    ∃! μ : @Measure G (borel G), leftHaarValue μ ∧ μ univ = 1

def haar_measurePreserving_mul_left : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : @Measure G (borel G)),
    leftHaarValue μ → ∀ a : G, MeasurePreserving (fun x => a * x) μ μ

def haar_measurePreserving_mul_right : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : @Measure G (borel G)),
    rightHaarValue μ → ∀ a : G, MeasurePreserving (fun x => x * a) μ μ

end Borel

/-- The Mathlib Haar measure normalized on the whole compact group. -/
def compactHaar_type :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G], Measure G

noncomputable def compactHaar_expected : compactHaar_type.{u} := fun G _ _ _ _ _ _ _ =>
  Measure.haarMeasure (⊤ : PositiveCompacts G)

def compactHaar_leftHaar : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G],
    letI : MeasurableSpace G := borel G
    letI : BorelSpace G := ⟨rfl⟩
    leftHaarValue (compactHaar_expected G)

def compactHaar_probability : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    IsProbabilityMeasure (compactHaar_expected G)

def compactHaar_regular : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    (compactHaar_expected G).Regular

def compactHaar_measurePreserving_mul_left : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (a : G),
    MeasurePreserving (fun x => a * x) (compactHaar_expected G) (compactHaar_expected G)

def compactHaar_measurePreserving_mul_right : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (a : G),
    MeasurePreserving (fun x => x * a) (compactHaar_expected G) (compactHaar_expected G)

def compactHaar_measurePreserving_inv : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    MeasurePreserving (fun x : G => x⁻¹) (compactHaar_expected G) (compactHaar_expected G)

end Specs.AN06.Groups.Haar
