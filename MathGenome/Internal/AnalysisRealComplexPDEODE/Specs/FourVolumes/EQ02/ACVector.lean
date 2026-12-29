import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACCurves
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory FourVolumes.EQ02
noncomputable section
namespace FourVolumes.EQ02

/-- Oriented primitive identities with local integrability. -/
def PrimitiveOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Set ℝ) (x v : ℝ → E) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, IntervalIntegrable v volume a b ∧ x b = x a + ∫ t in a..b, v t

end FourVolumes.EQ02

namespace Specs.FourVolumes.EQ02.ACVector
universe u v w

def ac_coordinatesType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {ι : Type w} [Fintype ι] (e : E ≃ₗ[ℝ] (ι → F)) {x : ℝ → E} {a b : ℝ},
    AbsolutelyContinuousOnInterval x a b ↔
      ∀ i, AbsolutelyContinuousOnInterval (fun t => e (x t) i) a b

def ac_complex_coordinatesType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type v} [Fintype ι] (e : E ≃ₗ[ℝ] (ι → ℂ)) {x : ℝ → E} {a b : ℝ},
    AbsolutelyContinuousOnInterval x a b ↔
      ∀ i, AbsolutelyContinuousOnInterval (fun t => (e (x t) i).re) a b ∧
        AbsolutelyContinuousOnInterval (fun t => (e (x t) i).im) a b

def ac_recoveryType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {x : ℝ → E} {a b : ℝ}, AbsolutelyContinuousOnInterval x a b →
    ∃ v : ℝ → E, (∀ᵐ t ∂volume.restrict (uIcc a b), HasDerivAt x (v t) t) ∧
      PrimitiveOn (uIcc a b) x v

def ac_of_primitiveType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {x v : ℝ → E} {a b : ℝ}, IntervalIntegrable v volume a b →
    (∀ t ∈ uIcc a b, x t = x a + ∫ r in a..t, v r) →
    AbsolutelyContinuousOnInterval x a b ∧
      ∀ᵐ t ∂volume.restrict (uIcc a b), HasDerivAt x (v t) t

def primitive_rebaseType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {I : Set ℝ} {x v : ℝ → E} {s : ℝ}, s ∈ I →
    (∀ t ∈ I, IntervalIntegrable v volume s t ∧ x t = x s + ∫ r in s..t, v r) →
    PrimitiveOn I x v

def primitive_localType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {I J : Set ℝ} {x v : ℝ → E}, PrimitiveOn I x v → J ⊆ I →
    PrimitiveOn J x v ∧ LocallyACOn J x

def primitive_joinType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {I J : Set ℝ} {x y z v : ℝ → E} {s : ℝ}, s ∈ I → s ∈ J →
    PrimitiveOn I x v → PrimitiveOn J y v → x s = y s →
    EqOn z x I → EqOn z y J → PrimitiveOn (I ∪ J) z v ∧ LocallyACOn (I ∪ J) z

def classical_of_acType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {I : Set ℝ} {x v : ℝ → E}, OrdConnected I → LocallyACOn I x →
    (∀ᵐ t ∂volume.restrict I, HasDerivAt x (v t) t) → ContinuousOn v I →
    ContinuousOn x I ∧ ∀ t ∈ I, HasDerivWithinAt x (v t) I t

def primitive_change_velocityType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {I : Set ℝ} {x v w : ℝ → E}, OrdConnected I → PrimitiveOn I x v →
    v =ᵐ[volume.restrict I] w → PrimitiveOn I x w

def ac_matrixType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : Type v} {n : Type w} [Fintype m] [Fintype n]
    (e : E ≃ₗ[ℝ] (m → n → ℝ)) {x : ℝ → E} {a b : ℝ},
    AbsolutelyContinuousOnInterval x a b ↔
      ∀ i j, AbsolutelyContinuousOnInterval (fun t => e (x t) i j) a b

def ac_complex_matrixType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : Type v} {n : Type w} [Fintype m] [Fintype n]
    (e : E ≃ₗ[ℝ] (m → n → ℂ)) {x : ℝ → E} {a b : ℝ},
    AbsolutelyContinuousOnInterval x a b ↔
      ∀ i j, AbsolutelyContinuousOnInterval (fun t => (e (x t) i j).re) a b ∧
        AbsolutelyContinuousOnInterval (fun t => (e (x t) i j).im) a b

def primitive_concatType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {I J : Set ℝ} {x y v w : ℝ → E} {s : ℝ},
    OrdConnected I → OrdConnected J → I ∩ J = {s} →
    PrimitiveOn I x v → PrimitiveOn J y w → x s = y s →
    ∃ z u : ℝ → E, EqOn z x I ∧ EqOn z y J ∧
      u =ᵐ[volume.restrict I] v ∧ u =ᵐ[volume.restrict J] w ∧
      PrimitiveOn (I ∪ J) z u ∧ LocallyACOn (I ∪ J) z

end Specs.FourVolumes.EQ02.ACVector
