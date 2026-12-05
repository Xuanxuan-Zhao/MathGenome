import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.Lifting
import Mathlib.Topology.EMetricSpace.Lipschitz

/-! AN06-D04-08 on the finite dyadic norm spaces in the two resolution settings. -/

open scoped ENNReal

namespace Specs.FourierAN06.Scales

open Specs.AN06.Fourier
open Specs.AN06.FunctionSpaces (besselPotential)
open Lifting (BoundedLifting IsHomogeneousLift)

noncomputable section

section FiniteNorm

variable {E : Type} [AddCommGroup E] [Module ℂ E]

/-- The extended seminorm laws used to give the finite-norm domain its
linear structure and norm topology. -/
structure DyadicNormLaws (N : E → ℝ≥0∞) : Prop where
  map_zero : N 0 = 0
  add_le (x y : E) : N (x + y) ≤ N x + N y
  map_smul (c : ℂ) (x : E) : N (c • x) = ‖c‖ₑ * N x

/-- The submodule with the original finite-norm set as its carrier. -/
def finiteNormSubmodule {N : E → ℝ≥0∞} (hN : DyadicNormLaws N) : Submodule ℂ E where
  carrier := {x | N x < ∞}
  zero_mem' := by simp [hN.map_zero]
  add_mem' hx hy := (hN.add_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hx, hy⟩)
  smul_mem' c x hx := by
    change N (c • x) < ∞
    rw [hN.map_smul]
    exact ENNReal.mul_lt_top (by simp) hx

/-- The topology of the dyadic norm of differences on its finite-norm domain. -/
@[instance_reducible]
def finiteNormMetric {N : E → ℝ≥0∞} (hN : DyadicNormLaws N) :
    PseudoEMetricSpace (finiteNormSubmodule hN) where
  edist x y := N ((x : E) - (y : E))
  edist_self x := by rw [sub_self, hN.map_zero]
  edist_comm x y := by
    have hneg (v : E) : N (-v) = N v := by
      simpa using hN.map_smul (-1 : ℂ) v
    rw [← neg_sub (y : E) (x : E), hneg]
  edist_triangle x y z := by
    simpa only [sub_add_sub_cancel] using hN.add_le ((x : E) - y) ((y : E) - z)

/-- A continuous identity inclusion of the original finite-norm domains,
with norm bound one. -/
def IsScaleInclusion (source target : E → ℝ≥0∞) : Prop :=
  ∃ (hsource : DyadicNormLaws source) (htarget : DyadicNormLaws target),
    letI := finiteNormMetric hsource
    letI := finiteNormMetric htarget
    ∃ L : finiteNormSubmodule hsource →L[ℂ] finiteNormSubmodule htarget,
      (∀ x, (L x : E) = (x : E)) ∧ Function.Injective L ∧ LipschitzWith 1 L

/-- A bicontinuous linear equivalence for the dyadic norm topologies,
acting by the specified multipliers in both directions. -/
def IsScaleLifting (J K : E → E) (source target : E → ℝ≥0∞) : Prop :=
  ∃ (hsource : DyadicNormLaws source) (htarget : DyadicNormLaws target),
    letI := finiteNormMetric hsource
    letI := finiteNormMetric htarget
    ∃ L : finiteNormSubmodule hsource ≃L[ℂ] finiteNormSubmodule htarget,
      (∀ x, (L x : E) = J x) ∧ (∀ y, (L.symm y : E) = K y) ∧
        BoundedLifting J K source target

end FiniteNorm

def inhomogeneousEmbeddingsAndLiftingType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ (r : InhomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → 1 ≤ q →
    (p < ∞ →
      IsScaleInclusion (inhomogeneousBesovNorm r s p (min p q))
        (inhomogeneousTriebelLizorkinNorm r s p q) ∧
      IsScaleInclusion (inhomogeneousTriebelLizorkinNorm r s p q)
        (inhomogeneousBesovNorm r s p (max p q))) ∧
    (∀ t : ℝ,
      IsScaleLifting (besselPotential t) (besselPotential (-t))
        (inhomogeneousBesovNorm r s p q) (inhomogeneousBesovNorm r (s - t) p q) ∧
      (p < ∞ →
        IsScaleLifting (besselPotential t) (besselPotential (-t))
          (inhomogeneousTriebelLizorkinNorm r s p q)
          (inhomogeneousTriebelLizorkinNorm r (s - t) p q)))

def homogeneousEmbeddingsAndLiftingType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d →
    (∀ (r : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
      1 ≤ p → p < ∞ → 1 ≤ q →
      IsScaleInclusion (homogeneousBesovNorm r s p (min p q))
        (homogeneousTriebelLizorkinNorm r s p q) ∧
      IsScaleInclusion (homogeneousTriebelLizorkinNorm r s p q)
        (homogeneousBesovNorm r s p (max p q))) ∧
    (∀ t : ℝ, ∃ J : PolynomialQuotient d ≃L[ℂ] PolynomialQuotient d,
      IsHomogeneousLift t J.toContinuousLinearMap ∧
      IsHomogeneousLift (-t) J.symm.toContinuousLinearMap ∧
      ∀ (r : HomogeneousResolution d) (s : ℝ) (p q : ℝ≥0∞),
        1 ≤ p → 1 ≤ q →
        IsScaleLifting J J.symm
          (homogeneousBesovNorm r s p q) (homogeneousBesovNorm r (s - t) p q) ∧
        (p < ∞ →
          IsScaleLifting J J.symm
            (homogeneousTriebelLizorkinNorm r s p q)
            (homogeneousTriebelLizorkinNorm r (s - t) p q)))

end

end Specs.FourierAN06.Scales
