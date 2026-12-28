import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C02_03
import Mathlib.LinearAlgebra.QuadraticForm.Signature

open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C03.HigherInterfaces.Model
open Specs.D04.C03.Symmetry.Model
open QuadraticForm

namespace Specs.FourVolumeAnalysis.AN02

/-- Dimensions of subspaces satisfying P on every nonzero vector. -/
def subspaceDims {V : Type} [AddCommGroup V] [Module ℝ V] (P : V → Prop) : Set ℕ :=
  {d | ∃ W : Submodule ℝ V, Module.finrank ℝ W = d ∧ ∀ v : W, v ≠ 0 → P v}

def subspaceDims_pullback : Prop :=
  ∀ {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (P : W → Prop), subspaceDims (fun v => P (e v)) = subspaceDims P

def nondegenerate_pullback : Prop :=
  ∀ {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (B : W → W → ℝ),
    (∀ v, (∀ u, B (e v) (e u) = 0) → v = 0) ↔ (∀ w, (∀ z, B w z = 0) → w = 0)

def hessian_nondegenerate_iff : Prop :=
  ∀ {n : ℕ} (U : Set (E n)) (f : E n → ℝ) (x : E n),
    IsOpen U → x ∈ U → ContDiffOn ℝ 2 f U →
    ((∀ v, (∀ u, higherDifferential 2 f x ![v,u] = 0) → v = 0) ↔ (hessian f x).det ≠ 0)

def hessian_indices : Prop :=
  ∀ {n : ℕ} (U : Set (E n)) (f : E n → ℝ) (x : E n),
    IsOpen U → x ∈ U → ContDiffOn ℝ 2 f U →
    IsGreatest (subspaceDims (fun v => 0 < higherDifferential 2 f x ![v,v]))
      (sigPos (hessian f x).toQuadraticForm') ∧
    IsGreatest (subspaceDims (fun v => higherDifferential 2 f x ![v,v] < 0))
      (sigNeg (hessian f x).toQuadraticForm')

def hessian_indices_sum : Prop :=
  ∀ {n : ℕ} (U : Set (E n)) (f : E n → ℝ) (x : E n),
    IsOpen U → x ∈ U → ContDiffOn ℝ 2 f U → (hessian f x).det ≠ 0 →
    sigPos (hessian f x).toQuadraticForm' + sigNeg (hessian f x).toQuadraticForm' = n

end Specs.FourVolumeAnalysis.AN02
