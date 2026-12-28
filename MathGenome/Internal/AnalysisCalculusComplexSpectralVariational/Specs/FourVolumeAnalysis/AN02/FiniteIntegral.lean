import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_03
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C08.ProperDerivative
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

noncomputable section
namespace Specs.FourVolumeAnalysis.AN02.FiniteIntegral
open Specs.D04.C06.DarbouxIntegral.Model Specs.D04.C06.JordanRegions.Model
open Specs.D04.C08.ProperDerivative.Model
open Module

def CoordIntegrableType := {n : ℕ} → {J : Set (E n)} → {V : Type} → [NormedAddCommGroup V] → [NormedSpace ℝ V] → {ι : Type} → [Fintype ι] → (_b : Basis ι ℝ V) → (J → V) → Prop
def CoordIntegrableValue : CoordIntegrableType := fun {_ _ _} [_] [_] {_} [_] b f =>
  ∀ i, RegionIntegrable (fun x => b.repr (f x) i)

def coordIntegralType := {n : ℕ} → {J : Set (E n)} → {V : Type} → [NormedAddCommGroup V] → [NormedSpace ℝ V] → {ι : Type} → [Fintype ι] → (_b : Basis ι ℝ V) → (J → V) → V
def coordIntegralValue : coordIntegralType := fun {_ _ _} [_] [_] {_} [_] b f =>
  ∑ i, regionIntegral (fun x => b.repr (f x) i) • b i

def bridgeType : Prop := ∀ {n : ℕ} {J : Set (E n)} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type} [Fintype ι] (b : Basis ι ℝ V) (f : J → V),
  Jordan J → CoordIntegrableValue b f →
  MeasureTheory.Integrable (zeroExtension f) MeasureTheory.volume ∧
  coordIntegralValue b f = ∫ x, zeroExtension f x

def changeBasisType : Prop := ∀ {n : ℕ} {J : Set (E n)} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type} [Fintype ι] (b : Basis ι ℝ V) {κ : Type} [Fintype κ] (c : Basis κ ℝ V) (f : J → V),
  Jordan J → CoordIntegrableValue b f →
  CoordIntegrableValue c f ∧ coordIntegralValue c f = coordIntegralValue b f

def linearType : Prop := ∀ {n : ℕ} {J : Set (E n)} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Type} [Fintype ι] (b : Basis ι ℝ V) {κ : Type} [Fintype κ] (c : Basis κ ℝ W) (f : J → V) (L : V →ₗ[ℝ] W),
  Jordan J → CoordIntegrableValue b f →
  CoordIntegrableValue c (fun x => L (f x)) ∧ coordIntegralValue c (fun x => L (f x)) = L (coordIntegralValue b f)

def normBoundType : Prop := ∀ {n : ℕ} {J : Set (E n)} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type} [Fintype ι] (b : Basis ι ℝ V) (f : J → V),
  Jordan J → CoordIntegrableValue b f →
  RegionIntegrable (fun x => ‖f x‖) ∧ ‖coordIntegralValue b f‖ ≤ regionIntegral (fun x => ‖f x‖)

def emptyType : Prop := ∀ {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type} [Fintype ι] (b : Basis ι ℝ V) (f : (∅ : Set (E n)) → V),
  CoordIntegrableValue b f ∧ coordIntegralValue b f = 0

def vectorType : Prop := ∀ {n : ℕ} {J : Set (E n)} {k : ℕ} (f : J → E k),
  Jordan J → (CoordIntegrableValue (Specs.D04.C01.EuclideanInterfaces.Model.standardBasis k) f ↔ VectorRegionIntegrable f) ∧
  coordIntegralValue (Specs.D04.C01.EuclideanInterfaces.Model.standardBasis k) f = vectorRegionIntegral f

def operatorType : Prop := ∀ {n : ℕ} {J : Set (E n)} {m k : ℕ} {ι : Type} [Fintype ι] (b : Basis ι ℝ (E m →L[ℝ] E k)) (A : J → E m →L[ℝ] E k),
  Jordan J → (CoordIntegrableValue b A ↔ OperatorRegionIntegrable A) ∧
  (OperatorRegionIntegrable A ↔ ∀ v, VectorRegionIntegrable (fun x => A x v)) ∧
  (OperatorRegionIntegrable A → coordIntegralValue b A = operatorRegionIntegral A)

def multiFiniteType : Prop := ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (r : ℕ),
  FiniteDimensional ℝ (V [×r]→L[ℝ] W)

def multiEvalType : Prop := ∀ {n : ℕ} {J : Set (E n)} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {r : ℕ} {ι : Type} [Fintype ι] (b : Basis ι ℝ (V [×r]→L[ℝ] W)) {κ : Type} [Fintype κ] (c : Basis κ ℝ W) (f : J → (V [×r]→L[ℝ] W)) (v : Fin r → V),
  Jordan J → CoordIntegrableValue b f →
  CoordIntegrableValue c (fun x => f x v) ∧ coordIntegralValue c (fun x => f x v) = coordIntegralValue b f v

end Specs.FourVolumeAnalysis.AN02.FiniteIntegral
