import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrderChange
import Mathlib.Analysis.Normed.Group.Quotient

noncomputable section
namespace IndexGeometry.GEO12.CalkinSymbol
open Psi OrderChange Set Filter
open scoped Topology

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]

abbrev ideal (E F : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] := compactOperator (RingHom.id ℂ) E F

abbrev cls (T : E →L[ℂ] F) := (ideal E F).mkQ T

def Spec.quotient : Prop := ∀ {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G],
    IsClosed (ideal E F : Set (E →L[ℂ] F)) ∧
    ∀ T : E →L[ℂ] F, ‖cls T‖ = sInf ((fun K => ‖T - K‖) '' (ideal E F : Set _)) ∧
      (cls T = 0 ↔ IsCompactOperator T) ∧
      (IsCompactOperator T → (∀ U : F →L[ℂ] G, IsCompactOperator (U.comp T)) ∧
        ∀ V : G →L[ℂ] E, IsCompactOperator (T.comp V))

def Spec.corner : Prop := ∀ {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    (i : E →L[ℂ] G) (p : G →L[ℂ] E) (j : F →L[ℂ] G) (q : G →L[ℂ] F),
    ‖i‖ ≤ 1 → ‖p‖ ≤ 1 → ‖j‖ ≤ 1 → ‖q‖ ≤ 1 →
    p.comp i = ContinuousLinearMap.id ℂ E → q.comp j = ContinuousLinearMap.id ℂ F →
    ∀ T : E →L[ℂ] F, ‖cls (j.comp (T.comp p))‖ = ‖cls T‖
end

variable {M : Manifold} {D T U : SmoothBundle M ℂ} {d : PositiveDensity M}
  {ν : Sobolev.DensityMeasure d} {g : RiemannianMetric M}

structure Level (ν : Sobolev.DensityMeasure d) (g : RiemannianMetric M)
    (D : SmoothBundle M ℂ) (s : ℝ) where
  h : D.Metric
  A : Sobolev.Partition D univ
  X : Sobolev.Scale.Model d A s
  Z : Sobolev.Scale.Model d A 0
  V : Type
  [group : NormedAddCommGroup V]
  [ip : InnerProductSpace ℂ V]
  [complete : CompleteSpace V]
  l2 : Z.V ≃L[ℂ] V
  pair : ∀ (u v : D.sections) (x y : Z.V),
    Sobolev.Scale.Regular ν u.val (Z.e.symm x).val →
    Sobolev.Scale.Regular ν v.val (Z.e.symm y).val →
    inner ℂ (l2 y) (l2 x) = Sobolev.l2Pair ν h univ u.val v.val
  change : X.V ≃L[ℂ] Z.V
  scalar : ∃ Q J : Action D D, PrincipalSymbol s Q (radial g D s) ∧
    Regularizing ν A J ∧ ExtendsAction ν X Z (Q + J) change.toContinuousLinearMap

attribute [instance] Level.group Level.ip Level.complete
variable {s t r : ℝ}

def transport (X : Level ν g D s) (Y : Level ν g T t) (L : X.X.V →L[ℂ] Y.X.V) :=
  (Y.change.trans Y.l2).toContinuousLinearMap.comp
    (L.comp (X.change.trans X.l2).symm.toContinuousLinearMap)

def Bound (g : RiemannianMetric M) (h : D.Metric) (k : T.Metric)
    (σ : Symbol D T) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ x (ξ : Cotangent M x), ξ (Geometry.sharp g x ξ) = 1 →
    ∀ v, (k.h x (σ x ξ v) (σ x ξ v)).re ≤ b^2 * (h.h x v v).re

def cov (a x : M) (z : Fin M.dim → ℝ) : Cotangent M x :=
  (chartBasis a x).constr ℝ z

def OnSphere (g : RiemannianMetric M) (σ : Symbol D T) : Prop :=
  ∀ (a : M) (i : Fin T.rank) (j : Fin D.rank),
    ContinuousOn (fun p : M × (Fin M.dim → ℝ) =>
      T.coord a p.1 (σ p.1 (cov a p.1 p.2) ((D.coord a p.1).symm (Pi.single j 1))) i)
      {p | p.1 ∈ operatorPatch D T a ∧
        cov a p.1 p.2 (Geometry.sharp g p.1 (cov a p.1 p.2)) = 1}

def Quantized (X : Level ν g D s) (Y : Level ν g T t) (σ : Symbol D T)
    (L : X.V →L[ℂ] Y.V) : Prop :=
  ∃ (P : ℕ → Action D T) (τ : ℕ → Symbol D T) (A : ℕ → X.X.V →L[ℂ] Y.X.V),
    (∀ n, PrincipalSymbol (s-t) (P n) (τ n) ∧ ExtendsAction ν X.X Y.X (P n) (A n)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, Bound g X.h Y.h (τ n - σ) ε) ∧
    Tendsto (fun n => cls (transport X Y (A n))) atTop (𝓝 (cls L))

namespace Spec
def levels : Prop := ∀ {M : Manifold}, Closed M → ∀ {d : PositiveDensity M}
    (ν : Sobolev.DensityMeasure d) (g : RiemannianMetric M) (D : SmoothBundle M ℂ)
    (h : D.Metric) (s : ℝ) (A : Sobolev.Partition D univ) (X : Sobolev.Scale.Model d A s),
    ∃ Y : Level ν g D s, Y.h = h ∧ Y.A = A ∧ HEq Y.X X

def l2Estimate : Prop := ∀ {M : Manifold}, Closed M → ∀ {d : PositiveDensity M}
    {ν : Sobolev.DensityMeasure d} {g : RiemannianMetric M}
    {D T : SmoothBundle M ℂ} {s t : ℝ} (X : Level ν g D s) (Y : Level ν g T t)
    {P : Action D T} {σ : Symbol D T}, PrincipalSymbol 0 P σ →
    ∀ L, ExtendsAction ν X.Z Y.Z P L → ∀ b, Bound g X.h Y.h σ b →
    ‖cls (Y.l2.toContinuousLinearMap.comp (L.comp X.l2.symm.toContinuousLinearMap))‖ ≤ b

def estimate : Prop := ∀ {M : Manifold}, Closed M → ∀ {d : PositiveDensity M}
    {ν : Sobolev.DensityMeasure d} {g : RiemannianMetric M}
    {D T : SmoothBundle M ℂ} {s t : ℝ} (X : Level ν g D s) (Y : Level ν g T t)
    {P : Action D T} {σ : Symbol D T}, PrincipalSymbol (s-t) P σ →
    ∀ L, ExtendsAction ν X.X Y.X P L → ∀ b, Bound g X.h Y.h σ b →
    ‖cls (transport X Y L)‖ ≤ b

def extension : Prop := ∀ {M : Manifold}, Closed M → ∀ {d : PositiveDensity M}
    {ν : Sobolev.DensityMeasure d} {g : RiemannianMetric M}
    {D T : SmoothBundle M ℂ} {s t : ℝ} (X : Level ν g D s) (Y : Level ν g T t),
    (∀ σ : Symbol D T, OnSphere g σ → ∃ L, Quantized X Y σ L) ∧
    (∀ {P σ}, PrincipalSymbol (s-t) P σ → ∀ L, ExtendsAction ν X.X Y.X P L →
      Quantized X Y σ (transport X Y L)) ∧
    ∀ {σ τ L K}, Quantized X Y σ L → Quantized X Y τ K →
      ∀ b, Bound g X.h Y.h (σ - τ) b → ‖cls L - cls K‖ ≤ b

def multiplication : Prop := ∀ {M : Manifold}, Closed M → ∀ {d : PositiveDensity M}
    {ν : Sobolev.DensityMeasure d} {g : RiemannianMetric M}
    {D T U : SmoothBundle M ℂ} {s t r : ℝ} (X : Level ν g D s) (Y : Level ν g T t)
    (Z : Level ν g U r) {σ τ L K}, Quantized X Y σ L → Quantized Y Z τ K →
    Quantized X Z (fun x ξ => (τ x ξ).comp (σ x ξ)) (K.comp L)
end Spec
end IndexGeometry.GEO12.CalkinSymbol
