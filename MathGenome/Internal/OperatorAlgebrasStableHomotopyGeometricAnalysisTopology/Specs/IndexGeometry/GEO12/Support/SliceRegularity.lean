import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Parabolic

noncomputable section
open Set
namespace IndexGeometry.GEO12.Parabolic.Systems
open Sobolev hiding Holder holderNorm

variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  (G : Background E) (Q : QuasilinearData E)

/-- The part of higher-scale dependence needed for the one-derivative
gain in C06.05. This tests the value on *all* admissible paths at the
indicated level, before knowing that a solution is smooth. -/
def LowerOrderOnScales (α : ℝ) (F : Slice E) : Prop :=
  ∀ (k : ℕ) (a b : ℝ), a < b →
    let I := Icc a b
    ∀ v ∈ Holder G.atlas I (k+2) α, (∀ t ∈ I, admissible G Q t (v t)) →
      (fun t => F t (v t)) ∈ Holder G.atlas I (k+1) α

/-- Retain the differential, uniform remainder and time compatibility
hypotheses of the local inverse theorem. -/
def FullSliceHypotheses (α : ℝ) (F : Slice E) : Prop :=
  SliceHypotheses G Q α F ∧ LowerOrderOnScales G Q α F

end IndexGeometry.GEO12.Parabolic.Systems

namespace IndexGeometry.GEO12.Parabolic.C06_05
open Sobolev Systems
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
  (G : Background E) (Q : QuasilinearData E)

def SmoothSolution (F : Slice E) (I : Set ℝ) (v : Path E) : Prop :=
  SmoothPath I v ∧ ∀ t ∈ I,
    admissible G Q t (v t) ∧ timeDerivative I v t = evolution G Q F v t

/-- Compact containment of the space-time first jets, locally on compact
subsets of each frame domain. This avoids a condition at chart boundaries. -/
def CompactJets (I : Set ℝ) (v : Path E) : Prop :=
  ∀ a : M, ∀ S : Set M, IsCompact S → S ⊆ patch E a →
    ∃ L : Set (Jet E), IsCompact L ∧ L ⊆ Q.allowed a ∧
      ∀ t ∈ I, ∀ x ∈ S, jet G.conn a t (v t) x ∈ L

def spatialJet (a : M) (k : ℕ) (z : Field E) (x : M) :=
  iteratedFDeriv ℝ k (fun y : X M =>
    let p := (chart a).symm y
    E.coord a p (z p)) (chart a x)

/-- Spatial derivatives only. The order zero bound includes the section. -/
def SpatialBounds (I : Set ℝ) (v : Path E) : Prop :=
  ∀ (k : ℕ) (a : M), ∀ S : Set M, IsCompact S → S ⊆ patch E a →
    ∃ C : ℝ, ∀ t ∈ I, ∀ x ∈ S, ‖spatialJet a k (v t) x‖ ≤ C

def SpatialLimit (T : ℝ) (v : Path E) (z : Field E) : Prop :=
  ∀ (k : ℕ) (a : M), ∀ S : Set M, IsCompact S → S ⊆ patch E a →
    ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, s < T ∧ ∀ t ∈ Ioo s T, ∀ x ∈ S,
      ‖spatialJet a k (v t) x - spatialJet a k z x‖ < ε

end IndexGeometry.GEO12.Parabolic.C06_05

namespace Specs.IndexGeometry.GEO12.Parabolic.SliceRegularity
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Parabolic.Systems

def hypothesisType := {M : Manifold} → {K : Type} → [RCLike K] →
  {E : SmoothBundle M K} → Background E → QuasilinearData E → ℝ → Slice E → Prop
def lowerOrderValue : hypothesisType := @LowerOrderOnScales
def fullValue : hypothesisType := @FullSliceHypotheses

/-- Same-scale smooth dependence gives, in particular, the membership
premise here. No same-scale condition at order zero or one is needed. -/
def ofPreserves : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (G : Background E) (Q : QuasilinearData E) (α : ℝ) (F : Slice E),
    SliceHypotheses G Q α F →
    (∀ (k : ℕ) (a b : ℝ), a < b →
      let I := Icc a b
      ∀ v ∈ Holder G.atlas I (k+2) α, (∀ t ∈ I, admissible G Q t (v t)) →
        (fun t => F t (v t)) ∈ Holder G.atlas I (k+2) α) →
    FullSliceHypotheses G Q α F

/-- Another way to supply the higher-scale hypothesis. Here only the
first differential has a same-level estimate at a base of that level.
The value is initially known only in the space two orders lower. -/
def ofOrderZero : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (G : Background E) (Q : QuasilinearData E) (α : ℝ) (F : Slice E) (J : Tower E),
    QuasilinearSystem G Q → 0 < α → α < 1 →
    (∀ t v, J 0 t v [] = F t v) → Multilinear G J Q →
    ScaleSmooth G Q J α → TimeCompatible G Q J →
    (∀ (k : ℕ) (a b : ℝ), a < b →
      let I := Icc a b
      let H := Holder G.atlas I (k+2) α
      let N := scaleNorm G.atlas I (k+2) α
      ∀ v ∈ H, (∀ t ∈ I, admissible G Q t (v t)) →
      ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
        ∀ u ∈ H, N (u-v) < δ → (∀ t ∈ I, admissible G Q t (u t)) →
        ∀ h ∈ H, liftTower J 0 u [h] ∈ H ∧ N (liftTower J 0 u [h]) ≤ C * N h) →
    FullSliceHypotheses G Q α F

def zeroSlice : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (G : Background E) (Q : QuasilinearData E) (α : ℝ),
    QuasilinearSystem G Q → 0 < α → α < 1 → FullSliceHypotheses G Q α 0

end Specs.IndexGeometry.GEO12.Parabolic.SliceRegularity
