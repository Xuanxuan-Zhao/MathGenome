import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.GeodesicLines

set_option autoImplicit false

namespace Specs.Geo0701.LineLimits

open SmoothManifolds.AtlasData P202.ConnectionData P202.MetricData
  P202.GeodesicData P202.LeviCivitaData P202.CompleteExponentialData
open Filter Set
open scoped Topology

universe u

def distanceMinusTimeType :=
  {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
    {S : SmoothManifold n .euclidean M} →
    RiemannianMetric S → (ℝ → Phase S) → Bool → ℝ → M → ℝ

/-- The distance minus time along either end of the line. The forward end
uses `true` and the backward end uses `false`. -/
noncomputable def distanceMinusTimeValue : distanceMinusTimeType.{u} :=
  fun g q forward t x =>
    lengthDistance g x (GeodesicLines.linePositionValue q (if forward then t else -t)) - t

def busemannType :=
  {n : ℕ} → {M : Type u} → [TopologicalSpace M] →
    {S : SmoothManifold n .euclidean M} →
    RiemannianMetric S → (ℝ → Phase S) → Bool → M → ℝ

/-- The Busemann function is the infimum of distance minus time over nonnegative times. -/
noncomputable def busemannValue : busemannType.{u} :=
  fun g q forward x => sInf ((fun t => distanceMinusTimeValue g q forward t x) '' Ici 0)

def antitoneType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    {C : Connection (tangentBundle S)} {hC : IsLeviCivita g C} {q : ℝ → Phase S},
    GeodesicLines.isUnitLineValue g C hC q →
    ∀ forward x, AntitoneOn (fun t => distanceMinusTimeValue g q forward t x) (Ici 0)

def lowerBoundType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    {C : Connection (tangentBundle S)} {hC : IsLeviCivita g C} {q : ℝ → Phase S},
    GeodesicLines.isUnitLineValue g C hC q →
    ∀ forward x (t : ℝ), 0 ≤ t →
      -lengthDistance g x (GeodesicLines.linePositionValue q 0) ≤
        distanceMinusTimeValue g q forward t x

def tendstoType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    {C : Connection (tangentBundle S)} {hC : IsLeviCivita g C} {q : ℝ → Phase S},
    GeodesicLines.isUnitLineValue g C hC q →
    ∀ forward x, Tendsto (fun t => distanceMinusTimeValue g q forward t x) atTop
      (𝓝 (busemannValue g q forward x))

def finiteLipschitzType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (q : ℝ → Phase S)
    (forward : Bool) (t : ℝ) (x y : M),
      |distanceMinusTimeValue g q forward t x - distanceMinusTimeValue g q forward t y| ≤
        lengthDistance g x y

def busemannLipschitzType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    {C : Connection (tangentBundle S)} {hC : IsLeviCivita g C} {q : ℝ → Phase S},
    GeodesicLines.isUnitLineValue g C hC q →
    ∀ forward x y, |busemannValue g q forward x - busemannValue g q forward y| ≤
      lengthDistance g x y

def uniformOnCompactType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    {C : Connection (tangentBundle S)} {hC : IsLeviCivita g C} {q : ℝ → Phase S},
    GeodesicLines.isUnitLineValue g C hC q →
    ∀ forward (K : Set M), IsCompact K →
      ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ t ≥ T, ∀ x ∈ K,
        |distanceMinusTimeValue g q forward t x - busemannValue g q forward x| < ε

def sumNonnegType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    {C : Connection (tangentBundle S)} {hC : IsLeviCivita g C} {q : ℝ → Phase S},
    GeodesicLines.isUnitLineValue g C hC q →
    ∀ x, 0 ≤ busemannValue g q true x + busemannValue g q false x

def onLineType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    {C : Connection (tangentBundle S)} {hC : IsLeviCivita g C} {q : ℝ → Phase S},
    GeodesicLines.isUnitLineValue g C hC q →
    ∀ s : ℝ,
      busemannValue g q true (GeodesicLines.linePositionValue q s) = -s ∧
      busemannValue g q false (GeodesicLines.linePositionValue q s) = s

end Specs.Geo0701.LineLimits
