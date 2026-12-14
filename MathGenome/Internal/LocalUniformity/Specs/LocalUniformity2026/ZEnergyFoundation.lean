import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZQuotient
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2

namespace LocalUniformity.Eisenstein.ZEnergySpec

open MeasureTheory Topology
open Hyperbolic ZQuotientSpec ZSeriesSpec
open KubSpec (Group)
open scoped ContDiff InnerProductSpace Matrix

noncomputable section

local instance orbitBorel (H : Subgroup Group) : MeasurableSpace (OrbitSpace H) :=
  borel (OrbitSpace H)

local instance torusBorel (Λ : AddSubgroup ℂ) : MeasurableSpace (ℂ ⧸ Λ) :=
  borel (ℂ ⧸ Λ)

/-- Evaluation at the orbit of an upper-half-space point, extended by zero elsewhere. -/
def liftScalar {H : Subgroup Group} (u : OrbitSpace H → ℂ) (p : Coordinates) : ℂ :=
  by
    classical
    exact if hp : p ∈ upper then u (project H ⟨p, hp⟩) else 0

structure Chart (H : Subgroup Group) where
  domain : Set Coordinates
  open_domain : IsOpen domain
  upper_domain : domain ⊆ upper
  open_embedding : IsOpenEmbedding (fun p : domain => project H ⟨p.val, upper_domain p.property⟩)

def Chart.chartMap {H : Subgroup Group} (c : Chart H) (p : c.domain) : OrbitSpace H :=
  project H ⟨p.val, c.upper_domain p.property⟩

/-- Quotient measure and a measurable orthonormal trivialization. The matrix
converts normalized upper-half-space components to components in the
trivialization. These are coordinate data for the metric and volume on M. -/
structure VolumeFrame (H : Subgroup Group) where
  measure : Measure (OrbitSpace H)
  local_volume : ∀ c : Chart H,
    Measure.map c.chartMap (Measure.comap Subtype.val hyperbolicVolume) =
      measure.restrict (Set.range c.chartMap)
  frame : Upper → Matrix (Fin 3) (Fin 3) ℝ
  measurable_frame : ∀ i j, Measurable (fun p => frame p i j)
  orthogonal : ∀ p, (frame p)ᵀ * frame p = 1
  transition : ∀ h ∈ H, ∀ p q : Upper, integralAction h p.val = q.val →
    ∀ v : Coordinates, (frame q).mulVec
      ((p.val 2 / q.val 2) • fderiv ℝ (integralAction h) p.val v) = (frame p).mulVec v

abbrev Gradient := EuclideanSpace ℂ (Fin 3)
abbrev ScalarL2 {H : Subgroup Group} (d : VolumeFrame H) := Lp ℂ 2 d.measure
abbrev GradientL2 {H : Subgroup Group} (d : VolumeFrame H) := Lp Gradient 2 d.measure
abbrev Ambient {H : Subgroup Group} (d : VolumeFrame H) :=
  WithLp 2 (ScalarL2 d × GradientL2 d)

/-- Smoothness is checked on the upper-half-space lift. Compact support is
taken on the quotient. -/
def SmoothTest {H : Subgroup Group} (u : OrbitSpace H → ℂ) : Prop :=
  HasCompactSupport u ∧ ContDiffOn ℝ ∞ (liftScalar u) upper

def smoothGradient {H : Subgroup Group} (d : VolumeFrame H)
    (u : OrbitSpace H → ℂ) (p : Upper) : Gradient :=
  WithLp.toLp 2 fun i => ∑ j : Fin 3, (d.frame p i j : ℂ) *
    (p.val 2 : ℂ) * partialDerivative j (liftScalar u) p.val

def SmoothGraph {H : Subgroup Group} (d : VolumeFrame H) (a : Ambient d) : Prop :=
  ∃ (u : OrbitSpace H → ℂ) (g : OrbitSpace H → Gradient)
    (hu : MemLp u 2 d.measure) (hg : MemLp g 2 d.measure),
    SmoothTest u ∧
    (∀ p : Upper, g (project H p) = smoothGradient d u p) ∧
    a = WithLp.toLp 2 (hu.toLp u, hg.toLp g)

/-- Completing the smooth graph in the product Hilbert space uses exactly
the energy norm on the original compactly supported smooth functions. -/
def energySubmodule {H : Subgroup Group} (d : VolumeFrame H) : Submodule ℂ (Ambient d) :=
  (Submodule.span ℂ {a | SmoothGraph d a}).topologicalClosure

abbrev EnergySpace {H : Subgroup Group} (d : VolumeFrame H) := ↥(energySubmodule d)

def scalarMap {H : Subgroup Group} (d : VolumeFrame H) :
    EnergySpace d →L[ℂ] ScalarL2 d :=
  (WithLp.fstL 2 ℂ _ _).comp (energySubmodule d).subtypeL

def gradientMap {H : Subgroup Group} (d : VolumeFrame H) :
    EnergySpace d →L[ℂ] GradientL2 d :=
  (WithLp.sndL 2 ℂ _ _).comp (energySubmodule d).subtypeL

/-- Mathlib's inner product is linear in the second slot. These forms are
linear in the source's first slot. -/
def l2Pair {H : Subgroup Group} {d : VolumeFrame H} (u v : ScalarL2 d) : ℂ :=
  ⟪v, u⟫_ℂ

def energyPair {H : Subgroup Group} {d : VolumeFrame H} (u v : EnergySpace d) : ℂ :=
  ⟪v.val, u.val⟫_ℂ

/-- Undo the orthonormal frame and the height normalization to recover the
ordinary partial derivative of the lift in any quotient chart. -/
def chartPartial {H : Subgroup Group} (d : VolumeFrame H)
    (g : GradientL2 d) (i : Fin 3) (p : Coordinates) : ℂ := by
  classical
  exact if hp : p ∈ upper then
    (∑ j : Fin 3, (d.frame ⟨p, hp⟩ j i : ℂ) *
      (g (project H ⟨p, hp⟩)) j) / (p 2 : ℂ)
  else 0

def IsWeakGradient {H : Subgroup Group} (d : VolumeFrame H)
    (u : ScalarL2 d) (g : GradientL2 d) : Prop :=
  ∀ (c : Chart H) (i : Fin 3) (φ : Coordinates → ℂ),
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ c.domain →
    (∫ p in c.domain, chartPartial d g i p * star (φ p)) =
      -(∫ p in c.domain, liftScalar (fun x => u x) p *
        star (partialDerivative i φ p))

/-- The actual cusp coordinates, with normalized horizontal Haar measure. -/
structure End (H : Subgroup Group) (m : Integer) (T : ℝ) where
  representative : Group
  lattice : AddSubgroup ℂ
  lattice_at : LatticeAt H m representative lattice
  open_region : IsOpen (cuspRegion H representative T)
  coord : (ℂ ⧸ lattice) × Set.Ioi T ≃ₜ ↥(cuspRegion H representative T)
  coord_lift : ∀ (p : Upper) (hp : p ∈ high T) (q : Upper),
    q.val = integralAction representative p.val →
    (coord ((QuotientAddGroup.mk (horizontal p.val) : ℂ ⧸ lattice), ⟨p.val 2, hp⟩)).val =
      project H q
  horizontalMeasure : Measure (ℂ ⧸ lattice)
  haar : horizontalMeasure.IsAddHaarMeasure
  probability : horizontalMeasure Set.univ = 1

structure Ends (H : Subgroup Group) (m : Integer) (T : ℝ) where
  count : ℕ
  endAt : Fin count → End H m T
  disjoint : Pairwise (fun i j =>
    Disjoint (cuspRegion H (endAt i).representative T) (cuspRegion H (endAt j).representative T))
  compact_core : IsCompact (⋃ i, cuspRegion H (endAt i).representative T)ᶜ

def tail {H : Subgroup Group} {m : Integer} {T : ℝ} (e : Ends H m T) (Y : ℝ) :
    Set (OrbitSpace H) :=
  ⋃ i, cuspRegion H (e.endAt i).representative Y

def horizontalMean {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : End H m T) (u : OrbitSpace H → ℂ) (y : Set.Ioi T) : ℂ :=
  ∫ z, u (e.coord (z, y)).val ∂e.horizontalMeasure

def HasZeroMeans {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : Ends H m T) {d : VolumeFrame H} (a : EnergySpace d) : Prop :=
  ∀ i, ∀ᵐ y ∂(Measure.comap Subtype.val (volume.restrict (Set.Ioi (2 * T)))),
    horizontalMean (e.endAt i) (fun x => scalarMap d a x) y = 0

def finiteRank {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (A : E →L[ℂ] F) : Prop :=
  FiniteDimensional ℂ (LinearMap.range A.toLinearMap)

def tailEstimate {H : Subgroup Group} {m : Integer} {T : ℝ}
    (d : VolumeFrame H) (e : Ends H m T) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ Y > 2 * T, ∀ u : EnergySpace d, HasZeroMeans e u →
    (∫ x in tail e Y, ‖scalarMap d u x‖ ^ 2 ∂d.measure) ≤ C * Y⁻¹ ^ 2 * ‖u‖ ^ 2

/-- A finite grid in a single chart, applied to one smoothly localized piece. -/
structure ChartGrid (H : Subgroup Group) (δ : ℝ) where
  chart : Chart H
  cutoff : Coordinates → ℝ
  smooth_cutoff : ContDiff ℝ ∞ cutoff
  compact_cutoff : HasCompactSupport cutoff
  supported_cutoff : tsupport cutoff ⊆ chart.domain
  count : ℕ
  lower : Fin count → Coordinates
  upperCorner : Fin count → Coordinates
  side : ∀ k i, lower k i < upperCorner k i ∧ upperCorner k i - lower k i ≤ δ
  contained : ∀ k, Set.Icc (lower k) (upperCorner k) ⊆ chart.domain
  disjoint : Pairwise (fun k l =>
    Disjoint {p : Coordinates | ∀ j, p j ∈ Set.Ioc (lower k j) (upperCorner k j)}
      {p : Coordinates | ∀ j, p j ∈ Set.Ioc (lower l j) (upperCorner l j)})

/-- The coordinate rectangles are half-open products of intervals. -/
def ChartGrid.box {H : Subgroup Group} {δ : ℝ} (g : ChartGrid H δ) (k : Fin g.count) :
    Set Coordinates := {p | ∀ j, p j ∈ Set.Ioc (g.lower k j) (g.upperCorner k j)}

def ChartGrid.boxImage {H : Subgroup Group} {δ : ℝ} (g : ChartGrid H δ) (k : Fin g.count) :
    Set (OrbitSpace H) := g.chart.chartMap '' {p : g.chart.domain | p.val ∈ g.box k}

def ChartGrid.average {H : Subgroup Group} {δ : ℝ} (g : ChartGrid H δ)
    (u : OrbitSpace H → ℂ) (k : Fin g.count) : ℂ :=
  (∏ j : Fin 3, (g.upperCorner k j - g.lower k j : ℝ))⁻¹ •
    ∫ p in g.box k, (g.cutoff p : ℂ) * liftScalar u p

def ChartGrid.approximate {H : Subgroup Group} {δ : ℝ} (g : ChartGrid H δ)
    (u : OrbitSpace H → ℂ) (x : OrbitSpace H) : ℂ :=
  ∑ k, (g.boxImage k).indicator (fun _ => g.average u k) x

def coreEstimate {H : Subgroup Group} {m : Integer} {T : ℝ}
    (d : VolumeFrame H) (e : Ends H m T) : Prop :=
  ∀ Y > 2 * T, ∃ C : ℝ, 0 ≤ C ∧ ∀ δ > 0,
    ∃ (n : ℕ) (grids : Fin n → ChartGrid H δ) (A : EnergySpace d →L[ℂ] ScalarL2 d),
      finiteRank A ∧
      (∀ u, ∀ᵐ x ∂d.measure.restrict (tail e Y)ᶜ, A u x =
        ∑ j, (grids j).approximate (fun z => scalarMap d u z) x) ∧
      (∀ u, ∀ᵐ x ∂d.measure.restrict (tail e Y), A u x = 0) ∧
      ∀ u, (∫ x in (tail e Y)ᶜ, ‖scalarMap d u x - A u x‖ ^ 2 ∂d.measure) ≤
        C * δ ^ 2 * ‖u‖ ^ 2


def finiteRankApproximation {H : Subgroup Group} (d : VolumeFrame H)
    (S : Submodule ℂ (EnergySpace d)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ↥S →L[ℂ] ScalarL2 d, FiniteDimensional ℂ (LinearMap.range A.toLinearMap) ∧
    ‖(scalarMap d).comp S.subtypeL - A‖ < ε

def volumeFrameStatement : Prop :=
  ∀ (H : Subgroup Group) (m : Integer), Geometry H m → Nonempty (VolumeFrame H)

def endsStatement : Prop :=
  ∀ (H : Subgroup Group) (m : Integer), Geometry H m → ∀ T : ℝ, 2 ≤ T →
    Nonempty (Ends H m T)

def smoothGraphStatement : Prop :=
  ∀ (H : Subgroup Group) (m : Integer), Geometry H m →
    ∀ (d : VolumeFrame H) (u : OrbitSpace H → ℂ), SmoothTest u →
    ∃ (g : OrbitSpace H → Gradient),
      MemLp u 2 d.measure ∧ MemLp g 2 d.measure ∧
      ∀ p : Upper, g (project H p) = smoothGradient d u p

def weakGradientStatement : Prop :=
  ∀ (H : Subgroup Group) (m : Integer), Geometry H m →
    ∀ d : VolumeFrame H, Function.Injective (scalarMap d) ∧
      ∀ a : EnergySpace d, IsWeakGradient d (scalarMap d a) (gradientMap d a)

def meanZeroStatement : Prop :=
  ∀ (H : Subgroup Group) (m : Integer), Geometry H m → ∀ T : ℝ, 2 ≤ T →
    ∀ (d : VolumeFrame H) (e : Ends H m T),
      ∃ S : Submodule ℂ (EnergySpace d), IsClosed (S : Set (EnergySpace d)) ∧
        ∀ u, u ∈ S ↔ HasZeroMeans e u

def tailStatement : Prop :=
  ∀ (H : Subgroup Group) (m : Integer), Geometry H m → ∀ T : ℝ, 2 ≤ T →
    ∀ (d : VolumeFrame H) (e : Ends H m T), tailEstimate d e

/-- Nonnegative real chart bumps whose positive locus covers an open
neighborhood of the compact set. -/
def cutoffCoverStatement : Prop :=
  ∀ (H : Subgroup Group) (m : Integer), Geometry H m →
    ∀ K : Set (OrbitSpace H), IsCompact K →
      ∃ (n : ℕ) (c : Fin n → Chart H) (b : Fin n → Coordinates → ℝ)
        (N : Set (OrbitSpace H)),
        (∀ j, ContDiff ℝ ∞ (b j) ∧ HasCompactSupport (b j) ∧
          tsupport (b j) ⊆ (c j).domain ∧ ∀ p, 0 ≤ b j p) ∧
        IsOpen N ∧ K ⊆ N ∧
        ∀ x ∈ N, ∃ (j : Fin n) (p : (c j).domain), (c j).chartMap p = x ∧ 0 < b j p.val

def coreStatement : Prop :=
  ∀ (H : Subgroup Group) (m : Integer), Geometry H m → ∀ T : ℝ, 2 ≤ T →
    ∀ (d : VolumeFrame H) (e : Ends H m T), coreEstimate d e

def approximationStatement : Prop :=
  ∀ (H : Subgroup Group) (m : Integer), Geometry H m → ∀ T : ℝ, 2 ≤ T →
    ∀ (d : VolumeFrame H) (e : Ends H m T) (S : Submodule ℂ (EnergySpace d)),
      (∀ u, u ∈ S ↔ HasZeroMeans e u) → finiteRankApproximation d S

end
end LocalUniformity.Eisenstein.ZEnergySpec
