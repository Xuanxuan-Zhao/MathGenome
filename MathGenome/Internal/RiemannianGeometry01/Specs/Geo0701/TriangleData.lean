import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteExponentialMinimizers
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0701.TriangleData
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
open P202.CompleteExponentialData P202.CurveData
open P202.Geometry
open Set

universe u v

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
  {C : Connection (tangentBundle S)} {p q r : M}

/-- An oriented geodesic side on the compact interval of length the endpoint
distance. Its extension supplies genuine endpoint velocities. -/
structure Side (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (p q : M) where
  leviCivita : IsLeviCivita g C
  domain : D13Unified.OpenTimeInterval
  phase : ℝ → Phase S
  segment_subset : Icc 0 (lengthDistance g p q) ⊆ domain.carrier
  geodesic : IsGeodesicOn S C domain.carrier phase
  start_eq : (phase 0).1 = p
  end_eq : (phase (lengthDistance g p q)).1 = q
  unit_speed : 0 < lengthDistance g p q →
    ∀ t ∈ Icc 0 (lengthDistance g p q), tangentNorm g (phase t).1 (phase t).2 = 1
  constant_of_zero : lengthDistance g p q = 0 →
    ∀ t ∈ Icc 0 (lengthDistance g p q), phase t = ⟨p, 0⟩

/-- The three sides go cyclically from 0 to 1, from 1 to 2, and from 2 to 0. -/
structure Triangle (g : RiemannianMetric S) (C : Connection (tangentBundle S)) where
  vertex : Fin 3 → M
  side : (i : Fin 3) → Side g C (vertex i) (vertex (i + 1))

def sideType := type_of% @Side
def triangleType := type_of% @Triangle

abbrev sideValue : sideType := @Side
abbrev triangleValue : triangleType := @Triangle

noncomputable def Side.length (_s : Side g C p q) : ℝ := lengthDistance g p q

def Side.point (s : Side g C p q) (t : ℝ) : M := (s.phase t).1

def Side.initialVelocity (s : Side g C p q) : TangentSpace S p :=
  s.start_eq ▸ (s.phase 0).2

def Side.reversedPhase (s : Side g C p q) : ℝ → Phase S :=
  affineCurve S s.phase (-1) s.length

/-- Reverse the chosen side by the affine map t ↦ L - t. -/
def Side.reverse (s : Side g C p q) : Side g C q p := by
  have hL : lengthDistance g q p = s.length :=
    CompleteExponentialMinimizers.lengthDistance_comm g q p
  have href {t : ℝ} (ht : t ∈ Icc 0 (lengthDistance g q p)) :
      (-1 : ℝ) * t + s.length ∈ Icc 0 s.length := by
    rw [hL] at ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine {
    leviCivita := s.leviCivita
    domain := GeodesicIVP.affineInterval s.domain (-1) s.length (neg_ne_zero.mpr one_ne_zero)
    phase := s.reversedPhase
    segment_subset := fun _ ht => s.segment_subset (href ht)
    geodesic := GeodesicIVP.geodesic_affine C (-1) s.length s.geodesic
    start_eq := ?_
    end_eq := ?_
    unit_speed := ?_
    constant_of_zero := ?_ }
  · simpa [Side.reversedPhase, affineCurve, Side.length] using s.end_eq
  · have htime : (-1 : ℝ) * lengthDistance g q p + s.length = 0 := by rw [hL]; ring
    simpa only [Side.reversedPhase, affineCurve, htime] using s.start_eq
  · intro hpos t ht
    rw [hL] at hpos
    simpa only [Side.reversedPhase, affineCurve, SmoothMetrics.tangentNorm_smul,
      abs_neg, abs_one, one_mul] using s.unit_speed hpos _ (href ht)
  · intro hz t ht
    rw [hL] at hz
    have hphase := s.constant_of_zero hz _ (href ht)
    have hpq : p = q := by
      have hend := s.constant_of_zero hz s.length ⟨by rw [hz], le_rfl⟩
      exact (congrArg (fun z : Phase S => z.1) hend).symm.trans s.end_eq
    change (⟨(s.phase ((-1 : ℝ) * t + s.length)).1,
      (-1 : ℝ) • (s.phase ((-1 : ℝ) * t + s.length)).2⟩ : Phase S) = ⟨q, 0⟩
    rw [hphase, hpq, smul_zero]

/-- Both sides are directed out of the common vertex. -/
noncomputable def includedAngle (s : Side g C p q) (t : Side g C p r)
    (_hs : 0 < s.length) (_ht : 0 < t.length) : ℝ :=
  Real.arccos (pairing g p s.initialVelocity t.initialVelocity)

noncomputable def Triangle.perimeter (T : Triangle g C) : ℝ :=
  (T.side 0).length + (T.side 1).length + (T.side 2).length

variable {m : ℕ} {N : Type v} [TopologicalSpace N]
  {S' : SmoothManifold m .euclidean N} {g' : RiemannianMetric S'}
  {C' : Connection (tangentBundle S')} {p' q' : N}

def Matches (T : Triangle g C) (T' : Triangle g' C') : Prop :=
  ∀ i, (T.side i).length = (T'.side i).length

/-- Both points are reached at the same arclength from the initial endpoints.
Reverse both orientations to use the terminal endpoints. -/
def CorrespondingPoints (s : Side g C p q) (t : Side g' C' p' q')
    (x : M) (y : N) : Prop :=
  ∃ a ∈ Icc 0 s.length ∩ Icc 0 t.length, s.point a = x ∧ t.point a = y

def lengthType := type_of% @Side.length
def pointType := type_of% @Side.point
def initialVelocityType := type_of% @Side.initialVelocity
def reversedPhaseType := type_of% @Side.reversedPhase
def includedAngleType := type_of% @includedAngle
def perimeterType := type_of% @Triangle.perimeter
def matchesType := type_of% @Matches
def correspondingPointsType := type_of% @CorrespondingPoints

def reverseType := type_of% @Side.reverse

/-- Every subinterval carries its arclength as the intrinsic distance. -/
def distanceAlongType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} {p q : M} (s : Side g C p q)
    {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ s.length →
      lengthDistance g (s.point a) (s.point b) = b - a

/-- The parametrization realizes the P202 infimum over piecewise C¹ curves. -/
def realizesLengthType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} {p q : M} (s : Side g C p q),
    ∃ γ : PiecewiseC1Curve S 0 s.length, EqOn γ s.point (Icc 0 s.length) ∧
      P202.CurveData.length g γ = lengthDistance g p q

def angleRangeType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} {p q r : M}
    (s : Side g C p q) (t : Side g C p r) (hs : 0 < s.length) (ht : 0 < t.length),
    includedAngle s t hs ht ∈ Icc 0 Real.pi

end Specs.Geo0701.TriangleData
