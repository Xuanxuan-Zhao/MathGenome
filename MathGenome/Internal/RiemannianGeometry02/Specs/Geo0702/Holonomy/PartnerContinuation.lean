import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.PartnerData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Complete

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Holonomy.PartnerContinuation

open Set
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.GeodesicData P202.MetricData P202.CompletenessData
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Holonomy.PartnerData

universe u v
variable {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {g : RiemannianMetric S} {h : RiemannianMetric T}

def restrictValue {C : Connection (tangentBundle S)} {a b c d : ℝ}
    (γ : Segment C a b) (hcd : c < d) (hs : Icc c d ⊆ Icc a b) : Segment C c d :=
  ⟨hcd, fun t => γ.phase ⟨t, hs t.property⟩, by
    obtain ⟨J, z, hz, hg, he⟩ := γ.extends_geodesic
    exact ⟨J, z, hs.trans hz, hg, fun t => he ⟨t, hs t.property⟩⟩⟩

/-- The source and target transports conjugate the map at the start of a segment. -/
def advanceValue {a b : ℝ} (γ : Segment (leviCivitaConnectionValue g) a b)
    (δ : Segment (leviCivitaConnectionValue h) a b) (s t : Icc a b)
    (A : TangentIsometry g h (γ.phase s).1 (δ.phase s).1) :
    TangentIsometry g h (γ.phase t).1 (δ.phase t).1 :=
  ((segmentTransportValue g γ s t).symm.trans A).trans (segmentTransportValue h δ s t)

def PartnerExistsUnique (g : RiemannianMetric S) (h : RiemannianMetric T)
    [ConnectedSpace N] : Prop :=
  LengthMetricComplete h →
  ∀ {p : M} {q : N} (I : TangentIsometry g h p q)
    (γ : Broken (leviCivitaConnectionValue g)), γ.point 0 = p →
    ∃! δ, IsGeodesicPartner I γ δ

def SegmentExistsUnique (h : RiemannianMetric T) [ConnectedSpace N] : Prop :=
  LengthMetricComplete h → ∀ {a b : ℝ}, a < b → ∀ w : Phase T,
    ∃! δ : Segment (leviCivitaConnectionValue h) a b, δ.phase δ.left = w

def SegmentVelocity (g : RiemannianMetric S) : Prop :=
  ∀ {a b : ℝ} (γ : Segment (leviCivitaConnectionValue g) a b) (s t : Icc a b),
    (segmentTransportValue g γ s t).val (γ.phase s).2 = (γ.phase t).2

def RestrictedTransport (g : RiemannianMetric S) : Prop :=
  ∀ {a b c d : ℝ} (γ : Segment (leviCivitaConnectionValue g) a b)
    (hcd : c < d) (hs : Icc c d ⊆ Icc a b) (s t : Icc c d),
    segmentTransportValue g (restrictValue γ hcd hs) s t =
      segmentTransportValue g γ ⟨s, hs s.property⟩ ⟨t, hs t.property⟩

/-- The affine reversal has the same interval and negates the original phase velocity. -/
def reverseTime {a b : ℝ} (t : Icc a b) : Icc a b :=
  ⟨a + b - t, ⟨by linarith [t.property.2], by linarith [t.property.1]⟩⟩

def ReversedTransport (g : RiemannianMetric S) : Prop :=
  ∀ {a b : ℝ} (γ : Segment (leviCivitaConnectionValue g) a b),
    ∃ (ρ : Segment (leviCivitaConnectionValue g) a b)
      (hp : ∀ s : Icc a b, (ρ.phase s).1 = (γ.phase (reverseTime s)).1),
      (∀ s : Icc a b, HEq (ρ.phase s).2
        (-(γ.phase (reverseTime s)).2)) ∧
      ∀ s t : Icc a b, (segmentTransportValue g ρ s t).reindex (hp s) (hp t) =
        segmentTransportValue g γ (reverseTime s) (reverseTime t)

def AdvanceComposition (g : RiemannianMetric S) (h : RiemannianMetric T) : Prop :=
  ∀ {a b : ℝ} (γ : Segment (leviCivitaConnectionValue g) a b)
    (δ : Segment (leviCivitaConnectionValue h) a b) (r s t : Icc a b)
    (A : TangentIsometry g h (γ.phase r).1 (δ.phase r).1),
    advanceValue γ δ s t (advanceValue γ δ r s A) = advanceValue γ δ r t A

def AdvanceRefl (g : RiemannianMetric S) (h : RiemannianMetric T) : Prop :=
  ∀ {a b : ℝ} (γ : Segment (leviCivitaConnectionValue g) a b)
    (δ : Segment (leviCivitaConnectionValue h) a b) (s : Icc a b)
    (A : TangentIsometry g h (γ.phase s).1 (δ.phase s).1), advanceValue γ δ s s A = A

def AdvanceVelocity (g : RiemannianMetric S) (h : RiemannianMetric T) : Prop :=
  ∀ {a b : ℝ} (γ : Segment (leviCivitaConnectionValue g) a b)
    (δ : Segment (leviCivitaConnectionValue h) a b) (s t : Icc a b)
    (A : TangentIsometry g h (γ.phase s).1 (δ.phase s).1),
    A.val (γ.phase s).2 = (δ.phase s).2 →
      (advanceValue γ δ s t A).val (γ.phase t).2 = (δ.phase t).2

/-- Concatenating a matching pair of segments to a witness of attainability. -/
def AttainableAdvance (g : RiemannianMetric S) (h : RiemannianMetric T) : Prop :=
  ∀ {p x : M} {q y : N} (I : TangentIsometry g h p q) (A : TangentIsometry g h x y),
    Attainable I x y A →
    ∀ {a b : ℝ} (γ : Segment (leviCivitaConnectionValue g) a b)
      (δ : Segment (leviCivitaConnectionValue h) a b)
      (hx : (γ.phase γ.left).1 = x) (hy : (δ.phase δ.left).1 = y),
      let B := A.reindex hx.symm hy.symm
      B.val (γ.phase γ.left).2 = (δ.phase δ.left).2 →
      ∀ t : Icc a b, Attainable I (γ.phase t).1 (δ.phase t).1
        (advanceValue γ δ γ.left t B)

def PartnerExistsUniqueStatement : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N} (g : RiemannianMetric S) (h : RiemannianMetric T) [ConnectedSpace N], PartnerExistsUnique g h

def SegmentExistsUniqueStatement : Prop :=
  ∀ {m : ℕ} {N : Type v} [TopologicalSpace N] {T : SmoothManifold m .euclidean N} (h : RiemannianMetric T) [ConnectedSpace N], SegmentExistsUnique h

def SegmentVelocityStatement : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S), SegmentVelocity g

def RestrictedTransportStatement : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S), RestrictedTransport g

def ReversedTransportStatement : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S), ReversedTransport g

def AdvanceCompositionStatement : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N} (g : RiemannianMetric S) (h : RiemannianMetric T) , AdvanceComposition g h

def AdvanceReflStatement : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N} (g : RiemannianMetric S) (h : RiemannianMetric T) , AdvanceRefl g h

def AdvanceVelocityStatement : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N} (g : RiemannianMetric S) (h : RiemannianMetric T) , AdvanceVelocity g h

def AttainableAdvanceStatement : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N] {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N} (g : RiemannianMetric S) (h : RiemannianMetric T) , AttainableAdvance g h


def advanceType := type_of% (@advanceValue.{u,v})
def restrictType := type_of% (@restrictValue.{u})

def AdvanceRestrictStatement : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    (g : RiemannianMetric S) (h : RiemannianMetric T)
    {a b c d : ℝ} (γ : Segment (leviCivitaConnectionValue g) a b)
    (δ : Segment (leviCivitaConnectionValue h) a b)
    (hcd : c < d) (hs : Icc c d ⊆ Icc a b) (s t : Icc c d)
    (A : TangentIsometry g h (γ.phase ⟨s, hs s.property⟩).1 (δ.phase ⟨s, hs s.property⟩).1),
    advanceValue (restrictValue γ hcd hs) (restrictValue δ hcd hs) s t A =
      advanceValue γ δ ⟨s, hs s.property⟩ ⟨t, hs t.property⟩ A

def AdvanceReverseStatement : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    (g : RiemannianMetric S) (h : RiemannianMetric T)
    {a b : ℝ} (γ : Segment (leviCivitaConnectionValue g) a b)
    (δ : Segment (leviCivitaConnectionValue h) a b)
    (A : TangentIsometry g h (γ.phase γ.left).1 (δ.phase δ.left).1),
    A.val (γ.phase γ.left).2 = (δ.phase δ.left).2 →
    ∃ (ρ : Segment (leviCivitaConnectionValue g) a b)
      (σ : Segment (leviCivitaConnectionValue h) a b)
      (eg : ∀ s : Icc a b, ρ.phase s =
        ⟨(γ.phase (reverseTime s)).1, -(γ.phase (reverseTime s)).2⟩)
      (eh : ∀ s : Icc a b, σ.phase s =
        ⟨(δ.phase (reverseTime s)).1, -(δ.phase (reverseTime s)).2⟩)
      (hg₀ : (ρ.phase ρ.left).1 = (γ.phase γ.right).1)
      (hh₀ : (σ.phase σ.left).1 = (δ.phase δ.right).1)
      (hg₁ : (ρ.phase ρ.right).1 = (γ.phase γ.left).1)
      (hh₁ : (σ.phase σ.right).1 = (δ.phase δ.left).1),
      let B := (advanceValue γ δ γ.left γ.right A).reindex hg₀.symm hh₀.symm
      B.val (ρ.phase ρ.left).2 = (σ.phase σ.left).2 ∧
        (advanceValue ρ σ ρ.left ρ.right B).reindex hg₁ hh₁ = A

/-- On a matching mesh the entire prefix at each break realizes the
corresponding transported isometry, including the initial break. -/
def PartnerAttainableAtBreakStatement : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {p : M} {q : N} (I : TangentIsometry g h p q)
    (γ : Broken (leviCivitaConnectionValue g)) (δ : Broken (leviCivitaConnectionValue h))
    (H : IsGeodesicPartner I γ δ) (i : Fin (γ.pieces+1)),
    let j := i.cast (congrArg Nat.succ H.pieces_eq)
    Attainable I (γ.point i) (δ.point j)
      (transportedIsometryValue I γ δ H.source_start H.target_start i j)

def AttainableCurvatureAlongStatement : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {p x : M} {q y : N} (I : TangentIsometry g h p q) (A : TangentIsometry g h x y),
    AttainableCurvatureAgreement I → Attainable I x y A →
    ∀ {a b : ℝ} (γ : Segment (leviCivitaConnectionValue g) a b)
      (δ : Segment (leviCivitaConnectionValue h) a b)
      (hx : (γ.phase γ.left).1 = x) (hy : (δ.phase δ.left).1 = y),
      let B := A.reindex hx.symm hy.symm
      B.val (γ.phase γ.left).2 = (δ.phase δ.left).2 →
      ∀ (t : Icc a b) (X Y Z : TangentSpace S (γ.phase t).1),
        let At := (advanceValue γ δ γ.left t B).val
        At ((riemannianCurvatureValue g).val (γ.phase t).1 X Y Z) =
          (riemannianCurvatureValue h).val (δ.phase t).1 (At X) (At Y) (At Z)


/-- Cutting at an interior time supplies the correct velocity for restarting,
and the composite has the original terminal transported isometry. -/
def SubdivideAdvanceStatement : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    (g : RiemannianMetric S) (h : RiemannianMetric T)
    {a b c : ℝ} (γ : Segment (leviCivitaConnectionValue g) a b)
    (δ : Segment (leviCivitaConnectionValue h) a b)
    (hac : a < c) (hcb : c < b)
    (A : TangentIsometry g h (γ.phase γ.left).1 (δ.phase δ.left).1),
    A.val (γ.phase γ.left).2 = (δ.phase δ.left).2 →
    let γ₁ := restrictValue γ hac (Icc_subset_Icc le_rfl hcb.le)
    let δ₁ := restrictValue δ hac (Icc_subset_Icc le_rfl hcb.le)
    let γ₂ := restrictValue γ hcb (Icc_subset_Icc hac.le le_rfl)
    let δ₂ := restrictValue δ hcb (Icc_subset_Icc hac.le le_rfl)
    let B := advanceValue γ₁ δ₁ γ₁.left γ₁.right A
    B.val (γ₂.phase γ₂.left).2 = (δ₂.phase δ₂.left).2 ∧
      advanceValue γ₂ δ₂ γ₂.left γ₂.right B = advanceValue γ δ γ.left γ.right A

def AttainableExtendStatement : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    [ConnectedSpace N] {g : RiemannianMetric S} {h : RiemannianMetric T},
    LengthMetricComplete h →
    ∀ {p x : M} {q y : N} (I : TangentIsometry g h p q) (A : TangentIsometry g h x y),
    Attainable I x y A →
    ∀ {a b : ℝ} (γ : Segment (leviCivitaConnectionValue g) a b) (hx : (γ.phase γ.left).1 = x),
    ∃ δ : Segment (leviCivitaConnectionValue h) a b,
      ∃ hy : (δ.phase δ.left).1 = y,
        let B := A.reindex hx.symm hy.symm
        B.val (γ.phase γ.left).2 = (δ.phase δ.left).2 ∧
        ∀ t : Icc a b, Attainable I (γ.phase t).1 (δ.phase t).1
          (advanceValue γ δ γ.left t B)

end Specs.Geo0702.Holonomy.PartnerContinuation
