import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HopfRinow
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.LengthDistance
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GeodesicBasic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.LeviCivitaBasic
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0301
import Batteries.Tactic.OpenPrivate

open Set Filter
open scoped ContDiff Manifold
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.MaximalFlowData (CurveFamily)
open P202.ConnectionData P202.MetricData
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.GeodesicDefs Specs.GeoEleven.GenomeMetrics
open Specs.GeoEleven.LengthDistance Specs.GeoEleven.LeviCivitaBasic Specs.GeoEleven.HopfRinow

namespace GeoEleven.HopfRinow

open GenomeAtlas (Matches)
open GenomeTangent (Evaluates totalEquiv)
open P202.Geometry.CompleteExponentialMinimizers (geodesicRepresentative)
open private comparison from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.LeviCivitaBasic
open private transferFamily transfer_maximal
  from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GeodesicBasic

noncomputable section

set_option maxHeartbeats 1000000

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
  {n : ℕ} {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}

local notation "I" => 𝓘(ℝ, E)
local notation "Conn" => AffineConnectionValue (M := M) I
local notation "Metric" => RiemannianMetricData (M := M) I
local notation "Phase" => P202.GeodesicData.Phase

omit [T2Space M] [SecondCountableTopology M] in
private theorem connection_eq {D B : Connection (tangentBundle S)}
    (h : D.cov = B.cov) : D = B := by
  cases D
  cases B
  cases h
  rfl

private theorem compatibleGeodesics (a : E ≃L[ℝ] Euclidean n) (hS : Matches a S)
    (g : Metric) (C : Conn) (hC : IsLeviCivitaValue g C) :
    ∃ (L : FiberComparison E S) (G : P202.MetricData.RiemannianMetric S)
      (D : Connection (tangentBundle S)),
      (∀ p, Evaluates p (L p)) ∧ PairingsAgree L g G ∧ P202.LeviCivitaData.IsLeviCivita G D ∧
      ∀ (γ : ℝ → M) (V : (t : ℝ) → TangentSpace I (γ t)) (s : Set ℝ),
        IsOpen s → (IsGeodesicOnValue C γ V s ↔
          P202.GeodesicData.IsGeodesicOn S D s (fun t => ⟨γ t, L (γ t) (V t)⟩)) := by
  obtain ⟨L, F, A, hL, hF, hcov, _, _, hgeo⟩ := GenomeCurveDerivative.comparison a S hS
  obtain ⟨K, H, B, e, hK, hH, hB, hp, hlc, _⟩ := comparison a S hS
  have hKL : K = L := by
    funext p
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    obtain ⟨r, hr⟩ : ∃ r : M → ℝ, Germ.ofFun r = u.val := Quotient.exists_rep u.val
    exact (hK p v u r hr).trans (hL p v u r hr).symm
  subst K
  have hHF : H = F := by
    apply LinearEquiv.ext
    intro X
    apply Subtype.ext
    exact funext fun p => (hH X p).trans (hF X p).symm
  subst H
  have hBA : B C = A C := by
    apply connection_eq
    apply LinearMap.ext
    intro X
    obtain ⟨X, rfl⟩ := F.surjective X
    apply LinearMap.ext
    intro Y
    obtain ⟨Y, rfl⟩ := F.surjective Y
    exact (hB C X Y).symm.trans (hcov C X Y)
  exact ⟨L, e g, A C, hL, hp g, hBA ▸ (hlc g C).mp hC, hgeo C⟩

omit [T2Space M] [SecondCountableTopology M] [FiniteDimensional ℝ E] in
private theorem geodesicallyComplete_iff (C : Conn) (D : Connection (tangentBundle S))
    (L : FiberComparison E S)
    (hgeo : ∀ (γ : ℝ → M) (V : (t : ℝ) → TangentSpace I (γ t)) (s : Set ℝ),
      IsOpen s → (IsGeodesicOnValue C γ V s ↔
        P202.GeodesicData.IsGeodesicOn S D s (fun t => ⟨γ t, L (γ t) (V t)⟩)))
    (F : CurveFamily (Phase S)) (hF : P202.GeodesicData.IsMaximalFamily S D F) :
    P202.HopfRinowData.GeodesicallyComplete S D ↔ GeodesicallyCompleteValue C := by
  let Q := totalEquiv (E := E) (S := S) L
  constructor
  · intro h p v
    let w : TangentBundle I M := ⟨p, v⟩
    let F' := transferFamily L F
    have hF' := transfer_maximal L C D hgeo F hF w
    have hI : (F'.interval w).carrier = univ := h _ _ _ (hF (Q w))
    exact ⟨fun t => (F'.curve w t).proj, fun t => (F'.curve w t).2,
      hI ▸ hF'.2.2.1, hF'.2.1⟩
  · intro h w J r hr
    obtain ⟨γ, V, hg, hinit⟩ := h w.1 ((L w.1).symm w.2)
    let K : D13Unified.OpenTimeInterval :=
      ⟨⟨univ, ⟨0, mem_univ 0⟩, ordConnected_univ⟩, isOpen_univ⟩
    let z : ℝ → Phase S := fun t => ⟨γ t, L (γ t) (V t)⟩
    have hz : z 0 = w := (congrArg Q hinit).trans (Q.apply_symm_apply w)
    refine Set.eq_univ_of_forall fun t => ?_
    exact (hr.2.2.2 K z (mem_univ 0) hz ((hgeo γ V univ isOpen_univ).mp hg)).1 (mem_univ t)

theorem hopfRinow : hopfRinowType := by
  intro E M _ _ _ _ _ _ _ _ _ g C hC
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) a
  obtain ⟨L, G, D, hL, hp, hLC, hgeo⟩ := compatibleGeodesics a hS g C hC
  obtain ⟨F, hF⟩ := Geo0701.C0105.family_exists S D
  have hr := Geo0701.C0301.hopfRinow S G D hLC
  have hcomplete := LengthDistance.complete_iff hS L hL g G hp
  have hdist := LengthDistance.distance_agrees hS L hL g G hp
  refine ⟨hcomplete.trans (hr.1.trans (geodesicallyComplete_iff C D L hgeo F hF)),
    hcomplete.trans (hr.2.1.trans ?_)⟩
  simp only [ClosedBoundedCompact, hdist]

theorem minimizingGeodesic : minimizingGeodesicType := by
  intro E M _ _ _ _ _ _ _ _ _ g C hC hc p q
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) a
  obtain ⟨L, G, D, hL, hp, hLC, hgeo⟩ := compatibleGeodesics a hS g C hC
  obtain ⟨F, hF⟩ := Geo0701.C0105.family_exists S D
  have hcG := (LengthDistance.complete_iff hS L hL g G hp).mp hc
  have hglobal := (Geo0701.C0301.hopfRinow S G D hLC).1.mp hcG
  obtain ⟨v, hend, hnorm⟩ := Geo0701.C0301.minimizingInitialVectorExists G D hLC hcG F hF p q
  let w : Phase S := ⟨p, v⟩
  let J := F.interval w
  let z := F.curve w
  let γ (t : ℝ) := (z t).1
  let V (t : ℝ) := (L (γ t)).symm (z t).2
  have hinit : z 0 = w := (hF w).2.1
  have hJ : J.carrier = univ := hglobal w J z (hF w)
  have hsol : P202.GeodesicData.IsGeodesicOn S D J.carrier z := (hF w).2.2.1
  have hz : (fun t => (⟨γ t, L (γ t) (V t)⟩ : Phase S)) = z := by
    funext t
    exact Sigma.ext rfl (heq_of_eq ((L (γ t)).apply_symm_apply (z t).2))
  have hg : IsGeodesicOnValue C γ V univ := by
    apply (hgeo γ V univ isOpen_univ).mpr
    rw [hz, ← hJ]
    exact hsol
  let η := geodesicRepresentative D J z hsol (a := 0) (b := 1) (by norm_num)
    (by rw [hJ]; exact subset_univ _)
  have hpiece := (LengthDistance.piecewiseC1_iff hS 0 1 γ).mpr ⟨η, rfl⟩
  have hdist := LengthDistance.distance_agrees hS L hL g G hp p q
  have hspeed (t : ℝ) : speedDef g γ t = distanceDef g p q := by
    obtain ⟨B, hB, hBV⟩ := hg.1 t (mem_univ t)
    have hder := (hB.hasMFDerivAt (by simp)).mfderiv
    have hvel : mfderiv 𝓘(ℝ) 𝓘(ℝ, E) γ t (1 : ℝ) = V t := by
      rw [hder]
      exact hBV
    have ht : t ∈ J.carrier := by rw [hJ]; exact mem_univ t
    have hn := P202.Geometry.GeodesicIVP.speed_is_constant G D hLC J z hsol ht (hF w).1
    have hn0 := congrArg (fun x : Phase S => tangentNorm G x.1 x.2) hinit
    calc
      speedDef g γ t = tangentNorm G (z t).1 (z t).2 := by
        unfold speedDef tangentNorm
        rw [hvel]
        change Real.sqrt (g.inner (γ t) (V t) (V t)) = _
        rw [← hp (γ t) (V t) (V t)]
        simp [V, γ]
      _ = tangentNorm G (z 0).1 (z 0).2 := hn
      _ = tangentNorm G p v := hn0
      _ = distanceDef g p q := hnorm.trans hdist.symm
  refine ⟨γ, V, hg, congrArg Sigma.fst hinit, hend, hpiece, hspeed, ?_⟩
  unfold lengthDef
  rw [intervalIntegral.integral_congr (g := fun _ => distanceDef g p q) (fun t _ => hspeed t)]
  simp

end
end GeoEleven.HopfRinow
