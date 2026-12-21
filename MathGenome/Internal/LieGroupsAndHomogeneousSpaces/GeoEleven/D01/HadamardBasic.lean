import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.HadamardBasic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.HopfRinow
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NormalCoordinates
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0411
import Batteries.Tactic.OpenPrivate

open Set
open scoped ContDiff Manifold
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open P202.ConnectionData P202.ExponentialData P202.ExponentialPullbackData
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs
open Specs.GeoEleven.GeodesicDefs Specs.GeoEleven.LeviCivitaBasic Specs.GeoEleven.GenomeMetrics
open Specs.GeoEleven.LengthDistance Specs.GeoEleven.NormalCoordinates
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.PartnerData

namespace GeoEleven.HadamardBasic

open private transferFamily transfer_maximal transfer_radial from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GeodesicBasic
open private exp_compare from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.NormalCoordinates

noncomputable section

set_option maxHeartbeats 400000

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {n : ℕ} {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}

local notation "IE" => 𝓘(ℝ, E)
local notation "Conn" => AffineConnectionValue (M := M) IE
local notation "Phase" => P202.GeodesicData.Phase

/-- Express a diffeomorphism defined on the affine fiber in Mathlib tangent coordinates. -/
private theorem transportDiffeomorphism [FiniteDimensional ℝ E]
    (a : E ≃L[ℝ] Euclidean n) (hS : GenomeAtlas.Matches a S)
    (p : M) (L : FiberComparison E S) (A : AffineFiberModel S p) :
    letI := A.topology
    ∀ D : SmoothManifolds.MapData.Diffeomorph A.manifold.smoothStructure.val S.smoothStructure.val,
      ∃ d : E ≃ₘ⟮IE, IE⟯ M,
        ∀ v : E, d v = D.toEquiv (L p ((tangentSpaceCastModel IE p).symm v)) := by
  letI := A.topology
  intro D
  let l := (tangentSpaceCastModel IE p).symm.toLinearEquiv.trans (L p)
  let B : E ≃L[ℝ] Euclidean n := (l.trans A.coordinates).toContinuousLinearEquiv
  obtain ⟨T, hT⟩ := GenomeAtlas.toGenome (M := E) B
  let c := GenomeAtlas.chart B (OpenPartialHomeomorph.refl E)
  have hc : c ∈ T.smoothStructure.val := by
    rw [hT]
    exact ⟨_, IsManifold.chart_mem_maximalAtlas (I := IE) (n := ∞) (0 : E), rfl⟩
  have hcS : c.source = univ := rfl
  have hcT : c.target = univ := by simp [c, GenomeAtlas.chart]
  have hAT : A.chart.target = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨w, hw⟩ := A.coordinates.surjective z.val
    have hzw : A.chart w = z := Subtype.ext ((A.chart_value w).trans hw)
    rw [← hzw]
    exact A.chart.map_source (A.chart_source ▸ mem_univ w)
  obtain ⟨U, hU⟩ := P202.Geometry.CartanHadamard.diffeomorphism_of_global_chart
    A.manifold A.chart A.chart_mem A.chart_source hAT
  obtain ⟨V, hV⟩ := P202.Geometry.CartanHadamard.diffeomorphism_of_global_chart T c hc hcS hcT
  have hmid : IsAtlas ({P202.CartanHadamardData.euclideanChart n} :
      Set (ModelChart n .euclidean (Euclidean n))) := by
    intro x
    exact ⟨_, mem_singleton _, mem_univ _⟩
  let e := (V.toEquiv.trans U.toEquiv.symm).trans D.toEquiv
  have hf : SmoothManifolds.MapData.IsSmoothMap T S e :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ A.manifold.smoothStructure.property.1.1 _ _
      (SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ hmid _ _
        V.contDiff_toFun U.contDiff_invFun) D.contDiff_toFun
  have hg : SmoothManifolds.MapData.IsSmoothMap S T e.symm :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ hmid _ _
      (SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _ A.manifold.smoothStructure.property.1.1 _ _
        D.contDiff_invFun U.contDiff_toFun) V.contDiff_invFun
  refine ⟨⟨e, (GenomeAtlas.smoothMaps hT hS e).1.mpr hf,
    (GenomeAtlas.smoothMaps hS hT e.symm).1.mpr hg⟩, fun v => ?_⟩
  change D.toEquiv (U.toEquiv.symm (V.toEquiv v)) = D.toEquiv (l v)
  congr 1
  apply U.toEquiv.injective
  rw [Equiv.apply_symm_apply, hU, hV, A.chart_value]
  rfl

private theorem comparisonGeodesic [FiniteDimensional ℝ E]
    [T2Space M] [SecondCountableTopology M]
    (a : E ≃L[ℝ] Euclidean n) (hS : GenomeAtlas.Matches a S)
    (L : FiberComparison E S) (F : SmoothVectorFieldValue (M := M) IE ≃ₗ[ℝ] Field S)
    (D : Conn ≃ Connection (tangentBundle S))
    (hL : ∀ p, GenomeTangent.Evaluates p (L p))
    (hF : ∀ X p, (F X).val p = L p (X p))
    (hD : ∀ C X Y, F (C.cov X Y) = (D C).cov (F X) (F Y))
    (C : Conn) (γ : ℝ → M) (V : (t : ℝ) → TangentSpace IE (γ t)) (s : Set ℝ)
    (hs : IsOpen s) :
    IsGeodesicOnValue C γ V s ↔
      P202.GeodesicData.IsGeodesicOn S (D C) s (fun t => ⟨γ t, L (γ t) (V t)⟩) := by
  obtain ⟨K, H, B, hK, hH, hB, _, _, hgeo⟩ := GenomeCurveDerivative.comparison a S hS
  have hKL : K = L := by
    funext p
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    apply LinearMap.ext
    intro u
    obtain ⟨r, hr⟩ := Quotient.exists_rep u.val
    exact (hK p v u r hr).trans (hL p v u r hr).symm
  subst K
  have hHF : H = F := by
    apply LinearEquiv.ext
    intro X
    apply Subtype.ext
    exact funext fun p => (hH X p).trans (hF X p).symm
  subst H
  have hBD : B C = D C := by
    apply P202.Geometry.LeviCivita.connection_ext
    intro X Y p
    obtain ⟨X', rfl⟩ := F.surjective X
    obtain ⟨Y', rfl⟩ := F.surjective Y
    exact congrArg (fun Z => Z.val p) ((hB C X' Y').symm.trans (hD C X' Y'))
  rw [← hBD]
  exact hgeo C γ V s hs

private theorem independentPair_of_map {V W : Type*}
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W] [Module ℝ W]
    (e : V →ₗ[ℝ] W) (v w : V) (h : LinearIndependent ℝ ![e v, e w]) :
    LinearIndependent ℝ ![v, w] := by
  apply LinearIndependent.of_comp e
  have he : e ∘ ![v, w] = ![e v, e w] := by
    funext i
    fin_cases i <;> rfl
  rwa [he]

private theorem nonpositive_of_equiv {V W : Type*}
    [AddCommMonoid V] [Module ℝ V] [AddCommMonoid W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W)
    (f : ∀ (x y : V), LinearIndependent ℝ ![x, y] → ℝ)
    (g : ∀ (x y : W), LinearIndependent ℝ ![x, y] → ℝ)
    (hagrees : ∀ x y h, ∃ h', f x y h = g (e x) (e y) h')
    (hnonpos : ∀ x y h, f x y h ≤ 0) :
    ∀ x y h, g x y h ≤ 0 := by
  intro x y hxy
  obtain ⟨u, rfl⟩ := e.surjective x
  obtain ⟨v, rfl⟩ := e.surjective y
  have h := independentPair_of_map e.toLinearMap u v hxy
  obtain ⟨_, hEq⟩ := hagrees u v h
  exact hEq ▸ hnonpos u v h

private theorem nonpositiveComparison
    (L : FiberComparison E S)
    (g : RiemannianMetricData (M := M) IE)
    (G : P202.MetricData.RiemannianMetric S)
    (R : CurvatureTensorData (M := M) IE)
    (U : P202.CurvatureData.CurvatureTensor S)
    (hsect : ∀ (p : M) (x y : TangentSpace IE p) (h : LinearIndependent ℝ ![x, y]),
      ∃ h', sectionalCurvatureValue g R p x y h =
        P202.CurvatureData.sectionalCurvature G U p (L p x) (L p y) h')
    (hK : ∀ (p : M) (x y : TangentSpace IE p) (h : LinearIndependent ℝ ![x, y]),
      sectionalCurvatureValue g R p x y h ≤ 0) :
    P202.NonpositiveJacobiData.NonpositiveSectionalCurvature G U := by
  intro p
  exact @nonpositive_of_equiv (TangentSpace IE p) (SmoothManifolds.TangentData.TangentSpace S p)
    _ _ _ _ (L p) (sectionalCurvatureValue g R p)
    (P202.CurvatureData.sectionalCurvature G U p) (hsect p) (hK p)

open P202.CompleteExponentialData
open P202.Geometry.CompleteExponentialMinimizers (geodesicRepresentative)
open Specs.GeoEleven.HadamardBasic

theorem cartanHadamard : cartanHadamardType := by
  intro E M _ _ _ _ _ _ _ _ _ _ g C hC R hR hK hc p
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) a
  obtain ⟨L, H, B, e, hL, hH, hB, hp, hLC, hcurv⟩ := GenomeCurvature.comparison a S hS
  obtain ⟨R', hR'⟩ := hcurv g C hC
  have hRR := hR'.unique R hR
  subst R'
  let G := e g
  let D := B C
  have hDeq : D = leviCivitaConnectionValue G := (hLC g C).mp hC
  have hD : P202.LeviCivitaData.IsLeviCivita G D :=
    hDeq.symm ▸ Geo0702.leviCivitaConnection_spec G
  have hT : P202.CurvatureData.RepresentsCurvature D (riemannianCurvatureValue G) :=
    hDeq.symm ▸ Geo0702.riemannianCurvature_spec G
  have hKG : P202.NonpositiveJacobiData.NonpositiveSectionalCurvature G
      (riemannianCurvatureValue G) :=
    nonpositiveComparison L g G R (riemannianCurvatureValue G) hR'.sectional hK
  have hcG := (LengthDistance.complete_iff hS L hL g G (hp g)).mp hc
  have hgeo := comparisonGeodesic a hS L H B hL hH hB C
  obtain ⟨F, hF⟩ := Geo0701.C0105.family_exists S D
  have hmax := transfer_maximal L C D hgeo F hF
  have hglobal := (Geo0701.C0301.hopfRinow S G D hD).1.mp hcG
  have hwhole (w : Phase S) : (F.interval w).carrier = univ := hglobal w _ _ (hF w)
  have hfull (v : SmoothManifolds.TangentData.TangentSpace S p) :
      (⟨p, v⟩ : Phase S) ∈ exponentialDomain F := by
    change 1 ∈ (F.interval ⟨p, v⟩).carrier
    rw [hwhole]
    exact mem_univ _
  have hExp (v : TangentSpace 𝓘(ℝ, E) p) := exp_compare L C F hmax p v
  have hdom (v : TangentSpace 𝓘(ℝ, E) p) := (hExp v).1.mpr (hfull (L p v))
  have hexp (v : TangentSpace 𝓘(ℝ, E) p) := (hExp v).2 (hfull (L p v))
  have hhad := Geo0701.C0411.simply_connected S G D hD _ hT hKG hcG F hF p
  obtain ⟨A⟩ := P202.Geometry.ExponentialPullbackComplete.affine_model_exists S p
  letI := A.topology
  obtain ⟨U, hU⟩ := hhad.1 A
  obtain ⟨u, hu⟩ := transportDiffeomorphism a hS p L A U
  refine ⟨eq_univ_of_forall hdom, ⟨u, fun v => (hu v).trans
    ((hU _).trans (hexp _).symm)⟩, ?_, ?_⟩
  · intro v
    let w : Phase S := ⟨p, L p v⟩
    let J := F.interval w
    let z := F.curve w
    let r := (transferFamily L F).curve ⟨p, v⟩
    let γ (t : ℝ) := (r t).proj
    let V (t : ℝ) := (r t).2
    have hg' := (hmax ⟨p, v⟩).2.2.1
    have hJ : J.carrier = univ := hwhole w
    have hg : IsGeodesicOnValue C γ V univ := hJ ▸ hg'
    have hi : HasGeodesicInitialDataValue γ V p v := (hmax ⟨p, v⟩).2.1
    have hr (t : ℝ) : γ t = expAt C p (t • v) := by
      rw [expAt, dite_eq_left (hdom (t • v))]
      exact ((transfer_radial L C D F hF hmax p v t).2 (hdom (t • v))).symm
    have hseg : Icc (0 : ℝ) 1 ⊆ J.carrier := by rw [hJ]; exact subset_univ _
    have hz := (hF w).2.2.1
    let η := geodesicRepresentative D J z hz (a := 0) (b := 1) (by norm_num) hseg
    have hpiece := (LengthDistance.piecewiseC1_iff hS 0 1 γ).mpr ⟨η, rfl⟩
    have hlen := P202.Geometry.GeodesicCriticalityCorners.geodesic_piece_length_of_eqOn
      G D hD J z hz (a := 0) (b := 1) (by norm_num) hseg η (fun _ _ => rfl)
    have hnorm : P202.MetricData.tangentNorm G (z 0).1 (z 0).2 =
        P202.MetricData.tangentNorm G p (L p v) :=
      congrArg (fun x : Phase S => P202.MetricData.tangentNorm G x.1 x.2) (hF w).2.1
    obtain ⟨v', hv', hvnorm⟩ := Geo0701.C0301.minimizingInitialVectorExists
      G D hD hcG F hF p (fiberExponential F p (L p v))
    have hveq : v' = L p v := U.toEquiv.injective ((hU v').trans (hv'.trans (hU _).symm))
    refine ⟨γ, V, hg, hi, hr, hpiece, ?_⟩
    change lengthDef g 0 1 η.toFun = _
    rw [LengthDistance.length_agrees hS L hL g G (hp g), hexp,
      LengthDistance.distance_agrees hS L hL g G (hp g)]
    change (∫ t in (0 : ℝ)..1, P202.CurveData.speed G η t) = _
    rw [hlen, hnorm, sub_zero, mul_one]
    exact (congrArg (P202.MetricData.tangentNorm G p) hveq.symm).trans hvnorm
  · intro q a b c d hab hcd J K γ η V W hJ hK hγ hη hp hηp hq hηq
    exact hhad.2.2 q a b c d hab hcd J K _ _ hJ hK
      ((hgeo γ V J.carrier J.isOpen).mp hγ) ((hgeo η W K.carrier K.isOpen).mp hη)
      hp hηp hq hηq

end
end GeoEleven.HadamardBasic
