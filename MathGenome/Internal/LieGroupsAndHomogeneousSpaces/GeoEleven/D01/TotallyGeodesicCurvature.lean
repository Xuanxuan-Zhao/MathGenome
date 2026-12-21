import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.TotallyGeodesicCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.GenomeCurveDerivative
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.ImmersionData
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.ImmersionGeometry

open Set Filter
open scoped Manifold ContDiff
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
open P202.ConnectionData P202.MetricData P202.CurveConnectionData P202.GeodesicData
open P202.CurvatureData
open P202.CurvatureEquationsData (bundleCurvature)
open P202.Geometry
open Specs.Geo0702.Immersion.ImmersionData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.PartnerData
open Specs.GeoEleven.TotallyGeodesicCurvature

namespace GeoEleven.TotallyGeodesicCurvature

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option linter.style.haveILetI false

universe u e f

abbrev TotallyGeodesic : TotallyGeodesicType.{u, e, f} :=
  fun C D i => TotallyGeodesicValue C D i

local notation "TS" => SmoothManifolds.TangentData.TangentSpace

section ImmersionGeometry

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M} {T : SmoothManifolds.AtlasData.SmoothManifold m .euclidean N}
  {i : M → N} {j : P202.MetricData.SmoothImmersion S T i}
  {g : P202.MetricData.RiemannianMetric S} {h : P202.MetricData.RiemannianMetric T}

private theorem image_acceleration (G : Geometry j g h)
    {c : ℝ → M} {V : (t : ℝ) → TS S (c t)} {t : ℝ}
    (hv : HasVelocityWithinAt S c univ t (V t))
    (ha : P202.CurveConnectionData.HasCovariantDerivativeAt (leviCivitaConnectionValue g) c V t 0) :
    P202.CurveConnectionData.HasCovariantDerivativeAt G.ambientLeviCivita (i ∘ c)
      (fun s => j.differential (c s) (V s)) t
      (G.secondFundamental (c t) (V t) (V t)).val := by
  letI := (normalSpace j G.ambientMetric G.splitting).topology
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) (c t) (V t)
  have hz := CurveCovariantDerivative.derivative_section_field G.normalConnection 0 X
    (mem_univ t) (hX.symm ▸ hv)
  have hz' : P202.CurveConnectionData.HasCovariantDerivativeAt G.normalConnection c
      (fun s => (0 : NormalFiber j G.ambientMetric (c s))) t 0 := by
    simpa only [ConnectionForms.section_zero_apply, map_zero] using hz
  have hGW := Geo0702.Immersion.ImmersionGeometry.gaussWeingarten_along G
    (leviCivitaConnectionValue g) (Geo0702.leviCivitaConnection_spec g)
  have hsub : (0 : TS S (c t)) - 0 = 0 := by
    rw [LeviCivita.tangent_sub_as_add, smul_zero, add_zero]
  simpa only [map_zero, LinearMap.zero_apply, hsub, zero_add, add_zero,
    Submodule.coe_zero] using
    hGW c univ t (mem_univ t) uniqueDiffWithinAt_univ (V t) hv V (fun _ => 0) 0 0 ha hz'

private theorem preserves_iff (G : Geometry j g h) :
    (∀ (q : ℝ → Phase S) (J : Set ℝ), IsOpen J →
      P202.GeodesicData.IsGeodesicOn S (leviCivitaConnectionValue g) J q →
      P202.GeodesicData.IsGeodesicOn T (leviCivitaConnectionValue h) J
        (fun t => ⟨i (q t).1, j.differential (q t).1 (q t).2⟩)) ↔
      ∀ p v w, G.secondFundamental p v w = 0 := by
  have hLC : G.ambientLeviCivita = leviCivitaConnectionValue h :=
    LeviCivita.uniqueness h _ _ G.isAmbientLeviCivita (Geo0702.leviCivitaConnection_spec h)
  constructor
  · intro hgeo
    have diag (p : M) (v : TS S p) : G.secondFundamental p v v = 0 := by
      let W : Phase S := ⟨p, v⟩
      let A := maximalGeodesicFamilyValue (leviCivitaConnectionValue g)
      have hA : IsMaximalThrough S (leviCivitaConnectionValue g) W (A.interval W) (A.curve W) :=
        Geo0702.maximalGeodesicFamily_spec (leviCivitaConnectionValue g) W
      obtain ⟨h0, hinit, hq, _⟩ := hA
      have hqi := hgeo (A.curve W) (A.interval W).carrier (A.interval W).isOpen hq
      have ha := image_acceleration G (hq 0 h0).1 (hq 0 h0).2
      rw [hLC] at ha
      have hzero := CurveCovariantDerivative.covariantDerivative_unique
        (leviCivitaConnectionValue h) (mem_univ (0 : ℝ)) uniqueDiffWithinAt_univ ha (hqi 0 h0).2
      have hz : G.secondFundamental (A.curve W 0).1 (A.curve W 0).2 (A.curve W 0).2 = 0 :=
        Subtype.ext hzero
      rw [hinit] at hz
      exact hz
    intro p v w
    have hvw := diag p (v + w)
    simp only [map_add, LinearMap.add_apply, diag, zero_add, add_zero] at hvw
    rw [G.secondFundamental_symmetric p w v] at hvw
    have htwo : (2 : ℝ) • G.secondFundamental p v w = 0 := by
      simpa only [two_smul] using hvw
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  · intro hB q J _ hq t ht
    have hvel := GaussLemma.velocity_smooth_postcomposition i j.smooth (mem_univ t) (hq t ht).1
    rw [← GaussWeingarten.immersion_differential_eq j] at hvel
    have ha := image_acceleration G (hq t ht).1 (hq t ht).2
    rw [hLC, hB] at ha
    exact ⟨hvel, ha⟩

private theorem curvature_eq (G : Geometry j g h)
    (hB : ∀ p v w, G.secondFundamental p v w = 0)
    (p : M) (v w z : TS S p) :
    j.differential p ((riemannianCurvatureValue g).val p v w z) =
      (riemannianCurvatureValue h).val (i p) (j.differential p v)
        (j.differential p w) (j.differential p z) := by
  letI := (ambientBundle j).space.topology
  letI := G.splitting.orthogonal.right.topology
  letI : AddCommGroup (Field S) :=
    @Submodule.addCommGroup ℝ ((p : M) → TS S p) _ _ _
      (P202.ConnectionData.sectionModule (tangentBundle S))
  letI : AddCommGroup (Section (ambientBundle j).space.bundle) :=
    @Submodule.addCommGroup ℝ ((p : M) → TS T (i p)) _ _ _
      (P202.ConnectionData.sectionModule (ambientBundle j).space.bundle)
  let C := leviCivitaConnectionValue g
  let D := G.ambientConnection
  have hLC : G.ambientLeviCivita = leviCivitaConnectionValue h :=
    LeviCivita.uniqueness h _ _ G.isAmbientLeviCivita (Geo0702.leviCivitaConnection_spec h)
  obtain ⟨K, _, hKB, _⟩ := Geo0702.Immersion.ImmersionGeometry.curvatureGeometry G C
    (Geo0702.leviCivitaConnection_spec g)
  have hcov (X Y : Field S) : D.cov X (K.tangentLift Y) = K.tangentLift (C.cov X Y) := by
    have hz : K.second X Y = 0 := by
      apply ConnectionForms.section_ext
      intro x
      rw [K.second_val, hKB, ConnectionForms.section_zero_apply]
      exact hB x (X.val x) (Y.val x)
    rw [K.gauss, hz, map_zero, add_zero]
  obtain ⟨X, rfl⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p v
  obtain ⟨Y, rfl⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p w
  obtain ⟨Z, rfl⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p z
  have hc : bundleCurvature D X Y (K.tangentLift Z) = K.tangentLift (bundleCurvature C X Y Z) := by
    simp only [bundleCurvature, hcov]
    let U := C.cov X (C.cov Y Z)
    let V := C.cov Y (C.cov X Z)
    let W := C.cov (P202.TorsionMetricData.bracket X Y) Z
    symm
    calc
      K.tangentLift (U - V - W) = K.tangentLift (U - V) - K.tangentLift W :=
        map_sub K.tangentLift (U - V) W
      _ = K.tangentLift U - K.tangentLift V - K.tangentLift W :=
        congrArg (fun s => s - K.tangentLift W) (map_sub K.tangentLift U V)
  have hA : RepresentsCurvature G.ambientLeviCivita (riemannianCurvatureValue h) := by
    rw [hLC]
    exact Geo0702.riemannianCurvature_spec h
  have hp := GaussCodazziRicci.pullback_curvature j G.ambientLeviCivita _
    G.isAmbientLeviCivita.1 hA (ambientBundle j) D G.isPullback X Y (K.tangentLift Z) p
  rw [hc, K.tangentLift_val, K.tangentLift_val, GaussCodazziRicci.bundleCurvature_tangent,
    ← Geo0702.riemannianCurvature_spec g X Y Z p] at hp
  exact hp

end ImmersionGeometry

open Specs.GeoEleven.AffineDefs Specs.GeoEleven.GeodesicDefs Specs.GeoEleven.GenomeMetrics
open GeoEleven.GenomeTangent GeoEleven.GenomeAtlas

private theorem geodesic_comparison
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} (a : E ≃L[ℝ] Euclidean n) (S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M)
    (hS : Matches a S) (L : FiberComparison E S) (hL : ∀ p, Evaluates p (L p))
    (B : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E) ≃ₗ[ℝ] Field S)
    (hB : ∀ X p, (B X).val p = L p (X p))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)) (D : Connection (tangentBundle S))
    (hcov : ∀ X Y, B (C.cov X Y) = D.cov (B X) (B Y))
    (c : ℝ → M) (V : (t : ℝ) → _root_.TangentSpace 𝓘(ℝ, E) (c t)) (J : Set ℝ)
    (hJ : IsOpen J) :
    IsGeodesicOnValue C c V J ↔ P202.GeodesicData.IsGeodesicOn S D J (fun t => ⟨c t, L (c t) (V t)⟩) := by
  obtain ⟨L', B', A, hL', hB', hcov', _, _, hgeo⟩ := GenomeCurveDerivative.comparison a S hS
  have hLL : L' = L := by
    funext p
    ext v : 1
    apply Subtype.ext
    ext k
    obtain ⟨r, _, hr⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff S p k.val).mp k.property
    rw [hL' p v k r hr.symm, hL p v k r hr.symm]
  subst L'
  have hBB (X) : B' X = B X := by
    apply ConnectionForms.section_ext
    intro p
    rw [hB', hB]
  have hCD : A C = D := by
    apply LeviCivita.connection_ext
    intro X Y p
    obtain ⟨x, rfl⟩ := B.surjective X
    obtain ⟨y, rfl⟩ := B.surjective Y
    rw [← hBB x, ← hBB y, ← hcov' C x y, hBB, hcov, hBB, hBB]
  rw [← hCD]
  exact hgeo C c V J hJ

open Specs.GeoEleven.CurvatureDefs

theorem immersion : immersionType := by
  intro E F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g h C D hC hD i hi hinj hmetric
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨b⟩ := GenomeAtlas.coordinates F
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) a
  obtain ⟨T, hT⟩ := GenomeAtlas.toGenome (M := N) b
  obtain ⟨L, B, AC, eg, hL, hB, hcov, heg, hLC, hR⟩ := GenomeCurvature.comparison a S hS
  obtain ⟨K, B', AD, eh, hK, hB', hcov', heh, hLD, hR'⟩ := GenomeCurvature.comparison b T hT
  have hsm := (GenomeAtlas.smoothMaps hS hT i).1.mp hi
  let d := SmoothManifolds.differential S T i hsm
  have hd := SmoothManifolds.differential_spec S T i hsm
  have hdiff := fun p => GenomeTangent.naturality a b S T hS hT L K hL hK i hi p (d p) (hd p)
  let j : P202.MetricData.SmoothImmersion S T i := ⟨hsm, d, hd, fun p x y hxy => by
    have he := congrArg (d p) ((L p).apply_symm_apply x)
    have he' := congrArg (d p) ((L p).apply_symm_apply y)
    rw [hdiff] at he he'
    exact (L p).symm.injective (hinj p ((K (i p)).injective (he.trans (hxy.trans he'.symm))))⟩
  have hj (p v) : j.differential p (L p v) = K (i p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p v) :=
    hdiff p v
  have hjm : IsMetricPreserving (eg g) (eh h) i j.differential := by
    intro p v w
    obtain ⟨v, rfl⟩ := (L p).surjective v
    obtain ⟨w, rfl⟩ := (L p).surjective w
    rw [hj, hj, heh h, heg g, hmetric]
  obtain ⟨G⟩ := Geo0702.Immersion.ImmersionData.geometry_exists j (eg g) (eh h) hjm
  have hgs c V J hJ := geodesic_comparison a S hS L hL B hB C _ (hcov C) c V J hJ
  have hgt c V J hJ := geodesic_comparison b T hT K hK B' hB' D _ (hcov' D) c V J hJ
  simp only [(hLC g C).mp hC] at hgs
  simp only [(hLD h D).mp hD] at hgt
  have hTG : TotallyGeodesic C D i ↔ ∀ p v w, G.secondFundamental p v w = 0 := by
    rw [← preserves_iff G]
    constructor
    · intro H q J hJ hq
      let c : ℝ → M := fun t => (q t).1
      let V : (t : ℝ) → _root_.TangentSpace 𝓘(ℝ, E) (c t) :=
        fun t => (L (c t)).symm (q t).2
      have hphase : (fun t => (⟨c t, L (c t) (V t)⟩ : Phase S)) = q := by
        funext t
        simp [c, V]
      have hq' := (hgs c V J hJ).mpr (hphase.symm ▸ hq)
      have himage := (hgt _ _ J hJ).mp (H c V J hJ hq')
      simpa only [← hj, Function.comp_apply, c, V, LinearEquiv.apply_symm_apply] using himage
    · intro H c V J hJ hv
      apply (hgt _ _ J hJ).mpr
      simpa only [← hj, Function.comp_apply] using
        H (fun t => ⟨c t, L (c t) (V t)⟩) J hJ ((hgs c V J hJ).mp hv)
  refine ⟨_, _, a, b, S, T, L, K, eg g, eh h, j, G, hS, hT, hL, hK, heg g, heh h, hj, hTG, ?_⟩
  intro H R R' hRC hRD p v w z
  obtain ⟨Q, hQ⟩ := hR g C hC
  obtain ⟨Q', hQ'⟩ := hR' h D hD
  rw [hQ.unique R hRC, hQ'.unique R' hRD]
  apply (K (i p)).injective
  rw [← hj, hQ.curvature, hQ'.curvature, ← hj, ← hj, ← hj]
  exact curvature_eq G (hTG.mp H) p (L p v) (L p w) (L p z)

end
end GeoEleven.TotallyGeodesicCurvature
