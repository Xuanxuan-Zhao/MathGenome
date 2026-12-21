import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.TransportedCurvatureSpan
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.HolonomyTransportBridge
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.GenomeCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.GenomeGroup
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.AmbroseSinger

open Set
open scoped ContDiff Manifold Matrix Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open SmoothManifolds (differential differential_spec differential_exists differential_comp)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
open SmoothManifolds.BundleMetricData SmoothManifolds.LieBracketData
open P202.ConnectionData (tangentBundle)

open private basedTransport_pairing from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.CurvatureSpan
open private mdifferentiableAt_rep from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.GenomeTangent
open GeoEleven.GenomeAtlas GeoEleven.GenomeTangent
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs Specs.GeoEleven.HolonomyDefs
open Specs.GeoEleven.GenomeMetrics
open Specs.Geo0702.Core.OrthogonalGroup (O Mat dim)
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue)
open Specs.Geo0702.Core.TransportData (basedTransportValue)
open Specs.Geo0702.Holonomy.AmbroseSinger (matrixToFiber)
open Specs.Geo0702.Holonomy.ImmersedGroup Specs.Geo0702.Holonomy.HolonomyLieGroups
open Specs.Geo0702.Holonomy.VerticalAlgebra
open Specs.Geo0702.Core.BundleCurvature (Tensor Represents)

namespace GeoEleven.TransportedCurvatureSpan

open Specs.GeoEleven.TransportedCurvatureSpan

universe u v
local notation "TS" => SmoothManifolds.TangentData.TangentSpace
noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

abbrev span : spanType := @spanValue

private theorem sameFiberComparison {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ} {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M}
    {L K : FiberComparison E S} (hL : ∀ p, Evaluates p (L p)) (hK : ∀ p, Evaluates p (K p)) :
    L = K := by
  funext p
  ext v g
  obtain ⟨f, _, hf⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff S p g.val).mp g.property
  exact (hL p v g f hf.symm).trans (hK p v g f hf.symm).symm

private theorem sameMetric {M : Type u} [TopologicalSpace M] {n : ℕ}
    {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M} {g h : P202.MetricData.RiemannianMetric S} (he : g.form = h.form) :
    g = h := by
  cases g
  cases h
  cases he
  rfl

private theorem spanComparison {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean M} (L : FiberComparison E S)
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E)) (g : P202.MetricData.RiemannianMetric S)
    (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)) (R' : Tensor (tangentBundle S))
    (hR : ∀ q x y z, L q (R.val q x y z) = R'.val q (L q x) (L q y) (L q z))
    (hTo : ∀ {a b : ℝ} {p q : M} (γ : BasedSmoothPathValue 𝓘(ℝ, E) a b p q),
      ∃ η : Geo0702.BasedPath S a b p q, Specs.GeoEleven.HolonomyTransportBridge.Reparametrizes γ η)
    (hFrom : ∀ {a b : ℝ} {p q : M} (η : Geo0702.BasedPath S a b p q),
      ∃ γ : BasedSmoothPathValue 𝓘(ℝ, E) a b p q, ∀ t : Icc a b, γ.val.curve t = η.val t)
    (hT : ∀ {a b : ℝ} {p q : M} (γ : BasedSmoothPathValue 𝓘(ℝ, E) a b p q)
      (η : Geo0702.BasedPath S a b p q), Specs.GeoEleven.HolonomyTransportBridge.Reparametrizes γ η →
      ∀ v w, IsParallelTransportValue C γ v w ↔
        basedTransportValue (leviCivitaConnectionValue g) η (L p v) = L q w)
    (p : M) :
    (spanValue C R p).map ((L p).arrowCongr (L p)).toLinearMap =
      Specs.Geo0702.Holonomy.CurvatureSpan.spanValue (leviCivitaConnectionValue g) R' p := by
  rw [spanValue, Submodule.map_span, Specs.Geo0702.Holonomy.CurvatureSpan.spanValue]
  congr 1
  ext A
  constructor
  · rintro ⟨_, ⟨q, a, b, γ, x, y, P, hP, rfl⟩, rfl⟩
    obtain ⟨η, hη⟩ := hTo γ
    let Q := ((L p).symm.trans P).trans (L q)
    refine ⟨q, a, b, η, L q x, L q y, Q, ?_, ?_⟩
    · intro w
      obtain ⟨v, rfl⟩ := (L p).surjective w
      simpa [Q] using ((hT γ η hη v (P v)).mp (hP v)).symm
    · apply LinearMap.ext
      intro w
      apply Q.injective
      simp [Q, LinearEquiv.arrowCongr_apply, hR]
  · rintro ⟨q, a, b, η, x, y, Q, hQ, rfl⟩
    obtain ⟨γ, hγ⟩ := hFrom η
    have hr : Specs.GeoEleven.HolonomyTransportBridge.Reparametrizes γ η :=
      ⟨id, contDiff_id, monotone_id, rfl, rfl, hγ⟩
    let P := ((L p).trans Q).trans (L q).symm
    let x₀ := (L q).symm x
    let y₀ := (L q).symm y
    refine ⟨P.symm.arrowCongr P.symm (R.val q x₀ y₀), ⟨q, a, b, γ, x₀, y₀, P, ?_, rfl⟩, ?_⟩
    · intro v
      apply (hT γ η hr v _).mpr
      simpa [P] using (hQ (L p v)).symm
    · apply LinearMap.ext
      intro w
      apply Q.injective
      simp [P, x₀, y₀, LinearEquiv.arrowCongr_apply, hR]

private theorem matrix_of_dotProduct {n : ℕ} (f : Euclidean n ≃ₗ[ℝ] Euclidean n)
    (hf : ∀ x y, dotProduct (f x) (f y) = dotProduct x y) :
    ∃ j : O n, ∀ x, f x = (j : Mat n) *ᵥ x := by
  let A : Mat n := LinearMap.toMatrix' f.toLinearMap
  have hA (x : Euclidean n) : A *ᵥ x = f x := by
    exact LinearMap.toMatrix'_mulVec f.toLinearMap x
  have hunit : A ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simpa [Matrix.mul_apply, dotProduct, A, LinearMap.toMatrix'_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
      using hf (Pi.single i 1) (Pi.single j 1)
  exact ⟨⟨A, hunit⟩, fun x => (hA x).symm⟩

private theorem matrixEntryDerivative {n : ℕ}
    [ChartedSpace (Euclidean (dim n)) (ULift.{u} (O n))]
    [IsManifold 𝓘(ℝ, Euclidean (dim n)) ∞ (ULift.{u} (O n))]
    {a : Euclidean (dim n) ≃L[ℝ] Euclidean (dim n)}
    {T : SmoothManifolds.AtlasData.SmoothManifold (dim n) .euclidean (ULift.{u} (O n))}
    (hT : Matches a T)
    (J : TangentSpace 𝓘(ℝ, Euclidean (dim n)) (1 : ULift.{u} (O n)) ≃ₗ[ℝ] TS T 1)
    (hJ : Evaluates 1 J)
    (W : TS T 1 ≃ₗ[ℝ] Specs.Geo0702.Core.OrthogonalGroup.Skew n)
    (hW : ∀ ξ i j, (W ξ : Mat n) i j =
      P202.ConnectionData.scalarDerivative T (fun k => (k.down : Mat n) i j) 1 ξ)
    (v : TangentSpace 𝓘(ℝ, Euclidean (dim n)) (1 : ULift.{u} (O n))) (i j : Fin n) :
    (W (J v) : Mat n) i j =
      mfderiv 𝓘(ℝ, Euclidean (dim n)) 𝓘(ℝ, ℝ)
        (fun k : ULift.{u} (O n) => (k.down : Mat n) i j) 1 v := by
  classical
  let entry (s t : Fin n) (k : ULift.{u} (O n)) := (k.down : Mat n) s t
  change (W (J v) : Mat n) i j =
    mfderiv 𝓘(ℝ, Euclidean (dim n)) 𝓘(ℝ, ℝ) (entry i j) 1 v
  -- An off-diagonal entry detects a skew matrix with a nonzero entry in that slot.
  have hscalar (s t : Fin n) (hst : s ≠ t) :
      SmoothManifolds.PartitionData.ScalarContDiffAt (⊤ : ℕ∞)
        T.smoothStructure.val (entry s t) 1 := by
    by_contra hn
    let A : Mat n := Matrix.single s t 1 - Matrix.single t s 1
    have hA : A ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ := by
      rw [LieAlgebra.Orthogonal.mem_so]
      simp [A, Matrix.transpose_sub, Matrix.transpose_single, neg_sub]
    have he := hW (W.symm ⟨A, hA⟩) s t
    rw [LinearEquiv.apply_symm_apply] at he
    change A s t = P202.ConnectionData.scalarDerivative T (entry s t) 1 _ at he
    simp [P202.ConnectionData.scalarDerivative, P202.ConnectionData.scalarGerm, hn,
      SmoothManifolds.CovectorData.germDifferential, A, hst, hst.symm] at he
  let g (s t : Fin n) (hst : s ≠ t) : SmoothManifolds.TangentData.SmoothGerm T 1 :=
    ⟨Filter.Germ.ofFun (entry s t), Algebra.subset_adjoin ⟨entry s t, hscalar s t hst, rfl⟩⟩
  by_cases hij : i = j
  · subst j
    have hsk := (LieAlgebra.Orthogonal.mem_so (Fin n) ℝ _).mp (W (J v)).property
    have hzero : (W (J v) : Mat n) i i = 0 := by
      have hh := congrArg (fun A : Mat n => A i i) hsk
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at hh
      linarith
    rw [hzero]
    -- Differentiating the unit length of the column forces the diagonal derivative to vanish.
    by_cases hd : MDifferentiableAt 𝓘(ℝ, Euclidean (dim n)) 𝓘(ℝ, ℝ) (entry i i) 1
    · have hoff (s : Fin n) (hs : s ≠ i) : HasMFDerivAt 𝓘(ℝ, Euclidean (dim n)) 𝓘(ℝ, ℝ)
          (fun a => entry s i a * entry s i a) 1 0 := by
        have h := (mdifferentiableAt_rep hT (g s i hs) (entry s i) rfl).hasMFDerivAt
        have hz : entry s i 1 = 0 := by simp [entry, hs]
        change HasMFDerivAt 𝓘(ℝ, Euclidean (dim n)) 𝓘(ℝ, ℝ) (entry s i * entry s i) 1 0
        simpa [hz] using h.mul h
      have hsum (s : Finset (Fin n)) (hs : i ∉ s) :
          HasMFDerivAt 𝓘(ℝ, Euclidean (dim n)) 𝓘(ℝ, ℝ)
            (fun a => ∑ k ∈ s, entry k i a * entry k i a) 1 0 := by
        induction s using Finset.induction_on with
        | empty =>
          simpa using (hasMFDerivAt_const (I := 𝓘(ℝ, Euclidean (dim n)))
            (I' := 𝓘(ℝ, ℝ)) (c := (0 : ℝ)) (1 : ULift.{u} (O n)))
        | insert k s hk ih =>
          have hki : k ≠ i := by aesop
          have his : i ∉ s := by aesop
          have he : (fun a => ∑ l ∈ insert k s, entry l i a * entry l i a) =
              (fun a => entry k i a * entry k i a) + (fun a => ∑ l ∈ s, entry l i a * entry l i a) := by
            funext a
            simp [Finset.sum_insert hk]
          rw [he]
          simpa only [add_zero] using (hoff k hki).add (ih his)
      have hh := (hd.hasMFDerivAt.mul hd.hasMFDerivAt).add
        (hsum (Finset.univ.erase i) (Finset.notMem_erase _ _))
      have heq : entry i i * entry i i + (fun a =>
          ∑ k ∈ Finset.univ.erase i, entry k i a * entry k i a) = fun _ => (1 : ℝ) := by
        funext a
        change entry i i a * entry i i a + (∑ k ∈ Finset.univ.erase i, entry k i a * entry k i a) = 1
        rw [Finset.add_sum_erase _ (fun k => entry k i a * entry k i a) (Finset.mem_univ i)]
        have hm := Matrix.mem_unitaryGroup_iff'.mp a.down.property
        have he := congrArg (fun A : Mat n => A i i) hm
        simpa [entry, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using he
      rw [heq] at hh
      have hz := congrArg (fun f : Euclidean (dim n) →L[ℝ] ℝ => f v) hh.mfderiv
      have hi : entry i i 1 = 1 := by simp [entry]
      simp only [mfderiv_const, hi, one_smul, add_zero, add_apply, zero_apply] at hz
      change 0 = (mfderiv 𝓘(ℝ, Euclidean (dim n)) 𝓘(ℝ, ℝ) (entry i i) 1) v + _ at hz
      exact (add_self_eq_zero.mp hz.symm).symm
    · exact (by rw [mfderiv_zero_of_not_mdifferentiableAt hd]; rfl)
  · rw [hW]
    change P202.ConnectionData.scalarDerivative T (entry i j) 1 (J v) = _
    simpa [P202.ConnectionData.scalarDerivative, P202.ConnectionData.scalarGerm, hscalar i j hij,
      SmoothManifolds.CovectorData.germDifferential, g] using hJ v (g i j hij) (entry i j) rfl

private theorem openInclusionRange {G P : Type u} {W : Type*} [TopologicalSpace G] [TopologicalSpace P]
    [AddCommGroup W] [Module ℝ W] {k m : ℕ}
    (S : SmoothManifolds.AtlasData.SmoothManifold k .euclidean G)
    (T : SmoothManifolds.AtlasData.SmoothManifold m .euclidean P)
    (U : TopologicalSpace.Opens G) (p : U) (f : G → P) (hf : IsSmoothMap S T f)
    (hi : IsSmoothMap (Specs.Geo0702.Holonomy.OrbitData.openManifold S U) T (fun z : U => f z.val))
    (B : TS T (f p.val) →ₗ[ℝ] W) :
    LinearMap.range (B.comp (differential (Specs.Geo0702.Holonomy.OrbitData.openManifold S U)
      T (fun z : U => f z.val) hi p)) =
      LinearMap.range (B.comp (differential S T f hf p.val)) := by
  let O := Specs.Geo0702.Holonomy.OrbitData.openManifold S U
  have hj := Specs.Geo0702.Holonomy.OrbitData.openManifold_inclusion S U
  let dU := differential O S Subtype.val hj p
  obtain ⟨d, hd⟩ := SmoothManifolds.NoncompactTopDegreeResults.open_subset_differential S U
    O (Specs.Geo0702.Holonomy.OrbitData.openManifold_atlas S U) hj p
  have hsurj : Function.Surjective dU := by
    have hEq : dU = d.toLinearMap := (differential_exists O S Subtype.val hj p).unique
      (differential_spec O S Subtype.val hj p) hd
    rw [hEq]
    exact d.surjective
  let dF := differential S T f hf p.val
  have hchain : differential O T (fun z : U => f z.val) hi p = dF.comp dU :=
    (differential_exists O T _ hi p).unique (differential_spec O T _ hi p)
      (differential_comp O S T Subtype.val f hj hf p _ _
        (differential_spec O S Subtype.val hj p) (differential_spec S T f hf p.val))
  calc
    _ = LinearMap.range ((B.comp dF).comp dU) :=
      congrArg (fun D => LinearMap.range (B.comp D)) hchain
    _ = _ := LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)

private theorem matrixToFiber_trans {n : ℕ} {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (L : V ≃ₗ[ℝ] W) (e : Euclidean n ≃ₗ[ℝ] W) :
    (L.arrowCongr L).toLinearMap.comp (matrixToFiber (e.trans L.symm)).toLinearMap =
      (matrixToFiber e).toLinearMap := by
  ext A w
  simp [matrixToFiber, LinearEquiv.arrowCongr_apply]

set_option maxHeartbeats 4000000 in
theorem transportedCurvatureSpan : transportedCurvatureSpanType.{u,v} := by
  intro E M _ _ _ _ _ _ _ _ _ g C hC R hR p
  dsimp only
  let n := Module.finrank ℝ E
  obtain ⟨a⟩ := GenomeAtlas.coordinates E
  obtain ⟨S, hS⟩ := GenomeAtlas.toGenome (M := M) a
  obtain ⟨L, m, hL, hm, hTo, hFrom, hT, hHol⟩ := HolonomyTransportBridge.comparison hS
  obtain ⟨L', _, _, m', hL', _, _, hm', _, hCurv⟩ := GenomeCurvature.comparison a S hS
  have heL := sameFiberComparison hL' hL
  subst L'
  have heM : m' g = m g := by
    apply sameMetric
    funext q
    ext x y
    obtain ⟨v, rfl⟩ := (L q).surjective x
    obtain ⟨w, rfl⟩ := (L q).surjective y
    exact ((hm' g) q v w).trans ((hm g) q v w).symm
  obtain ⟨R₀, hR₀⟩ := hCurv g C hC
  have heR : R = R₀ := hR₀.unique R hR
  subst R₀
  let g' := m g
  let C' := leviCivitaConnectionValue g'
  have hC' : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C' g'.form :=
    (Geo0702.leviCivitaConnection_spec g').2
  obtain ⟨R', hR', has⟩ := Geo0702.Holonomy.AmbroseSinger.ambroseSinger g' C' hC'
  have h' : (Specs.Geo0702.Holonomy.PartnerData.riemannianCurvatureValue g').val = R'.val :=
    (Geo0702.BundleCurvature.tangent_represents C' R' _ hR').mp (Geo0702.riemannianCurvature_spec g')
  have hcmp (q : M) (x y z : TangentSpace 𝓘(ℝ, E) q) :
      L q (R.val q x y z) = R'.val q (L q x) (L q y) (L q z) := by
    have hh := hR₀.curvature q x y z
    rw [heM] at hh
    simpa only [g', h'] using hh
  have hSpan := spanComparison L C g' R R' hcmp @hTo @hFrom (fun γ η hη => hT g C hC γ η hη) p
  obtain ⟨_, e', T, H, F, omegaForm, X, D, K, _, hcomp, hopen, hi, hrange⟩ := has p
  letI := F.topology
  let q₀ := (⟨⟨p, e'⟩, trivial⟩ : {_q : Geo0702.FrameData.FrameTotal g' // True})
  letI := K.topology
  have hFull : restrictedMatrices hC' q₀ = matrixHolonomy hC' q₀ := by
    ext j
    unfold restrictedMatrices matrixHolonomy Specs.Geo0702.Holonomy.LoopSets.restrictedHolonomyValue
      Specs.Geo0702.Holonomy.LoopSets.fullHolonomyValue
    constructor
    · rintro ⟨A, ⟨a, b, γ, _, hγ⟩, hA⟩
      exact ⟨A, ⟨a, b, γ, hγ⟩, hA⟩
    · rintro ⟨A, ⟨a, b, γ, hγ⟩, hA⟩
      exact ⟨A, ⟨a, b, γ, SimplyConnectedSpace.paths_homotopic _ _, hγ⟩, hA⟩
  have hCarrier : (K.subgroup : Set (ULift.{u} (O n))) = matrixHolonomy hC' q₀ := K.carrier_eq
  have hU : connectedComponent (1 : K.subgroup) = univ := by
    apply eq_univ_of_forall
    intro j
    apply (hcomp j).mpr
    rw [hFull, ← hCarrier]
    exact j.property
  have hConn : ConnectedSpace K.subgroup :=
    connectedSpace_iff_connectedComponent.mpr ⟨1, hU⟩
  let e := e'.val.trans (L p).symm
  have he (x y : Euclidean n) : g.inner p (e x) (e y) = dotProduct x y := by
    rw [← hm g p (e x) (e y)]
    change g'.form p (L p (e x)) (L p (e y)) = _
    simpa [e] using e'.property x y
  have hCoord (A : TangentSpace 𝓘(ℝ, E) p ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p) :
      A ∈ fullHolonomyValue g C hC p ↔
        ∃ j : K.subgroup, ∀ z : Euclidean n, A (e z) = e ((j.val.down : Mat n) *ᵥ z) := by
    constructor
    · intro hA
      obtain ⟨a, b, γ, hγ⟩ := ((hHol g C hC p).1 A).mp hA
      let A' := ((L p).symm.trans A).trans (L p)
      have hA' : ∀ v, A' v = basedTransportValue C' γ v := by
        intro v
        obtain ⟨w, rfl⟩ := (L p).surjective v
        simpa [A'] using (hγ w).symm
      have hOrth : ∀ v w, g'.form p (A' v) (A' w) = g'.form p v w := by
        intro v w
        simp only [hA']
        exact basedTransport_pairing C' g' hC' γ v w
      let f := (e'.val.trans A').trans e'.val.symm
      have hf : ∀ x y, dotProduct (f x) (f y) = dotProduct x y := by
        intro x y
        rw [← e'.property, ← e'.property x y]
        simpa [f] using hOrth (e'.val x) (e'.val y)
      obtain ⟨j, hj⟩ := matrix_of_dotProduct f hf
      have hj' (z : Euclidean n) : A' (e'.val z) = e'.val ((j : Mat n) *ᵥ z) := by
        simpa [f] using congrArg e'.val (hj z)
      have hjK : (ULift.up j : ULift.{u} (O n)) ∈ K.subgroup := by
        change (ULift.up j : ULift.{u} (O n)) ∈ (K.subgroup : Set (ULift.{u} (O n)))
        rw [hCarrier]
        exact ⟨⟨A', hOrth⟩, ⟨a, b, γ, hA'⟩, hj'⟩
      exact ⟨⟨⟨j⟩, hjK⟩, fun z => by simpa [e, A'] using congrArg (L p).symm (hj' z)⟩
    · rintro ⟨j, hj⟩
      have hjK := j.property
      change j.val ∈ (K.subgroup : Set _) at hjK
      rw [hCarrier] at hjK
      obtain ⟨A', ⟨a, b, γ, hγ⟩, hA'⟩ := hjK
      apply ((hHol g C hC p).1 A).mpr
      refine ⟨a, b, γ, fun v => ?_⟩
      obtain ⟨z, rfl⟩ := e.surjective v
      rw [hj, ← hγ]
      simpa [e] using hA' z
  let k := orbitDimension X q₀ - n
  let ak : Euclidean k ≃L[ℝ] Euclidean k := ContinuousLinearEquiv.refl ℝ _
  let ar : Euclidean (dim n) ≃L[ℝ] Euclidean (dim n) := ContinuousLinearEquiv.refl ℝ _
  obtain ⟨hkHaus, hkSC, ck, hkM, hkG, hkMatch, _⟩ := GenomeGroup.fromGenome ak K.manifold K.lieGroup
  obtain ⟨hrHaus, hrSC, cr, hrM, hrG, hrMatch, _⟩ := GenomeGroup.fromGenome ar T H
  letI := ck
  letI := cr
  letI := hkM
  letI := hrM
  letI := hkG
  letI := hrG
  letI := hkHaus
  letI := hkSC
  letI := hrHaus
  letI := hrSC
  have hsmooth : ContMDiff 𝓘(ℝ, Euclidean k) 𝓘(ℝ, Euclidean (dim n)) ∞
      (Subtype.val : K.subgroup → ULift.{u} (O n)) :=
    (GenomeAtlas.smoothMaps hkMatch hrMatch _).1.mpr K.immersion.1
  obtain ⟨Jk, hJk, _⟩ := GenomeTangent.fiberComparison ak K.manifold hkMatch
  obtain ⟨Jr, hJr, _⟩ := GenomeTangent.fiberComparison ar T hrMatch
  have hdiff (j : K.subgroup) (v : TangentSpace 𝓘(ℝ, Euclidean k) j) :
      differential K.manifold T Subtype.val K.immersion.1 j (Jk j v) =
      Jr j.val (mfderiv 𝓘(ℝ, Euclidean k) 𝓘(ℝ, Euclidean (dim n))
        (Subtype.val : K.subgroup → ULift.{u} (O n)) j v) :=
    GenomeTangent.naturality ak ar K.manifold T hkMatch hrMatch _ _ hJk hJr _
      hsmooth j _ (differential_spec K.manifold T _ K.immersion.1 j) v
  have hinj (j : K.subgroup) : Function.Injective
      (mfderiv 𝓘(ℝ, Euclidean k) 𝓘(ℝ, Euclidean (dim n))
        (Subtype.val : K.subgroup → ULift.{u} (O n)) j) := by
    intro v w hvw
    apply (Jk j).injective
    apply (SmoothManifolds.MapClasses.smooth_tangent_invariants K.manifold T Subtype.val
      K.immersion.1 j _ (differential_spec K.manifold T _ K.immersion.1 j)).2.1.mp
        (K.immersion.2 j)
    rw [hdiff, hdiff, hvw]
  let B₀ := (LieAlgebra.Orthogonal.so (Fin n) ℝ).toSubmodule.subtype.comp omegaForm.lieMatrix.toLinearMap
  let B := B₀.comp (Jr 1).toLinearMap
  let incl : Specs.GeoEleven.ImmersedSubgroup.Inclusion
      (Euclidean k) K.subgroup (Euclidean (dim n)) (ULift.{u} (O n)) :=
    ⟨K.subgroup.subtype, Subtype.val_injective, hsmooth, hinj⟩
  refine ⟨e, K.subgroup, k, K.topology, ck, cr, hkHaus, hkSC, hrHaus, hrSC, hkM, hrM, hkG,
    hrG, hConn, incl, B, he, rfl, hCoord, ?_, ?_⟩
  · exact matrixEntryDerivative hrMatch (Jr 1) (hJr 1) omegaForm.lieMatrix omegaForm.lieMatrix_apply
  · let U : TopologicalSpace.Opens K.subgroup := ⟨connectedComponent 1, hopen⟩
    let unit : U := ⟨1, mem_connectedComponent⟩
    let dK := differential K.manifold T Subtype.val K.immersion.1 (1 : K.subgroup)
    let G₀ := (matrixToFiber e'.val).toLinearMap.comp B₀
    have hGen : LinearMap.range (G₀.comp dK) =
        Specs.Geo0702.Holonomy.CurvatureSpan.spanValue C' R' p :=
      (openInclusionRange K.manifold T U unit Subtype.val K.immersion.1 hi G₀).symm.trans hrange
    let J : (TangentSpace 𝓘(ℝ, E) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) p) ≃ₗ[ℝ]
      (TS S p →ₗ[ℝ] TS S p) := (L p).arrowCongr (L p)
    have heJ : J.toLinearMap.comp (matrixToFiber e).toLinearMap =
        (matrixToFiber e'.val).toLinearMap := matrixToFiber_trans (L p) e'.val
    let dM := (mfderiv 𝓘(ℝ, Euclidean k) 𝓘(ℝ, Euclidean (dim n))
      (Subtype.val : K.subgroup → ULift.{u} (O n)) 1).toLinearMap
    let f := (matrixToFiber e).toLinearMap.comp (B.comp dM)
    have hTranslate : J.toLinearMap.comp f = (G₀.comp dK).comp (Jk 1).toLinearMap := by
      apply LinearMap.ext
      intro v
      have hh : dK (Jk 1 v) = Jr 1 (dM v) := hdiff 1 v
      exact (DFunLike.congr_fun heJ (B (dM v))).trans (congrArg G₀ hh.symm)
    apply Submodule.map_injective_of_injective J.injective
    exact calc
      (LinearMap.range f).map J.toLinearMap = LinearMap.range (J.toLinearMap.comp f) :=
        (LinearMap.range_comp _ _).symm
      _ = LinearMap.range ((G₀.comp dK).comp (Jk 1).toLinearMap) := congrArg LinearMap.range hTranslate
      _ = LinearMap.range (G₀.comp dK) :=
        LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (Jk 1).surjective)
      _ = _ := hGen
      _ = (spanValue C R p).map J.toLinearMap := hSpan.symm

end
end GeoEleven.TransportedCurvatureSpan
