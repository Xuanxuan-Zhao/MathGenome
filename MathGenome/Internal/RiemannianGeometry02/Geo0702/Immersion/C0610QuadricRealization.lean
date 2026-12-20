import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.C0610QuadricRealization
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.C0610CoordinateRealization
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.QuadricDevelopment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section

namespace Geo0702.Immersion.C0610QuadricRealization

open SmoothManifolds (differential differential_spec)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.BundleData SmoothManifolds.TangentData SmoothManifolds.FrameData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.SpaceFormData
  P202.KillingHopfData
open P202.Geometry.KillingHopf.Transport
open Specs.Geo0702.Core.Models Specs.Geo0702.Immersion.ImmersionData
open Specs.Geo0702.Immersion.C0610QuadricRealization
open Specs.Geo0702.Immersion.C0610CoordinateRealization (ConnectionCoordinates)
open Specs.Geo0702.Immersion.QuadricDevelopment (PullsBackGerms Develops ambientValue)
open Specs.Geo0702.Immersion.FundamentalData (sumPairingValue)
open Specs.Geo0702.Immersion.AugmentedConnection (pairingValue)
open Geo0702.Immersion.C0610CoordinateRealization
  (transport assemble_development literal_coordinate_models)

universe u v w

private def hyperboloidOfChart {d : ℕ} {a : ℝ} (ha : 0 < a)
    (T : SmoothManifold d .euclidean (P202.HyperboloidData.Hyperboloid d a))
    (h : RiemannianMetric T)
    (hchart : P202.ModelPolarData.HasProjectionChart T)
    (hind : P202.HyperboloidData.IsInduced h) : HyperboloidModel d a := by
  let chart := Classical.choose hchart
  obtain ⟨hmem, hsource, _, hproj⟩ := Classical.choose_spec hchart
  exact ⟨T, hchart,
    P202.Geometry.HyperboloidModel.inclusion_smoothAt ha T chart hmem hsource hproj, h,
    P202.Geometry.HyperboloidModel.tangent_identification d a ha T chart hmem hsource hproj, hind⟩

/-- Coordinate evaluation commutes with identification of equal base points. -/
private theorem coordinate_cast {d l : ℕ} {X : Type} [TopologicalSpace X]
    {T : SmoothManifold d .euclidean X}
    (L : ∀ p, TangentSpace T p →ₗ[ℝ] Euclidean l)
    {p q : X} (hpq : p = q) (x : TangentSpace T p) :
    L p x = L q (tangentCast T hpq x) := by
  subst q
  rfl

section
variable {n k : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
  {B : SmoothVectorBundle S k ι E}
  {c : ℝ} (Q : SpaceForm.{u} (n + k) c)

local instance : TopologicalSpace Q.carrier := Q.topology

private theorem realize_in_target
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (N : NormalData B)
    {U : Set M} (hU : IsOpen U) (R : SmoothManifold n .euclidean U)
    (hi : IsSmoothMap R S Subtype.val)
    (T : ∀ q : U, ((TangentSpace S q.val × E q.val) × ℝ) ≃ₗ[ℝ] Euclidean (n + k + 1))
    (hR : R.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas S.smoothStructure.val U hU))
    (hdev : Develops g C N c T)
    (hI : ∀ q, Function.Bijective (differential R S Subtype.val hi q))
    (gU : RiemannianMetric R)
    (hgU : IsMetricPreserving gU g Subtype.val (differential R S Subtype.val hi))
    {X : Type} [TopologicalSpace X] {A : SmoothManifold (n + k) .euclidean X}
    {h : RiemannianMetric A} {K : Connection (tangentBundle A)}
    (hK : IsLeviCivita h K)
    (e : CrossIsometry Q.manifold A Q.metric h)
    (J : ConnectionCoordinates h K c (ambientValue (n + k) c))
    (f : U → X) (hf : IsSmoothMap R A f)
    (D : ∀ q, TangentSpace R q →ₗ[ℝ] TangentSpace A (f q))
    (hD : PullsBackGerms R A f D)
    (hpos : ∀ q, J.position (f q) = T q (0, 1))
    (hsolder : ∀ q x, J.linear (f q) (D q x) =
      T q ((differential R S Subtype.val hi q x, 0), 0))
    (hrange : ∀ q, Set.range (J.linear (f q)) =
      {z | ambientValue (n + k) c (J.position (f q)) z = 0}) :
    let I := differential R S Subtype.val hi
    let P := P202.PullbackData.bundle B R Subtype.val hi
    letI := P.space.topology
    ∃ NU : NormalData P.space.bundle,
      (∀ q, NU.metric.form q = N.metric.form q.val) ∧
      P202.PullbackData.IsPullback B N.connection Subtype.val hi P NU.connection ∧
      (∀ q x y, NU.form q x y = N.form q.val (I q x) (I q y)) ∧
      Nonempty (Realization gU Q.metric NU) := by
  obtain ⟨J', hlin, hposition⟩ := transport e hK Q.leviCivita J
  let f' : U → Q.carrier := e.homeomorph.symm ∘ f
  have hf' : IsSmoothMap R Q.manifold f' :=
    SmoothManifolds.manifoldContDiff_comp (⊤ : ℕ∞) _ _ _
      A.smoothStructure.property.1.1 _ _ hf e.smooth_inverse
  have hmap (q : U) : e.homeomorph (f' q) = f q := e.homeomorph.apply_symm_apply (f q)
  have hpos' (q : U) : J'.position (f' q) = T q (0, 1) := by
    rw [hposition, hmap, hpos]
  let F (q : U) : (TangentSpace S q.val × E q.val) →ₗ[ℝ] Euclidean (n + k + 1) :=
    (T q).toLinearMap.comp (LinearMap.inl ℝ (TangentSpace S q.val × E q.val) ℝ)
  rcases hdev with ⟨hpair, hsm, _, _, htan, _, _, _, hder⟩
  have hF (q : U) : Function.Injective (F q) :=
    (T q).injective.comp (fun _ _ hx => congrArg Prod.fst hx)
  have hrange' (q : U) : Set.range (F q) = Set.range (J'.linear (f' q)) := by
    obtain ⟨L, hL, _⟩ := Geo0702.Models.crossIsometry_differential e (f' q)
    have hsurj : Function.Surjective (e.linear (f' q)) := hL ▸ L.surjective
    have hrangeComp :
        Set.range ((J.linear (e.homeomorph (f' q))).comp (e.linear (f' q))) =
          Set.range (J.linear (e.homeomorph (f' q))) := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨e.linear (f' q) x, rfl⟩
      · rintro ⟨x, rfl⟩
        obtain ⟨y, hy⟩ := hsurj x
        exact ⟨y, congrArg (J.linear (e.homeomorph (f' q))) hy⟩
    rw [hlin, hrangeComp, hmap, hrange, hpos]
    exact htan q
  have hpair' (q : U) (x y : TangentSpace S q.val × E q.val) :
      ambientValue (n + k) c (F q x) (F q y) =
        pairing g q.val x.1 y.1 + N.metric.form q.val x.2 y.2 := by
    change ambientValue (n + k) c (T q (x, 0)) (T q (y, 0)) = _
    rw [hpair]
    simp [pairingValue, sumPairingValue]
  have hsolder' (q : U) (x : TangentSpace R q) :
      J'.linear (f' q) (differential R Q.manifold f' hf' q x) =
        F q (differential R S Subtype.val hi q x, 0) := by
    have hcomp := crossDifferential_comp R A Q.manifold f e.homeomorph.symm hf
      e.smooth_inverse q (D q) (tangentPush A Q.manifold e.homeomorph.symm e.smooth_inverse (f q))
      (hD q) (tangentPush_spec A Q.manifold e.homeomorph.symm e.smooth_inverse (f q))
    have hdiff := crossDifferential_unique R Q.manifold f' hf' q _ _
      (differential_spec R Q.manifold f' hf' q) hcomp
    rw [hdiff, hlin]
    simp only [LinearMap.comp_apply]
    rw [coordinate_cast J.linear (hmap q)]
    exact (congrArg (J.linear (f q))
      (cross_forward_inverse e.homeomorph e.smooth e.smooth_inverse e.linear e.differential
        (f q) (D q x))).trans (hsolder q x)
  obtain ⟨NU, hmetric, hconn, hform, r, _⟩ :=
    assemble_development g C N J' Q.leviCivita hU R hR hi gU f' hf' F
      hI hgU hF hrange' hpair' hsolder'
      (fun Y ξ j => hsm Y ξ (0 : GlobalSmooth S) j) (by
        intro X Y ξ q
        simp only [ConnectionCoordinates.project, LinearMap.sub_apply, LinearMap.id_apply,
          LinearMap.smulRight_apply, smul_smul, mul_comm _ c, hpos' q]
        exact (hder q X Y ξ).1)
  exact ⟨NU, hmetric, hconn, hform, ⟨r⟩⟩

end

/-- Local marked realizations in every nonflat complete simply connected space form. -/
theorem local_existence_nonflat : LocalExistenceNonflat.{u,v,w} := by
  intro n k M _ S ι E _ _ _ B g C hC N c Q hc hd he
  let := Q.topology
  intro p
  obtain ⟨U, hU, hp, R, hi, T, hR, hdev, hI, hs, hh⟩ :=
    Geo0702.Immersion.QuadricDevelopment.into_quadric g C hC N c hc hd he p
  let inclusion : SmoothImmersion R S Subtype.val :=
    ⟨hi, differential R S Subtype.val hi, differential_spec R S Subtype.val hi,
      fun q => (hI q).1⟩
  obtain ⟨gU, hgU⟩ := Geo0702.Immersion.ImmersionData.inducedMetric_exists inclusion g
  refine ⟨U, hU, hp, R, hi, gU, hR, hI, hgU, ?_⟩
  rcases Q.standard with ⟨hzero, _⟩ | ⟨hpos, A, P, ⟨e⟩⟩ | ⟨hneg, T', h, hchart, hind, ⟨e⟩⟩
  · exact (hc hzero).elim
  · have hr : 1 / Real.sqrt c = radiusValue c := by rw [radiusValue, abs_of_pos hpos]
    revert e P
    rw [hr]
    intro P e
    obtain ⟨f, D, hf, hD, hposF, hdiffF, _, _, _⟩ := hs hpos P
    obtain ⟨J, hlin, hposition, hrange⟩ := literal_coordinate_models.2.1 hpos P
    refine realize_in_target Q g C N hU R hi T hR hdev hI gU hgU P.leviCivita e J f hf D hD
      (fun q => ?_) (fun q x => ?_) (fun q => hrange (f q))
    · rw [hposition, hposF]
    · rw [hlin, hdiffF]
  · have hr : 1 / Real.sqrt (-c) = radiusValue c := by rw [radiusValue, abs_of_neg hneg]
    revert e hind hchart h T'
    rw [hr]
    intro T' h hchart hind e
    let P := hyperboloidOfChart (one_div_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hc)))
      T' h hchart hind
    obtain ⟨K, hK, _⟩ := leviCivita_exists_unique P.metric
    obtain ⟨f, D, hf, hD, hposF, hdiffF, _, _, _⟩ := hh hneg P
    obtain ⟨J, hlin, hposition, hrange⟩ := literal_coordinate_models.2.2 hneg P K hK
    refine realize_in_target Q g C N hU R hi T hR hdev hI gU hgU hK e J f hf D hD
      (fun q => ?_) (fun q x => ?_) (fun q => hrange (f q))
    · rw [hposition, hposF]
      exact Fin.cons_self_tail _
    · rw [hlin, hdiffF]
      exact Fin.cons_self_tail _

end Geo0702.Immersion.C0610QuadricRealization
