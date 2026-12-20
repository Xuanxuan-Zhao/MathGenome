import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.C0610FlatRealization
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.C0610CoordinateRealization
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.EuclideanDevelopment
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.ModelGeometry
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.Immersion.C0610FlatRealization

open SmoothManifolds (differential differential_spec)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.BundleData SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.FrameData
open SmoothManifolds.ParametricTransversalityData (liftedEuclideanChart)
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.SpaceFormData P202.KillingHopfData
open P202.Geometry.EuclideanSphericalModels
  (euclideanChart euclideanChart_mem euclideanCoordinates euclideanModel euclidean_conclusion)
open P202.Geometry.KillingHopf.Transport
open Specs.Geo0702.Core.Models
open Specs.Geo0702.Immersion.C0610FlatRealization
open Specs.Geo0702.Immersion.C0610CoordinateRealization (flatPairing ConnectionCoordinates)
open Geo0702.Immersion.C0610CoordinateRealization
  (flatCoordinates flatCoordinates_range flatPairing_apply transport assemble_development)
open private isometryOfDevelopment inverseIsometry from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.ModelGeometry

universe u v w

private theorem standard_euclidean_comparison {d : ℕ} (hd : 2 ≤ d)
    (Q : SpaceForm.{u} d 0) :
    letI := Q.topology
    Nonempty (CrossIsometry (euclideanModel d).manifold Q.manifold
      (euclideanModel d).metric Q.metric) := by
  letI := Q.topology
  letI := Q.simply_connected
  have hG := euclidean_conclusion d
  letI : SimplyConnectedSpace (P202.SpaceFormData.E d) := hG.2.1
  exact isometryOfDevelopment
    (P202.Geometry.GlobalSpaceFormDevelopment.euclidean_development _ hd (euclideanModel d) hG)
    hG.2.2.1 Q.leviCivita Q.represents Q.constant_sectional Q.complete

private theorem unlift_euclidean_smooth {d : ℕ}
    (A : SmoothManifold d .euclidean (ULift.{u} (Euclidean d)))
    (hA : liftedEuclideanChart d ∈ A.smoothStructure.val) :
    IsSmoothMap A (euclideanModel d).manifold
      (fun z : ULift.{u} (Euclidean d) => WithLp.toLp 2 z.down) := by
  intro z
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
    A.smoothStructure.property.1 (euclideanModel d).manifold.smoothStructure.property.1
    _ z).mpr
  exact ⟨((PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).symm.continuous.comp
    Homeomorph.ulift.continuous).continuousAt,
    liftedEuclideanChart d, hA, euclideanChart d, euclideanChart_mem d,
    Set.mem_univ _, (by simp), Set.univ, isOpen_univ, Set.mem_univ _,
    id, contDiff_id.contDiffOn, Filter.Eventually.of_forall fun _ => rfl⟩

private theorem unlift_euclidean_coordinates {d : ℕ}
    (A : SmoothManifold d .euclidean (ULift.{u} (Euclidean d)))
    (hA : liftedEuclideanChart d ∈ A.smoothStructure.val)
    (z : ULift.{u} (Euclidean d))
    (L : TangentSpace A z ≃ₗ[ℝ] Euclidean d)
    (hL : IsChartCoordinates A z (liftedEuclideanChart d) L)
    (v : TangentSpace A z) :
    WithLp.ofLp (euclideanCoordinates d (WithLp.toLp 2 z.down)
      (tangentPush A (euclideanModel d).manifold
        (fun x : ULift.{u} (Euclidean d) => WithLp.toLp 2 x.down)
        (unlift_euclidean_smooth A hA) z v)) = L v := by
  let G := euclideanModel d
  let f (x : ULift.{u} (Euclidean d)) : P202.SpaceFormData.E d := WithLp.toLp 2 x.down
  let hf := unlift_euclidean_smooth A hA
  let F := (tangentStructure G.manifold).fiberCoordinates.equiv
    (euclideanChart d) (euclideanChart_mem d) (f z) (by simp [f])
  have hF := (tangentStructure G.manifold).fiberCoordinates.isCoordinates (euclideanChart d)
    (euclideanChart_mem d) (f z) (by simp [f])
  have hcoord := crossDifferential_jacobian A G.manifold f hf z _ (tangentPush_spec A G.manifold f hf z)
    (liftedEuclideanChart d) (euclideanChart d) hA (euclideanChart_mem d)
    (Set.mem_univ _) (by simp [f]) L F hL hF Set.univ id isOpen_univ
    (Set.mem_univ _) contDiff_id.contDiffOn (.of_forall fun _ => rfl) v
  rw [fderiv_id] at hcoord
  exact hcoord

private theorem coordinates_of_equal_maps
    {n d : ℕ} {M : Type u} {Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
    {R : SmoothManifold n .euclidean M} {T : SmoothManifold d .euclidean Y}
    {b f : M → Y} (hbf : b = f) (hf : IsSmoothMap R T f) (q : M)
    (L : TangentSpace R q →ₗ[ℝ] TangentSpace T (b q))
    (hL : CrossDifferential R T b q L)
    (J : ∀ y, TangentSpace T y →ₗ[ℝ] Euclidean d) (x : TangentSpace R q) :
    J (b q) (L x) = J (f q) (tangentPush R T f hf q x) := by
  subst b
  rw [crossDifferential_unique R T f hf q L _ hL (tangentPush_spec R T f hf q)]

/-- At zero curvature the Cartesian development realizes the prescribed metric,
normal connection and second fundamental form on an open neighborhood. -/
theorem local_existence_flat : LocalExistenceFlat.{u,v,w} := by
  intro n k M _ S ι E _ _ _ B g C hC N Q hd heq
  letI := Q.topology
  intro p
  obtain ⟨D⟩ := Geo0702.Immersion.EuclideanDevelopment.exists_development g C hC N heq p
  obtain ⟨R, _, hR, hi⟩ := SmoothManifolds.exists_openSubset_smoothManifold S D.U D.isOpen_U
  let I := differential R S Subtype.val hi
  have hI (q : D.U) : Function.Bijective (I q) := by
    obtain ⟨L, hL⟩ :=
      SmoothManifolds.OrientedTopDegreeResults.LocalTransport.open_inclusion_differential_equiv
        S D.U D.isOpen_U R hR hi q
    have hIL := crossDifferential_unique R S Subtype.val hi q (I q) L.toLinearMap
      (differential_spec R S Subtype.val hi q) hL
    rw [hIL]
    exact L.bijective
  let inclusion : SmoothImmersion R S Subtype.val :=
    ⟨hi, I, differential_spec R S Subtype.val hi, fun q => (hI q).injective⟩
  obtain ⟨gU, hgU⟩ := Geo0702.Immersion.ImmersionData.inducedMetric_exists inclusion g
  let fLift : D.U → ULift.{u} (Euclidean (n + k)) := fun q => ULift.up (D.f q.val)
  have hfLift : IsSmoothMap R D.target fLift := fun q =>
    SmoothManifolds.manifoldContDiffAt_comp S.smoothStructure.property.1.1 (hi q)
      (D.smooth q.val q.property)
  let G := euclideanModel (n + k)
  let a (z : ULift.{u} (Euclidean (n + k))) : P202.SpaceFormData.E (n + k) :=
    WithLp.toLp 2 z.down
  let ha := unlift_euclidean_smooth D.target D.target_chart
  let f₀ := a ∘ fLift
  have hf₀ : IsSmoothMap R G.manifold f₀ :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _
      D.target.smoothStructure.property.1.1 _ _ hfLift ha
  let K := tangentPush D.target G.manifold a ha
  let F := differential R D.target fLift hfLift
  let J₀ := flatCoordinates (n + k)
  have hcart (q : D.U) (x : TangentSpace R q) :
      J₀.linear (f₀ q) (tangentPush R G.manifold f₀ hf₀ q x) = D.T q (I q x, 0) := by
    obtain ⟨L, J, hL, hJ, hdeveloped⟩ := D.differential q
    have hcomp : CrossDifferential R D.target fLift q (L.comp (I q)) :=
      P202.Geometry.LocalSpaceFormDevelopment.Localization.differential_comp_at
        R S D.target Subtype.val (ULift.up ∘ D.f) q (D.smooth q.val q.property)
        (I q) L (differential_spec R S Subtype.val hi q) hL
    have hF := crossDifferential_unique R D.target fLift hfLift q (F q) (L.comp (I q))
      (differential_spec R D.target fLift hfLift q) hcomp
    have hDf := crossDifferential_unique R G.manifold f₀ hf₀ q
      (tangentPush R G.manifold f₀ hf₀ q) ((K (fLift q)).comp (F q))
      (tangentPush_spec R G.manifold f₀ hf₀ q)
      (crossDifferential_comp R D.target G.manifold fLift a hfLift ha q (F q) (K (fLift q))
        (differential_spec R D.target fLift hfLift q) (tangentPush_spec D.target G.manifold a ha (fLift q)))
    rw [hDf]
    calc
      _ = J (F q x) :=
        unlift_euclidean_coordinates D.target D.target_chart (fLift q) J hJ (F q x)
      _ = _ := by
        rw [hF]
        exact LinearMap.congr_fun hdeveloped (I q x)
  obtain ⟨e⟩ := standard_euclidean_comparison hd Q
  let e' := inverseIsometry e
  obtain ⟨J, hJ, _⟩ := transport e' G.leviCivita Q.leviCivita J₀
  have hJrange (y : Q.carrier) : Set.range (J.linear y) = Set.univ := by
    obtain ⟨L, hL, _⟩ := Geo0702.Models.crossIsometry_differential e' y
    rw [hJ, ← hL]
    have hsurj := Set.range_eq_univ.mp (flatCoordinates_range (n + k) (e'.homeomorph y))
    exact (hsurj.comp L.surjective).range_eq
  let f := e.homeomorph ∘ f₀
  have hf : IsSmoothMap R Q.manifold f :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _
      G.manifold.smoothStructure.property.1.1 _ _ hf₀ e.smooth
  have hsolder (q : D.U) (x : TangentSpace R q) :
      J.linear (f q) (differential R Q.manifold f hf q x) = D.T q (I q x, 0) := by
    rw [hJ]
    have hback : e'.homeomorph ∘ f = f₀ := funext fun z => e.homeomorph.symm_apply_apply (f₀ z)
    have hcomp := crossDifferential_comp R Q.manifold G.manifold f e'.homeomorph
      hf e'.smooth q (differential R Q.manifold f hf q) (e'.linear (f q))
      (differential_spec R Q.manifold f hf q) (e'.differential (f q))
    exact (coordinates_of_equal_maps hback hf₀ q _ hcomp J₀.linear x).trans (hcart q x)
  have hpair (q : D.U) (x y : TangentSpace S q.val × E q.val) :
      flatPairing (n + k) (D.T q x) (D.T q y) =
        pairing g q.val x.1 y.1 + N.metric.form q.val x.2 y.2 := by
    rw [flatPairing_apply]
    exact D.isometric q x y
  have hproject (y : Q.carrier) : J.project y = LinearMap.id := by
    simp [ConnectionCoordinates.project]
  obtain ⟨NU, hm, hc, hb, r, _⟩ :=
    assemble_development g C N J Q.leviCivita D.isOpen_U R hR hi gU f hf
      (fun q => (D.T q).toLinearMap) hI hgU
      (fun q => (D.T q).injective)
      (fun q => ((D.T q).surjective.range_eq).trans (hJrange (f q)).symm)
      hpair hsolder
      (fun Y ξ j q hq => (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
        (D.smooth_pair Y ξ ⟨q, hq⟩ j))
      (fun X Y ξ q => by
        rw [hproject]
        exact funext fun j => D.differentiate_pair X Y ξ q j)
  exact ⟨D.U, D.isOpen_U, D.mem_U, R, hi, gU, hR, hI, hgU, NU, hm, hc, hb, ⟨r⟩⟩

end Geo0702.Immersion.C0610FlatRealization
