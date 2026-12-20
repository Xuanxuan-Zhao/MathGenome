import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.GlobalProduct
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.InvariantSubbundles
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.DeRham

set_option autoImplicit false

noncomputable section

namespace Geo0702.Holonomy.DeRham

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.LeafData
open Geo0701.Specs.UniversalDeck (projection)
open P202.MetricData P202.LeviCivitaData P202.ConnectionData
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue)
open Specs.Geo0702.Holonomy.DeRham
open Specs.Geo0702.Holonomy.LeafContinuation (MarkedLeaf)
open Specs.Geo0702.Holonomy.LoopSets (fiberOrthogonalGroupValue fullHolonomyValue)
open Specs.Geo0702.Holonomy.SplittingLeaves (tangentDistribution)

universe u

attribute [local instance] leafTopology

theorem local_deRham : LocalDeRham.{u} := by
  intro n k l M _ S g E F hsplit hE hF p
  exact LocalProduct.local_product g _ E F (leviCivitaConnection_spec g) hsplit hE hF p

private theorem exists_markedLeaves
    {n k : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (E : BundleData.SmoothSubbundle (tangentBundle S) k)
    (hE : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) E) :
    ∃ A : Set (ModelChart n .euclidean M),
      IsCountableAdaptedAtlas (tangentDistribution E) A ∧
      ∀ p, Nonempty (MarkedLeaf g E A p) := by
  have hinv := SplittingLeaves.parallel_involutive _ E (leviCivitaConnection_spec g).1 hE
  obtain ⟨_, A, hA, hp, _, _, hleaf⟩ :=
    SplittingLeaves.riemannian_leaves.{u,u} (tangentDistribution E) g hinv
  refine ⟨A, hA, fun p => ?_⟩
  obtain ⟨T, hconn, hcharts, hT, _, h, hi, hinduced⟩ := hleaf p
  let _ : ConnectedSpace (leafSet A k p) := hconn
  let a : leafSet A k p := ⟨p, hp p⟩
  obtain ⟨_, hsurj, _, W, hW, _, _⟩ := UniversalCover.smoothCover T a
  have hcover := (P202.Geometry.CoveringMetricCompleteness.smoothCovering_iff_branches
    W T (projection a)).mpr ⟨hsurj, hW⟩
  obtain ⟨j, hj, _⟩ := P202.Geometry.CoveringMetricCompleteness.pullback_metric
    W T (projection a) hcover h
  exact ⟨⟨T, h, hconn, hcharts, hT, fun x v w => (hinduced x v w).symm,
    a, rfl, W, j, hW, hj⟩⟩

theorem global_deRham : GlobalDeRham.{u} := by
  intro n k l M _ _ _ S g hg E F hsplit hE hF p
  obtain ⟨A, hA, hfirst⟩ := exists_markedLeaves g E hE
  obtain ⟨D, hD, hsecond⟩ := exists_markedLeaves g F hF
  let R := (hsecond p).some
  let first (y : leafSet D l p) := (hfirst y.val).some
  let L := first R.point
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    P, hP, G, hG, φ, hφ, _, ha, hb, hdist⟩ :=
    GlobalProduct.globalProduct g hg E F hsplit hE hF A D hA hD p R first
  have h : IntrinsicProduct g E F A D R.point.val p :=
    ⟨L.leaf, R.leaf, L.integral, R.integral, L.metric, R.metric, L.point, R.point,
      L.connected, R.connected, L.plaques, R.plaques, L.point_val, R.point_val,
      L.induced, R.induced, P, hP, G, φ, hG, hφ, ha, hb, hdist⟩
  rw [R.point_val] at h
  exact ⟨A, D, hA, hD, h⟩

private theorem isCompl_metric_orthogonal
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (p : M) (U : Submodule ℝ (TangentSpace S p)) :
    IsCompl U ((pairing g p).orthogonal U) := by
  let _ : FiniteDimensional ℝ (TangentSpace S p) := (SmoothManifolds.tangent_dimension S p).1
  have href : (pairing g p).IsRefl := fun x y h => (g.symmetric p y x).trans h
  apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint href).mpr
  apply Submodule.disjoint_def.mpr
  intro x hx hxo
  by_contra hne
  exact (ne_of_gt (g.positive p x hne)) (hxo x hx)

theorem holonomy_deRham : HolonomyDeRham.{u} := by
  intro n M _ _ S g p U V hUV hort hhol
  have hC : BundleData.IsMetricCompatible (leviCivitaConnectionValue g) g.form :=
    (leviCivitaConnection_spec g).2
  have hinv (A : fiberOrthogonalGroupValue (g.form p))
      (hA : A ∈ fullHolonomyValue (leviCivitaConnectionValue g) g hC p) :
      (A : TangentSpace S p ≃ₗ[ℝ] TangentSpace S p) '' (U : Set (TangentSpace S p)) =
        (U : Set (TangentSpace S p)) := by
    obtain ⟨a, b, γ, hγ⟩ := hA
    rw [funext hγ]
    exact hhol a b γ
  obtain ⟨k, E, l, F, hE, hpE, _, _, hF, horth, _⟩ :=
    InvariantSubbundles.invariantSubbundle_extension _ g hC p U hinv
  have hsplit : Specs.Geo0702.Holonomy.LocalProduct.IsOrthogonalSplitting g E F := by
    intro q
    rw [horth q]
    exact ⟨isCompl_metric_orthogonal g q (E.fiber q), fun x hx y hy => hy x hx⟩
  have hpF : F.fiber p = V := by
    rw [horth p, hpE]
    apply le_antisymm _ (fun y hy x hx => hort x hx y hy)
    intro z hz
    have hzsup : z ∈ U ⊔ V := hUV.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hzsup
    have hz' : pairing g p x x = 0 := by
      calc
        pairing g p x x = pairing g p x x + pairing g p x y := by rw [hort x hx y hy, add_zero]
        _ = pairing g p x (x + y) := (map_add (pairing g p x) x y).symm
        _ = 0 := hz x hx
    have hzero : x = 0 := by
      by_contra hne
      exact (ne_of_gt (g.positive p x hne)) hz'
    simpa [hzero] using hy
  refine ⟨k, l, E, F, hpE, hpF, hsplit, hE, hF, local_deRham g E F hsplit hE hF, ?_⟩
  intro hsc hg
  let _ : SimplyConnectedSpace M := hsc
  exact global_deRham g hg E F hsplit hE hF p

end Geo0702.Holonomy.DeRham
