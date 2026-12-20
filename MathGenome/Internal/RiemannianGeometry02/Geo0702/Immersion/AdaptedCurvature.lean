import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.AdaptedCurvature
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.FundamentalData
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.BundleCurvature

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

namespace Geo0702.Immersion.AdaptedCurvature

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.SectionExtensionData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.TorsionMetricData
open P202.CurvatureEquationsData (bundleCurvature)
open P202.Geometry.ConnectionForms
  (section_ext section_add_apply section_zero_apply section_smul_apply scalarDerivative_global)
open P202.Geometry.GaussCodazziRicci (bundleCurvature_apply bundleCurvature_add)
open Specs.Geo0702.Immersion.ImmersionData (NormalData)
open Specs.Geo0702.Immersion.FundamentalData (secondSection)
open Geo0702.Immersion.FundamentalData

universe u v w

variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
  {B : SmoothVectorBundle S k ι E}
variable (V : SumBundle B) (g : RiemannianMetric S)
  (C : Connection (tangentBundle S)) (N : NormalData B)

local notation "D" => adaptedConnection V g C N
local notation "G" => sumMetric V g N

private theorem cov_pair_apply (X Y : Field S) (ξ : Section B) (p : M) :
    letI := V.space.topology
    ((D).cov X (pairSection V Y ξ)).val p =
      ((C.cov X Y).val p - shape g N p (ξ.val p) (X.val p),
        (N.connection.cov X ξ).val p + N.form p (X.val p) (Y.val p)) :=
  adaptedConnection_formula V g C N X Y ξ _ (fun _ => rfl) p

private theorem cov_tangentPart (X : Field S) :
    letI := V.space.topology
    ∀ s : Section V.space.bundle,
      tangentPart V ((D).cov X s) =
        C.cov X (tangentPart V s) + (-1 : ℝ) • shapeSection g N (normalPart V s) X := by
  letI := V.space.topology
  intro s
  apply section_ext
  intro p
  change (((D).cov X s).val p).1 =
    (C.cov X (tangentPart V s)).val p + (-1 : ℝ) • shape g N p (s.val p).2 (X.val p)
  rw [← P202.Geometry.LeviCivita.tangent_sub_as_add]
  exact congrArg Prod.fst
    (adaptedConnection_formula V g C N X (tangentPart V s) (normalPart V s) s (fun _ => rfl) p)

private theorem cov_normalPart (X : Field S) :
    letI := V.space.topology
    ∀ s : Section V.space.bundle,
      normalPart V ((D).cov X s) =
        N.connection.cov X (normalPart V s) + secondSection N X (tangentPart V s) := by
  letI := V.space.topology
  intro s
  apply section_ext
  intro p
  exact congrArg Prod.snd
    (adaptedConnection_formula V g C N X (tangentPart V s) (normalPart V s) s (fun _ => rfl) p)

@[simp] private theorem tangentPart_pair (Y : Field S) (ξ : Section B) :
    letI := V.space.topology
    tangentPart V (pairSection V Y ξ) = Y :=
  section_ext fun _ => rfl

@[simp] private theorem normalPart_pair (Y : Field S) (ξ : Section B) :
    letI := V.space.topology
    normalPart V (pairSection V Y ξ) = ξ :=
  section_ext fun _ => rfl

@[simp] private theorem shapeSection_zero (X : Field S) : shapeSection g N 0 X = 0 := by
  apply section_ext
  intro p
  apply (P202.ScalarData.musical g p).injective
  apply LinearMap.ext
  intro y
  change pairing g p (shape g N p 0 (X.val p)) y = pairing g p 0 y
  simp only [shape_pairing g N, map_zero, LinearMap.zero_apply]

@[simp] private theorem secondSection_zero_right (X : Field S) :
    secondSection N X 0 = 0 := by
  apply section_ext
  intro p
  change N.form p (X.val p) 0 = 0
  exact map_zero _

private theorem secondSection_add_right (X Y Z : Field S) :
    secondSection N X (Y + Z) = secondSection N X Y + secondSection N X Z :=
  section_ext fun p => (N.form p (X.val p)).map_add (Y.val p) (Z.val p)

private theorem secondSection_smul_right (X : Field S) (b : ℝ) (Y : Field S) :
    secondSection N X (b • Y) = b • secondSection N X Y :=
  section_ext fun p => (N.form p (X.val p)).map_smul b (Y.val p)

private theorem secondSection_symm (X Y : Field S) :
    secondSection N X Y = secondSection N Y X :=
  section_ext fun p => N.symmetric p _ _

theorem solder_closed (hC : IsLeviCivita g C) (X Y : Field S) (p : M) :
    letI := V.space.topology
    ((D).cov X (pairSection V Y 0)).val p -
      ((D).cov Y (pairSection V X 0)).val p = (pairSection V (bracket X Y) 0).val p := by
  letI := V.space.topology
  have hXY : (bracket X Y).val p = (C.cov X Y).val p - (C.cov Y X).val p := by
    rw [P202.Geometry.CurvatureAlgebra.bracket_cov C hC.1]
    rw [section_add_apply, section_smul_apply, P202.Geometry.LeviCivita.tangent_sub_as_add]
  have hshape (Z : Field S) : shape g N p 0 (Z.val p) = 0 :=
    congrArg (fun W : Field S => W.val p) (shapeSection_zero g N Z)
  rw [cov_pair_apply, cov_pair_apply]
  simp only [map_zero, section_zero_apply, hshape, zero_add, pairSection_val]
  apply Prod.ext
  · change ((C.cov X Y).val p - 0) - ((C.cov Y X).val p - 0) = (bracket X Y).val p
    simp only [P202.Geometry.LeviCivita.tangent_sub_as_add p _ 0, smul_zero, add_zero]
    exact hXY.symm
  · exact sub_eq_zero.mpr (N.symmetric p _ _)

private theorem pairing_symm (p : M) (x y : TangentSpace S p) :
    pairing g p x y = pairing g p y x := g.symmetric p x y

theorem metric_compatible (hC : IsLeviCivita g C) :
    letI := V.space.topology
    MetricCompatible V.space.bundle D G := by
  letI := V.space.topology
  intro X s t p
  let Y := tangentPart V s
  let Z := tangentPart V t
  let ξ := normalPart V s
  let η := normalPart V t
  let F : GlobalSmooth S := ⟨fun q => pairing g q (Y.val q) (Z.val q),
    Geo0702.BundleCurvature.pairing_smooth_of_coordinates g.form g.smooth Y Z⟩
  let H : GlobalSmooth S := ⟨fun q => N.metric.form q (ξ.val q) (η.val q),
    Geo0702.BundleCurvature.pairing_smooth_of_coordinates N.metric.form N.metric.smooth ξ η⟩
  have hd :
      scalarDerivative S (F + H).val p (X.val p) =
        scalarDerivative S F.val p (X.val p) + scalarDerivative S H.val p (X.val p) := by
    rw [scalarDerivative_global, scalarDerivative_global, scalarDerivative_global, map_add]
    rfl
  have ht := hC.2 X Y Z p
  have hn := N.metricCompatible X ξ η p
  change scalarDerivative S F.val p (X.val p) = _ at ht
  change scalarDerivative S H.val p (X.val p) = _ at hn
  change scalarDerivative S (F + H).val p (X.val p) =
    sumPairing g N p (((D).cov X s).val p) (t.val p) +
      sumPairing g N p (s.val p) (((D).cov X t).val p)
  rw [hd, ht, hn, adaptedConnection_formula V g C N X Y ξ s (fun _ => rfl) p,
    adaptedConnection_formula V g C N X Z η t (fun _ => rfl) p]
  change _ =
    (pairing g p ((C.cov X Y).val p - shape g N p (ξ.val p) (X.val p)) (Z.val p) +
      N.metric.form p ((N.connection.cov X ξ).val p + N.form p (X.val p) (Y.val p))
        (η.val p)) +
    (pairing g p (Y.val p) ((C.cov X Z).val p - shape g N p (η.val p) (X.val p)) +
      N.metric.form p (ξ.val p)
        ((N.connection.cov X η).val p + N.form p (X.val p) (Z.val p)))
  rw [pairing_symm g p (Y.val p) (_ - _)]
  simp only [P202.Geometry.LeviCivita.tangent_sub_as_add, map_add, map_smul,
    LinearMap.add_apply, LinearMap.smul_apply, neg_one_smul,
    shape_pairing g N]
  rw [pairing_symm g p ((C.cov X Z).val p) (Y.val p),
    N.metric.symmetric p (ξ.val p) (N.form p (X.val p) (Z.val p))]
  ring

/-- The tangent column of the curvature, using Gauss and Codazzi. -/
private theorem curvature_tangent (hC : IsLeviCivita g C) {c : ℝ}
    (he : Equations g C hC N c) (X Y Z : Field S) (p : M) :
    letI := V.space.topology
    (bundleCurvature D X Y (pairSection V Z 0)).val p =
      (c • (pairing g p (Y.val p) (Z.val p) • X.val p -
        pairing g p (X.val p) (Z.val p) • Y.val p), 0) := by
  letI := V.space.topology
  apply Prod.ext
  · rw [bundleCurvature_apply]
    change (tangentPart V ((D).cov X ((D).cov Y (pairSection V Z 0)))).val p -
      (tangentPart V ((D).cov Y ((D).cov X (pairSection V Z 0)))).val p -
      (tangentPart V ((D).cov (bracket X Y) (pairSection V Z 0))).val p = _
    have h := he.1 X Y Z p
    rw [P202.Geometry.CurvatureAlgebra.curvature_apply] at h
    simp only [cov_tangentPart, cov_normalPart, tangentPart_pair, normalPart_pair, map_zero,
      shapeSection_zero, smul_zero, zero_add, add_zero, section_add_apply, section_smul_apply,
      neg_one_smul]
    change (C.cov X (C.cov Y Z)).val p -
      shape g N p (N.form p (Y.val p) (Z.val p)) (X.val p) -
      ((C.cov Y (C.cov X Z)).val p -
        shape g N p (N.form p (X.val p) (Z.val p)) (Y.val p)) -
      (C.cov (bracket X Y) Z).val p = _
    simp only [P202.Geometry.LeviCivita.tangent_sub_as_add, shape] at h ⊢
    linear_combination (norm := module) h
  · rw [bundleCurvature_apply]
    change (normalPart V ((D).cov X ((D).cov Y (pairSection V Z 0)))).val p -
      (normalPart V ((D).cov Y ((D).cov X (pairSection V Z 0)))).val p -
      (normalPart V ((D).cov (bracket X Y) (pairSection V Z 0))).val p = 0
    have hb : secondSection N (bracket X Y) Z =
        secondSection N (C.cov X Y) Z + (-1 : ℝ) • secondSection N (C.cov Y X) Z := by
      rw [P202.Geometry.CurvatureAlgebra.bracket_cov C hC.1 X Y,
        secondSection_symm N (_ + _) Z, secondSection_add_right, secondSection_smul_right,
        secondSection_symm N Z (C.cov X Y), secondSection_symm N Z (C.cov Y X)]
    have h := he.2.1 X Y Z p
    change (N.connection.cov X (secondSection N Y Z)).val p -
      (secondSection N (C.cov X Y) Z).val p - (secondSection N Y (C.cov X Z)).val p =
      (N.connection.cov Y (secondSection N X Z)).val p -
      (secondSection N (C.cov Y X) Z).val p - (secondSection N X (C.cov Y Z)).val p at h
    simp only [cov_tangentPart, cov_normalPart, tangentPart_pair, normalPart_pair, map_zero,
      shapeSection_zero, smul_zero, zero_add, add_zero, hb, section_add_apply, section_smul_apply,
      neg_one_smul]
    linear_combination (norm := abel) h

private theorem shape_self_adjoint (p : M) (ξ : E p) (x y : TangentSpace S p) :
    pairing g p (shape g N p ξ x) y = pairing g p x (shape g N p ξ y) := by
  rw [pairing_symm g p x (shape g N p ξ y), shape_pairing g N, shape_pairing g N,
    N.symmetric p x y]

/-- The normal diagonal block vanishes by the Ricci equation. -/
private theorem curvature_normal_normal (hC : IsLeviCivita g C) {c : ℝ}
    (he : Equations g C hC N c) (X Y : Field S) (ξ : Section B) (p : M) :
    letI := V.space.topology
    ((bundleCurvature D X Y (pairSection V 0 ξ)).val p).2 = 0 := by
  letI := V.space.topology
  let r := normalPart V (bundleCurvature D X Y (pairSection V 0 ξ))
  change r.val p = 0
  have hexpand : r.val p = (bundleCurvature N.connection X Y ξ).val p -
      N.form p (X.val p) (shape g N p (ξ.val p) (Y.val p)) +
      N.form p (Y.val p) (shape g N p (ξ.val p) (X.val p)) := by
    change ((bundleCurvature D X Y (pairSection V 0 ξ)).val p).2 = _
    rw [bundleCurvature_apply, bundleCurvature_apply]
    change (normalPart V ((D).cov X ((D).cov Y (pairSection V 0 ξ)))).val p -
      (normalPart V ((D).cov Y ((D).cov X (pairSection V 0 ξ)))).val p -
      (normalPart V ((D).cov (bracket X Y) (pairSection V 0 ξ))).val p = _
    simp only [cov_tangentPart, cov_normalPart, tangentPart_pair, normalPart_pair, map_zero,
      secondSection_zero_right, zero_add, add_zero, secondSection_smul_right, section_add_apply,
      section_smul_apply, neg_one_smul]
    change _ = (N.connection.cov X (N.connection.cov Y ξ)).val p -
      (N.connection.cov Y (N.connection.cov X ξ)).val p -
      (N.connection.cov (bracket X Y) ξ).val p -
      (secondSection N X (shapeSection g N ξ Y)).val p +
      (secondSection N Y (shapeSection g N ξ X)).val p
    abel
  have hz : N.metric.form p (r.val p) (r.val p) = 0 := by
    conv_lhs => arg 1; rw [hexpand]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, he.2.2 X Y ξ r p,
      P202.Geometry.LeviCivita.tangent_sub_as_add, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [shape_self_adjoint g N p (ξ.val p)
        (shape g N p (r.val p) (X.val p)) (Y.val p),
      shape_self_adjoint g N p (r.val p)
        (shape g N p (ξ.val p) (X.val p)) (Y.val p)]
    rw [pairing_symm g p (shape g N p (ξ.val p) (X.val p))
        (shape g N p (r.val p) (Y.val p))]
    rw [shape_pairing g N, shape_pairing g N]
    ring
  by_contra h
  exact (ne_of_gt (N.metric.positive p (r.val p) h)) hz

private theorem curvature_normal (hC : IsLeviCivita g C) {c : ℝ}
    (he : Equations g C hC N c) (X Y : Field S) (ξ : Section B) (p : M) :
    letI := V.space.topology
    (bundleCurvature D X Y (pairSection V 0 ξ)).val p = 0 := by
  letI := V.space.topology
  apply Prod.ext
  · let s := pairSection V 0 ξ
    let t := tangentPart V (bundleCurvature D X Y s)
    change t.val p = 0
    obtain ⟨R, hR, _⟩ := Geo0702.BundleCurvature.tensor_exists_unique D
    have hsmooth (u v : Section V.space.bundle) :
        (fun q => (G).form q (u.val q) (v.val q)) ∈ SmoothManifolds.globalSmoothAlgebra S :=
      Geo0702.BundleCurvature.pairing_smooth_of_coordinates (G).form (G).smooth u v
    have h := Geo0702.BundleCurvature.skew_adjoint D R hR (G).form hsmooth
      (metric_compatible V g C N hC) p (X.val p) (Y.val p) (s.val p) ((pairSection V t 0).val p)
    rw [hR X Y s p, hR X Y (pairSection V t 0) p, curvature_tangent V g C N hC he] at h
    change pairing g p (t.val p) (t.val p) + N.metric.form p _ 0 +
      (pairing g p 0 _ + N.metric.form p (ξ.val p) 0) = 0 at h
    simp only [map_zero, LinearMap.zero_apply, add_zero] at h
    by_contra ht
    exact (ne_of_gt (g.positive p (t.val p) ht)) h
  · exact curvature_normal_normal V g C N hC he X Y ξ p

theorem curvature_formula (hC : IsLeviCivita g C) {c : ℝ}
    (he : Equations g C hC N c) (X Y : Field S) :
    letI := V.space.topology
    ∀ (s : Section V.space.bundle) (p : M),
      (bundleCurvature D X Y s).val p =
        c • ((G).form p ((pairSection V Y 0).val p) (s.val p) • (pairSection V X 0).val p -
          (G).form p ((pairSection V X 0).val p) (s.val p) • (pairSection V Y 0).val p) := by
  letI := V.space.topology
  intro s p
  let Z := tangentPart V s
  let ξ := normalPart V s
  have hs : s = pairSection V Z 0 + pairSection V 0 ξ := by
    apply section_ext
    intro q
    simp only [section_add_apply, pairSection_val, section_zero_apply, Prod.mk_add_mk,
      add_zero, zero_add]
    rfl
  conv_lhs => rw [hs]
  rw [bundleCurvature_add, section_add_apply, curvature_tangent V g C N hC he,
    curvature_normal V g C N hC he, add_zero]
  change _ = c • ((pairing g p (Y.val p) (Z.val p) + N.metric.form p 0 (ξ.val p)) •
    (X.val p, 0) - (pairing g p (X.val p) (Z.val p) + N.metric.form p 0 (ξ.val p)) •
    (Y.val p, 0))
  simp only [map_zero, LinearMap.zero_apply, add_zero]
  exact Prod.ext rfl (by simp)

theorem exists_adapted_connection :
    Specs.Geo0702.Immersion.AdaptedCurvature.ExistsAdaptedConnection := by
  intro n k a M _ S ι E _ _ _ B g C hC N
  let V := sumBundle B
  refine ⟨V, sumMetric V g N, adaptedConnection V g C N, theta_smooth V, rfl, adaptedConnection_formula V g C N,
    metric_compatible V g C N hC, solder_closed V g C N hC, ?_⟩
  intro c he X Y s p
  exact curvature_formula V g C N hC he X Y s p

end Geo0702.Immersion.AdaptedCurvature
