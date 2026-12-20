import MathGenome.Internal.RiemannianGeometry02.Geo0702.Curvature.SubmersionData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Curvature.BasicKoszul
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0103
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.TorsionAndMetric
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.MetricSplittings

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

namespace Geo0702.BasicKoszul

open SmoothManifolds (differential differential_spec manifoldContDiffAt_comp)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
open SmoothManifolds.DistributionData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.TorsionMetricData
open Filter
open scoped Topology ContDiff
open Geo0702.SubmersionData
open Specs.Geo0702.Curvature.BasicKoszul
open P202.Geometry

universe u

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}

theorem related_bracket : RelatedBracket.{u} := by
  intro n m M N _ _ S T f hf U V X Y X₀ Y₀ hm hX hY p hp
  have hfp := hm hp
  obtain ⟨A, hA⟩ := localTangentField_exists_representative X p hp
  obtain ⟨B, hB⟩ := localTangentField_exists_representative Y p hp
  obtain ⟨A₀, hA₀⟩ := localTangentField_exists_representative X₀ (f p) hfp
  obtain ⟨B₀, hB₀⟩ := localTangentField_exists_representative Y₀ (f p) hfp
  have hc : Tendsto f (𝓝 p) (𝓝 (f p)) :=
    (hf p).1
  have hrA : ∀ᶠ q in 𝓝 p, differential S T f hf q (A.val q) = A₀.val (f q) := by
    filter_upwards [U.isOpen.mem_nhds hp, hA, hc.eventually hA₀] with q hq ha ha₀
    rw [ha, ha₀, hX q hq]
  have hrB : ∀ᶠ q in 𝓝 p, differential S T f hf q (B.val q) = B₀.val (f q) := by
    filter_upwards [U.isOpen.mem_nhds hp, hB, hc.eventually hB₀] with q hq hb hb₀
    rw [hb, hb₀, hY q hq]
  rw [localLieBracket_eq_of_eventuallyEq X Y p hp A B hA hB,
    localLieBracket_eq_of_eventuallyEq X₀ Y₀ (f p) hfp A₀ B₀ hA₀ hB₀]
  exact LeviCivita.bracket_related_at f hf _ (differential_spec S T f hf) A B A₀ B₀ p hrA hrB

private def globalLocal {U : TopologicalSpace.Opens M} (X : Field S) :
    LocalTangentField S U :=
  ⟨X.val, fun p _ => (originalField S X).smooth p⟩

theorem vertical_basic_bracket : VerticalBasicBracket.{u} := by
  intro n m M N _ _ S T f g hf U V W X X₀ hW hX p hp
  let Z : LocalTangentField T V := globalLocal (0 : Field T)
  change differential S T f hf p ((localLieBracket W X).val p) = 0
  rw [related_bracket hf W X Z X₀ hX.1 (fun q hq => hW q hq)
    (fun q hq => (hX.2 q hq).2) p hp]
  obtain ⟨A, hA⟩ := localTangentField_exists_representative X₀ (f p) (hX.1 hp)
  rw [localLieBracket_eq_of_eventuallyEq Z X₀ (f p) (hX.1 hp) 0 A
    (Filter.Eventually.of_forall fun _ => rfl) hA]
  have hz : bracket (0 : Field T) A = 0 := by
    simpa only [zero_smul] using TorsionAndMetric.bracket_smul_left (0 : ℝ) (0 : Field T) A
  rw [hz]
  rfl

theorem local_bracket_skew {U : TopologicalSpace.Opens M}
    (X Y : LocalTangentField S U) (p : U) :
    (localLieBracket X Y).val p = -(localLieBracket Y X).val p := by
  obtain ⟨A, hA⟩ := localTangentField_exists_representative X p p.property
  obtain ⟨B, hB⟩ := localTangentField_exists_representative Y p p.property
  rw [localLieBracket_eq_of_eventuallyEq X Y p p.property A B hA hB,
    localLieBracket_eq_of_eventuallyEq Y X p p.property B A hB hA]
  simpa only [ConnectionForms.section_smul_apply, neg_one_smul] using
    congrArg (fun W : Field S => W.val p) (TorsionAndMetric.bracket_skew A B)

theorem oneill_skew : OneillSkew.{u} := by
  intro n m M N _ _ S T f g hf U X Y p
  change (1 / 2 : ℝ) • verticalProjection g hf p ((localLieBracket X Y).val p) =
    -((1 / 2 : ℝ) • verticalProjection g hf p ((localLieBracket Y X).val p))
  rw [local_bracket_skew]
  exact (congrArg ((1 / 2 : ℝ) • ·) (LinearMap.map_neg (R := ℝ) (S := ℝ) (M := TangentSpace S p)
    (M₂ := TangentSpace S p) (verticalProjection g hf p) _)).trans (smul_neg _ _)

open SmoothManifolds.ModelData SmoothManifolds.BundleData
  SmoothManifolds.SectionExtensionData SmoothManifolds.ConstantRankData
  SmoothManifolds.BundleOperationsData SmoothManifolds.MetricSplittingData

private noncomputable def liftVector (g : RiemannianMetric S) (hf : IsSmoothMap S T f)
    (hs : ∀ p, Function.Surjective (differential S T f hf p))
    (p : M) (v : TangentSpace T (f p)) : TangentSpace S p :=
  ((horizontalDifferentialEquiv g hf p (hs p)).symm v).val

private theorem liftVector_mem (hf : IsSmoothMap S T f) (hs) (p : M)
    (v : TangentSpace T (f p)) :
    liftVector g hf hs p v ∈ horizontalSpace g hf p :=
  ((horizontalDifferentialEquiv g hf p (hs p)).symm v).property

private theorem differential_liftVector (hf : IsSmoothMap S T f) (hs) (p : M)
    (v : TangentSpace T (f p)) :
    differential S T f hf p (liftVector g hf hs p v) = v :=
  (horizontalDifferentialEquiv g hf p (hs p)).apply_symm_apply v

private theorem differential_horizontalProjection (hf : IsSmoothMap S T f)
    (p : M) (v : TangentSpace S p) :
    differential S T f hf p (horizontalProjection g hf p v) = differential S T f hf p v := by
  have he := congrArg (differential S T f hf p)
    (verticalProjection_add_horizontalProjection g hf p v)
  have hz : differential S T f hf p (verticalProjection g hf p v) = 0 :=
    verticalProjection_mem g hf p v
  change differential S T f hf p (verticalProjection g hf p v + horizontalProjection g hf p v) =
    differential S T f hf p v at he
  rw [(differential S T f hf p).map_add, hz, zero_add] at he
  exact he

private theorem liftVector_differential (hf : IsSmoothMap S T f) (hs) (p : M)
    (v : TangentSpace S p) :
    liftVector g hf hs p (differential S T f hf p v) = horizontalProjection g hf p v := by
  apply congrArg Subtype.val
    (a₂ := (⟨horizontalProjection g hf p v, horizontalProjection_mem g hf p v⟩ :
      horizontalSpace g hf p))
  apply (horizontalDifferentialEquiv g hf p (hs p)).injective
  exact (differential_liftVector (g := g) hf hs p _).trans
    (differential_horizontalProjection (g := g) hf p v).symm

/-- Smooth horizontal lifts of smooth tangent vectors along the submersion. -/
private theorem liftVector_smooth (hf : IsSmoothMap S T f)
    (hs : ∀ p, Function.Surjective (differential S T f hf p))
    (w : (p : M) → TangentSpace T (f p))
    (hw : IsSmoothMap S (tangentBundle T).totalManifold
      (fun p => (⟨f p, w p⟩ : Bundle.TotalSpace (Euclidean m) (TangentSpace T)))) :
    SmoothSection (tangentBundle S) (fun p => liftVector g hf hs p (w p)) := by
  let B := tangentBundle S
  let D := tangentBundle T
  let P := P202.PullbackData.bundle D S f hf
  letI := P.space.topology
  let L := differential S T f hf
  have hL := SmoothMetrics.differential_totalMap_smooth f hf L (differential_spec S T f hf)
  let A : SmoothBundleMorphism B P.space.bundle :=
    ⟨L, SmoothManifolds.BundleOperations.pullback_smooth_lift D P B.totalManifold
      Bundle.TotalSpace.proj (fun q => L q.proj q.snd) B.projection_smooth hL⟩
  have hrank (p : M) : Module.finrank ℝ (LinearMap.range (A.linearMap p)) = m := by
    rw [LinearMap.range_eq_top.mpr (hs p), finrank_top]
    exact SmoothManifolds.ConstantRankBundles.finrank_fiber P.space.bundle p
  have hK := (SmoothManifolds.ConstantRankBundles.kernel_image_subbundles
    B P.space.bundle A m hrank).1
  obtain ⟨W⟩ := SmoothManifolds.MetricSplittings.orthogonal_splitting_of_metric
    B g (verticalSpace hf) hK
  letI := W.right.topology
  let rho (p : M) : horizontalSpace g hf p ≃ₗ[ℝ] TangentSpace T (f p) :=
    horizontalDifferentialEquiv g hf p (hs p)
  have hrho : IsSmoothMap W.right.bundle.totalManifold P.space.bundle.totalManifold
      (fun x => (⟨x.proj, rho x.proj x.snd⟩ :
        Bundle.TotalSpace (Euclidean m) (fun p => TangentSpace T (f p)))) := by
    intro x
    exact manifoldContDiffAt_comp B.totalManifold.smoothStructure.property.1.1
      (W.right_inclusion x) (A.smooth _)
  have hi := SmoothManifolds.MetricSplittings.inverse_smooth W.right.bundle P.space.bundle rho hrho
  have hpull := SmoothManifolds.BundleOperations.pullback_smooth_lift D P S id w
    (SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _ S.smoothStructure.property.1) hw
  intro p
  exact manifoldContDiffAt_comp W.right.bundle.totalManifold.smoothStructure.property.1.1
    (manifoldContDiffAt_comp P.space.bundle.totalManifold.smoothStructure.property.1.1
      (hpull p) (hi _)) (W.right_inclusion _)

theorem smooth_projections : SmoothProjections.{u} := by
  intro n m M N _ _ S T f g hf hs U X
  have hproject (Y : Field S) : SmoothSection (tangentBundle S)
      (fun p => horizontalProjection g hf p (Y.val p)) := by
    have hd := SmoothMetrics.differential_totalMap_smooth f hf _ (differential_spec S T f hf)
    have hw := liftVector_smooth (g := g) hf hs
      (fun p => differential S T f hf p (Y.val p))
      (fun p => manifoldContDiffAt_comp (tangentBundle S).totalManifold.smoothStructure.property.1.1
        (Y.property p) (hd _))
    simpa only [liftVector_differential] using hw
  constructor
  · intro p hp
    obtain ⟨Y, hY⟩ := localTangentField_exists_representative X p hp
    let B := tangentBundle S
    let R := tangentRealization S
    letI := (tangentStructure S).topology
    have hn := SmoothManifolds.SectionExtension.section_smul_smoothAt B
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp
        ((-1 : GlobalSmooth S).property) p) (hproject Y p)
    have hv := SmoothManifolds.SectionExtension.section_add_smoothAt B (Y.property p) hn
    apply manifoldContDiffAt_comp B.totalManifold.smoothStructure.property.1.1
      (SmoothManifolds.SectionExtension.section_smoothAt_congr B hv ?_)
      (R.smooth_to_original _)
    filter_upwards [hY] with q hq
    rw [hq]
    change X.val q + (-1 : ℝ) • horizontalProjection g hf q (X.val q) =
      verticalProjection g hf q (X.val q)
    rw [neg_one_smul ℝ (horizontalProjection g hf q (X.val q)), ← sub_eq_add_neg]
    exact (Submodule.projection_eq_self_sub_projection
      (Specs.Geo0702.Curvature.SubmersionData.vertical_horizontal_isCompl g hf q).symm
      (X.val q)).symm
  · intro p hp
    obtain ⟨Y, hY⟩ := localTangentField_exists_representative X p hp
    letI := (tangentStructure S).topology
    exact manifoldContDiffAt_comp (tangentBundle S).totalManifold.smoothStructure.property.1.1
      (SmoothManifolds.SectionExtension.section_smoothAt_congr (tangentBundle S) (hproject Y p)
        (hY.mono fun q hq => congrArg (horizontalProjection g hf q) hq))
      ((tangentRealization S).smooth_to_original _)

private theorem smooth_endomorphism_of_local_fields
    (L : (p : M) → TangentSpace S p →ₗ[ℝ] TangentSpace S p)
    (hL : ∀ {U : TopologicalSpace.Opens M} (X : LocalTangentField S U),
      IsLocalField (tangentStructure S) U (fun p => L p (X.val p))) :
    IsSmoothMap (tangentBundle S).totalManifold (tangentBundle S).totalManifold
      (fun x => (⟨x.proj, L x.proj x.snd⟩ : Bundle.TotalSpace (Euclidean n) (TangentSpace S))) := by
  let B := tangentBundle S
  let R := tangentRealization S
  letI := (tangentStructure S).topology
  apply SmoothManifolds.MetricSplittings.smooth_of_columns B B L
  intro p
  obtain ⟨i, hi⟩ := B.covers p
  let U : TopologicalSpace.Opens M :=
    ⟨B.baseSet i, B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet⟩
  refine ⟨i, i, hi, hi, fun j => ?_⟩
  let X : LocalTangentField S U :=
    ⟨fun q => (B.trivialization i).symm q (Pi.single j 1), fun q hq =>
      manifoldContDiffAt_comp B.totalManifold.smoothStructure.property.1.1
        (SmoothMetrics.localFrame_smoothAt i j q hq) (R.smooth_to_original _)⟩
  apply SmoothManifolds.FrameData.VectorSmoothAt.comp
    (g := fun q => (⟨q, L q (X.val q)⟩ : Bundle.TotalSpace (Euclidean n) (TangentSpace S)))
    B.totalManifold.smoothStructure.property.1.1
    (SmoothManifolds.Frames.trivializationCoordinates_smoothAt B i
      ⟨p, L p (X.val p)⟩ hi)
  exact manifoldContDiffAt_comp (tangentStructure S).manifold.smoothStructure.property.1.1
    (hL X p hi) (R.smooth_from_original _)

/-- The two projection maps are smooth on the realized tangent total space. -/
theorem projections_totalMap_smooth (hf : IsSmoothMap S T f)
    (hs : ∀ p, Function.Surjective (differential S T f hf p)) :
    IsSmoothMap (tangentBundle S).totalManifold (tangentBundle S).totalManifold
      (fun x => ⟨x.proj, verticalProjection g hf x.proj x.snd⟩) ∧
    IsSmoothMap (tangentBundle S).totalManifold (tangentBundle S).totalManifold
      (fun x => ⟨x.proj, horizontalProjection g hf x.proj x.snd⟩) :=
  ⟨smooth_endomorphism_of_local_fields _ (fun X => (smooth_projections hf hs X).1),
    smooth_endomorphism_of_local_fields _ (fun X => (smooth_projections hf hs X).2)⟩

private theorem localCov_eq_of_representatives (C : Connection (tangentBundle S))
    {U : TopologicalSpace.Opens M} (X Y : LocalTangentField S U) (p : M)
    (A B : Field S) (hA : ∀ᶠ q in 𝓝 p, A.val q = X.val q)
    (hB : ∀ᶠ q in 𝓝 p, B.val q = Y.val q) :
    localCov C X.val Y.val p = (C.cov A B).val p :=
  ConnectionForms.localCov_eq (tangentBundle S) C _ _ p A B hA hB

/-- Covariant derivatives on an open domain retain the local smoothness of the inputs. -/
theorem localCov_isLocalField (C : Connection (tangentBundle S))
    {U : TopologicalSpace.Opens M} (X Y : LocalTangentField S U) :
    IsLocalField (tangentStructure S) U (localCov C X.val Y.val) := by
  intro p hp
  obtain ⟨A, hA⟩ := localTangentField_exists_representative X p hp
  obtain ⟨B, hB⟩ := localTangentField_exists_representative Y p hp
  letI := (tangentStructure S).topology
  apply manifoldContDiffAt_comp (tangentBundle S).totalManifold.smoothStructure.property.1.1
    (SmoothManifolds.SectionExtension.section_smoothAt_congr (tangentBundle S)
      ((C.cov A B).property p) ?_) ((tangentRealization S).smooth_to_original _)
  filter_upwards [hA.eventually_nhds, hB.eventually_nhds] with q ha hb
  exact (localCov_eq_of_representatives C X Y q A B ha hb).symm

private theorem pairing_derivative_representative (g : RiemannianMetric S)
    (A B : Field S) (a b : (p : M) → TangentSpace S p) (p : M)
    (ha : ∀ᶠ q in 𝓝 p, A.val q = a q) (hb : ∀ᶠ q in 𝓝 p, B.val q = b q)
    (v : TangentSpace S p) :
    scalarDerivative S (fun q => pairing g q (A.val q) (B.val q)) p v =
      scalarDerivative S (fun q => pairing g q (a q) (b q)) p v := by
  apply LeviCivita.scalarDerivative_of_germ _ (LeviCivita.fieldPairing g A B)
  filter_upwards [ha, hb] with q haq hbq
  change pairing g q (A.val q) (B.val q) = _
  rw [haq, hbq]

/-- Koszul's identity on the common open domain of three smooth fields. -/
theorem local_koszul (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) {U : TopologicalSpace.Opens M}
    (X Y Z : LocalTangentField S U) (p : U) :
    2 * pairing g p (localCov C X.val Y.val p) (Z.val p) =
      scalarDerivative S (fun q => pairing g q (Y.val q) (Z.val q)) p (X.val p) +
      scalarDerivative S (fun q => pairing g q (Z.val q) (X.val q)) p (Y.val p) -
      scalarDerivative S (fun q => pairing g q (X.val q) (Y.val q)) p (Z.val p) -
      pairing g p (X.val p) ((localLieBracket Y Z).val p) +
      pairing g p (Y.val p) ((localLieBracket Z X).val p) +
      pairing g p (Z.val p) ((localLieBracket X Y).val p) := by
  obtain ⟨A, hA⟩ := localTangentField_exists_representative X p p.property
  obtain ⟨B, hB⟩ := localTangentField_exists_representative Y p p.property
  obtain ⟨E, hE⟩ := localTangentField_exists_representative Z p p.property
  have hpA := hA.self_of_nhds
  have hpB := hB.self_of_nhds
  have hpE := hE.self_of_nhds
  have hk := Geo0701.C0103.koszul_formula g C hC A B E p
  rw [pairing_derivative_representative g B E _ _ p hB hE,
    pairing_derivative_representative g E A _ _ p hE hA,
    pairing_derivative_representative g A B _ _ p hA hB, hpA, hpB, hpE] at hk
  rw [localCov_eq_of_representatives C X Y p A B hA hB,
    localLieBracket_eq_of_eventuallyEq Y Z p p.property B E hB hE,
    localLieBracket_eq_of_eventuallyEq Z X p p.property E A hE hA,
    localLieBracket_eq_of_eventuallyEq X Y p p.property A B hA hB]
  exact hk

private theorem local_metric_compatible (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) {U : TopologicalSpace.Opens M}
    (X Y Z : LocalTangentField S U) (p : U) :
    scalarDerivative S (fun q => pairing g q (Y.val q) (Z.val q)) p (X.val p) =
      pairing g p (localCov C X.val Y.val p) (Z.val p) +
      pairing g p (Y.val p) (localCov C X.val Z.val p) := by
  obtain ⟨A, hA⟩ := localTangentField_exists_representative X p p.property
  obtain ⟨B, hB⟩ := localTangentField_exists_representative Y p p.property
  obtain ⟨E, hE⟩ := localTangentField_exists_representative Z p p.property
  have hk := hC.2 A B E p
  rw [pairing_derivative_representative g B E _ _ p hB hE,
    hA.self_of_nhds, hB.self_of_nhds, hE.self_of_nhds] at hk
  rw [localCov_eq_of_representatives C X Y p A B hA hB,
    localCov_eq_of_representatives C X Z p A E hA hE]
  exact hk

private theorem local_torsion_free (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) {U : TopologicalSpace.Opens M}
    (X Y : LocalTangentField S U) (p : U) :
    localCov C X.val Y.val p - localCov C Y.val X.val p = (localLieBracket X Y).val p := by
  obtain ⟨A, hA⟩ := localTangentField_exists_representative X p p.property
  obtain ⟨B, hB⟩ := localTangentField_exists_representative Y p p.property
  rw [localCov_eq_of_representatives C X Y p A B hA hB,
    localCov_eq_of_representatives C Y X p B A hB hA,
    localLieBracket_eq_of_eventuallyEq X Y p p.property A B hA hB]
  have hz := congrArg (fun V : Field S => V.val p) (hC.1 A B)
  change (torsion C A B).val p = (0 : Field S).val p at hz
  simp only [torsion, ConnectionForms.section_add_apply, ConnectionForms.section_smul_apply,
    ConnectionForms.section_zero_apply, neg_one_smul, ← sub_eq_add_neg] at hz
  exact sub_eq_zero.mp hz

private theorem pairing_symm (g : RiemannianMetric S) (p : M) (v w : TangentSpace S p) :
    pairing g p v w = pairing g p w v :=
  g.symmetric p v w

private theorem pairing_sub_right (g : RiemannianMetric S) (p : M)
    (v w z : TangentSpace S p) :
    pairing g p v (w - z) = pairing g p v w - pairing g p v z :=
  LinearMap.map_sub (R := ℝ) (S := ℝ) (M := TangentSpace S p) (M₂ := ℝ)
    (pairing g p v) w z

private theorem orthogonal_pair (hf : IsSmoothMap S T f) (p : M)
    {v w : TangentSpace S p} (hv : v ∈ verticalSpace hf p) (hw : w ∈ horizontalSpace g hf p) :
    pairing g p v w = 0 :=
  (LinearMap.BilinForm.mem_orthogonal_iff.mp hw) v hv

private theorem pair_horizontalProjection_left (hf : IsSmoothMap S T f)
    (p : M) (v : TangentSpace S p) {w : TangentSpace S p}
    (hw : w ∈ horizontalSpace g hf p) :
    pairing g p (horizontalProjection g hf p v) w = pairing g p v w := by
  have hs := congrArg (fun z => pairing g p w z)
    (verticalProjection_add_horizontalProjection g hf p v)
  change pairing g p w (verticalProjection g hf p v + horizontalProjection g hf p v) =
    pairing g p w v at hs
  rw [(pairing g p w).map_add,
    pairing_symm g p w (verticalProjection g hf p v),
    orthogonal_pair hf p (verticalProjection_mem g hf p v) hw, zero_add] at hs
  rwa [pairing_symm g p (horizontalProjection g hf p v) w, pairing_symm g p v w]

private theorem pair_verticalProjection_right (hf : IsSmoothMap S T f)
    (p : M) {w : TangentSpace S p} (hw : w ∈ verticalSpace hf p) (v : TangentSpace S p) :
    pairing g p w (verticalProjection g hf p v) = pairing g p w v := by
  have hs := congrArg (fun z => pairing g p w z)
    (verticalProjection_add_horizontalProjection g hf p v)
  change pairing g p w (verticalProjection g hf p v + horizontalProjection g hf p v) =
    pairing g p w v at hs
  rw [(pairing g p w).map_add,
    orthogonal_pair hf p hw (horizontalProjection_mem g hf p v), add_zero] at hs
  exact hs

private theorem pair_related (hf : IsSmoothMap S T f)
    (hi : ∀ (p : M) (v w : horizontalSpace g hf p),
      pairing h (f p) (differential S T f hf p v) (differential S T f hf p w) =
        pairing g p v w) (p : M) (v : TangentSpace S p)
    {w : TangentSpace S p} (hw : w ∈ horizontalSpace g hf p) :
    pairing g p v w =
      pairing h (f p) (differential S T f hf p v) (differential S T f hf p w) := by
  calc
    _ = pairing g p (horizontalProjection g hf p v) w :=
      (pair_horizontalProjection_left hf p v hw).symm
    _ = pairing h (f p) (differential S T f hf p (horizontalProjection g hf p v))
          (differential S T f hf p w) :=
      (hi p ⟨_, horizontalProjection_mem g hf p v⟩ ⟨w, hw⟩).symm
    _ = _ := congrArg (fun z => pairing h (f p) z (differential S T f hf p w))
      (differential_horizontalProjection (g := g) hf p v)

private theorem derivative_zero_near (p : M) (F : M → ℝ)
    (he : ∀ᶠ q in 𝓝 p, F q = 0) (v : TangentSpace S p) :
    scalarDerivative S F p v = 0 := by
  rw [ConnectionForms.scalarDerivative_representative F (0 : GlobalSmooth S) p
    (he.mono fun q hq => hq.symm)]
  have hz : SmoothManifolds.globalToGerm S p (0 : GlobalSmooth S) = 0 := rfl
  rw [hz]
  exact v.val.map_zero

private theorem derivative_pairing_pullback (hf : IsSmoothMap S T f)
    (hi : ∀ (p : M) (v w : horizontalSpace g hf p),
      pairing h (f p) (differential S T f hf p v) (differential S T f hf p w) =
        pairing g p v w)
    {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
    (X Y : LocalTangentField S U) (X₀ Y₀ : LocalTangentField T V)
    (hX : IsBasicHorizontalLift g hf X X₀) (hY : IsBasicHorizontalLift g hf Y Y₀)
    (p : U) (v : TangentSpace S p) :
    scalarDerivative S (fun q => pairing g q (X.val q) (Y.val q)) p v =
      scalarDerivative T (fun q => pairing h q (X₀.val q) (Y₀.val q)) (f p)
        (differential S T f hf p v) := by
  obtain ⟨A, hA⟩ := localTangentField_exists_representative X₀ (f p) (hX.1 p.property)
  obtain ⟨B, hB⟩ := localTangentField_exists_representative Y₀ (f p) (hY.1 p.property)
  let F := LeviCivita.fieldPairing h A B
  let F' := SmoothManifolds.VectorFields.composeGlobal S T f hf F
  have hF : F.val =ᶠ[𝓝 (f p)] (fun q => pairing h q (X₀.val q) (Y₀.val q)) := by
    filter_upwards [hA, hB] with q ha hb
    exact congrArg₂ (fun v w => pairing h q v w) ha hb
  have hF' : F'.val =ᶠ[𝓝 (p : M)] (fun q => pairing g q (X.val q) (Y.val q)) := by
    filter_upwards [(hf p).1.tendsto.eventually hF, U.isOpen.mem_nhds p.property] with q hq hqu
    have hx := hX.2 q hqu
    have hy := hY.2 q hqu
    have he := hi q ⟨X.val q, hx.1⟩ ⟨Y.val q, hy.1⟩
    change pairing h (f q) (differential S T f hf q (X.val q))
      (differential S T f hf q (Y.val q)) = pairing g q (X.val q) (Y.val q) at he
    rw [hx.2, hy.2] at he
    exact hq.trans he
  rw [ConnectionForms.scalarDerivative_representative _ F' p hF',
    ConnectionForms.scalarDerivative_representative _ F (f p) hF]
  exact (differential_spec S T f hf p v (SmoothManifolds.globalToGerm T (f p) F)
    (SmoothManifolds.globalToGerm S p F') F.val rfl rfl).symm

private theorem vertical_test_field (g : RiemannianMetric S) (hf : IsSmoothMap S T f)
    (hs : ∀ p, Function.Surjective (differential S T f hf p))
    {U : TopologicalSpace.Opens M} (p : U)
    (v : TangentSpace S p) (hv : v ∈ verticalSpace hf p) :
    ∃ W : LocalTangentField S U, (∀ q ∈ U, W.val q ∈ verticalSpace hf q) ∧ W.val p = v := by
  obtain ⟨Y, hY⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p v
  refine ⟨⟨_, (smooth_projections (g := g) hf hs (globalLocal (U := U) Y)).1⟩,
    fun q _ => verticalProjection_mem g hf q (Y.val q), ?_⟩
  change verticalProjection g hf p (Y.val p) = v
  rw [hY]
  exact Submodule.projection_apply_of_mem_left
    (Specs.Geo0702.Curvature.SubmersionData.vertical_horizontal_isCompl g hf p) hv

private theorem basic_test_field (hf : IsSmoothMap S T f)
    (hs : ∀ p, Function.Surjective (differential S T f hf p))
    {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
    (hm : Set.MapsTo f U V) (p : U) (v : TangentSpace T (f p)) :
    ∃ (Z : LocalTangentField S U) (Z₀ : LocalTangentField T V),
      IsBasicHorizontalLift g hf Z Z₀ ∧ Z₀.val (f p) = v := by
  obtain ⟨Y, hY⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle T) (f p) v
  have hsm := liftVector_smooth (g := g) hf hs (fun q => Y.val (f q))
    (fun q => manifoldContDiffAt_comp T.smoothStructure.property.1.1 (hf q) (Y.property (f q)))
  let Z : Field S := ⟨_, hsm⟩
  exact ⟨globalLocal Z, globalLocal Y,
    ⟨hm, fun q _ => ⟨liftVector_mem hf hs q _, differential_liftVector hf hs q _⟩⟩, hY⟩

private theorem local_vertical_koszul (hf : IsSmoothMap S T f)
    (hi : ∀ (p : M) (v w : horizontalSpace g hf p),
      pairing h (f p) (differential S T f hf p v) (differential S T f hf p w) = pairing g p v w)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
    (X Y W : LocalTangentField S U) (X₀ Y₀ : LocalTangentField T V)
    (hX : IsBasicHorizontalLift g hf X X₀) (hY : IsBasicHorizontalLift g hf Y Y₀)
    (hW : ∀ q ∈ U, W.val q ∈ verticalSpace hf q) (p : U) :
    2 * pairing g p (localCov C X.val Y.val p) (W.val p) =
      pairing g p (W.val p) ((localLieBracket X Y).val p) := by
  have hk := local_koszul g C hC X Y W p
  have hYW : ∀ᶠ q in 𝓝 (p : M), pairing g q (Y.val q) (W.val q) = 0 := by
    filter_upwards [U.isOpen.mem_nhds p.property] with q hq
    rw [pairing_symm g q _ _]
    exact orthogonal_pair hf q (hW q hq) (hY.2 q hq).1
  have hWX : ∀ᶠ q in 𝓝 (p : M), pairing g q (W.val q) (X.val q) = 0 := by
    filter_upwards [U.isOpen.mem_nhds p.property] with q hq
    exact orthogonal_pair hf q (hW q hq) (hX.2 q hq).1
  have hWY := vertical_basic_bracket hf W Y Y₀ hW hY p p.property
  have hYW' : (localLieBracket Y W).val p ∈ verticalSpace hf p := by
    rw [local_bracket_skew Y W p]
    exact Submodule.neg_mem (R := ℝ) (M := TangentSpace S p) _ hWY
  have hWX' := vertical_basic_bracket hf W X X₀ hW hX p p.property
  have hWD : differential S T f hf p (W.val p) = 0 := hW p p.property
  rw [derivative_zero_near (p : M) _ hYW, derivative_zero_near (p : M) _ hWX,
    derivative_pairing_pullback hf hi X Y X₀ Y₀ hX hY p, hWD,
    (scalarDerivative T _ (f p)).map_zero,
    pairing_symm g p (X.val p) ((localLieBracket Y W).val p),
    pairing_symm g p (Y.val p) ((localLieBracket W X).val p),
    orthogonal_pair hf p hYW' (hX.2 p p.property).1,
    orthogonal_pair hf p hWX' (hY.2 p p.property).1] at hk
  simpa only [add_zero, zero_add, sub_zero] using hk

theorem vertical_covariant_derivative : VerticalCovariantDerivative.{u} := by
  intro n m M N _ _ S T f g h hf hs hi C hC U V X Y X₀ Y₀ hX hY p
  let a := verticalProjection g hf p (localCov C X.val Y.val p)
  let b := oneillA g hf X Y p
  have ha : a ∈ verticalSpace hf p := verticalProjection_mem g hf p _
  have hb : b ∈ verticalSpace hf p :=
    Submodule.smul_mem (R := ℝ) (M := TangentSpace S p) _ _ (verticalProjection_mem g hf p _)
  let w : TangentSpace S p := a - b
  have hw : w ∈ verticalSpace hf p :=
    Submodule.sub_mem (R := ℝ) (M := TangentSpace S p) _ ha hb
  obtain ⟨W, hW, hWp⟩ := vertical_test_field (g := g) hf hs p w hw
  have hk := local_vertical_koszul hf hi C hC X Y W X₀ Y₀ hX hY hW p
  rw [hWp, pairing_symm g p (localCov C X.val Y.val p) w,
    ← pair_verticalProjection_right (g := g) hf p hw (localCov C X.val Y.val p),
    ← pair_verticalProjection_right (g := g) hf p hw ((localLieBracket X Y).val p)] at hk
  have hhalf : pairing g p w b =
      (1 / 2 : ℝ) * pairing g p w (verticalProjection g hf p ((localLieBracket X Y).val p)) :=
    (pairing g p w).map_smul _ _
  have hz : pairing g p w w = 0 := by
    change pairing g p w (a - b) = 0
    rw [pairing_sub_right g p w]
    change 2 * pairing g p w a = _ at hk
    linarith only [hk, hhalf]
  by_contra hne
  exact (g.positive p w (sub_ne_zero.mpr hne)).ne' hz

theorem mixed_covariant_derivatives : MixedCovariantDerivatives.{u} := by
  intro n m M N _ _ S T f g h hf hs hi C hC U V W X Y X₀ Y₀ hW hX hY p
  have hzero : ∀ᶠ q in 𝓝 (p : M), pairing g q (W.val q) (X.val q) = 0 := by
    filter_upwards [U.isOpen.mem_nhds p.property] with q hq
    exact orthogonal_pair hf q (hW q hq) (hX.2 q hq).1
  have hm := local_metric_compatible C hC Y W X p
  rw [derivative_zero_near (p : M) _ hzero,
    ← pair_verticalProjection_right hf p (hW p p.property),
    vertical_covariant_derivative hf hs hi C hC Y X Y₀ X₀ hY hX p] at hm
  have hfirst : pairing g p (localCov C Y.val W.val p) (X.val p) =
      -pairing g p (W.val p) (oneillA g hf Y X p) := by
    linarith only [hm]
  refine ⟨hfirst, ?_⟩
  have ht := local_torsion_free C hC W Y p
  have hpair := congrArg (fun v => pairing g p (X.val p) v) ht
  change pairing g p (X.val p) (localCov C W.val Y.val p - localCov C Y.val W.val p) =
    pairing g p (X.val p) ((localLieBracket W Y).val p) at hpair
  rw [pairing_sub_right g p (X.val p),
    pairing_symm g p (X.val p) (localCov C W.val Y.val p),
    pairing_symm g p (X.val p) (localCov C Y.val W.val p),
    pairing_symm g p (X.val p) ((localLieBracket W Y).val p),
    orthogonal_pair hf p (vertical_basic_bracket hf W Y Y₀ hW hY p p.property)
      (hX.2 p p.property).1] at hpair
  linarith only [hpair, hfirst]

theorem horizontal_covariant_derivative : HorizontalCovariantDerivative.{u} := by
  intro n m M N _ _ S T f g h hf hs hi C D hC hD U V X Y X₀ Y₀ hX hY p hp
  let a := differential S T f hf p
    (horizontalProjection g hf p (localCov C X.val Y.val p))
  let b := localCov D X₀.val Y₀.val (f p)
  let w : TangentSpace T (f p) := a - b
  let q : U := ⟨p, hp⟩
  let r : V := ⟨f p, hX.1 hp⟩
  obtain ⟨Z, Z₀, hZ, hZp⟩ := basic_test_field (g := g) hf hs hX.1 q w
  have pairBracket (A B E : LocalTangentField S U) (A₀ B₀ E₀ : LocalTangentField T V)
      (hA : IsBasicHorizontalLift g hf A A₀) (hB : IsBasicHorizontalLift g hf B B₀)
      (hE : IsBasicHorizontalLift g hf E E₀) :
      pairing g p (E.val p) ((localLieBracket A B).val p) =
        pairing h (f p) (E₀.val (f p)) ((localLieBracket A₀ B₀).val (f p)) := by
    rw [pairing_symm g p (E.val p), pair_related hf hi p _ (hE.2 p hp).1,
      related_bracket hf A B A₀ B₀ hA.1 (fun z hz => (hA.2 z hz).2)
        (fun z hz => (hB.2 z hz).2) p hp, (hE.2 p hp).2,
      pairing_symm h (f p)]
  have hk := local_koszul g C hC X Y Z q
  have hk₀ := local_koszul h D hD X₀ Y₀ Z₀ r
  have hpullXY := derivative_pairing_pullback hf hi X Y X₀ Y₀ hX hY q (Z.val p)
  have hpullYZ := derivative_pairing_pullback hf hi Y Z Y₀ Z₀ hY hZ q (X.val p)
  have hpullZX := derivative_pairing_pullback hf hi Z X Z₀ X₀ hZ hX q (Y.val p)
  dsimp only [q, r] at hk hk₀ hpullXY hpullYZ hpullZX
  rw [hpullYZ, hpullZX, hpullXY, (hX.2 p hp).2, (hY.2 p hp).2, (hZ.2 p hp).2,
    pairBracket Y Z X Y₀ Z₀ X₀ hY hZ hX,
    pairBracket Z X Y Z₀ X₀ Y₀ hZ hX hY,
    pairBracket X Y Z X₀ Y₀ Z₀ hX hY hZ,
    pair_related hf hi p _ (hZ.2 p hp).1, (hZ.2 p hp).2,
    ← differential_horizontalProjection (g := g) hf p (localCov C X.val Y.val p)] at hk
  have he : pairing h (f p) a w = pairing h (f p) b w := by
    change 2 * pairing h (f p) a (Z₀.val (f p)) = _ at hk
    change 2 * pairing h (f p) b (Z₀.val (f p)) = _ at hk₀
    change Z₀.val (f p) = w at hZp
    rw [hZp] at hk hk₀
    linarith only [hk, hk₀]
  have hz : pairing h (f p) w w = 0 := by
    rw [pairing_symm h (f p) a w, pairing_symm h (f p) b w] at he
    change pairing h (f p) w (a - b) = 0
    rw [pairing_sub_right h (f p) w, he, sub_self]
  by_contra hne
  exact (h.positive (f p) w (sub_ne_zero.mpr hne)).ne' hz

/-- The horizontal derivative of basic fields is a basic field on their open domain. -/
theorem horizontal_covariant_derivative_lift (hf : IsSmoothMap S T f)
    (hs : ∀ p, Function.Surjective (differential S T f hf p))
    (hi : ∀ (p : M) (v w : horizontalSpace g hf p),
      pairing h (f p) (differential S T f hf p v) (differential S T f hf p w) = pairing g p v w)
    (C : Connection (tangentBundle S)) (D : Connection (tangentBundle T))
    (hC : IsLeviCivita g C) (hD : IsLeviCivita h D)
    {U : TopologicalSpace.Opens M} {V : TopologicalSpace.Opens N}
    (X Y : LocalTangentField S U) (X₀ Y₀ : LocalTangentField T V)
    (hX : IsBasicHorizontalLift g hf X X₀) (hY : IsBasicHorizontalLift g hf Y Y₀) :
    IsBasicHorizontalLift g hf
      ⟨fun p => horizontalProjection g hf p (localCov C X.val Y.val p),
        (smooth_projections hf hs ⟨_, localCov_isLocalField C X Y⟩).2⟩
      ⟨localCov D X₀.val Y₀.val, localCov_isLocalField D X₀ Y₀⟩ :=
  ⟨hX.1, fun p hp => ⟨horizontalProjection_mem g hf p _,
    horizontal_covariant_derivative hf hs hi C D hC hD X Y X₀ Y₀ hX hY p hp⟩⟩

end Geo0702.BasicKoszul
