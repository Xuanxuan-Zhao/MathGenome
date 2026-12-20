import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.FundamentalData
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.InducedConnections
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.TorsionAndMetric
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LeviCivita

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Geo0702.Immersion.FundamentalData

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData SmoothManifolds.BundleMetricData
  SmoothManifolds.SectionExtensionData SmoothManifolds.FrameData
open P202.ConnectionData P202.MetricData
open P202.Geometry.ConnectionForms (section_ext section_add_apply section_smul_apply
  mulSection_apply)
open Filter
open scoped Topology

open Specs.Geo0702.Immersion.ImmersionData (NormalData)

universe u v w

variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
  {B : SmoothVectorBundle S k ι E}

abbrev shape := @Specs.Geo0702.Immersion.FundamentalData.shapeValue
abbrev covariantB := @Specs.Geo0702.Immersion.FundamentalData.covariantBValue
abbrev Equations := @Specs.Geo0702.Immersion.FundamentalData.equationsValue
abbrev sumPairing := @Specs.Geo0702.Immersion.FundamentalData.sumPairingValue
abbrev theta := @Specs.Geo0702.Immersion.FundamentalData.thetaValue
abbrev IsAdaptedConnection := @Specs.Geo0702.Immersion.FundamentalData.connectionFormulaValue
abbrev SumBundle := @Specs.Geo0702.Immersion.FundamentalData.SumBundle

theorem shape_pairing : Specs.Geo0702.Immersion.FundamentalData.ShapePairingFor (B := B) := by
  intro g N p ξ x y
  let ℓ : Module.Dual ℝ (TangentSpace S p) := (N.metric.form p).flip ξ ∘ₗ N.form p x
  change (P202.ScalarData.musical g p) ((P202.ScalarData.musical g p).symm ℓ) y = ℓ y
  rw [LinearEquiv.apply_symm_apply]

theorem shape_smooth : Specs.Geo0702.Immersion.FundamentalData.ShapeSmoothFor (B := B) := by
  intro g N ξ X
  let ℓ : (p : M) → Module.Dual ℝ (TangentSpace S p) :=
    fun p => (N.metric.form p).flip (ξ.val p) ∘ₗ N.form p (X.val p)
  have hℓ : SmoothSection (cotangentBundle S) ℓ := by
    apply P202.Geometry.InducedConnections.dual_smooth_of_evaluations
      (tangentBundle S) (cotangentDual S)
    intro Y p
    exact P202.Geometry.TorsionAndMetric.metricPairing_smooth B N.metric
      (Specs.Geo0702.Immersion.FundamentalData.secondSection N X Y) ξ p
  let I := SmoothManifolds.MetricSplittings.metricIso (tangentBundle S) g (cotangentDual S)
  intro p
  exact SmoothManifolds.manifoldContDiffAt_comp
    (cotangentBundle S).totalManifold.smoothStructure.property.1.1
    (hℓ p) (I.inverse_smooth ⟨p, ℓ p⟩)

def shapeSection (g : RiemannianMetric S) (N : NormalData B)
    (ξ : Section B) (X : Field S) : Field S :=
  ⟨fun p => shape g N p (ξ.val p) (X.val p), shape_smooth g N ξ X⟩

theorem sumBundle_exists : Specs.Geo0702.Immersion.FundamentalData.SumBundleExistsFor (B := B) :=
  SmoothManifolds.BundleOperations.exists_directSum (tangentBundle S) B

/-- The canonical smooth direct sum on the prescribed tangent and normal fibers. -/
def sumBundle (B : SmoothVectorBundle S k ι E) : SumBundle B :=
  Classical.choice (sumBundle_exists (B := B))

section SumSections

variable (V : SumBundle B)

def pairSection (Y : Field S) (ξ : Section B) :
    letI := V.space.topology
    Section V.space.bundle := by
  letI := V.space.topology
  refine ⟨fun p => (Y.val p, ξ.val p), fun p => ?_⟩
  obtain ⟨i, hi⟩ := (tangentBundle S).covers p
  obtain ⟨j, hj⟩ := B.covers p
  have hp : p ∈ V.space.bundle.baseSet (i,j) := (V.baseSet (i,j)).symm ▸ ⟨hi,hj⟩
  have ho : IsOpen (V.space.bundle.baseSet (i,j)) :=
    (V.space.bundle.trivialization_baseSet (i,j)) ▸
      (V.space.bundle.trivialization (i,j)).open_baseSet
  apply SmoothManifolds.SectionExtension.smoothAt_of_coordinates V.space.bundle (i,j) hp
  apply VectorSmoothAt.pi
  intro l
  refine Fin.addCases (fun l => ?_) (fun l => ?_) l
  · have hY := SmoothManifolds.SectionExtension.coordinates_smoothAt
      (tangentBundle S) i hi (Y.property p)
    apply (hY.postcomp (ContinuousLinearMap.proj l).contDiff).congr
    filter_upwards [ho.mem_nhds hp] with q hq
    exact (V.coordinates_left (i,j) q hq (Y.val q, ξ.val q) l).symm
  · have hξ := SmoothManifolds.SectionExtension.coordinates_smoothAt B j hj (ξ.property p)
    apply (hξ.postcomp (ContinuousLinearMap.proj l).contDiff).congr
    filter_upwards [ho.mem_nhds hp] with q hq
    exact (V.coordinates_right (i,j) q hq (Y.val q, ξ.val q) l).symm

@[simp] theorem pairSection_val (Y : Field S) (ξ : Section B) (p : M) :
    letI := V.space.topology
    (pairSection V Y ξ).val p = (Y.val p, ξ.val p) := rfl

def tangentPart :
    letI := V.space.topology
    Section V.space.bundle → Field S := by
  letI := V.space.topology
  intro s
  refine ⟨fun p => (s.val p).1, fun p => ?_⟩
  obtain ⟨i, hi⟩ := (tangentBundle S).covers p
  obtain ⟨j, hj⟩ := B.covers p
  have hp : p ∈ V.space.bundle.baseSet (i,j) := (V.baseSet (i,j)).symm ▸ ⟨hi,hj⟩
  have ho : IsOpen (V.space.bundle.baseSet (i,j)) :=
    (V.space.bundle.trivialization_baseSet (i,j)) ▸
      (V.space.bundle.trivialization (i,j)).open_baseSet
  apply SmoothManifolds.SectionExtension.smoothAt_of_coordinates (tangentBundle S) i hi
  apply VectorSmoothAt.pi
  intro l
  have hs := SmoothManifolds.SectionExtension.coordinates_smoothAt
    V.space.bundle (i,j) hp (s.property p)
  apply (hs.postcomp (ContinuousLinearMap.proj (Fin.castAdd k l)).contDiff).congr
  filter_upwards [ho.mem_nhds hp] with q hq
  exact V.coordinates_left (i,j) q hq (s.val q) l

def normalPart :
    letI := V.space.topology
    Section V.space.bundle → Section B := by
  letI := V.space.topology
  intro s
  refine ⟨fun p => (s.val p).2, fun p => ?_⟩
  obtain ⟨i, hi⟩ := (tangentBundle S).covers p
  obtain ⟨j, hj⟩ := B.covers p
  have hp : p ∈ V.space.bundle.baseSet (i,j) := (V.baseSet (i,j)).symm ▸ ⟨hi,hj⟩
  have ho : IsOpen (V.space.bundle.baseSet (i,j)) :=
    (V.space.bundle.trivialization_baseSet (i,j)) ▸
      (V.space.bundle.trivialization (i,j)).open_baseSet
  apply SmoothManifolds.SectionExtension.smoothAt_of_coordinates B j hj
  apply VectorSmoothAt.pi
  intro l
  have hs := SmoothManifolds.SectionExtension.coordinates_smoothAt
    V.space.bundle (i,j) hp (s.property p)
  apply (hs.postcomp (ContinuousLinearMap.proj (Fin.natAdd n l)).contDiff).congr
  filter_upwards [ho.mem_nhds hp] with q hq
  exact V.coordinates_right (i,j) q hq (s.val q) l

@[simp] theorem tangentPart_val :
    letI := V.space.topology
    ∀ (s : Section V.space.bundle) p, (tangentPart V s).val p = (s.val p).1 :=
  fun _ _ => rfl

@[simp] theorem normalPart_val :
    letI := V.space.topology
    ∀ (s : Section V.space.bundle) p, (normalPart V s).val p = (s.val p).2 :=
  fun _ _ => rfl

theorem theta_smooth : Specs.Geo0702.Immersion.FundamentalData.ThetaSmoothFor V := by
  letI := V.space.topology
  intro X
  exact (pairSection V X 0).property

end SumSections


section AdaptedConnection

variable (V : SumBundle B)
variable (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (N : NormalData B)

private abbrev SumSection := letI := V.space.topology; Section V.space.bundle
private abbrev SumConnection := letI := V.space.topology; Connection V.space.bundle

private theorem shape_add_normal (p : M) (ξ η : E p) (x : TangentSpace S p) :
    shape g N p (ξ + η) x = shape g N p ξ x + shape g N p η x := by
  apply (P202.ScalarData.musical g p).injective
  apply LinearMap.ext
  intro y
  change pairing g p (shape g N p (ξ + η) x) y =
    pairing g p (shape g N p ξ x + shape g N p η x) y
  simp only [map_add, LinearMap.add_apply, shape_pairing g N]

private theorem shape_smul_normal (p : M) (c : ℝ) (ξ : E p) (x : TangentSpace S p) :
    shape g N p (c • ξ) x = c • shape g N p ξ x := by
  apply (P202.ScalarData.musical g p).injective
  apply LinearMap.ext
  intro y
  change pairing g p (shape g N p (c • ξ) x) y =
    pairing g p (c • shape g N p ξ x) y
  simp only [map_smul, LinearMap.smul_apply, shape_pairing g N]

private theorem tangentPart_add (s t : SumSection V) :
    tangentPart V (s + t) = tangentPart V s + tangentPart V t :=
  section_ext fun _ => rfl

private theorem normalPart_add (s t : SumSection V) :
    normalPart V (s + t) = normalPart V s + normalPart V t :=
  section_ext fun _ => rfl

private theorem tangentPart_smul (c : ℝ) (s : SumSection V) :
    tangentPart V (c • s) = c • tangentPart V s :=
  section_ext fun _ => rfl

private theorem normalPart_smul (c : ℝ) (s : SumSection V) :
    normalPart V (c • s) = c • normalPart V s :=
  section_ext fun _ => rfl

private theorem tangentPart_mul (f : GlobalSmooth S) (s : SumSection V) :
    letI := V.space.topology
    tangentPart V (mulSection f s) = mulSection f (tangentPart V s) :=
  section_ext fun _ => rfl

private theorem normalPart_mul (f : GlobalSmooth S) (s : SumSection V) :
    letI := V.space.topology
    normalPart V (mulSection f s) = mulSection f (normalPart V s) :=
  section_ext fun _ => rfl

private def adaptedCov (X : Field S) (s : SumSection V) : SumSection V :=
  pairSection V
    (C.cov X (tangentPart V s) + (-1 : ℝ) • shapeSection g N (normalPart V s) X)
    (N.connection.cov X (normalPart V s) +
      Specs.Geo0702.Immersion.FundamentalData.secondSection N X (tangentPart V s))

private theorem adaptedCov_val (X : Field S) (s : SumSection V) (p : M) :
    (adaptedCov V g C N X s).val p =
      ((C.cov X (tangentPart V s)).val p + (-1 : ℝ) • shape g N p (s.val p).2 (X.val p),
        (N.connection.cov X (normalPart V s)).val p + N.form p (X.val p) (s.val p).1) :=
  rfl

/-- The connection on the smooth sum, with the Gauss and Weingarten terms. -/
def adaptedConnection : letI := V.space.topology; Connection V.space.bundle := by
  letI := V.space.topology
  exact {
    cov :=
      LinearMap.mk₂ ℝ (adaptedCov V g C N)
        (by
          intro X Y s
          apply section_ext
          intro p
          simp only [adaptedCov_val, section_add_apply, map_add, LinearMap.add_apply, Prod.mk_add_mk, smul_add]
          congr 1 <;> abel)
        (by
          intro c X s
          apply section_ext
          intro p
          simp only [adaptedCov_val, section_smul_apply, map_smul, LinearMap.smul_apply,
            Prod.smul_mk, smul_add, smul_smul, neg_mul, one_mul, mul_neg, mul_one])
        (by
          intro X s t
          apply section_ext
          intro p
          simp only [adaptedCov_val, tangentPart_add, normalPart_add, section_add_apply, map_add,
            Prod.fst_add, Prod.snd_add, shape_add_normal, Prod.mk_add_mk, smul_add]
          congr 1 <;> abel)
        (by
          intro c X s
          apply section_ext
          intro p
          simp only [adaptedCov_val, tangentPart_smul, normalPart_smul, section_smul_apply,
            map_smul, Prod.smul_fst, Prod.smul_snd, shape_smul_normal, Prod.smul_mk,
            smul_add, smul_smul, neg_mul, one_mul, mul_neg, mul_one])
    linear_field := by
      intro f X s
      apply section_ext
      intro p
      simp only [LinearMap.mk₂_apply, adaptedCov_val, C.linear_field, N.connection.linear_field,
        mulSection_apply, map_smul, LinearMap.smul_apply, Prod.smul_mk, smul_add, smul_smul, neg_mul, one_mul, mul_neg, mul_one]
    leibniz := by
      intro X f s
      apply section_ext
      intro p
      simp only [LinearMap.mk₂_apply, adaptedCov_val, tangentPart_mul, normalPart_mul,
        C.leibniz, N.connection.leibniz, section_add_apply, mulSection_apply, Prod.smul_fst,
        Prod.smul_snd, shape_smul_normal, map_smul, Prod.smul_mk, tangentPart_val, normalPart_val, smul_add, smul_smul, neg_mul, one_mul, mul_neg, mul_one]
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, add_assoc] }

theorem adaptedConnection_formula : IsAdaptedConnection g C N V (adaptedConnection V g C N) := by
  intro X Y ξ s hs p
  have hY : tangentPart V s = Y := section_ext fun q => congrArg Prod.fst (hs q)
  have hξ : normalPart V s = ξ := section_ext fun q => congrArg Prod.snd (hs q)
  change (adaptedCov V g C N X s).val p = _
  simp only [adaptedCov_val, hY, hξ, hs p, P202.Geometry.LeviCivita.tangent_sub_as_add]

theorem connection_exists_unique :
    Specs.Geo0702.Immersion.FundamentalData.ConnectionExistsUniqueFor g C N V := by
  letI := V.space.topology
  refine ⟨adaptedConnection V g C N, adaptedConnection_formula V g C N, ?_⟩
  intro D hD
  have cov_injective : Function.Injective (fun K : SumConnection V => K.cov) := by
    intro K L heq
    cases K
    cases L
    cases heq
    rfl
  apply cov_injective
  apply LinearMap.ext
  intro X
  apply LinearMap.ext
  intro s
  apply section_ext
  intro p
  exact (hD X (tangentPart V s) (normalPart V s) s (fun _ => rfl) p).trans
    (adaptedConnection_formula V g C N X (tangentPart V s) (normalPart V s) s
      (fun _ => rfl) p).symm

@[simp] theorem sumPairing_apply (p : M) (x y : TangentSpace S p × E p) :
    sumPairing g N p x y = pairing g p x.1 y.1 + N.metric.form p x.2 y.2 := rfl

/-- The direct-sum pairing is a smooth Euclidean metric on the actual sum bundle. -/
def sumMetric : letI := V.space.topology; SmoothFiberMetric V.space.bundle := by
  letI := V.space.topology
  refine ⟨sumPairing g N, ?_, ?_, ?_⟩
  · intro p x y
    change g.form p x.1 y.1 + N.metric.form p x.2 y.2 =
      g.form p y.1 x.1 + N.metric.form p y.2 x.2
    rw [g.symmetric p x.1 y.1, N.metric.symmetric p x.2 y.2]
  · intro p x hx
    change 0 < g.form p x.1 x.1 + N.metric.form p x.2 x.2
    by_cases ht : x.1 = 0
    · have hn : x.2 ≠ 0 := fun h => hx (Prod.ext ht h)
      simpa only [ht, map_zero, LinearMap.zero_apply, zero_add] using
        N.metric.positive p x.2 hn
    · have hn : 0 ≤ N.metric.form p x.2 x.2 := by
        by_cases h : x.2 = 0
        · simp [h]
        · exact le_of_lt (N.metric.positive p x.2 h)
      exact add_pos_of_pos_of_nonneg (g.positive p x.1 ht) hn
  · intro i j l p hp
    let b := SmoothManifolds.ConstantRankBundles.trivializationFrame V.space.bundle i
    obtain ⟨e, he⟩ := P202.Geometry.ConnectionForms.local_frame_representative
      V.space.bundle b ⟨p, hp⟩
    have ht := P202.Geometry.TorsionAndMetric.metricPairing_smooth (tangentBundle S) g
      (tangentPart V (e j)) (tangentPart V (e l)) p
    have hn := P202.Geometry.TorsionAndMetric.metricPairing_smooth B N.metric
      (normalPart V (e j)) (normalPart V (e l)) p
    have ho : IsOpen (V.space.bundle.baseSet i) :=
      (V.space.bundle.trivialization_baseSet i) ▸ (V.space.bundle.trivialization i).open_baseSet
    apply ((ht.prod hn).postcomp (contDiff_fst.add contDiff_snd)).congr
    filter_upwards [ho.mem_nhds hp, he j, he l] with q hq hj hl
    have column (index : Fin (n + k)) :
        b.section_ index ⟨q, hq⟩ = (V.space.bundle.trivialization i).symm q
          (Pi.single index 1) := by
      change ((Pi.basisFun ℝ (Fin (n + k))).map
        (V.space.bundle.fiberCoordinates i q hq).symm) index = _
      simp only [Module.Basis.map_apply, Pi.basisFun_apply,
        SmoothVectorBundle.fiberCoordinates_symm_apply]
    rw [SmoothManifolds.SectionExtension.totalSection_of_mem _ q hq, column j] at hj
    rw [SmoothManifolds.SectionExtension.totalSection_of_mem _ q hq, column l] at hl
    simp only [tangentPart_val, normalPart_val, sumPairing_apply, hj, hl]
    rfl

end AdaptedConnection

end Geo0702.Immersion.FundamentalData
