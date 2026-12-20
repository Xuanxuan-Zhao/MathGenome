import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.C0610CoordinateRealization
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.KillingHopf
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.ImmersionData
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.TorsionAndMetric
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.QuadricDerivative
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1600000

noncomputable section

namespace Geo0702.Immersion.C0610CoordinateRealization

open SmoothManifolds (differential differential_spec)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.BundleData SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.BundleOperationsData SmoothManifolds.FrameData SmoothManifolds.ConstantRankData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.SpaceFormData
  P202.KillingHopfData P202.PullbackData P202.GaussWeingartenData
open P202.Geometry.KillingHopf (cross_pushField cross_pushField_apply)
open P202.Geometry.KillingHopf.Transport P202.Geometry.KillingHopf.CurvatureTransport
open P202.Geometry.PullbackConnections
open Specs.Geo0702.Core.Models Specs.Geo0702.Immersion.ImmersionData
open Specs.Geo0702.Immersion.C0610CoordinateRealization
open Specs.Geo0702.Immersion.FundamentalData (shapeValue)
open Filter
open scoped Topology

universe u v w z

abbrev ConnectionCoordinates := @Specs.Geo0702.Immersion.C0610CoordinateRealization.ConnectionCoordinates

theorem transport : Transport.{u,z} := by
  intro d l Q Y _ _ T R h g K C e hK hC c a J
  let L := tangentEquiv R T e.homeomorph e.smooth e.smooth_inverse
  have hL (p : Y) : (L p).toLinearMap = e.linear p :=
    crossDifferential_unique R T e.homeomorph e.smooth p _ _
      (tangentPush_spec R T e.homeomorph e.smooth p) (e.differential p)
  let A : FieldTransport R T :=
    { homeomorph := e.homeomorph
      smooth := e.smooth
      linear := L
      differential := tangentPush_spec R T e.homeomorph e.smooth
      fields := cross_pushField e.homeomorph e.smooth e.smooth_inverse e.linear e.differential
      fields_apply := fun X p => by
        change L p (X.val p) = _
        rw [← LinearEquiv.coe_coe, hL]
        exact cross_pushField_apply e.homeomorph e.smooth e.smooth_inverse
          e.linear e.differential X p }
  have ha (p : Y) (x : TangentSpace R p) : A.linear p x = e.linear p x :=
    DFunLike.congr_fun (hL p) x
  have hp (p : Y) (x y : TangentSpace R p) :
      pairing h (A.homeomorph p) (A.linear p x) (A.linear p y) = pairing g p x y := by
    rw [ha, ha]
    exact e.preserves p x y
  let F (p : Y) := (J.linear (e.homeomorph p)).comp (e.linear p)
  have hs (X : Field R) (j : Fin l) :
      ∃ b : GlobalSmooth T, ∀ p, (composeGlobal A b).val p = F p (X.val p) j := by
    obtain ⟨b, hb⟩ := J.smooth (A.fields X) j
    refine ⟨b, fun p => ?_⟩
    change b.val (A.homeomorph p) = J.linear (A.homeomorph p) (e.linear p (X.val p)) j
    rw [hb, ← A.fields_apply, ha]
  refine ⟨{
    linear := F
    injective := fun p => (J.injective _).comp (by
      rw [← hL p]
      exact (L p).injective)
    position := fun p => J.position (e.homeomorph p)
    preserves := fun p x y => (J.preserves _ _ _).trans (e.preserves p x y)
    radial := fun p x => J.radial _ _
    position_norm := fun p => J.position_norm _
    smooth := fun X j => by
      obtain ⟨b, hb⟩ := hs X j
      exact ⟨composeGlobal A b, hb⟩
    derivative := ?_ }, fun _ => rfl, fun _ => rfl⟩
  intro X V p j
  obtain ⟨b, hb⟩ := J.smooth (A.fields V) j
  have hv : (composeGlobal A b).val = fun q => F q (V.val q) j := by
    funext q
    change b.val (A.homeomorph q) = J.linear (A.homeomorph q) (e.linear q (V.val q)) j
    rw [hb, ← A.fields_apply, ha]
  have hb' : b.val = fun q => J.linear q ((A.fields V).val q) j := funext hb
  change scalarDerivative R (fun q => F q (V.val q) j) p (X.val p) = _
  rw [← hv, P202.Geometry.ConnectionForms.scalarDerivative_global,
    act_related_at A X (A.fields X) p (A.fields_apply X p),
    ← P202.Geometry.ConnectionForms.scalarDerivative_global, hb',
    J.derivative, ← A.fields_apply, ← A.fields_apply, hp,
    ← connection_related A g h hp C K hC hK, ha]
  rfl

open P202.Geometry

private theorem scalar_connection_along
    {n m : ℕ} {N M : Type u} [TopologicalSpace N] [TopologicalSpace M]
    {T : SmoothManifold n .euclidean N} {S : SmoothManifold m .euclidean M}
    (C : Connection (tangentBundle T))
    (L : ∀ q, TangentSpace T q →ₗ[ℝ] ℝ)
    (H : ∀ q, LinearMap.BilinForm ℝ (TangentSpace T q))
    (l : Field T → GlobalSmooth T) (hl : ∀ Y q, (l Y).val q = L q (Y.val q))
    (h : ∀ A Y q, (act T A (l Y)).val q =
      L q ((C.cov A Y).val q) + H q (A.val q) (Y.val q))
    (f : M → N) (hf : IsSmoothMap S T f)
    (P : PullbackBundle (tangentBundle T) S f) :
    letI := P.space.topology
    ∀ (D : Connection P.space.bundle), IsPullback (tangentBundle T) C f hf P D →
    ∀ (X : Field S) (s : Section P.space.bundle) (p : M),
      scalarDerivative S (fun z => L (f z) (s.val z)) p (X.val p) =
        L (f p) ((D.cov X s).val p) +
          H (f p) (SmoothManifolds.differential S T f hf p (X.val p)) (s.val p) := by
  classical
  letI := P.space.topology
  intro D hD X s p
  let B := tangentBundle T
  let v := differential S T f hf p (X.val p)
  obtain ⟨g, e, hg⟩ := exists_expansion B f hf P s p
  let b (j : Fin n) := pullScalar f hf (l (e j))
  let k : GlobalSmooth S := ∑ j, g j * b j
  have hb (j : Fin n) (q : M) : (b j).val q = L (f q) ((e j).val (f q)) :=
    hl (e j) (f q)
  have hk : k.val =ᶠ[𝓝 p] (fun q => L (f q) (s.val q)) := by
    filter_upwards [hg] with q hq
    rw [hq]
    simp only [k, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      Subalgebra.coe_mul, Pi.mul_apply, hb, map_sum, map_smul, smul_eq_mul]
  obtain ⟨A, hA⟩ := ConnectionForms.section_evaluation_surjective B (f p) v
  have hact (j : Fin n) :
      (act S X (b j)).val p = L (f p) (pointDerivative C (e j).val (f p) v) +
        H (f p) v ((e j).val (f p)) := by
    rw [scalar_chain f hf]
    change scalarDerivative T (l (e j)).val (f p) v = _
    rw [← hA, ConnectionForms.scalarDerivative_global,
      ConnectionForms.pointDerivative_global B C, h]
  have hcov : (D.cov X s).val p = expansionValue B f hf C X g e p := by
    rw [uniqueness B f hf P C D (pullback B f hf P C) hD (pullback_isPullback B f hf P C)]
    exact derivativeValue_eq B f hf P C X s p g e hg
  have hs : s.val p = ∑ j, (g j).val p • (e j).val (f p) :=
    @mem_of_mem_nhds M _ p {q | s.val q = ∑ j, (g j).val q • (e j).val (f q)} hg
  rw [ConnectionForms.scalarDerivative_representative _ k p hk,
    ← ConnectionForms.act_apply X k p, hcov, hs]
  change (act S X k).val p = L (f p) (expansionValue B f hf C X g e p) +
    H (f p) v (∑ j, (g j).val p • (e j).val (f p))
  simp only [k, expansionValue, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
    act_mul_apply, hact, hb, map_add, map_smul, smul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- The coordinate derivative of a pullback section consists of its
covariant derivative and the radial contribution. -/
theorem derivative_along_map
    {n d l : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold d .euclidean Q}
    {h : RiemannianMetric T} {K : Connection (tangentBundle T)}
    {c : ℝ} {a : LinearMap.BilinForm ℝ (Euclidean l)}
    (J : ConnectionCoordinates h K c a)
    (f : M → Q) (hf : IsSmoothMap S T f) (P : PullbackBundle (tangentBundle T) S f) :
    letI := P.space.topology
    ∀ (D : Connection P.space.bundle),
      IsPullback (tangentBundle T) K f hf P D →
      ∀ (X : Field S) (s : Section P.space.bundle) (p : M),
        (fun j => scalarDerivative S (fun q => J.linear (f q) (s.val q) j) p (X.val p)) =
          J.linear (f p) ((D.cov X s).val p) +
            (-c * pairing h (f p) (differential S T f hf p (X.val p)) (s.val p)) •
              J.position (f p) := by
  letI := P.space.topology
  intro D hD X s p
  let L (j : Fin l) (q : Q) := (LinearMap.proj j).comp (J.linear q)
  let H (j : Fin l) (q : Q) : LinearMap.BilinForm ℝ (TangentSpace T q) :=
    (-c * J.position q j) • pairing h q
  choose b hb using J.smooth
  have hpoint (j : Fin l) (A Y : Field T) (q : Q) :
      (act T A (b Y j)).val q = L j q ((K.cov A Y).val q) + H j q (A.val q) (Y.val q) := by
    rw [← ConnectionForms.scalarDerivative_global, show (b Y j).val = _ from funext (hb Y j),
      J.derivative]
    change J.linear q ((K.cov A Y).val q) j +
      (-c * pairing h q (A.val q) (Y.val q)) * J.position q j =
      J.linear q ((K.cov A Y).val q) j + (-c * J.position q j) * pairing h q (A.val q) (Y.val q)
    ring
  funext j
  have he := scalar_connection_along K (L j) (H j) (fun Y => b Y j)
    (fun Y => hb Y j) (hpoint j) f hf P D hD X s p
  change scalarDerivative S (fun q => J.linear (f q) (s.val q) j) p (X.val p) =
    J.linear (f p) ((D.cov X s).val p) j + (-c * J.position (f p) j) *
    pairing h (f p) (differential S T f hf p (X.val p)) (s.val p) at he
  rw [he]
  change _ + (-c * J.position (f p) j) * _ = _ + (-c * _ ) * J.position (f p) j
  ring

theorem along_map : AlongMap.{u} := by
  intro n d l M Q _ _ S T h K c a J f hf P
  letI := P.space.topology
  intro D hD X s p
  have hd := derivative_along_map J f hf P D hD X s p
  have ht (q : Q) (v : TangentSpace T q) : J.project q (J.linear q v) = J.linear q v := by
    change _ - a (J.position q) (J.linear q v) • (c • J.position q) = _
    rw [LinearMap.id_apply, smul_smul, mul_comm, J.radial, sub_zero]
  have hr (q : Q) (b : ℝ) : J.project q ((-c * b) • J.position q) = 0 := by
    by_cases hc : c = 0
    · simp [hc]
    rw [map_smul]
    suffices J.project q (J.position q) = 0 by rw [this, smul_zero]
    change _ - a (J.position q) (J.position q) • (c • J.position q) = _
    rw [J.position_norm q hc, smul_smul]
    have he : 1 / c * c = 1 := by field_simp
    rw [LinearMap.id_apply, he, one_smul, sub_self]
  rw [hd, map_add, ht, hr, add_zero]

section NormalRealization

open SmoothManifolds.BundleOperationsData SmoothManifolds.MetricSplittingData
  SmoothManifolds.ConstantRankData
open P202.GaussWeingartenData
open P202.Geometry.GaussWeingarten (normalProjectionMorphism normalProjection_normal)
open Specs.Geo0702.Immersion.ImmersionData

variable {n m k : ℕ} {M : Type u} {Y : Type u} [TopologicalSpace M] [TopologicalSpace Y]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean Y}
  {g : RiemannianMetric S} {h : RiemannianMetric T}
  {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
  {B : SmoothVectorBundle S k ι E} {N : NormalData B}
  {f : M → Y} {i : SmoothImmersion S T f}

/-- Assemble a realization from a smooth ambient-valued normal map and
the two projected derivative identities. -/
private theorem realization_of_normal_derivatives (G : Geometry i g h) :
    letI := (ambientBundle i).space.topology
    ∀ (L : SmoothBundleMorphism B (ambientBundle i).space.bundle)
      (_hinj : ∀ p, Function.Injective (L.linearMap p))
      (_hspan : ∀ p, Set.range (L.linearMap p) = ↑(NormalFiber i G.ambientMetric p))
      (_hisom : ∀ p v w, pairing h (f p) (L.linearMap p v) (L.linearMap p w) =
        N.metric.form p v w),
      letI := (normalSpace i G.ambientMetric G.splitting).topology
      let P := normalProjection i G.ambientMetric G.splitting
      (∀ (X Y : Field S) (V : Section (ambientBundle i).space.bundle),
        (∀ p, V.val p = i.differential p (Y.val p)) →
        ∀ p, P p ((G.ambientConnection.cov X V).val p) =
          P p (L.linearMap p (N.form p (X.val p) (Y.val p)))) →
      (∀ (X : Field S) (s : Section B) (V : Section (ambientBundle i).space.bundle),
        (∀ p, V.val p = L.linearMap p (s.val p)) →
        ∀ p, P p ((G.ambientConnection.cov X V).val p) =
          P p (L.linearMap p ((N.connection.cov X s).val p))) →
      ∃ r : Realization g h N, r.map = f := by
  letI := (ambientBundle i).space.topology
  intro L hinj hspan hisom
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  intro P hB hC
  letI := G.splitting.orthogonal.right.topology
  letI := G.splitting.sum.space.topology
  let Pm := normalProjectionMorphism i (ambientBundle i) G.ambientMetric G.splitting
  let normalMap (p : M) := (Pm.linearMap p).comp (L.linearMap p)
  have hmem (p : M) (ξ : E p) : L.linearMap p ξ ∈ NormalFiber i G.ambientMetric p := by
    rw [← SetLike.mem_coe, ← hspan p]
    exact ⟨ξ, rfl⟩
  have hvalue (p : M) (ξ : E p) : (normalMap p ξ).val = L.linearMap p ξ := by
    exact congrArg Subtype.val (normalProjection_normal i (ambientBundle i)
      G.ambientMetric G.splitting p (⟨_, hmem p ξ⟩ : NormalFiber i G.ambientMetric p))
  have hbij (p : M) : Function.Bijective (normalMap p) := by
    constructor
    · intro ξ η h
      apply hinj p
      rw [← hvalue, ← hvalue, h]
    · intro z
      have hz : z.val ∈ Set.range (L.linearMap p) := by
        rw [hspan p]
        exact z.property
      obtain ⟨ξ, hξ⟩ := hz
      exact ⟨ξ, Subtype.ext ((hvalue p ξ).trans hξ)⟩
  let e (p : M) := LinearEquiv.ofBijective (normalMap p) (hbij p)
  have hes : IsSmoothMap B.totalManifold (normalSpace i G.ambientMetric G.splitting).bundle.totalManifold (fun q => ⟨q.proj, e q.proj q.snd⟩) :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _
      (ambientBundle i).space.bundle.totalManifold.smoothStructure.property.1.1 _ _
      L.smooth Pm.smooth
  let Φ : SmoothBundleIso B (normalSpace i G.ambientMetric G.splitting).bundle :=
    ⟨e, hes, SmoothManifolds.MetricSplittings.inverse_smooth _ _ e hes⟩
  refine ⟨⟨f, i, G, Φ, ?_, ?_, ?_⟩, rfl⟩
  · intro p v w
    rw [G.normalForm]
    change pairing h (f p) (normalMap p v).val (normalMap p w).val = _
    rw [hvalue, hvalue]
    exact hisom p v w
  · intro X s
    apply P202.Geometry.ConnectionForms.section_ext
    intro p
    let t := Geo0702.BundleData.mapBundleSection (isoMorphism (G := G) Φ) s
    obtain ⟨V, hV, hcov⟩ := G.normalConnection_eq_projection X t
    change (G.normalConnection.cov X t).val p = e p ((N.connection.cov X s).val p)
    exact (hcov p).trans (hC X s V (fun q => (hV q).trans (hvalue q (s.val q))) p)
  · intro p v w
    obtain ⟨X, hX⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
      (tangentBundle S) p v
    obtain ⟨Y, hY⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
      (tangentBundle S) p w
    obtain ⟨V, hV, hb⟩ := G.secondFundamental_eq_projection X Y
    rw [← hX, ← hY, hb p]
    exact (hB X Y V hV p).symm

end NormalRealization

section Restriction

open SmoothManifolds.BundleOperationsData SmoothManifolds.BundleMetricData
  SmoothManifolds.FrameData SmoothManifolds.PartitionData SmoothManifolds.SectionExtensionData
open P202.PullbackData
open P202.Geometry.PullbackConnections
open P202.Geometry.ConnectionForms (mulSection_apply)
open Filter
open scoped Topology BigOperators

variable {n m k : ℕ} {M X : Type u} [TopologicalSpace M] [TopologicalSpace X]
  {S : SmoothManifold n .euclidean M} {R : SmoothManifold m .euclidean X}
  {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
  {B : SmoothVectorBundle S k ι E} (N : NormalData B)
  {f : X → M} (i : SmoothImmersion R S f)

include i in
private def pullbackNormalMetric (P : PullbackBundle B R f) :
    letI := P.space.topology
    SmoothFiberMetric P.space.bundle := by
  letI := P.space.topology
  refine ⟨fun q => N.metric.form (f q), fun q => N.metric.symmetric (f q),
    fun q => N.metric.positive (f q), ?_⟩
  intro j a b q hq
  have hq' : f q ∈ B.baseSet j := by rw [P.baseSet] at hq; exact hq
  have hbase : IsOpen (B.baseSet j) :=
    B.trivialization_baseSet j ▸ (B.trivialization j).open_baseSet
  let g : M → ℝ := fun z => N.metric.form z
    ((B.trivialization j).symm z (Pi.single a 1))
    ((B.trivialization j).symm z (Pi.single b 1))
  have hg : VectorSmoothAt S.smoothStructure.val g (f q) :=
    N.metric.smooth j a b (f q) hq'
  exact (hg.comp S.smoothStructure.property.1.1 (i.smooth q)).congr (by
    filter_upwards [(i.smooth q).1.tendsto.eventually (hbase.mem_nhds hq')] with z hz
    have hz' : z ∈ P.space.bundle.baseSet j := by rw [P.baseSet]; exact hz
    have he (w : Euclidean k) :
        (P.space.bundle.trivialization j).symm z w = (B.trivialization j).symm (f z) w := by
      apply (B.fiberCoordinates j (f z) hz).injective
      change ((B.trivialization j) ⟨f z, (P.space.bundle.trivialization j).symm z w⟩).2 =
        (B.fiberCoordinates j (f z) hz) ((B.trivialization j).symm (f z) w)
      rw [← P.coordinates j z hz]
      exact ((P.space.bundle.fiberCoordinates j z hz').apply_symm_apply w).trans
        (((B.fiberCoordinates j (f z) hz).apply_symm_apply w).symm)
    simp only [g, he])

/-- Pullback of the bilinear form along the inclusion differential, with
smoothness checked against arbitrary fields of the restricted manifold. -/
private theorem pullbackForm_smooth (P : PullbackBundle B R f) :
    letI := P.space.topology
    ∀ Y Z : Field R, SmoothSection P.space.bundle
      (fun q => N.form (f q) (i.differential q (Y.val q)) (i.differential q (Z.val q))) := by
  letI := P.space.topology
  intro Y Z q
  let PT := P202.PullbackData.bundle (tangentBundle S) R f i.smooth
  letI := PT.space.topology
  let A := P202.Geometry.GaussWeingarten.differentialMorphism i PT
  let Y' := P202.Geometry.GaussWeingarten.mapSections (tangentBundle R) PT.space.bundle A Y
  let Z' := P202.Geometry.GaussWeingarten.mapSections (tangentBundle R) PT.space.bundle A Z
  obtain ⟨a, Y₀, hY⟩ := section_germ_expansion (tangentBundle S) f i.smooth PT Y' q
  obtain ⟨b, Z₀, hZ⟩ := section_germ_expansion (tangentBundle S) f i.smooth PT Z' q
  let W (j l : Fin n) := pullSection B f i.smooth P
    (Specs.Geo0702.Immersion.FundamentalData.secondSection N (Y₀ j) (Z₀ l))
  let V : Section P.space.bundle := ∑ j : Fin n, ∑ l : Fin n, mulSection (a j * b l) (W j l)
  apply SmoothManifolds.SectionExtension.section_smoothAt_congr P.space.bundle (V.property q)
  filter_upwards [hY, hZ] with z hy hz
  change (Y'.val z) = _ at hy
  change (Z'.val z) = _ at hz
  change V.val z = N.form (f z) (Y'.val z) (Z'.val z)
  rw [hy, hz]
  simp only [V, W, Submodule.coe_sum, Finset.sum_apply, mulSection_apply,
    map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  change ((a j).val z * (b l).val z) • N.form (f z) ((Y₀ j).val (f z)) ((Z₀ l).val (f z)) =
    ((b l).val z * (a j).val z) • N.form (f z) ((Y₀ j).val (f z)) ((Z₀ l).val (f z))
  rw [mul_comm]

private def pullbackNormalData (P : PullbackBundle B R f) :
    letI := P.space.topology
    NormalData P.space.bundle := by
  letI := P.space.topology
  let C := pullback B f i.smooth P N.connection
  refine
    { metric := pullbackNormalMetric N i P
      connection := C
      metricCompatible := ?_
      form := fun q => (N.form (f q)).compl₁₂ (i.differential q) (i.differential q)
      symmetric := fun q x y => N.symmetric (f q) (i.differential q x) (i.differential q y)
      smooth := pullbackForm_smooth N i P }
  exact P202.Geometry.TorsionAndMetric.metric_map_product B N.metric N.connection
    N.metricCompatible f i.smooth P C (pullback_isPullback B f i.smooth P N.connection)

end Restriction

section OpenGerms

open SmoothManifolds.BundleOperationsData SmoothManifolds.SectionExtensionData
open SmoothManifolds.SectionExtension (totalSection totalSection_smooth totalSection_of_mem
  weighted_section_smooth)
open P202.Geometry.PullbackConnections (pullSection)
open Filter
open scoped Topology

variable {n k : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {U : Set M} (hU : IsOpen U)
  {R : SmoothManifold n .euclidean U}
  (hR : R.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
    (openSubsetAtlas S.smoothStructure.val U hU))
  {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
  {B : SmoothVectorBundle S k ι E}

include hR in
/-- A section on the open pullback agrees near each point with the
restriction of an original global section. -/
private theorem section_germ_of_open_pullback (P : PullbackBundle B R Subtype.val) :
    letI := P.space.topology
    ∀ (s : Section P.space.bundle) (q : U),
      ∃ t : Section B, ∀ᶠ z in 𝓝 q, t.val z.val = s.val z := by
  letI := P.space.topology
  intro s q
  have hs : ManifoldSmooth R.smoothStructure.val B.totalManifold.smoothStructure.val
      (fun z : U => (⟨z.val, s.val z⟩ : Bundle.TotalSpace (Euclidean k) E)) :=
    SmoothManifolds.manifoldContDiff_comp ⊤ _ _ _
      P.space.bundle.totalManifold.smoothStructure.property.1.1 _ _ s.property P.canonical_smooth
  have hs' : ManifoldSmooth (openSubsetAtlas S.smoothStructure.val U hU)
      B.totalManifold.smoothStructure.val
      (fun z : U => (⟨z.val, s.val z⟩ : Bundle.TotalSpace (Euclidean k) E)) := by
    intro z
    refine ⟨(hs z).1, fun e he => (hs z).2 e ?_⟩
    rw [hR]
    exact SmoothManifolds.subset_maximalExtension
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas ⊤ _ S.smoothStructure.property.1 U hU) he
  obtain ⟨χ, hχ, _, hχone, hχsupp, _⟩ :=
    SmoothManifolds.exists_local_bump S q.val U hU q.property
  let t : (x : M) → E x := fun x => χ x • totalSection s.val x
  have hts : SmoothSection B t :=
    weighted_section_smooth B hχ (totalSection_smooth B hU s.val hs') hχsupp
  refine ⟨⟨t, hts⟩, ?_⟩
  filter_upwards [continuous_subtype_val.continuousAt.tendsto hχone] with z hz
  change χ z.val • totalSection s.val z.val = s.val z
  rw [show χ z.val = 1 from hz, one_smul, totalSection_of_mem s.val z.val z.property]

end OpenGerms


section Assembly

open SmoothManifolds.ConstantRankBundles (trivializationFrame)
open SmoothManifolds.SectionExtension (totalSection_of_mem coordinates_smoothAt smoothAt_of_coordinates)
open P202.Geometry.GaussWeingarten (differentialMorphism mapSections mapSections_apply
  normalProjection_image)
open P202.Geometry.ConnectionForms (local_frame_representative section_evaluation_surjective
  pointDerivative_global locality_section section_zero_apply)

private theorem coordinate_morphism_smooth
    {n r s l : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {ι : Type v} {κ : Type z} {E : M → Type w} {V : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (V p)] [∀ p, Module ℝ (V p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean s) V)]
    (B : SmoothVectorBundle S r ι E) (D : SmoothVectorBundle S s κ V)
    (J : ∀ p, V p →ₗ[ℝ] Euclidean l) (hJ : ∀ p, Function.Injective (J p))
    (hJD : ∀ t : Section D, ∀ p, VectorSmoothAt S.smoothStructure.val (fun q => J q (t.val q)) p)
    (L : ∀ p, E p →ₗ[ℝ] V p)
    (hL : ∀ t : Section B, ∀ p,
      VectorSmoothAt S.smoothStructure.val (fun q => J q (L q (t.val q))) p) :
    IsSmoothMap B.totalManifold D.totalManifold
      (fun q => (⟨q.proj, L q.proj q.snd⟩ : Bundle.TotalSpace (Euclidean s) V)) := by
  classical
  apply SmoothManifolds.MetricSplittings.smooth_of_columns B D L
  intro p
  obtain ⟨i, hi⟩ := B.covers p
  obtain ⟨j, hj⟩ := D.covers p
  obtain ⟨b, hb⟩ := local_frame_representative B (trivializationFrame B i) ⟨p, hi⟩
  obtain ⟨e, he⟩ := local_frame_representative D (trivializationFrame D j) ⟨p, hj⟩
  have hrep : ∀ᶠ q in 𝓝 p, ∀ m, (e m).val q =
      (D.trivialization j).symm q (Pi.single m 1) := by
    have ho : IsOpen (D.baseSet j) :=
      D.trivialization_baseSet j ▸ (D.trivialization j).open_baseSet
    filter_upwards [ho.mem_nhds hj, Filter.eventually_all.mpr he] with q hq h m
    rw [h m, totalSection_of_mem _ q hq]
    change (D.fiberCoordinates j q hq).symm ((Pi.basisFun ℝ (Fin s)) m) = _
    rw [Pi.basisFun_apply, D.fiberCoordinates_symm_apply]
  let A (q : M) := SmoothManifolds.QuotientBundles.columnOperator (fun m => J q ((e m).val q))
  have hA (q : M) (hq : q ∈ D.baseSet j)
      (heq : ∀ m, (e m).val q = (D.trivialization j).symm q (Pi.single m 1))
      (x : Euclidean s) : A q x = J q ((D.fiberCoordinates j q hq).symm x) := by
    rw [SmoothManifolds.QuotientBundles.columnOperator_apply]
    have hsum : x = ∑ m, x m • Pi.single m 1 := by
      simpa using ((Pi.basisFun ℝ (Fin s)).sum_equivFun x).symm
    conv_rhs => rw [hsum]
    simp only [map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro m _
    rw [heq m]
    rfl
  obtain ⟨G, hG⟩ := (A p).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (by
      intro x y h
      apply (D.fiberCoordinates j p hj).symm.injective
      apply hJ p
      change A p x = A p y at h
      rw [hA p hj (mem_of_mem_nhds hrep), hA p hj (mem_of_mem_nhds hrep)] at h
      exact h))
  let Gc := G.toContinuousLinearMap
  let T (q : M) := SmoothManifolds.QuotientBundles.columnOperator
    (fun m => Gc (J q ((e m).val q)))
  have hT (q : M) (x : Euclidean s) : T q x = Gc (A q x) := by
    simp only [T, A, SmoothManifolds.QuotientBundles.columnOperator_apply, map_sum, map_smul]
  have hTp : T p = ContinuousLinearMap.id ℝ (Euclidean s) := by
    apply ContinuousLinearMap.ext
    intro x
    exact (hT p x).trans (DFunLike.congr_fun hG x)
  have hTs := SmoothManifolds.BundleOperations.columnOperator_smooth
    (fun m => (hJD (e m) p).postcomp Gc.contDiff)
  change VectorSmoothAt S.smoothStructure.val T p at hTs
  have hInv : (T p).IsInvertible := by
    rw [hTp]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ _)
  have hNear : ∀ᶠ q in 𝓝 p, (T q).IsInvertible :=
    hTs.1.preimage_mem_nhds (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds hInv)
  refine ⟨i, j, hi, hj, fun m => ?_⟩
  have hs := (hTs.inverse hInv).clm_apply ((hL (b m) p).postcomp Gc.contDiff)
  apply hs.congr
  have hio : IsOpen (B.baseSet i) :=
    B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
  have hjo : IsOpen (D.baseSet j) :=
    D.trivialization_baseSet j ▸ (D.trivialization j).open_baseSet
  filter_upwards [hNear, hrep, hio.mem_nhds hi, hjo.mem_nhds hj, hb m] with q hinv heq hqi hqj hbq
  let x := D.fiberCoordinates j q hqj (L q ((b m).val q))
  have hx : T q x = Gc (J q (L q ((b m).val q))) := by
    rw [hT, hA q hqj heq, LinearEquiv.symm_apply_apply]
  rw [← hx]
  have hh := hinv.inverse_apply_self x
  change ContinuousLinearMap.inverse (T q) (T q x) = _
  rw [hh]
  change ((D.trivialization j) ⟨q, L q ((b m).val q)⟩).2 = _
  rw [hbq, totalSection_of_mem _ q hqi]
  change ((D.trivialization j) ⟨q, L q ((B.fiberCoordinates i q hqi).symm
    ((Pi.basisFun ℝ (Fin r)) m))⟩).2 = _
  rw [Pi.basisFun_apply, B.fiberCoordinates_symm_apply]

private theorem pullback_coordinate_smooth
    {n d l : ℕ} {M Q : Type u} [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold d .euclidean Q}
    {h : RiemannianMetric T} {K : Connection (tangentBundle T)}
    {c : ℝ} {a : LinearMap.BilinForm ℝ (Euclidean l)}
    (J : ConnectionCoordinates h K c a)
    (f : M → Q) (hf : IsSmoothMap S T f) (P : PullbackBundle (tangentBundle T) S f) :
    letI := P.space.topology
    ∀ (s : Section P.space.bundle) (p : M),
      VectorSmoothAt S.smoothStructure.val (fun q => J.linear (f q) (s.val q)) p := by
  letI := P.space.topology
  intro s p
  classical
  obtain ⟨g, Y, he⟩ := section_germ_expansion (tangentBundle T) f hf P s p
  choose b hb using J.smooth
  apply VectorSmoothAt.pi
  intro j
  let r : GlobalSmooth S := ∑ m, g m * pullScalar f hf (b (Y m) j)
  have hr : VectorSmoothAt S.smoothStructure.val r.val p :=
    (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
    ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp r.property p)
  apply hr.congr
  filter_upwards [he] with q hq
  rw [hq]
  simp only [r, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Subalgebra.coe_mul,
    Pi.mul_apply, ConnectionForms.mulSection_apply, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro m _
  rw [show (pullScalar f hf (b (Y m) j)).val q = (b (Y m) j).val (f q) from rfl, hb]
  rfl

theorem assemble_development : Assemble.{u,v,w} := by
  intro n k l M Q _ _ S T ι E _ _ _ B g C N h K c a J hK U hU R hR hi gU f hf F
    I hI hg hF hrange hpair hsolder hs hd
  classical
  let iU : SmoothImmersion R S Subtype.val := ⟨hi, I, differential_spec R S Subtype.val hi,
    fun q => (hI q).1⟩
  let i : SmoothImmersion R T f := ⟨hf, differential R T f hf, differential_spec R T f hf,
    fun q x y he => (hI q).1 (congrArg Prod.fst
      ((hF q) ((hsolder q x).symm.trans ((congrArg (J.linear (f q)) he).trans (hsolder q y)))))⟩
  let P := P202.PullbackData.bundle B R Subtype.val hi
  letI := P.space.topology
  let NU := pullbackNormalData N iU P
  have hNU : IsPullback B N.connection Subtype.val hi P NU.connection :=
    pullback_isPullback B Subtype.val hi P N.connection
  let A (q : U) := (F q).codRestrictOfInjective (J.linear (f q)) (J.injective (f q))
    (fun x => by
      change F q x ∈ Set.range (J.linear (f q))
      rw [← hrange q]
      exact ⟨x, rfl⟩)
  have hA (q : U) (x) : J.linear (f q) (A q x) = F q x :=
    LinearMap.codRestrictOfInjective_comp_apply _ _ _ _ x
  have hAt (q : U) (x) : A q (I q x, 0) = i.differential q x :=
    J.injective (f q) ((hA q _).trans (hsolder q x).symm)
  have hAp (q : U) (x y) :
      pairing h (f q) (A q x) (A q y) =
        pairing g q.val x.1 y.1 + N.metric.form q.val x.2 y.2 := by
    rw [← J.preserves, hA, hA, hpair]
  have hiMetric : IsMetricPreserving gU h f i.differential := by
    intro q x y
    rw [← hAt, ← hAt]
    simpa only [hAp, map_zero, LinearMap.zero_apply, add_zero] using (hg q x y)
  obtain ⟨G⟩ := Geo0702.Immersion.ImmersionData.geometry_exists i gU h hiMetric
  have hK' : K = G.ambientLeviCivita := by
    obtain ⟨D, _, hD⟩ := leviCivita_exists_unique h
    exact (hD _ hK).trans (hD _ G.isAmbientLeviCivita).symm
  let L (q : U) := (A q).comp (LinearMap.inr ℝ (TangentSpace S q.val) (E q.val))
  have hL (q : U) (ξ : E q.val) : J.linear (f q) (L q ξ) = F q (0, ξ) := hA q _
  let AP := ambientBundle i
  letI := AP.space.topology
  have hcoord (Y : Field S) (ξ : Section B) (q : U) (j : Fin l) :
      VectorSmoothAt R.smoothStructure.val (fun z => F z (Y.val z.val, ξ.val z.val) j) q := by
    have hh : VectorSmoothAt S.smoothStructure.val
        (totalize (fun z : U => F z (Y.val z.val, ξ.val z.val) j)) q.val :=
      hs Y ξ j q.val q.property
    apply (hh.comp S.smoothStructure.property.1.1 (hi q)).congr
    exact Eventually.of_forall (fun z => totalize_of_mem _ z.val z.property)
  let Lm : SmoothBundleMorphism P.space.bundle AP.space.bundle := ⟨L, by
    apply coordinate_morphism_smooth P.space.bundle AP.space.bundle
      (fun q => J.linear (f q)) (fun q => J.injective (f q))
      (pullback_coordinate_smooth J f hf AP) L
    intro s q
    obtain ⟨ξ, hξ⟩ := section_germ_of_open_pullback hU hR P s q
    apply (VectorSmoothAt.pi (hcoord 0 ξ q)).congr
    filter_upwards [hξ] with z hz
    rw [hL, ← hz, section_zero_apply]⟩
  have hAi (q : U) : Function.Injective (A q) := by
    intro x y hxy
    apply hF q
    rw [← hA, ← hA, hxy]
  have hAs (q : U) : Function.Surjective (A q) := by
    intro y
    obtain ⟨x, hx⟩ : J.linear (f q) y ∈ Set.range (F q) := by
      rw [hrange q]
      exact ⟨y, rfl⟩
    exact ⟨x, J.injective (f q) ((hA q x).trans hx)⟩
  have hspan (q : U) : Set.range (Lm.linearMap q) = ↑(NormalFiber i G.ambientMetric q) := by
    ext z
    change (∃ ξ, A q (0, ξ) = z) ↔
      (∀ y ∈ LinearMap.range (i.differential q), G.ambientMetric.form q y z = 0)
    rw [G.ambientForm]
    constructor
    · rintro ⟨ξ, rfl⟩ _ ⟨x, rfl⟩
      rw [← hAt]
      change pairing h (f q) (A q (I q x, 0)) (A q (0, ξ)) = 0
      simp [hAp]
    · intro hz
      obtain ⟨⟨x, ξ⟩, rfl⟩ := hAs q z
      obtain ⟨v, hv⟩ := (hI q).2 x
      have hz' := hz (i.differential q v) ⟨v, rfl⟩
      rw [← hAt, hv] at hz'
      change pairing h (f q) (A q (x, 0)) (A q (x, ξ)) = 0 at hz'
      have hx : pairing g q.val x x = 0 := by simpa [hAp] using hz'
      have hx0 : x = 0 := by
        by_contra hne
        exact (ne_of_gt (g.positive q.val x hne)) hx
      exact ⟨ξ, by rw [hx0]⟩
  have hnormal (q : U) (x : TangentSpace S q.val) (ξ : E q.val) :
      normalProjection i G.ambientMetric G.splitting q (A q (x, ξ)) =
        normalProjection i G.ambientMetric G.splitting q (L q ξ) := by
    obtain ⟨y, hy⟩ := (hI q).2 x
    have hadd : (x, ξ) = (x, 0) + (0, ξ) := by simp
    rw [hadd, map_add, map_add, ← hy, hAt]
    have hz := normalProjection_image i AP G.ambientMetric G.splitting q y
    change normalProjection i G.ambientMetric G.splitting q (i.differential q y) = 0 at hz
    rw [hz, zero_add]
    rfl
  let PT := P202.PullbackData.bundle (tangentBundle S) R Subtype.val hi
  letI := PT.space.topology
  let lift (X : Field R) := mapSections (tangentBundle R) PT.space.bundle
    (differentialMorphism iU PT) X
  have hlift (X : Field R) (q : U) : (lift X).val q = I q (X.val q) := rfl
  have hambient := G.isPullback
  rw [← hK'] at hambient
  have hcov (X : Field R) (Y : Field S) (ξ : Section B)
      (V : Section AP.space.bundle) (q : U)
      (he : ∀ᶠ z in 𝓝 q, V.val z = A z (Y.val z.val, ξ.val z.val)) :
      ∀ X₀ : Field S, X₀.val q.val = I q (X.val q) →
      (G.ambientConnection.cov X V).val q =
        A q ((C.cov X₀ Y).val q.val - shapeValue g N q.val (ξ.val q.val) (X₀.val q.val),
          (N.connection.cov X₀ ξ).val q.val + N.form q.val (X₀.val q.val) (Y.val q.val)) := by
    intro X₀ hX₀
    apply J.injective (f q)
    rw [← along_map J f hf AP G.ambientConnection hambient X V q, hA, ← hd X₀ Y ξ q]
    congr 1
    funext j
    have hnear : (fun z => F z (Y.val z.val, ξ.val z.val) j) =ᶠ[𝓝 q]
        (fun z => J.linear (f z) (V.val z) j) := by
      filter_upwards [he] with z hz
      rw [hz, hA]
    have hv := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr (hcoord Y ξ q j)
    obtain ⟨b, hb, hbg⟩ := SmoothManifolds.exists_global_representative R q _ hv
    let b' : GlobalSmooth R := ⟨b, (SmoothManifolds.mem_globalSmoothAlgebra_iff R _).mpr hb⟩
    rw [ConnectionForms.scalarDerivative_representative _ b' q (hbg.trans hnear),
      ← ConnectionForms.scalarDerivative_representative _ b' q hbg, hX₀]
    have hchain := scalar_chain_local Subtype.val hi
      (totalize (fun z : U => F z (Y.val z.val, ξ.val z.val) j)) q
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr (hs Y ξ j q.val q.property)) (X.val q)
    simpa only [totalize_of_mem _ _ (Subtype.property _)] using hchain
  have hReal : ∃ r : Realization gU h NU, r.map = f := by
    apply realization_of_normal_derivatives G Lm
    · exact fun q x y hxy => congrArg Prod.snd (hAi q hxy)
    · exact hspan
    · intro q x y
      change pairing h (f q) (A q (0, x)) (A q (0, y)) = N.metric.form q.val x y
      rw [hAp]
      simp
    · intro X Y V hV q
      obtain ⟨X₀, hX₀⟩ := section_evaluation_surjective (tangentBundle S) q.val (I q (X.val q))
      obtain ⟨Y₀, hY₀⟩ := section_germ_of_open_pullback hU hR PT (lift Y) q
      have he : ∀ᶠ z in 𝓝 q, V.val z = A z (Y₀.val z.val, (0 : Section B).val z.val) := by
        filter_upwards [hY₀] with z hz
        rw [hV, hz, hlift, section_zero_apply, hAt]
      have hYq : Y₀.val q.val = I q (Y.val q) := by
        have hh := @mem_of_mem_nhds U _ q {z | Y₀.val z.val = (lift Y).val z} hY₀
        exact hh
      rw [hcov X Y₀ 0 V q he X₀ hX₀, hnormal]
      rw [show (N.connection.cov X₀ (0 : Section B)).val q.val = 0 by
        rw [(N.connection.cov X₀).map_zero, section_zero_apply], zero_add, hX₀,
        hYq]
      try rfl
    · intro X s V hV q
      obtain ⟨X₀, hX₀⟩ := section_evaluation_surjective (tangentBundle S) q.val (I q (X.val q))
      obtain ⟨ξ, hξ⟩ := section_germ_of_open_pullback hU hR P s q
      have he : ∀ᶠ z in 𝓝 q, V.val z = A z ((0 : Field S).val z.val, ξ.val z.val) := by
        filter_upwards [hξ] with z hz
        rw [hV, ← hz, section_zero_apply]
        rfl
      have hp : (NU.connection.cov X s).val q = (N.connection.cov X₀ ξ).val q.val := by
        let t := pullSection B Subtype.val hi P ξ
        have hgerm : ∀ᶠ z in 𝓝 q, s.val z = t.val z := by
          filter_upwards [hξ] with z hz
          exact hz.symm
        rw [locality_section P.space.bundle NU.connection X s t q hgerm,
          hNU X ξ t (fun _ => rfl) q, ← hX₀, pointDerivative_global B N.connection]
      rw [hcov X 0 ξ V q he X₀ hX₀, hnormal, section_zero_apply, map_zero, add_zero, hp]
  exact ⟨NU, fun _ => rfl, hNU, fun _ _ _ => rfl, hReal⟩

end Assembly

section Models

open P202.Geometry.EuclideanSphericalModels
open P202.Geometry.ConnectionForms (scalarDerivative_global)
open Specs.Geo0702.Immersion.QuadricDevelopment (ambientValue)

theorem flatPairing_apply (d : ℕ) (x y : Euclidean d) :
    flatPairing d x y = ∑ i, x i * y i := by
  simp [flatPairing, LinearMap.sum_apply, LinearMap.compl₁₂_apply]

private theorem flat_coefficient (d : ℕ) (Y : Field (euclideanManifold d))
    (j : Fin d) (p : E d) :
    (frameCoefficient (euclideanGlobalFrame d) Y j).val p = euclideanCoordinates d p (Y.val p) j :=
  congrFun (euclideanGlobalFrame_coordinates d p (Y.val p)) j

def flatCoordinates : FlatCoordinatesType := by
  intro d
  let L (p : E d) :=
    ((euclideanCoordinates d p).trans (WithLp.linearEquiv 2 ℝ (Euclidean d))).toLinearMap
  refine {
    linear := L
    injective := fun p => ((euclideanCoordinates d p).trans (WithLp.linearEquiv 2 ℝ _)).injective
    position := WithLp.ofLp
    preserves := ?_
    radial := by simp
    position_norm := by simp
    smooth := fun Y j => ⟨frameCoefficient (euclideanGlobalFrame d) Y j, flat_coefficient d Y j⟩
    derivative := ?_ }
  · intro p x y
    change flatPairing d (L p x) (L p y) = pairing (euclideanMetric d) p x y
    rw [flatPairing_apply, euclideanMetric_standard, PiLp.inner_apply]
    simp [L, mul_comm]
  · intro X Y p j
    change scalarDerivative (euclideanManifold d) (fun q => L q (Y.val q) j) p (X.val p) =
      L p (((euclideanConnection d).cov X Y).val p) j + (-0 * _) * _
    rw [show (fun q => L q (Y.val q) j) =
      (frameCoefficient (euclideanGlobalFrame d) Y j).val from (funext (flat_coefficient d Y j)).symm,
      scalarDerivative_global, neg_zero, zero_mul, zero_mul, add_zero]
    exact (congrArg (fun b : GlobalSmooth (euclideanManifold d) => b.val p)
      (euclidean_covariant_coefficient d X Y j)).symm.trans
        (flat_coefficient d ((euclideanConnection d).cov X Y) j p)

theorem flatCoordinates_range (d : ℕ) (p : E d) :
    Set.range ((flatCoordinates d).linear p) = Set.univ :=
  Function.Surjective.range_eq ((euclideanCoordinates d p).trans
    (WithLp.linearEquiv 2 ℝ (Euclidean d))).surjective

private theorem ambient_apply {d : ℕ} (c : ℝ) (x y : Euclidean (d + 1)) :
    ambientValue d c x y =
      ∑ i : Fin (d + 1), (if i = 0 ∧ c < 0 then -1 else 1 : ℝ) * (x i * y i) := by
  unfold ambientValue
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.compl₁₂_apply, LinearMap.proj_apply]
  rfl

theorem spherical_pairing {d : ℕ} {c : ℝ} (hc : 0 < c)
    (x y : Euclidean (d + 1)) :
    inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = ambientValue d c x y := by
  rw [ambient_apply, PiLp.inner_apply]
  simp [not_lt_of_ge hc.le, mul_comm]

open private sphereField sphereCoordinate_derivative spherical_intrinsic
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.QuadricDerivative

open HyperboloidAdapter in
def sphericalCoordinates : SphericalCoordinatesType := by
  intro d c hc A B
  have ha : 0 < radiusValue c := one_div_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hc.ne'))
  have ha2 : (radiusValue c)^2 = c⁻¹ := by
    rw [radiusValue, div_pow, one_pow, Real.sq_sqrt (abs_nonneg c), abs_of_pos hc, one_div]
  let L (p : Sphere d (radiusValue c)) :=
    (WithLp.linearEquiv 2 ℝ (Euclidean (d + 1))).toLinearMap.comp (sphericalDifferentialValue B p)
  have ht (p : Sphere d (radiusValue c)) (x : TangentSpace B.manifold p) :
      inner ℝ p.val (sphericalDifferentialValue B p x) = 0 :=
    show sphericalDifferentialValue B p x ∈ {v | inner ℝ p.val v = 0} from
      (Geo0702.Models.sphericalDifferential_spec B p).2.1 ▸
        (show sphericalDifferentialValue B p x ∈ Set.range (sphericalDifferentialValue B p) from ⟨x, rfl⟩)
  refine {
    linear := L
    injective := fun p => (WithLp.linearEquiv 2 ℝ (Euclidean (d + 1))).injective.comp
      (Geo0702.Models.sphericalDifferential_spec B p).1
    position := fun p => WithLp.ofLp p.val
    preserves := ?_
    radial := ?_
    position_norm := ?_
    smooth := fun Y j => ⟨(sphereField B Y).1 j, fun p => sphereCoordinate_derivative B ha Y p j⟩
    derivative := ?_ }
  · intro p x y
    rw [← spherical_pairing hc]
    exact ((Geo0702.Models.sphericalDifferential_spec B p).2.2 x y).symm
  · intro p x
    rw [← spherical_pairing hc]
    change (c * inner ℝ p.val (sphericalDifferentialValue B p x)) • WithLp.ofLp p.val = 0
    rw [ht, mul_zero, zero_smul]
  · intro p _
    rw [← spherical_pairing hc]
    exact (Geo0702.Models.sphericalQuadric d c hc p.val).mp p.property
  · intro X Y p j
    change scalarDerivative B.manifold (fun q => L q (Y.val q) j) p (X.val p) = _
    rw [show (fun q => L q (Y.val q) j) = ((sphereField B Y).1 j).val from
      (funext (fun q => sphereCoordinate_derivative B ha Y q j)).symm, scalarDerivative_global]
    have he := congrArg (fun z : E (d + 1) => z j) (spherical_intrinsic B ha X Y p)
    refine he.trans ?_
    change L p ((B.connection.cov X Y).val p) j +
      (-pairing B.metric p (X.val p) (Y.val p) / (radiusValue c)^2) * p.val j =
      L p ((B.connection.cov X Y).val p) j + (-c * pairing B.metric p (X.val p) (Y.val p)) * p.val j
    rw [ha2, div_eq_mul_inv, inv_inv]
    ring

theorem sphericalCoordinates_range {d : ℕ} {c : ℝ} (hc : 0 < c)
    {A : EuclideanModel (d + 1)} (B : SphericalModel d (radiusValue c) A)
    (p : Sphere d (radiusValue c)) :
    Set.range ((sphericalCoordinates hc B).linear p) =
      {x | ambientValue d c ((sphericalCoordinates hc B).position p) x = 0} := by
  ext x
  change (∃ v, WithLp.ofLp (sphericalDifferentialValue B p v) = x) ↔
    ambientValue d c (WithLp.ofLp p.val) x = 0
  rw [← spherical_pairing hc]
  change (∃ v, WithLp.ofLp (sphericalDifferentialValue B p v) = x) ↔
    WithLp.toLp 2 x ∈ {y | inner ℝ p.val y = 0}
  rw [← (Geo0702.Models.sphericalDifferential_spec B p).2.1]
  apply exists_congr
  intro v
  change WithLp.ofLp (sphericalDifferentialValue B p v) = WithLp.ofLp (WithLp.toLp 2 x) ↔ _
  exact (WithLp.ofLp_injective 2).eq_iff

open P202.HyperboloidData

/-- Split signed coordinates into spatial coordinates and the time coordinate. -/
def splitCoordinates (d : ℕ) : Euclidean (d + 1) ≃ₗ[ℝ] Ambient d where
  toFun x := (fun i => x i.succ, x 0)
  invFun x := Fin.cons x.2 x.1
  left_inv x := Fin.cons_self_tail x
  right_inv x := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem hyperbolic_pairing {d : ℕ} {c : ℝ} (hc : c < 0)
    (x y : Euclidean (d + 1)) :
    lorentz (splitCoordinates d x) (splitCoordinates d y) = ambientValue d c x y := by
  rw [ambient_apply, Fin.sum_univ_succ]
  simp [splitCoordinates, lorentz, spatialDot, hc, sub_eq_add_neg, add_comm]

open P202.Geometry.HyperboloidModel hiding lorentz in
open HyperboloidAdapter in
def hyperbolicCoordinatesOf : HyperbolicCoordinatesType := by
  intro d c hc B C hC
  have ha : 0 < radiusValue c := one_div_pos.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hc.ne))
  have ha2 : (radiusValue c)^2 = (-c)⁻¹ := by
    rw [radiusValue, div_pow, one_pow, Real.sq_sqrt (abs_nonneg c), abs_of_neg hc, one_div]
  let chart := Classical.choose B.chart
  have hchart := (Classical.choose_spec B.chart).1
  have hs := (Classical.choose_spec B.chart).2.1
  have hp := (Classical.choose_spec B.chart).2.2.2
  let F := ambientField ha B.manifold chart hchart hs hp
  let J := hyperboloidDifferentialValue B.manifold
  let L (q : Hyperboloid d (radiusValue c)) := (splitCoordinates d).symm.toLinearMap.comp (J q)
  let pos (q : Hyperboloid d (radiusValue c)) := (splitCoordinates d).symm q.val
  have hF (Y : Field B.manifold) (q) : evaluateAmbient (F Y) q = J q (Y.val q) :=
    evaluate_ambientField ha B.manifold chart hchart hs hp Y q
  have hintr (A Y : Field B.manifold) (q) :
      evaluateAmbient (ordinaryDerivative A (F Y)) q =
        J q ((C.cov A Y).val q) + (-c * pairing B.metric q (A.val q) (Y.val q)) • q.val := by
    have he := covariant_ambient_formula ha B.manifold chart hchart hs hp B.metric B.induced C hC A Y q
    change J q ((C.cov A Y).val q) = _ at he
    rw [eq_sub_iff_add_eq] at he
    rw [← he]
    congr 2
    rw [ha2, div_eq_mul_inv, inv_inv]
    ring
  let b (Y : Field B.manifold) (j : Fin (d + 1)) : GlobalSmooth B.manifold :=
    Fin.cases (motive := fun _ => GlobalSmooth B.manifold) (F Y).2 (F Y).1 j
  have hb (Y : Field B.manifold) (j : Fin (d + 1)) (q) :
      (b Y j).val q = L q (Y.val q) j := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact congrArg Prod.snd (hF Y q)
    · exact congrArg (fun z : Ambient d => z.1 i) (hF Y q)
  refine {
    linear := L
    position := pos
    injective := fun q => (splitCoordinates d).symm.injective.comp (B.tangent q).1
    preserves := ?_
    radial := ?_
    position_norm := ?_
    smooth := fun Y j => ⟨b Y j, hb Y j⟩
    derivative := ?_ }
  · intro p x y
    rw [← hyperbolic_pairing hc]
    change lorentz ((splitCoordinates d) ((splitCoordinates d).symm (J p x)))
      ((splitCoordinates d) ((splitCoordinates d).symm (J p y))) = _
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact (B.induced p x y).symm
  · intro p x
    have hm : J p x ∈ tangentPlane p.val := by
      rw [← (B.tangent p).2]
      exact ⟨x, rfl⟩
    rw [← hyperbolic_pairing hc]
    change (c * lorentz ((splitCoordinates d) ((splitCoordinates d).symm p.val))
      ((splitCoordinates d) ((splitCoordinates d).symm (J p x)))) • pos p = 0
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, show lorentz p.val (J p x) = 0 from hm,
      mul_zero, zero_smul]
  · intro p _
    rw [← hyperbolic_pairing hc]
    change lorentz ((splitCoordinates d) ((splitCoordinates d).symm p.val))
      ((splitCoordinates d) ((splitCoordinates d).symm p.val)) = _
    rw [LinearEquiv.apply_symm_apply]
    exact ((Geo0702.Models.futureQuadric d c hc p.val).mp p.property).1
  · intro X Y p j
    change scalarDerivative B.manifold (fun q => L q (Y.val q) j) p (X.val p) = _
    rw [show (fun q => L q (Y.val q) j) = (b Y j).val from (funext (hb Y j)).symm,
      scalarDerivative_global]
    have he := congrArg (splitCoordinates d).symm (hintr X Y p)
    rw [map_add, map_smul] at he
    exact (show (act B.manifold X (b Y j)).val p =
      (splitCoordinates d).symm (evaluateAmbient (ordinaryDerivative X (F Y)) p) j from
        Fin.cases rfl (fun _ => rfl) j).trans (congrFun he j)

theorem hyperbolicCoordinates_range {d : ℕ} {c : ℝ} (hc : c < 0)
    (B : HyperboloidModel d (radiusValue c)) (C : Connection (tangentBundle B.manifold))
    (hC : IsLeviCivita B.metric C) (p : Hyperboloid d (radiusValue c)) :
    Set.range ((hyperbolicCoordinatesOf hc B C hC).linear p) =
      {x | ambientValue d c ((hyperbolicCoordinatesOf hc B C hC).position p) x = 0} := by
  ext x
  change (∃ v, (splitCoordinates d).symm (hyperboloidDifferentialValue B.manifold p v) = x) ↔
    ambientValue d c ((splitCoordinates d).symm p.val) x = 0
  rw [← hyperbolic_pairing hc, LinearEquiv.apply_symm_apply]
  change (∃ v, (splitCoordinates d).symm (hyperboloidDifferentialValue B.manifold p v) = x) ↔
    splitCoordinates d x ∈ tangentPlane p.val
  rw [← (B.tangent p).2]
  apply exists_congr
  intro v
  constructor
  · intro hv
    rw [← hv, LinearEquiv.apply_symm_apply]
  · intro hv
    rw [hv, LinearEquiv.symm_apply_apply]

theorem literal_coordinate_models : LiteralCoordinateModels := by
  refine ⟨?_, ?_, ?_⟩
  · intro d
    exact ⟨flatCoordinates d, fun _ _ => rfl, fun _ => rfl, flatCoordinates_range d⟩
  · intro d c hc A B
    exact ⟨sphericalCoordinates hc B, fun _ _ => rfl, fun _ => rfl, sphericalCoordinates_range hc B⟩
  · intro d c hc B C hC
    exact ⟨hyperbolicCoordinatesOf hc B C hC, fun _ _ => rfl, fun _ => rfl,
      hyperbolicCoordinates_range hc B C hC⟩

end Models

end Geo0702.Immersion.C0610CoordinateRealization
