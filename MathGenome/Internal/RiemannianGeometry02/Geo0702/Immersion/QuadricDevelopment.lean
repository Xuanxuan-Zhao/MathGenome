import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.QuadricDevelopment
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.AugmentedFlat
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.FlatFrame
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Models
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.QuadricDerivative
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ScalarCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section

namespace Geo0702.Immersion.QuadricDevelopment

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BundleData
  SmoothManifolds.TangentData SmoothManifolds.FrameData SmoothManifolds.SectionExtensionData
open SmoothManifolds.SectionExtension (totalSection totalSection_of_mem)
open P202.ConnectionData P202.MetricData P202.LeviCivitaData
open P202.Geometry.ConnectionForms (section_evaluation_surjective pointDerivative_congr
  pointDerivative_global section_zero_apply)
open Specs.Geo0702.Immersion.QuadricDevelopment
open Specs.Geo0702.Immersion.FundamentalData (equationsValue sumPairingValue thetaValue shapeValue)
open Specs.Geo0702.Immersion.AugmentedConnection (pairingValue)
open Specs.Geo0702.Core.BundleCurvature (Tensor Represents)
open Filter Set Module
open P202.SpaceFormData P202.Geometry.KillingHopf.Transport P202.Geometry.ScalarCalculus
  P202.Geometry.EuclideanSphericalModels
open Specs.Geo0702.Core.Models (radiusValue HyperboloidModel sphericalDifferentialValue
  hyperboloidDifferentialValue)
open SmoothManifolds.MapData
open scoped Topology BigOperators ContDiff

universe u v w

abbrev ambient : AmbientType := ambientValue
abbrev flatDerivative : FlatDerivativeType := @flatDerivativeValue

private theorem ambient_apply {d : ℕ} (c : ℝ) (x y : Euclidean (d + 1)) :
    ambient d c x y =
      ∑ i : Fin (d + 1), (if i = 0 ∧ c < 0 then -1 else 1 : ℝ) * (x i * y i) := by
  unfold ambient ambientValue
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.compl₁₂_apply, LinearMap.proj_apply]
  rfl

private theorem sumPairing_apply
    {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E} (g : RiemannianMetric S)
    (N : Specs.Geo0702.Immersion.ImmersionData.NormalData B) (p : M)
    (x y : TangentSpace S p × E p) :
    sumPairingValue g N p x y = pairing g p x.1 y.1 + N.metric.form p x.2 y.2 := rfl

private theorem augmentation_pairing_apply
    {F : Type w} [AddCommGroup F] [Module ℝ F]
    (g : LinearMap.BilinForm ℝ F) (c : ℝ) (x y : F × ℝ) :
    pairingValue g c x y = g x.1 y.1 + c⁻¹ * (x.2 * y.2) := rfl

private theorem ambient_single {d : ℕ} (c : ℝ) (i j : Fin (d + 1)) :
    ambient d c (Pi.single i 1) (Pi.single j 1) =
      if i = j then (if i.val < (if c < 0 then 1 else 0) then -1 else 1) else 0 := by
  classical
  rw [ambient_apply]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  have hi : i.val < (if c < 0 then 1 else 0) ↔ i = 0 ∧ c < 0 := by
    by_cases hc : c < 0
    · simp [hc]
    · simp [hc]
  by_cases hij : i = j
  · subst j
    simp [hi]
  · simp [hij, Ne.symm hij]

private theorem initial_isometry {d : ℕ} {F : Type w} [AddCommGroup F] [Module ℝ F]
    (c : ℝ) (g : LinearMap.BilinForm ℝ F)
    (h : Geo0702.BundleData.HasIndex (d + 1) (if c < 0 then 1 else 0) g)
    (e : F) (he : g e e = 1 / c) :
    ∃ T : F ≃ₗ[ℝ] Euclidean (d + 1),
      (∀ x y, ambient d c (T x) (T y) = g x y) ∧ (c < 0 → 0 < T e 0) := by
  classical
  obtain ⟨_, b, hb⟩ := h
  let T := b.equivFun
  have hT (x y : F) : ambient d c (T x) (T y) = g x y := by
    have key (i : Fin (d + 1)) : T.symm (Pi.single i 1) = b i :=
      T.symm_apply_eq.mpr (by simp [T, Finsupp.single_eq_pi_single])
    rw [P202.Geometry.SmoothMetrics.bilinear_coordinates
          (LinearEquiv.refl ℝ (Euclidean (d + 1))) (ambient d c),
        P202.Geometry.SmoothMetrics.bilinear_coordinates T g]
    simp only [LinearEquiv.refl_apply, LinearEquiv.refl_symm, key, hb, ambient_single]
  have hz (hn : c < 0) : T e 0 ≠ 0 := by
    intro hzero
    have hnon : 0 ≤ ambient d c (T e) (T e) := by
      rw [ambient_apply]
      apply Finset.sum_nonneg
      intro i _
      by_cases hi : i = 0
      · simp [hi, hzero]
      · exact by simp [hi, mul_self_nonneg]
    rw [hT, he] at hnon
    exact (not_le_of_gt (div_neg_of_pos_of_neg one_pos hn)) hnon
  by_cases hneg : T e 0 < 0
  · refine ⟨T.trans (LinearEquiv.neg ℝ), ?_, ?_⟩
    · intro x y
      change ambient d c (-T x) (-T y) = g x y
      simp [map_neg, hT]
    · intro _
      change 0 < -T e 0
      exact neg_pos.mpr hneg
  · exact ⟨T, hT, fun hn => lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm (hz hn))⟩

private theorem frame_coordinate_smooth
    {d n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {ι : Type v} {F : M → Type w} [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean d) F)]
    {B : SmoothVectorBundle S d ι F} {U : Set M} {hU : IsOpen U}
    (b : LocalFrame B U hU) (s : Section B) (i : Fin d) :
    SmoothOnBase S (totalize (fun q : U => (b.basis q).equivFun (s.val q.val) i)) U := by
  intro q hq
  let t := restrictGlobalSection s U hU
  exact VectorSmoothAt.totalize hU
    ((SmoothManifolds.Frames.smooth_section_iff_coefficients B U hU b t.val).mp t.property
      i ⟨q, hq⟩)

private theorem global_frame_derivative
    {d n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {ι : Type v} {F : M → Type w} [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (d + 1)) F)]
    {B : SmoothVectorBundle S (d + 1) ι F} {U V : Set M} {hU : IsOpen U}
    {hV : IsOpen V} (hUV : U ⊆ V) (b : LocalFrame B V hV) (D : Connection B)
    (hpar : ∀ (s : LocalSection B V hV) (q : V) (v : TangentSpace S q.val) (i : Fin (d + 1)),
      scalarDerivative S (totalize (fun z : V => (b.basis z).equivFun (s.val z) i)) q.val v =
      (b.basis q).equivFun (pointDerivative D (totalSection s.val) q.val v) i)
    (s : Section B) (X : Field S) (q : U) :
    flatDerivative (S := S) (fun z : U => (b.basis ⟨z.val, hUV z.property⟩).equivFun (s.val z.val))
      q (X.val q.val) = (b.basis ⟨q.val, hUV q.property⟩).equivFun ((D.cov X s).val q.val) := by
  funext i
  let t := restrictGlobalSection s V hV
  let z : V := ⟨q.val, hUV q.property⟩
  have hlocal : ∀ᶠ y in 𝓝 q.val, s.val y = totalSection t.val y := by
    filter_upwards [hV.mem_nhds z.property] with y hy
    exact (totalSection_of_mem t.val y hy).symm
  have hd := hpar t z (X.val q.val) i
  change _ = (b.basis z).equivFun (pointDerivative D (totalSection t.val) q.val (X.val q.val)) i at hd
  have hd' : pointDerivative D (totalSection t.val) q.val (X.val q.val) =
      (D.cov X s).val q.val := by
    calc
      _ = pointDerivative D s.val q.val (X.val q.val) :=
        congrArg (fun L : TangentSpace S q.val →ₗ[ℝ] F q.val => L (X.val q.val))
          (pointDerivative_congr B D s.val (totalSection t.val) q.val
            ⟨s, Eventually.of_forall fun _ => rfl⟩ hlocal).symm
      _ = _ := pointDerivative_global B D s q.val X
  rw [hd'] at hd
  have he :
      totalize (fun y : V => (b.basis y).equivFun (s.val y.val) i) =ᶠ[𝓝 q.val]
      totalize (fun y : U => (b.basis ⟨y.val, hUV y.property⟩).equivFun (s.val y.val) i) := by
    filter_upwards [hU.mem_nhds q.property] with y hy
    rw [totalize_of_mem _ y (hUV hy), totalize_of_mem _ y hy]
  change scalarDerivative S _ q.val (X.val q.val) = _
  rw [← P202.Geometry.ScalarCalculus.scalarDerivative_congr (frame_coordinate_smooth b s i q.val z.property) he]
  exact hd
theorem development : Development.{u,v,w} := by
  classical
  intro n k M _ S ι E _ _ _ B g C hC N c hc _hd he p
  let V := FundamentalData.sumBundle B
  letI := V.space.topology
  let W := AugmentedConnection.bundle V.space.bundle
  letI := W.line.space.topology
  letI := W.sum.space.topology
  obtain ⟨D, K, Ghat, hD, hK, hG, hmetric, hflat⟩ :=
    AugmentedFlat.exists_flat_augmentation g C hC N c hc he V W
  let R : Tensor W.sum.space.bundle :=
    ⟨fun _ => 0, by simp, fun _ _ _ => (0 : Section W.sum.space.bundle).property⟩
  have hR : Represents K R := by
    intro X Y s q
    change (0 : (TangentSpace S q × E q) × ℝ) =
      (P202.CurvatureEquationsData.bundleCurvature K X Y s).val q
    rw [hflat X Y s, section_zero_apply]
  have he₀ : Ghat.form p (0, 1) (0, 1) = 1 / c := by
    rw [hG]
    simp [one_div]
  obtain ⟨T₀, hT₀, ht₀⟩ := initial_isometry c (Ghat.form p) (Ghat.index p) (0, 1) he₀
  obtain ⟨O, hO, hpO, _, b, hb, hiso, hpar⟩ :=
    FlatFrame.metric_trivialization K R Set.univ p isOpen_univ (mem_univ p)
      ⟨hR, fun _ _ => rfl⟩ Ghat.form Ghat.smooth hmetric (ambient (n + k) c) T₀ hT₀
  let radial := AugmentedConnection.pairSection W (0 : Section V.space.bundle) 1
  have hradial (q : M) : radial.val q = (0, 1) := by
    change ((0 : Section V.space.bundle).val q, (1 : GlobalSmooth S).val q) = _
    rw [section_zero_apply]
    rfl
  let t := totalize (fun q : O => (b.basis q).equivFun (radial.val q.val) 0)
  have hnear : ∀ᶠ q in 𝓝 p, c < 0 → 0 < t q := by
    by_cases hn : c < 0
    · have hcont : ContinuousAt t p := (frame_coordinate_smooth b radial 0 p hpO).1
      have hpos : 0 < t p := by
        change 0 < totalize (fun q : O => (b.basis q).equivFun (radial.val q.val) 0) p
        rw [totalize_of_mem _ p hpO, hradial, hb]
        exact ht₀ hn
      have hp' : Set.Ioi (0 : ℝ) ∈ 𝓝 (t p) := Ioi_mem_nhds hpos
      exact (hcont.eventually hp').mono fun _ h _ => h
    · exact Eventually.of_forall fun _ hn' => (hn hn').elim
  obtain ⟨P, hP, hPo, hpP⟩ := eventually_nhds_iff.mp hnear
  let U := O ∩ P
  have hU : IsOpen U := hO.inter hPo
  have hpU : p ∈ U := ⟨hpO, hpP⟩
  have hUO : U ⊆ O := inter_subset_left
  let frame : LocalFrame W.sum.space.bundle U hU := restrictFrame b hUO
  let T := fun q : U => (frame.basis q).equivFun
  let f : U → Euclidean (n + k + 1) := fun q => T q (0, 1)
  let G := ambient (n + k) c
  have hT (q : U) (s t : (TangentSpace S q.val × E q.val) × ℝ) :
      G (T q s) (T q t) = pairingValue (sumPairingValue g N q.val) c s t := by
    calc
      _ = Ghat.form q.val s t := hiso ⟨q.val, hUO q.property⟩ s t
      _ = _ := congrArg (fun H => H q.val s t) hG
  have hproj (q : U) (s : TangentSpace S q.val × E q.val) (a : ℝ) :
      T q (s, a) - (c * G (f q) (T q (s, a))) • f q = T q (s, 0) := by
    have hf₀ : c * G (f q) (T q (s, a)) = a := by
      change c * G (T q (0, 1)) (T q (s, a)) = a
      simp [hT]
      field_simp
    rw [hf₀]
    change T q (s, a) - a • T q (0, 1) = T q (s, 0)
    rw [← map_smul, ← map_sub]
    congr 1
    simp
  have hcoord (s : Section W.sum.space.bundle) (q : U) (X : Field S) :
      flatDerivative (S := S) (fun z : U => T z (s.val z.val)) q (X.val q.val) =
        T q ((K.cov X s).val q.val) :=
    global_frame_derivative (hU := hU) hUO b K hpar s X q
  have hrad (q : U) (X : Field S) :
      flatDerivative (S := S) f q (X.val q.val) = T q ((X.val q.val, 0), 0) := by
    have hrad' : f = fun z : U => T z (radial.val z.val) := by
      funext z
      rw [hradial]
    rw [hrad', hcoord]
    have h := hK X 0 1 radial (fun _ => rfl) q.val
    rw [h]
    simp [section_zero_apply, thetaValue, map_zero]
  have differentiated (q : U) (X Y : Field S) (ξ : Section B) :
      flatDerivative (S := S) (fun z : U => T z ((Y.val z.val, ξ.val z.val), 0)) q
        (X.val q.val) =
      T q (((C.cov X Y).val q.val - shapeValue g N q.val (ξ.val q.val) (X.val q.val),
        (N.connection.cov X ξ).val q.val + N.form q.val (X.val q.val) (Y.val q.val)),
        -c * pairing g q.val (X.val q.val) (Y.val q.val)) := by
    let s := FundamentalData.pairSection V Y ξ
    let z := AugmentedConnection.pairSection W s 0
    have hz : (fun q : U => T q ((Y.val q.val, ξ.val q.val), 0)) =
        (fun q : U => T q (z.val q.val)) := rfl
    rw [hz, hcoord]
    rw [hK X s 0 z (fun _ => rfl), hD X Y ξ s (fun _ => rfl)]
    simp [s, FundamentalData.pairSection, thetaValue]
  have hprojected (q : U) (X Y : Field S) (ξ : Section B) :
      let z := flatDerivative (S := S)
        (fun z : U => T z ((Y.val z.val, ξ.val z.val), 0)) q (X.val q.val)
      z - (c * G (f q) z) • f q =
      T q (((C.cov X Y).val q.val - shapeValue g N q.val (ξ.val q.val) (X.val q.val),
        (N.connection.cov X ξ).val q.val + N.form q.val (X.val q.val) (Y.val q.val)), 0) := by
    dsimp only
    rw [differentiated]
    exact hproj q _ _
  refine ⟨U, hU, hpU, T, hT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Y ξ a i
    exact frame_coordinate_smooth frame
      (AugmentedConnection.pairSection W (FundamentalData.pairSection V Y ξ) a) i
  · intro q
    refine ⟨?_, ?_⟩
    · change G (T q (0, 1)) (T q (0, 1)) = _
      simp [hT, one_div]
    · intro hn
      have h := hP q.val q.property.2 hn
      change 0 < totalize (fun z : O => (b.basis z).equivFun (radial.val z.val) 0) q.val at h
      rw [totalize_of_mem _ q.val (hUO q.property), hradial] at h
      exact h
  · intro q x
    obtain ⟨X, hX⟩ := section_evaluation_surjective (tangentBundle S) q.val x
    rw [← hX]
    exact hrad q X
  · intro q
    ext z
    obtain ⟨⟨s, a⟩, rfl⟩ := (T q).surjective z
    change (∃ t, T q (t, 0) = T q (s, a)) ↔ G (T q (0, 1)) (T q (s, a)) = 0
    simp only [(T q).injective.eq_iff, Prod.mk.injEq, hT, augmentation_pairing_apply,
      map_zero, LinearMap.zero_apply, zero_add, one_mul, mul_eq_zero, inv_eq_zero, hc, false_or]
    constructor
    · rintro ⟨_, _, ha⟩
      exact ha.symm
    · rintro rfl
      exact ⟨s, rfl, rfl⟩
  · intro q x y
    change G (T q ((x, 0), 0)) (T q ((y, 0), 0)) = _
    rw [hT]
    simp
  · intro q ξ η
    change G (T q ((0, ξ), 0)) (T q ((0, η), 0)) = _
    rw [hT]
    simp
  · intro q
    ext z
    obtain ⟨⟨⟨y, η⟩, a⟩, rfl⟩ := (T q).surjective z
    change (∃ ξ, T q ((0, ξ), 0) = T q ((y, η), a)) ↔
      G (T q (0, 1)) (T q ((y, η), a)) = 0 ∧
        ∀ x, G (T q ((x, 0), 0)) (T q ((y, η), a)) = 0
    simp only [(T q).injective.eq_iff, Prod.mk.injEq, hT, augmentation_pairing_apply,
      sumPairing_apply, map_zero, LinearMap.zero_apply, zero_add, add_zero, one_mul,
      zero_mul, mul_zero, mul_eq_zero, inv_eq_zero, hc, false_or]
    constructor
    · rintro ⟨ξ, ⟨hy, hη⟩, ha⟩
      rw [← hy, ← ha]
      simp
    · rintro ⟨rfl, hy⟩
      have hy₀ : y = 0 := by
        by_contra hny
        exact (ne_of_gt (g.positive q.val y hny)) (hy y)
      subst y
      exact ⟨η, ⟨rfl, rfl⟩, rfl⟩
  · intro q X Y ξ
    refine ⟨hprojected q X Y ξ, ?_, ?_⟩
    · have h := hprojected q X Y (0 : Section B)
      simp only [section_zero_apply, map_zero, zero_add] at h
      dsimp only
      rw [h, LinearEquiv.symm_apply_apply]
    · have h := hprojected q X (0 : Field S) ξ
      simp only [section_zero_apply, map_zero, add_zero] at h
      dsimp only
      rw [h, LinearEquiv.symm_apply_apply]

private def splitCoordinates (d : ℕ) :
    Euclidean (d + 1) ≃ₗ[ℝ] P202.HyperboloidData.Ambient d where
  toFun x := (fun i => x i.succ, x 0)
  invFun x := Fin.cons x.2 x.1
  left_inv x := Fin.cons_self_tail x
  right_inv x := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem spherical_pairing {d : ℕ} {c : ℝ} (hc : 0 < c)
    (x y : Euclidean (d + 1)) :
    inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 y) = ambient d c x y := by
  rw [ambient_apply, PiLp.inner_apply]
  simp [not_lt_of_ge hc.le, mul_comm]

private theorem hyperbolic_pairing {d : ℕ} {c : ℝ} (hc : c < 0)
    (x y : Euclidean (d + 1)) :
    P202.HyperboloidData.lorentz (splitCoordinates d x) (splitCoordinates d y) =
      ambient d c x y := by
  rw [ambient_apply, Fin.sum_univ_succ]
  simp [splitCoordinates, P202.HyperboloidData.lorentz, P202.HyperboloidData.spatialDot,
    hc, sub_eq_add_neg, add_comm]

theorem literal_models : LiteralModels := by
  constructor
  · intro d c hc
    let L := (WithLp.linearEquiv 2 ℝ (Euclidean (d + 1))).symm
    refine ⟨L, spherical_pairing hc, fun x => ?_⟩
    change WithLp.toLp 2 x ∈ _ ↔ _
    rw [← spherical_pairing hc, ← Geo0702.Models.sphericalQuadric d c hc]
  · intro d c hc
    refine ⟨splitCoordinates d, hyperbolic_pairing hc, fun x => ?_⟩
    rw [Geo0702.Models.futureQuadric d c hc, hyperbolic_pairing hc]
    rfl

private theorem vector_to_euclidean_at {n d : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (A : EuclideanModel d)
    (F : M → E d) (p : M)
    (hF : VectorSmoothAt S.smoothStructure.val (fun q => WithLp.ofLp (F q)) p) :
    ManifoldSmoothAt S.smoothStructure.val A.manifold.smoothStructure.val F p := by
  have hd : euclideanChart d ∈ A.manifold.smoothStructure.val := by
    rw [A.standard]
    exact euclideanChart_mem d
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
    S.smoothStructure.property.1 A.manifold.smoothStructure.property.1 F p).mpr
  refine ⟨(PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).symm.continuous.continuousAt.comp
    hF.1, e, he, euclideanChart d, hd, hp, by simp, ?_⟩
  exact hF.2 e he hp

private theorem vector_to_euclidean_map {n d : ℕ} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n .euclidean M) (A : EuclideanModel d)
    (F : M → E d)
    (hF : ∀ p, VectorSmoothAt S.smoothStructure.val (fun q => WithLp.ofLp (F q)) p) :
    IsSmoothMap S A.manifold F :=
  fun p => vector_to_euclidean_at S A F p (hF p)

private theorem cross_scalar_chain {n d : ℕ} {M : Type u} {Q : Type}
    [TopologicalSpace M] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold d .euclidean Q}
    (f : M → Q) (hf : IsSmoothMap S T f) (r : Q → ℝ) (q : M)
    (v : TangentSpace S q) (hr : VectorSmoothAt T.smoothStructure.val r (f q))
    (hs : VectorSmoothAt S.smoothStructure.val (fun z => r (f z)) q) :
    scalarDerivative T r (f q) (tangentPush S T f hf q v) =
      scalarDerivative S (fun z => r (f z)) q v := by
  exact tangentPush_spec S T f hf q v _ _ r
    (scalarGerm_val hr).symm (scalarGerm_val hs).symm

open private sphereCoordinate sphereCoordinate_derivative from MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.QuadricDerivative

private theorem sphere_coordinates
    {n d : ℕ} {M : Type u} [TopologicalSpace M] (S : SmoothManifold n .euclidean M)
    {a : ℝ} (ha : 0 < a) {A : EuclideanModel (d + 1)} (B : SphericalModel d a A)
    (F : M → Euclidean (d + 1))
    (hF : ∀ (q : M), VectorSmoothAt S.smoothStructure.val F q)
    (hmem : ∀ q, WithLp.toLp 2 (F q) ∈ Metric.sphere (0 : E (d + 1)) a) :
    ∃ (f : M → Sphere d a) (hf : IsSmoothMap S B.manifold f),
      (∀ q, (f q).val = WithLp.toLp 2 (F q)) ∧
      ∀ q (v : TangentSpace S q) (i : Fin (d + 1)),
        sphericalDifferentialValue B (f q) (tangentPush S B.manifold f hf q v) i =
          scalarDerivative S (fun z => F z i) q v := by
  let f : M → Sphere d a := fun q => ⟨WithLp.toLp 2 (F q), hmem q⟩
  have hf : IsSmoothMap S B.manifold f := by
    apply SmoothManifolds.TransversePreimage.smooth_factor_of_immersion
      S B.manifold A.manifold Subtype.val B.inclusion.smooth
      (P202.Geometry.ModelPolarDomains.spherical_inclusion_immersion B) f
    · exact (continuous_iff_continuousAt.mpr fun q =>
        (PiLp.homeomorph 2 (fun _ : Fin (d + 1) => ℝ)).symm.continuous.continuousAt.comp
          (hF q).1).subtype_mk _
    · exact vector_to_euclidean_map S A _ hF
  refine ⟨f, hf, fun _ => rfl, ?_⟩
  intro q v i
  let r := sphereCoordinate B i
  have hr : VectorSmoothAt B.manifold.smoothStructure.val r.val (f q) :=
    (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff _ _).mp r.property (f q))
  have hs := (hF q).postcomp (ContinuousLinearMap.proj i).contDiff
  have h := cross_scalar_chain f hf r.val q v hr hs
  obtain ⟨Y, hY⟩ := P202.Geometry.ConnectionForms.section_evaluation_surjective
    (tangentBundle B.manifold) (f q) (tangentPush S B.manifold f hf q v)
  rw [← hY, P202.Geometry.ConnectionForms.scalarDerivative_global,
    sphereCoordinate_derivative B ha, hY] at h
  exact h

private theorem hyperboloid_coordinates
    {n d : ℕ} {M : Type u} [TopologicalSpace M] (S : SmoothManifold n .euclidean M)
    {a : ℝ} (B : HyperboloidModel d a)
    (F : M → Euclidean (d + 1))
    (hF : ∀ (q : M), VectorSmoothAt S.smoothStructure.val F q)
    (hmem : ∀ q, ((fun i : Fin d => F q i.succ), F q 0) ∈ P202.HyperboloidData.upperSheet d a) :
    ∃ (f : M → P202.HyperboloidData.Hyperboloid d a) (hf : IsSmoothMap S B.manifold f),
      (∀ q, (f q).val = ((fun i : Fin d => F q i.succ), F q 0)) ∧
      ∀ q (v : TangentSpace S q),
        hyperboloidDifferentialValue B.manifold (f q) (tangentPush S B.manifold f hf q v) =
          ((fun i : Fin d => scalarDerivative S (fun z => F z i.succ) q v),
            scalarDerivative S (fun z => F z 0) q v) := by
  let f : M → P202.HyperboloidData.Hyperboloid d a := fun q => ⟨_, hmem q⟩
  have hfi (q : M) (i : Fin (d + 1)) :
      VectorSmoothAt S.smoothStructure.val (fun z => F z i) q :=
    (hF q).postcomp (ContinuousLinearMap.proj i).contDiff
  have hsp (q : M) : VectorSmoothAt S.smoothStructure.val (fun z => fun i : Fin d => F z i.succ) q :=
    VectorSmoothAt.pi fun i => hfi q i.succ
  have hf : IsSmoothMap S B.manifold f := by
    obtain ⟨chart, hchart, hsource, _, hcoord⟩ := B.chart
    intro q
    obtain ⟨e, he, hqe⟩ := S.smoothStructure.property.1.1 q
    apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
      S.smoothStructure.property.1 B.manifold.smoothStructure.property.1 f q).mpr
    refine ⟨((continuous_iff_continuousAt.mpr fun z => (hsp z).1.prodMk (hfi z 0).1).subtype_mk hmem).continuousAt, e, he,
      chart, hchart, hqe, hsource ▸ mem_univ _, ?_⟩
    have heq : (fun z => (chart (f z)).val) = fun z => fun i : Fin d => F z i.succ := by
      funext z
      exact hcoord (f z)
    unfold SmoothManifolds.ChartContDiffAt SmoothManifolds.MapData.ChartContDiffAt
    rw [heq]
    exact (hsp q).2 e he hqe
  refine ⟨f, hf, fun _ => rfl, ?_⟩
  intro q v
  apply Prod.ext
  · funext i
    exact cross_scalar_chain f hf (fun z => z.val.1 i) q v
      ((B.inclusion_smooth (f q)).postcomp
        (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)).contDiff))
      (hfi q i.succ)
  · exact cross_scalar_chain f hf (fun z => z.val.2) q v
      ((B.inclusion_smooth (f q)).postcomp contDiff_snd)
      (hfi q 0)

private theorem open_coordinates
    {n d : ℕ} {M : Type u} [TopologicalSpace M] (S : SmoothManifold n .euclidean M)
    {U : Set M} (R : SmoothManifold n .euclidean U)
    (hi : IsSmoothMap R S Subtype.val)
    (F : U → Euclidean (d + 1))
    (hF : ∀ i, SmoothOnBase S (totalize (fun q : U => F q i)) U)
    (q : U) :
    VectorSmoothAt R.smoothStructure.val F q ∧
    ∀ (v : TangentSpace R q) (i : Fin (d + 1)),
      scalarDerivative R (fun z => F z i) q v =
        Specs.Geo0702.Immersion.QuadricDevelopment.flatDerivativeValue (S := S) F q
          (SmoothManifolds.differential R S Subtype.val hi q v) i := by
  let H : M → Euclidean (d + 1) := fun p i => totalize (fun z : U => F z i) p
  have hH : VectorSmoothAt S.smoothStructure.val H q.val :=
    VectorSmoothAt.pi fun i => hF i q.val q.property
  have hHi : (fun z : U => H z.val) = F := by
    funext z i
    exact totalize_of_mem (fun y : U => F y i) z.val z.property
  let A := euclideanModel (d + 1)
  have hg := vector_to_euclidean_at S A (fun p => WithLp.toLp 2 (H p)) q.val hH
  have hq := SmoothManifolds.manifoldContDiffAt_comp S.smoothStructure.property.1.1 (hi q) hg
  have he : VectorSmoothAt R.smoothStructure.val F q := by
    rw [← hHi]
    refine ⟨(hH.1.comp continuous_subtype_val.continuousAt), fun e he heq => ?_⟩
    exact hq.2 e he (euclideanChart (d + 1)) (euclideanChart_mem _) heq (by simp)
  refine ⟨he, fun v i => ?_⟩
  have hh := P202.Geometry.PullbackConnections.scalar_chain_local Subtype.val hi
    (fun p => H p i) q ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
      (hF i q.val q.property)) v
  change scalarDerivative R (fun z : U => H z.val i) q v = _ at hh
  rwa [show (fun z : U => H z.val i) = (fun z : U => F z i) by rw [← hHi]] at hh


theorem into_quadric : IntoQuadric.{u,v,w} := by
  intro n k M _ S ι E _ _ _ B g C hC N c hc hd he p
  obtain ⟨U, hU, hp, T, hdev⟩ := development g C hC N c hc hd he p
  obtain ⟨R, _, hR, hi⟩ := SmoothManifolds.exists_openSubset_smoothManifold S U hU
  let I := SmoothManifolds.differential R S Subtype.val hi
  have hI (q : U) : Function.Bijective (I q) := by
    obtain ⟨L, hL⟩ :=
      SmoothManifolds.OrientedTopDegreeResults.LocalTransport.open_inclusion_differential_equiv
        S U hU R hR hi q
    have hL' : I q = L.toLinearMap :=
      crossDifferential_unique R S Subtype.val hi q _ _
        (SmoothManifolds.differential_spec R S Subtype.val hi q) hL
    rw [hL']
    exact L.bijective
  have hdev' := hdev
  rcases hdev' with ⟨_, hs, hlevel, hdf, htan, hj, _, _, _⟩
  let F := fun q : U => T q (0, 1)
  let dF := fun (q : U) (v : TangentSpace R q) => T q ((I q v, 0), 0)
  have hFs (i : Fin (n + k + 1)) : SmoothOnBase S (totalize (fun q : U => F q i)) U := by
    have hOne (x : M) : (1 : GlobalSmooth S).val x = 1 := rfl
    simpa only [F, P202.Geometry.ConnectionForms.section_zero_apply, hOne, Prod.zero_eq_mk] using
      hs (0 : Field S) (0 : Section B) 1 i
  have hFsm (q : U) : VectorSmoothAt R.smoothStructure.val F q :=
    (open_coordinates S R hi F hFs q).1
  have hFd (q : U) (v : TangentSpace R q) (i : Fin (n + k + 1)) :
      scalarDerivative R (fun z => F z i) q v = dF q v i :=
    ((open_coordinates S R hi F hFs q).2 v i).trans (congrFun (hdf q (I q v)) i)
  have hdFinj (q : U) : Function.Injective (dF q) := by
    intro x y hxy
    exact (hI q).1 (congrArg (fun s : (TangentSpace S q.val × E q.val) × ℝ => s.1.1)
      ((T q).injective hxy))
  refine ⟨U, hU, hp, R, hi, T, hR, hdev, hI, ?_, ?_⟩
  · intro hcpos A Q
    have hmem (q : U) : WithLp.toLp 2 (F q) ∈ Metric.sphere (0 : P202.SpaceFormData.E (n + k + 1)) (radiusValue c) :=
      (Geo0702.Models.sphericalQuadric (n + k) c hcpos _).2
        ((spherical_pairing hcpos _ _).trans (hlevel q).1)
    obtain ⟨f, hf, hpos, hdiff⟩ := sphere_coordinates R
      (div_pos one_pos (Real.sqrt_pos.2 (abs_pos.2 hc))) Q F hFsm hmem
    let D := tangentPush R Q.manifold f hf
    have hD (q : U) (v : TangentSpace R q) :
        sphericalDifferentialValue Q (f q) (D q v) = WithLp.toLp 2 (dF q v) := by
      ext i
      exact (hdiff q v i).trans (hFd q v i)
    refine ⟨f, D, hf, tangentPush_spec R Q.manifold f hf, hpos, hD, ?_, ?_, ?_⟩
    · intro q v w hvw
      apply hdFinj q
      exact WithLp.toLp_injective 2 ((hD q v).symm.trans
        ((congrArg (sphericalDifferentialValue Q (f q)) hvw).trans (hD q w)))
    · intro q v w
      rw [(Geo0702.Models.sphericalDifferential_spec Q (f q)).2.2, hD, hD, spherical_pairing hcpos]
      exact hj q (I q v) (I q w)
    · intro q
      rw [(Geo0702.Models.sphericalDifferential_spec Q (f q)).2.1]
      ext z
      obtain ⟨x, rfl⟩ := (WithLp.linearEquiv 2 ℝ (Euclidean (n + k + 1))).symm.surjective z
      change inner ℝ (f q).val (WithLp.toLp 2 x) = 0 ↔
        ∃ y, WithLp.toLp 2 (T q (y, 0)) = WithLp.toLp 2 x
      rw [hpos, spherical_pairing hcpos]
      have h := Set.ext_iff.mp (htan q) x
      exact h.symm.trans (exists_congr fun _ => (WithLp.toLp_injective 2).eq_iff.symm)
  · intro hcneg Q
    have hmem (q : U) : splitCoordinates (n + k) (F q) ∈
        P202.HyperboloidData.upperSheet (n + k) (radiusValue c) := by
      rw [Geo0702.Models.futureQuadric (n + k) c hcneg, hyperbolic_pairing hcneg]
      exact ⟨(hlevel q).1, (hlevel q).2 hcneg⟩
    obtain ⟨f, hf, hpos, hdiff⟩ := hyperboloid_coordinates R Q F hFsm hmem
    let D := tangentPush R Q.manifold f hf
    have hD (q : U) (v : TangentSpace R q) :
        hyperboloidDifferentialValue Q.manifold (f q) (D q v) =
          splitCoordinates (n + k) (dF q v) := by
      rw [hdiff]
      exact Prod.ext (funext fun i => hFd q v i.succ) (hFd q v 0)
    refine ⟨f, D, hf, tangentPush_spec R Q.manifold f hf, hpos, hD, ?_, ?_, ?_⟩
    · intro q v w hvw
      apply hdFinj q
      exact (splitCoordinates (n + k)).injective ((hD q v).symm.trans
        ((congrArg (hyperboloidDifferentialValue Q.manifold (f q)) hvw).trans (hD q w)))
    · intro q v w
      change P202.MetricData.pairing Q.metric (f q) (D q v) (D q w) = _
      rw [Q.induced]
      change P202.HyperboloidData.lorentz (hyperboloidDifferentialValue Q.manifold (f q) (D q v))
        (hyperboloidDifferentialValue Q.manifold (f q) (D q w)) = _
      rw [hD, hD, hyperbolic_pairing hcneg]
      exact hj q (I q v) (I q w)
    · intro q
      rw [(Q.tangent (f q)).2]
      ext z
      obtain ⟨x, rfl⟩ := (splitCoordinates (n + k)).surjective z
      change P202.HyperboloidData.lorentz (f q).val (splitCoordinates (n + k) x) = 0 ↔
        ∃ y, splitCoordinates (n + k) (T q (y, 0)) = splitCoordinates (n + k) x
      have hpos' : (f q).val = splitCoordinates (n + k) (F q) := hpos q
      rw [hpos', hyperbolic_pairing hcneg]
      have h := Set.ext_iff.mp (htan q) x
      exact h.symm.trans (exists_congr fun _ => (splitCoordinates (n + k)).injective.eq_iff.symm)

end Geo0702.Immersion.QuadricDevelopment
