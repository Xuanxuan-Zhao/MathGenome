import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.BundleCurvature
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.BundleCalculus
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GaussCodazziRicci

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace Geo0702.BundleCurvature

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.FrameData SmoothManifolds.SectionExtensionData
  P202.ConnectionData P202.MetricData P202.TorsionMetricData
open P202.Geometry
open ConnectionForms (section_evaluation_surjective section_add_apply section_smul_apply
  mulSection_apply section_ext)
open GaussCodazziRicci (bundleCurvature_apply bundleCurvature_add bundleCurvature_smul
  bundleCurvature_mul bundleCurvature_locality)
open Specs.Geo0702.Core.BundleCurvature
open Filter
open scoped Topology

universe u v w
variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

private abbrev Rsec := @BundleData.bundleCurvature

private theorem rsec_swap (C : Connection B) (X Y : Field S) (s : Section B) :
    Rsec C X Y s = (-1 : ℝ) • Rsec C Y X s := by
  apply section_ext
  intro p
  simp only [bundleCurvature_apply, section_smul_apply]
  rw [TorsionAndMetric.bracket_skew X Y, map_smul, LinearMap.smul_apply,
    section_smul_apply]
  module

private theorem rsec_mul_right (C : Connection B) (f : GlobalSmooth S)
    (X Y : Field S) (s : Section B) :
    Rsec C X (mulSection f Y) s = mulSection f (Rsec C X Y s) := by
  apply section_ext
  intro p
  simp only [bundleCurvature_apply, TorsionAndMetric.bracket_mul_right, C.linear_field,
    C.leibniz, map_add, LinearMap.add_apply, section_add_apply, mulSection_apply]
  module

private theorem rsec_mul_left (C : Connection B) (f : GlobalSmooth S)
    (X Y : Field S) (s : Section B) :
    Rsec C (mulSection f X) Y s = mulSection f (Rsec C X Y s) := by
  rw [rsec_swap C (mulSection f X) Y, rsec_mul_right, rsec_swap C X Y]
  apply section_ext
  intro p
  simp only [section_smul_apply, mulSection_apply]
  exact smul_comm _ _ _

private def rsecLinear (C : Connection B) :
    Field S →ₗ[ℝ] Field S →ₗ[ℝ] Section B →ₗ[ℝ] Section B where
  toFun X := {
    toFun Y := {
      toFun := Rsec C X Y
      map_add' := bundleCurvature_add B C X Y
      map_smul' := bundleCurvature_smul B C X Y }
    map_add' := by
      intro Y Z
      apply LinearMap.ext
      intro s
      apply section_ext
      intro p
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, bundleCurvature_apply,
        TorsionAndMetric.bracket_add_right, map_add, section_add_apply]
      abel
    map_smul' := by
      intro c Y
      apply LinearMap.ext
      intro s
      apply section_ext
      intro p
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, bundleCurvature_apply,
        TorsionAndMetric.bracket_smul_right, map_smul, section_smul_apply, RingHom.id_apply]
      module }
  map_add' := by
    intro X Z
    apply LinearMap.ext
    intro Y
    apply LinearMap.ext
    intro s
    apply section_ext
    intro p
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, bundleCurvature_apply,
      TorsionAndMetric.bracket_add_left, map_add, section_add_apply]
    abel
  map_smul' := by
    intro c X
    apply LinearMap.ext
    intro Y
    apply LinearMap.ext
    intro s
    apply section_ext
    intro p
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, bundleCurvature_apply,
      TorsionAndMetric.bracket_smul_left, map_smul, section_smul_apply, RingHom.id_apply]
    module

private theorem rsec_eq_left (C : Connection B) (X X' Y : Field S) (s : Section B)
    (p : M) (h : X.val p = X'.val p) : (Rsec C X Y s).val p = (Rsec C X' Y s).val p := by
  let H : Field S →ₗ[ℝ] E p :=
    (InducedConnections.sectionEvaluation B p).comp
      ((LinearMap.applyₗ s).comp ((LinearMap.applyₗ Y).comp (rsecLinear C)))
  apply CurvatureAlgebra.tensorOperator_congr p H _ X X' h
  intro f Z
  change (Rsec C (mulSection f Z) Y s).val p = f.val p • (Rsec C Z Y s).val p
  rw [rsec_mul_left, mulSection_apply]

private theorem rsec_eq_right (C : Connection B) (X Y Y' : Field S) (s : Section B)
    (p : M) (h : Y.val p = Y'.val p) : (Rsec C X Y s).val p = (Rsec C X Y' s).val p := by
  simpa only [rsec_swap C X Y s, rsec_swap C X Y' s, section_smul_apply] using
    congrArg (fun z : E p => (-1 : ℝ) • z) (rsec_eq_left C Y Y' X s p h)

private theorem rsec_eq_section (C : Connection B) (X Y : Field S) (s t : Section B)
    (p : M) (h : s.val p = t.val p) : (Rsec C X Y s).val p = (Rsec C X Y t).val p := by
  let H := (InducedConnections.sectionEvaluation B p).comp (rsecLinear C X Y)
  have hz (z : Section B) (hzp : z.val p = 0) : H z = 0 := by
    obtain ⟨f, e, he, hf⟩ := ConnectionForms.section_zero_decomposition B z p hzp
    change (Rsec C X Y z).val p = 0
    rw [bundleCurvature_locality B C X Y z _ p he]
    change H (∑ j, mulSection (f j) (e j)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    change (Rsec C X Y (mulSection (f j) (e j))).val p = 0
    rw [Rsec, BundleData.bundleCurvature, bundleCurvature_mul, mulSection_apply, hf, zero_smul]
  change H s = H t
  apply eq_of_sub_eq_zero
  rw [← map_sub]
  exact hz (s - t) (sub_eq_zero.mpr h)

private theorem sectionLift_exists (p : M) :
    ∃ L : E p →ₗ[ℝ] Section B,
      (InducedConnections.sectionEvaluation B p).comp L = LinearMap.id :=
  (InducedConnections.sectionEvaluation B p).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (section_evaluation_surjective B p))

private def sectionLift (p : M) : E p →ₗ[ℝ] Section B :=
  (sectionLift_exists (B := B) p).choose

private theorem sectionLift_value (p : M) (z : E p) :
    (sectionLift (B := B) p z).val p = z :=
  LinearMap.congr_fun (sectionLift_exists (B := B) p).choose_spec z

private def fiber (C : Connection B) (p : M) :
    TangentSpace S p →ₗ[ℝ] TangentSpace S p →ₗ[ℝ] E p →ₗ[ℝ] E p where
  toFun x := {
    toFun y := (InducedConnections.sectionEvaluation B p).comp
      ((rsecLinear C (sectionLift (B := tangentBundle S) p x)
        (sectionLift (B := tangentBundle S) p y)).comp (sectionLift (B := B) p))
    map_add' := by
      intro y z
      apply LinearMap.ext
      intro t
      simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply]
    map_smul' := by
      intro c y
      apply LinearMap.ext
      intro t
      simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply, RingHom.id_apply] }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    apply LinearMap.ext
    intro t
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply, LinearMap.comp_apply]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro t
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
      LinearMap.comp_apply, RingHom.id_apply]

private theorem fiber_apply (C : Connection B) (X Y : Field S) (s : Section B) (p : M) :
    fiber C p (X.val p) (Y.val p) (s.val p) = (Rsec C X Y s).val p := by
  change (Rsec C (sectionLift (B := tangentBundle S) p (X.val p))
    (sectionLift (B := tangentBundle S) p (Y.val p)) (sectionLift (B := B) p (s.val p))).val p = _
  rw [rsec_eq_left C _ X _ _ p (sectionLift_value p _),
    rsec_eq_right C X _ Y _ p (sectionLift_value p _),
    rsec_eq_section C X Y _ s p (sectionLift_value p _)]

private theorem fiber_test_ext {P Q :
    (p : M) → TangentSpace S p →ₗ[ℝ] TangentSpace S p →ₗ[ℝ] E p →ₗ[ℝ] E p}
    (h : ∀ (X Y : Field S) (s : Section B) (p : M),
      P p (X.val p) (Y.val p) (s.val p) = Q p (X.val p) (Y.val p) (s.val p)) : P = Q := by
  funext p
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro s
  obtain ⟨X, rfl⟩ := section_evaluation_surjective (tangentBundle S) p x
  obtain ⟨Y, rfl⟩ := section_evaluation_surjective (tangentBundle S) p y
  obtain ⟨t, rfl⟩ := section_evaluation_surjective B p s
  exact h X Y t p

theorem tensor_exists_unique : tensor_exists_uniqueType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B C
  let R : Tensor B := {
    val := fiber C
    alternating := by
      intro p x t
      obtain ⟨X, rfl⟩ := section_evaluation_surjective (tangentBundle S) p x
      obtain ⟨s, rfl⟩ := section_evaluation_surjective B p t
      rw [fiber_apply]
      have h := congrArg (fun z : Section B => z.val p) (rsec_swap C X X s)
      rw [section_smul_apply, neg_one_smul] at h
      have hsum : (2 : ℝ) • (Rsec C X X s).val p = 0 := by
        rw [two_smul, ← eq_neg_iff_add_eq_zero]
        exact h
      exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)
    smooth := by
      intro X Y s
      have hs : SmoothSection B (Rsec C X Y s).val := (Rsec C X Y s).property
      simpa only [fiber_apply] using hs }
  refine ⟨R, fiber_apply C, ?_⟩
  intro T hT
  have hval : T.val = R.val := fiber_test_ext (B := B) (fun X Y s p =>
    (hT X Y s p).trans (fiber_apply C X Y s p).symm)
  suffices ∀ (T R : Tensor B), T.val = R.val → T = R from this T R hval
  intro T R h
  cases T
  cases R
  cases h
  rfl

theorem tangent_represents : tangent_representsType.{u} := by
  intro n a M _ S C R T hR
  constructor
  · intro hT
    apply fiber_test_ext (B := tangentBundle S)
    intro X Y Z p
    rw [hT X Y Z p, hR X Y Z p, BundleData.bundleCurvature,
      GaussCodazziRicci.bundleCurvature_tangent]
  · intro h X Y Z p
    rw [h, hR X Y Z p, BundleData.bundleCurvature, GaussCodazziRicci.bundleCurvature_tangent]

private theorem frame_cov_global (C : Connection B) {U : Set M} {hU : IsOpen U}
    (b : LocalFrame B U hU) (s : Section B) (p : U) (X : Field S) (i : Fin r) :
    (b.basis p).equivFun ((C.cov X s).val p.val) i =
      scalarDerivative S (totalize (fun q : U => (b.basis q).equivFun (s.val q.val) i))
        p.val (X.val p.val) +
      ∑ l, connectionForm C b p i l (X.val p.val) *
        (b.basis p).equivFun (s.val p.val) l := by
  let t := restrictGlobalSection s U hU
  have he : ∀ᶠ q in 𝓝 p.val, s.val q = SmoothManifolds.SectionExtension.totalSection (E := E) (V := U) t.val q := by
    filter_upwards [hU.mem_nhds p.property] with q hq
    exact (SmoothManifolds.SectionExtension.totalSection_of_mem t.val q hq).symm
  have hd := ConnectionForms.pointDerivative_congr B C s.val _ p.val
    ⟨s, Eventually.of_forall (fun _ => rfl)⟩ he
  have hh := Geo0702.BundleCalculus.local_frame_formula B C b t p (X.val p.val) i
  change (b.basis p).equivFun (ConnectionForms.pointDerivative C
    (SmoothManifolds.SectionExtension.totalSection (E := E) (V := U) t.val)
    p.val (X.val p.val)) i = _ at hh
  rw [← hd, ConnectionForms.pointDerivative_global] at hh
  exact hh

private theorem connectionForm_of_frame_germ (C : Connection B)
    {U : Set M} {hU : IsOpen U} (b : LocalFrame B U hU)
    (s : Section B) (p : U) (j : Fin r)
    (hs : ∀ᶠ q in 𝓝 p.val, s.val q = SmoothManifolds.SectionExtension.totalSection (E := E) (V := U) (b.section_ j) q)
    (X : Field S) (i : Fin r) :
    connectionForm C b p i j (X.val p.val) =
      (b.basis p).equivFun ((C.cov X s).val p.val) i := by
  have hd := ConnectionForms.pointDerivative_congr B C s.val _ p.val
    ⟨s, Eventually.of_forall (fun _ => rfl)⟩ hs
  change (b.basis p).equivFun
    (ConnectionForms.pointDerivative C (SmoothManifolds.SectionExtension.totalSection (E := E) (V := U) (b.section_ j))
      p.val (X.val p.val)) i = _
  rw [← hd, ConnectionForms.pointDerivative_global]

private theorem scalarDerivative_of_coefficients
    {U : Set M} {hU : IsOpen U} (b : LocalFrame B U hU)
    (s : Section B) (p : U) (i : Fin r) (f : M → ℝ)
    (h : (totalize (fun q : U => (b.basis q).equivFun (s.val q.val) i)) =ᶠ[𝓝 p.val] f)
    (x : TangentSpace S p.val) :
    scalarDerivative S (totalize (fun q : U => (b.basis q).equivFun (s.val q.val) i))
      p.val x = scalarDerivative S f p.val x := by
  have hs := (SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞)
    S.smoothStructure.val B.totalManifold.smoothStructure.val
    (fun p => (⟨p, s.val p⟩ : Bundle.TotalSpace (Euclidean r) E)) U hU).mp
      (fun q _ => s.property q)
  obtain ⟨g, hg⟩ := ConnectionForms.local_coefficients_representative B b
    (fun q => s.val q.val) hs p
  exact (ConnectionForms.scalarDerivative_representative _ (g i) p.val (hg i) x).trans
    (ConnectionForms.scalarDerivative_representative f (g i) p.val ((hg i).trans h) x).symm

theorem frame_formula : frame_formulaType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B C R hR U hU b X Y p i j
  dsimp only
  obtain ⟨e, he⟩ := ConnectionForms.local_frame_representative B b p
  have hej : ∀ᶠ q in 𝓝 p.val, (e j).val q =
      SmoothManifolds.SectionExtension.totalSection (E := E) (V := U) (b.section_ j) q := he j
  have hep : (e j).val p.val = b.basis p j := by
    simpa only [SmoothManifolds.SectionExtension.totalSection_of_mem _ _ p.property, b.basis_eq]
      using hej.self_of_nhds
  have ha (Z : Field S) (k : Fin r) :
      connectionForm C b p k j (Z.val p.val) =
        (b.basis p).equivFun ((C.cov Z (e j)).val p.val) k :=
    connectionForm_of_frame_germ C b (e j) p j hej Z k
  have hnear (Z : Field S) :
      totalize (fun q : U => (b.basis q).equivFun ((C.cov Z (e j)).val q.val) i)
        =ᶠ[𝓝 p.val] totalize (fun q : U => connectionForm C b q i j (Z.val q.val)) := by
    filter_upwards [hU.mem_nhds p.property, hej.eventually_nhds] with q hq hEq
    simp only [totalize_of_mem _ q hq]
    exact (connectionForm_of_frame_germ C b (e j) ⟨q, hq⟩ j hEq Z i).symm
  rw [← hep, hR X Y (e j) p.val, BundleData.bundleCurvature, bundleCurvature_apply]
  simp only [map_sub, Pi.sub_apply]
  rw [frame_cov_global C b (C.cov Y (e j)) p X i,
    frame_cov_global C b (C.cov X (e j)) p Y i,
    scalarDerivative_of_coefficients b _ p i _ (hnear Y),
    scalarDerivative_of_coefficients b _ p i _ (hnear X)]
  simp_rw [← ha, Finset.sum_sub_distrib]
  ring

theorem complex_linear : complex_linearType.{u,v,w} := by
  intro n k a M _ S ι E _ _ _ B J C R hR hC
  refine ⟨?_, frame_formula C R hR⟩
  intro p x y z
  obtain ⟨X, rfl⟩ := section_evaluation_surjective (tangentBundle S) p x
  obtain ⟨Y, rfl⟩ := section_evaluation_surjective (tangentBundle S) p y
  obtain ⟨s, rfl⟩ := section_evaluation_surjective B p z
  change R.val p (X.val p) (Y.val p) ((J.mulISection s).val p) = _
  rw [hR, hR, BundleData.bundleCurvature, bundleCurvature_apply, bundleCurvature_apply]
  unfold BundleData.IsComplexConnection at hC
  simp only [hC]
  change J.mulI p ((C.cov X (C.cov Y s)).val p) -
    J.mulI p ((C.cov Y (C.cov X s)).val p) -
    J.mulI p ((C.cov (bracket X Y) s).val p) = _
  simp only [map_sub]

theorem skew_adjoint : skew_adjointType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B C R hR g hg hC p x y z w
  obtain ⟨X, rfl⟩ := section_evaluation_surjective (tangentBundle S) p x
  obtain ⟨Y, rfl⟩ := section_evaluation_surjective (tangentBundle S) p y
  obtain ⟨s, rfl⟩ := section_evaluation_surjective B p z
  obtain ⟨t, rfl⟩ := section_evaluation_surjective B p w
  let G (s t : Section B) : GlobalSmooth S := ⟨fun q => g q (s.val q) (t.val q), hg s t⟩
  have hact (Z : Field S) (s t : Section B) :
      act S Z (G s t) = G (C.cov Z s) t + G s (C.cov Z t) := by
    apply Subtype.ext
    funext q
    exact (ConnectionForms.scalarDerivative_global (G s t) Z q).symm.trans (hC Z s t q)
  have hb := TorsionAndMetric.bracket_act X Y (G s t) p
  rw [ConnectionForms.scalarDerivative_global, hact (bracket X Y),
    hact Y s t, hact X s t, map_add, map_add] at hb
  simp only [hact, Subalgebra.coe_add, Pi.add_apply] at hb
  rw [hR X Y s p, hR X Y t p]
  simp only [BundleData.bundleCurvature, bundleCurvature_apply, map_sub, LinearMap.sub_apply]
  change _ = 0
  change g p ((C.cov (bracket X Y) s).val p) (t.val p) +
    g p (s.val p) ((C.cov (bracket X Y) t).val p) = _ at hb
  simp only [G] at hb
  linarith only [hb]

/-- Smooth matrix coefficients of a fiberwise pairing give smooth evaluations
on sections, also for indefinite and degenerate pairings. -/
theorem pairing_smooth_of_coordinates (g : (p : M) → LinearMap.BilinForm ℝ (E p))
    (hg : ∀ (i : ι) (j l : Fin r), SmoothOnBase S
      (fun p => g p ((B.trivialization i).symm p (Pi.single j 1))
        ((B.trivialization i).symm p (Pi.single l 1))) (B.baseSet i))
    (s t : Section B) :
    (fun p => g p (s.val p) (t.val p)) ∈ SmoothManifolds.globalSmoothAlgebra S := by
  apply (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr
  intro p
  apply (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
  obtain ⟨i, hi⟩ := B.covers p
  let cs : M → Euclidean r := fun q => ((B.trivialization i) ⟨q, s.val q⟩).2
  let ct : M → Euclidean r := fun q => ((B.trivialization i) ⟨q, t.val q⟩).2
  have hs := SmoothManifolds.SectionExtension.coordinates_smoothAt B i hi (s.property p)
  have ht := SmoothManifolds.SectionExtension.coordinates_smoothAt B i hi (t.property p)
  let gram (j l : Fin r) (q : M) :=
    g q ((B.trivialization i).symm q (Pi.single j 1))
      ((B.trivialization i).symm q (Pi.single l 1))
  have hsum : VectorSmoothAt S.smoothStructure.val
      (fun q => ∑ j : Fin r, ∑ l : Fin r, cs q j * (ct q l * gram j l q)) p := by
    apply VectorSmoothAt.sum
    intro j
    apply VectorSmoothAt.sum
    intro l
    exact ((hs.postcomp (ContinuousLinearMap.proj j).contDiff).prod
      (((ht.postcomp (ContinuousLinearMap.proj l).contDiff).prod
        (hg i j l p hi)).postcomp (contDiff_fst.mul contDiff_snd))).postcomp
          (contDiff_fst.mul contDiff_snd)
  apply hsum.congr
  have ho : IsOpen (B.baseSet i) := B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
  filter_upwards [ho.mem_nhds hi] with q hq
  exact (SmoothMetrics.bilinear_coordinates (B.fiberCoordinates i q hq)
    (g q) (s.val q) (t.val q)).symm

theorem hermitian_skew_adjoint : hermitian_skew_adjointType.{u,v,w} := by
  intro n k a M _ S ι E _ _ _ B J C R hR g hC p x y s t
  let gr (q : M) := (g.form q).compr₂ Complex.reLm
  let gi (q : M) := (g.form q).compr₂ Complex.imLm
  have hgr (s t : Section B) :
      (fun q => gr q (s.val q) (t.val q)) ∈ SmoothManifolds.globalSmoothAlgebra S := by
    apply pairing_smooth_of_coordinates (B := B)
    intro i j l q hq
    exact VectorSmoothAt.postcomp (g.smooth i j l q hq) Complex.reCLM.contDiff
  have hgi (s t : Section B) :
      (fun q => gi q (s.val q) (t.val q)) ∈ SmoothManifolds.globalSmoothAlgebra S := by
    apply pairing_smooth_of_coordinates (B := B)
    intro i j l q hq
    exact VectorSmoothAt.postcomp (g.smooth i j l q hq) Complex.imCLM.contDiff
  have hcr : BundleData.IsMetricCompatible C gr := by
    intro X u v q
    exact (hC.2 X u v q).1
  have hci : BundleData.IsMetricCompatible C gi := by
    intro X u v q
    exact (hC.2 X u v q).2
  apply Complex.ext
  · exact skew_adjoint C R hR gr hgr hcr p x y s t
  · exact skew_adjoint C R hR gi hgi hci p x y s t

end Geo0702.BundleCurvature
