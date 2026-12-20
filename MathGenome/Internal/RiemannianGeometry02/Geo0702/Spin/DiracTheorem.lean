import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.MetricSplittings
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.OrientedTopDegree
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LeviCivita
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.DiracTheorem
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Dirac
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Current
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TestSections
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Divergence
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace Geo0702.Spin.DiracTheorem

open Set Bundle MeasureTheory Filter
open scoped Topology
open SmoothManifolds (ModelKind manifoldInterior isOpen_manifoldInterior)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.SectionExtension
open SmoothManifolds.BoundaryData (intrinsicBoundary)
open SmoothManifolds.MapData SmoothManifolds.FrameData
open P202.MetricData (RiemannianMetric)
open P202.ConnectionData P202.LeviCivitaData P202.ScalarData
open P202.Geometry.ConnectionForms
  (pointDerivative_congr pointDerivative_global section_evaluation_surjective)
open Geo0702.BundleData Geo0702.FrameData Geo0702.CliffordSpec Geo0702.SpinStructureData
open Geo0702.Spin.SpinorBundleSpec
open Specs.Geo0702.Core.Principal Specs.Geo0702.Core.AssociatedBundle
open Specs.Geo0702.Spin.Dirac Specs.Geo0702.Spin.Current Specs.Geo0702.Spin.DiracTheorem

open private makeOperator chosenBasis from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Dirac
open private continuousAt_form from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.TestSections
open private markedFrame_isometry from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Spinors

universe u v w

variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean (k + k)) E)]
  {B : SmoothVectorBundle S (k + k) ι E} {J : ComplexStructure B}

private def closedSupport {U : Set M} {hU : IsOpen U}
    (s : LocalSection B U hU) : Set M := sectionSupport (totalSection s.val)

private theorem derivative_eq_zero_off_support {k' : ℕ}
    {E' : M → Type w} [∀ p, AddCommGroup (E' p)] [∀ p, Module ℝ (E' p)]
    [TopologicalSpace (TotalSpace (Euclidean k') E')]
    {B' : SmoothVectorBundle S k' ι E'}
    (C : Connection B') {s : ∀ p, E' p} {x : M}
    (hx : x ∉ sectionSupport s) : pointDerivative C s x = 0 := by
  have he : ∀ᶠ q in 𝓝 x, (0 : Section B').val q = s q := by
    filter_upwards [isClosed_closure.compl_mem_nhds hx] with q hq
    exact (not_ne_iff.mp fun hn => hq (subset_closure hn)).symm
  refine (pointDerivative_congr B' C (0 : Section B').val s x
    ⟨0, Eventually.of_forall (fun _ => rfl)⟩ he).symm.trans ?_
  apply LinearMap.ext
  intro v
  obtain ⟨X, hX⟩ := section_evaluation_surjective (tangentBundle S) x v
  rw [← hX, pointDerivative_global B' C, map_zero, LinearMap.zero_apply]
  rfl

private theorem support_localOperator (g : RiemannianMetric S) (CS : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (D : DiracOperator g J CS cl) {U : Set M} {hU : IsOpen U} (s : LocalSection B U hU) :
    closedSupport (D.localOperator U hU s) ⊆ closedSupport s := by
  classical
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hn
  by_cases hxU : x ∈ U
  · apply hx
    rw [totalSection_of_mem _ _ hxU, D.local_formula U hU s ⟨x, hxU⟩
      (chosenBasis g x).val (chosenBasis g x).property]
    simp [frameExpression, derivative_eq_zero_off_support CS hn]
  · exact hx (by simp [totalSection, hxU])

private theorem relativeSupport_eq {U : Set M} {hU : IsOpen U}
    (s : LocalSection B U hU) :
    sectionSupport s.val = Subtype.val ⁻¹' closedSupport s := by
  classical
  unfold sectionSupport closedSupport
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  congr 2
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa only [mem_ofPred_eq, totalSection_of_mem _ _ q.property] using hq
  · intro hp
    by_cases h : p ∈ U
    · exact ⟨⟨p, h⟩, by simpa only [mem_ofPred_eq, totalSection_of_mem _ _ h] using hp, rfl⟩
    · exact False.elim (hp (by simp [totalSection, h]))

private theorem pairing_support_subset (H : HermitianMetric J)
    {U : Set M} {hU : IsOpen U} (s t : LocalSection B U hU) {K : Set M}
    (hK : IsClosed K) (hst : Subtype.val '' (sectionSupport s.val ∩ sectionSupport t.val) ⊆ K) :
    tsupport (pairing H s t) ⊆ K := by
  classical
  apply closure_minimal _ hK
  intro x hx
  by_cases h : x ∈ U
  · apply hst
    refine ⟨⟨x, h⟩, ⟨subset_closure ?_, subset_closure ?_⟩, rfl⟩
    · intro hz
      exact hx (by simp [pairing, h, show s.val ⟨x, h⟩ = 0 from hz])
    · intro hz
      exact hx (by simp [pairing, h, show t.val ⟨x, h⟩ = 0 from hz])
  · exact False.elim (hx (by simp [pairing, h]))

private theorem pairing_integrable (g : RiemannianMetric S) (H : HermitianMetric J)
    {U : Set M} {hU : IsOpen U} (s t : LocalSection B U hU) {K : Set M}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hst : Subtype.val '' (sectionSupport s.val ∩ sectionSupport t.val) ⊆ K) :
    letI : MeasurableSpace M := borel M
    Integrable (pairing H s t) (Geo0702.Volume.measure g) := by
  classical
  letI : T2Space M := S.topologicalManifold.hausdorff
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  letI : IsFiniteMeasureOnCompacts (Geo0702.Volume.measure g) :=
    ⟨fun T hT => (Geo0702.Volume.measure_regular g).2.1 T hT⟩
  have hsupport := pairing_support_subset H s t hK.isClosed hst
  have hc : Continuous (pairing H s t) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ U
    · apply (continuousAt_form H
        (totalSection_smooth B hU s.val s.property x hx)
        (totalSection_smooth B hU t.val t.property x hx)).congr
      filter_upwards [hU.mem_nhds hx] with q hq
      simp [pairing, hq, totalSection_of_mem]
    · apply (show ContinuousAt (fun _ : M => (0 : ℂ)) x from continuousAt_const).congr
      filter_upwards [isClosed_closure.compl_mem_nhds
        (show x ∉ tsupport (pairing H s t) from fun h => hx (hKU (hsupport h)))] with q hq
      exact (Function.notMem_support.mp fun h => hq (subset_closure h)).symm
  exact hc.integrable_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure hsupport)

private theorem local_commutator (g : RiemannianMetric S) (CS : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (D : DiracOperator g J CS cl)
    (U : Set M) (hU : IsOpen U) (s t : LocalSection B U hU)
    (f : M → ℝ) (x : U)
    (hf : VectorSmoothAt S.smoothStructure.val f x.val)
    (ht : ∀ y : U, t.val y = f y.val • s.val y) :
    (D.localOperator U hU t).val x - f x.val • (D.localOperator U hU s).val x =
      D.symbol x.val (scalarDerivative S f x.val) (s.val x) := by
  obtain ⟨F, hF, hFf⟩ := SmoothManifolds.exists_global_representative S x.val f
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr hf)
  let F₀ : GlobalSmooth S := ⟨F, (SmoothManifolds.mem_globalSmoothAlgebra_iff S F).mpr hF⟩
  obtain ⟨s₀, hs₀⟩ := P202.Geometry.ConnectionForms.exists_section_representative B U hU
    (totalSection s.val) (totalSection_smooth B hU s.val s.property) x.val x.property
  have hloc {z : LocalSection B U hU} {z₀ : Section B}
      (hz : ∀ᶠ y in 𝓝 x.val, z₀.val y = totalSection z.val y) :
      (D.localOperator U hU z).val x = (D.operator z₀).val x.val := by
    let ⟨b, hb⟩ := chosenBasis g x.val
    have he : pointDerivative CS z₀.val x.val = pointDerivative CS (totalSection z.val) x.val :=
      pointDerivative_congr B CS z₀.val _ x.val ⟨z₀, Eventually.of_forall (fun _ => rfl)⟩ hz
    rw [D.local_formula U hU z x b hb, D.in_frame z₀ x.val b hb]
    unfold frameExpression
    rw [he]
  have ht₀ : ∀ᶠ y in 𝓝 x.val, (mulSection F₀ s₀).val y = totalSection t.val y := by
    filter_upwards [hU.mem_nhds x.property, hs₀, hFf] with y hy hsy hfy
    change F y • s₀.val y = totalSection t.val y
    rw [hfy, hsy, totalSection_of_mem _ _ hy, totalSection_of_mem _ _ hy, ht]
  have hsx : s₀.val x.val = s.val x := by
    simpa only [totalSection_of_mem _ _ x.property] using hs₀.self_of_nhds
  have hfx : F₀.val x.val = f x.val := hFf.self_of_nhds
  have hd : scalarDerivative S F₀.val x.val = scalarDerivative S f x.val := by
    exact LinearMap.ext fun v =>
      (P202.Geometry.ScalarCalculus.scalarDerivative_congr hf hFf.symm v).symm
  rw [hloc ht₀, hloc hs₀]
  simpa only [hfx, hd, hsx] using D.commutator F₀ s₀ x.val

private theorem current (g : RiemannianMetric S) (H : HermitianMetric J)
    (C : Connection (tangentBundle S)) (CS : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (hC : IsLeviCivita g C) (hCS : IsHermitianConnection J H CS)
    (hc : CliffordCompatible C CS cl)
    (hskew : ∀ x v s t, H.form x (cl x v s) t = -H.form x s (cl x v t))
    (D : DiracOperator g J CS cl) :
    ∀ (U : Set M) (hU : IsOpen U) (s t : LocalSection B U hU),
    ∃ R I : LocalSection (tangentBundle S) U hU,
      (∀ (x : U) (v : TangentSpace S x.val),
        (⟨g.form x.val (R.val x) v, g.form x.val (I.val x) v⟩ : ℂ) =
          H.form x.val (cl x.val v (s.val x)) (t.val x)) ∧
      sectionSupport R.val ∪ sectionSupport I.val ⊆
        sectionSupport s.val ∩ sectionSupport t.val ∧
      ∀ x : U, complexDivergence C R I x =
        H.form x.val ((D.localOperator U hU s).val x) (t.val x) -
        H.form x.val (s.val x) ((D.localOperator U hU t).val x) := by
  intro U hU s t
  obtain ⟨R, I, hpair, hsupp, hdiv⟩ :=
    Geo0702.Spin.Current.currentIdentity g J H C CS cl hC hCS hc hskew U hU s t
  refine ⟨R, I, hpair, hsupp, fun x => ?_⟩
  let b := chosenBasis g x.val
  rw [D.local_formula U hU s x b.val b.property, D.local_formula U hU t x b.val b.property]
  exact hdiv x b.val b.property

private theorem support_zeroExtension_of_subset {U : Set M} {hU : IsOpen U}
    (s : LocalSection (tangentBundle S) U hU) {K : Set M} (hK : IsClosed K)
    (hsub : sectionSupport s.val ⊆ Subtype.val ⁻¹' K) :
    sectionSupport (totalSection s.val) ⊆ K := by
  classical
  apply closure_minimal _ hK
  intro x hx
  by_cases h : x ∈ U
  · apply hsub (subset_closure (a := (⟨x, h⟩ : U)) _)
    change totalSection s.val x ≠ 0 at hx
    change s.val ⟨x, h⟩ ≠ 0
    simpa only [totalSection_of_mem _ _ h] using hx
  · exact False.elim (hx (by simp [totalSection, h]))

/-- Zero extension of a tangent field whose support stays in its open domain. -/
private def extendCurrentPart {U K : Set M} {hU : IsOpen U}
    (R : LocalSection (tangentBundle S) U hU) (hKU : K ⊆ U) (hK : IsClosed K)
    (hR : sectionSupport (totalSection R.val) ⊆ K) : Field S := by
  refine ⟨totalSection R.val, fun x => ?_⟩
  by_cases hx : x ∈ U
  · exact totalSection_smooth (tangentBundle S) hU R.val R.property x hx
  · apply section_smoothAt_congr (tangentBundle S)
      (smoothSection_zero (tangentBundle S) x)
    filter_upwards [hK.compl_mem_nhds (show x ∉ K from fun h => hx (hKU h))] with y hy
    exact (not_ne_iff.mp fun hn => hy (hR (subset_closure hn))).symm

private theorem integral_green (g : RiemannianMetric S) (H : HermitianMetric J)
    (C : Connection (tangentBundle S)) (CS : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (hC : IsLeviCivita g C) (hCS : IsHermitianConnection J H CS)
    (hc : CliffordCompatible C CS cl)
    (hskew : ∀ x v s t, H.form x (cl x v s) t = -H.form x s (cl x v t))
    (D : DiracOperator g J CS cl)
    (U : Set M) (hU : IsOpen U) (s t : LocalSection B U hU) :
    letI : MeasurableSpace M := borel M
    let μ := Geo0702.Volume.measure g
    IsCompact (sectionSupport s.val ∩ sectionSupport t.val) →
    Subtype.val '' (sectionSupport s.val ∩ sectionSupport t.val) ⊆ manifoldInterior S →
    Integrable (pairing H (D.localOperator U hU s) t) μ ∧
    Integrable (pairing H s (D.localOperator U hU t)) μ ∧
    (∫ x, pairing H (D.localOperator U hU s) t x ∂μ) =
      ∫ x, pairing H s (D.localOperator U hU t) x ∂μ := by
  classical
  letI : MeasurableSpace M := borel M
  letI : T2Space M := S.topologicalManifold.hausdorff
  dsimp only
  intro hk hKI
  let overlap := sectionSupport s.val ∩ sectionSupport t.val
  let K := Subtype.val '' overlap
  have hKU : K ⊆ U := fun _ ⟨x, _, hx⟩ => hx ▸ x.property
  have hK : IsCompact K := hk.image continuous_subtype_val
  have hKclosed : IsClosed K := hK.isClosed
  let Ds := D.localOperator U hU s
  let Dt := D.localOperator U hU t
  have hDs : sectionSupport Ds.val ⊆ sectionSupport s.val := by
    rw [relativeSupport_eq Ds, relativeSupport_eq s]
    exact preimage_mono (support_localOperator g CS cl D s)
  have hDt : sectionSupport Dt.val ⊆ sectionSupport t.val := by
    rw [relativeSupport_eq Dt, relativeSupport_eq t]
    exact preimage_mono (support_localOperator g CS cl D t)
  have hs := pairing_integrable g H Ds t hK hKU
    (image_mono (inter_subset_inter hDs Subset.rfl))
  have ht := pairing_integrable g H s Dt hK hKU
    (image_mono (inter_subset_inter Subset.rfl hDt))
  obtain ⟨R, I, _, hsupport, hdiv⟩ := current g H C CS cl hC hCS hc hskew D U hU s t
  have hR : sectionSupport (totalSection R.val) ⊆ K :=
    support_zeroExtension_of_subset R hKclosed
      ((subset_union_left.trans hsupport).trans (subset_preimage_image Subtype.val overlap))
  have hI : sectionSupport (totalSection I.val) ⊆ K :=
    support_zeroExtension_of_subset I hKclosed
      ((subset_union_right.trans hsupport).trans (subset_preimage_image Subtype.val overlap))
  let R₀ := extendCurrentPart R hKU hKclosed hR
  let I₀ := extendCurrentPart I hKU hKclosed hI
  let Z : Geo0702.Divergence.ComplexField S := (R₀, I₀)
  have hZ : Geo0702.Divergence.complexSupport Z ⊆ K := union_subset hR hI
  have hZclosed : IsClosed (Geo0702.Divergence.complexSupport Z) :=
    isClosed_closure.union isClosed_closure
  have hboundary : K ⊆ (intrinsicBoundary S)ᶜ := by
    simpa only [SmoothManifolds.compl_intrinsicBoundary] using hKI
  obtain ⟨_, hzero⟩ := Geo0702.Divergence.integral_complexDivergence_zero g C hC Z
    (hK.of_isClosed_subset hZclosed hZ) (hZ.trans hboundary)
  have heq : Geo0702.Divergence.complexDivergence C Z =
      fun p => pairing H Ds t p - pairing H s Dt p := by
    funext p
    by_cases hp : p ∈ U
    · simpa [Geo0702.Divergence.complexDivergence,
        Specs.Geo0702.Core.Divergence.complexDivergenceValue, Z, divergence, R₀, I₀, extendCurrentPart,
        complexDivergence, pairing, hp, Ds, Dt] using hdiv ⟨p, hp⟩
    · have hRp : p ∉ sectionSupport R₀.val := fun h => hp (hKU (hR h))
      have hIp : p ∉ sectionSupport I₀.val := fun h => hp (hKU (hI h))
      apply Complex.ext <;>
        simp [Geo0702.Divergence.complexDivergence,
          Specs.Geo0702.Core.Divergence.complexDivergenceValue, Z, divergence,
          derivative_eq_zero_off_support C hRp, derivative_eq_zero_off_support C hIp, pairing, hp]
  change (∫ x, Geo0702.Divergence.complexDivergence C Z x ∂Geo0702.Volume.measure g) = 0 at hzero
  rw [heq, integral_sub hs ht, sub_eq_zero] at hzero
  exact ⟨hs, ht, hzero⟩

private theorem global_green (g : RiemannianMetric S) (H : HermitianMetric J)
    (CS : Connection B) (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (D : DiracOperator g J CS cl)
    (green : ∀ (U : Set M) (hU : IsOpen U) (s t : LocalSection B U hU),
      letI : MeasurableSpace M := borel M
      let μ := Specs.Geo0702.Core.Volume.measureValue g
      IsCompact (sectionSupport s.val ∩ sectionSupport t.val) →
      Subtype.val '' (sectionSupport s.val ∩ sectionSupport t.val) ⊆ manifoldInterior S →
      Integrable (pairing H (D.localOperator U hU s) t) μ ∧
      Integrable (pairing H s (D.localOperator U hU t)) μ ∧
      (∫ x, pairing H (D.localOperator U hU s) t x ∂μ) =
        ∫ x, pairing H s (D.localOperator U hU t) x ∂μ)
    (s t : Section B) :
    letI : MeasurableSpace M := borel M
    let μ := Specs.Geo0702.Core.Volume.measureValue g
    IsCompact (sectionSupport s.val ∩ sectionSupport t.val) →
    sectionSupport s.val ∩ sectionSupport t.val ⊆ manifoldInterior S →
    Integrable (fun x => H.form x ((D.operator s).val x) (t.val x)) μ ∧
    Integrable (fun x => H.form x (s.val x) ((D.operator t).val x)) μ ∧
    (∫ x, H.form x ((D.operator s).val x) (t.val x) ∂μ) =
      ∫ x, H.form x (s.val x) ((D.operator t).val x) ∂μ := by
  classical
  letI : MeasurableSpace M := borel M
  dsimp only
  intro hK hKI
  have hsupp (z : Section B) :
      sectionSupport (restrictSection univ isOpen_univ z).val = Subtype.val ⁻¹' sectionSupport z.val := by
    rw [relativeSupport_eq]
    have h : totalSection (restrictSection univ isOpen_univ z).val = z.val := by
      funext x
      exact totalSection_of_mem _ _ (mem_univ x)
    exact congrArg (fun zval => Subtype.val ⁻¹' sectionSupport zval) h
  have hsmall : IsCompact (sectionSupport (restrictSection univ isOpen_univ s).val ∩
      sectionSupport (restrictSection univ isOpen_univ t).val) := by
    rw [hsupp, hsupp, ← preimage_inter]
    exact Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simp)
  have hsub : Subtype.val '' (sectionSupport (restrictSection univ isOpen_univ s).val ∩
      sectionSupport (restrictSection univ isOpen_univ t).val) ⊆ manifoldInterior S := by
    rw [hsupp, hsupp, ← preimage_inter]
    exact image_preimage_subset _ _ |>.trans hKI
  have h (z : Section B) : ∀ x : (univ : Set M),
      (D.localOperator univ isOpen_univ (restrictSection univ isOpen_univ z)).val x =
        (D.operator z).val x.val :=
    D.restriction univ isOpen_univ z (restrictSection univ isOpen_univ z) (fun _ => rfl)
  have hleft : pairing H (D.localOperator univ isOpen_univ (restrictSection univ isOpen_univ s))
      (restrictSection univ isOpen_univ t) = fun x => H.form x ((D.operator s).val x) (t.val x) := by
    funext x
    rw [pairing, dite_eq_left (mem_univ x), h]
    rfl
  have hright : pairing H (restrictSection univ isOpen_univ s)
      (D.localOperator univ isOpen_univ (restrictSection univ isOpen_univ t)) =
      fun x => H.form x (s.val x) ((D.operator t).val x) := by
    funext x
    rw [pairing, dite_eq_left (mem_univ x), h]
    rfl
  rw [← hleft, ← hright]
  exact green univ isOpen_univ (restrictSection univ isOpen_univ s)
    (restrictSection univ isOpen_univ t) hsmall hsub

private theorem support_restrictSection (U : Set M) (hU : IsOpen U) (s : Section B) :
    closedSupport (restrictSection U hU s) ⊆ sectionSupport s.val := by
  classical
  apply closure_mono
  intro x hx
  by_cases h : x ∈ U
  · change totalSection (restrictSection U hU s).val x ≠ 0 at hx
    change s.val x ≠ 0
    simpa only [totalSection_of_mem _ _ h, restrictSection] using hx
  · exact False.elim (hx (by simp [totalSection, h]))

private theorem pairing_test_swap (H : HermitianMetric J)
    (z : LocalSection B (manifoldInterior S) (isOpen_manifoldInterior S))
    (s : Section B) (x : M) :
    pairing H (restrictSection _ _ s) z x = star (Specs.Geo0702.Spin.TestSections.pairing H z s x) := by
  classical
  by_cases hx : x ∈ manifoldInterior S
  · simpa [pairing, Specs.Geo0702.Spin.TestSections.pairing, restrictSection, hx] using
      H.conjugate_symm x (s.val x) (z.val ⟨x, hx⟩)
  · simp [pairing, Specs.Geo0702.Spin.TestSections.pairing, hx]

private theorem formal_adjoint (g : RiemannianMetric S) (H : HermitianMetric J)
    (C : Connection (tangentBundle S)) (CS : Connection B)
    (cl : ∀ x, TangentSpace S x →ₗ[ℝ] Module.End ℝ (E x))
    (hC : IsLeviCivita g C) (hCS : IsHermitianConnection J H CS)
    (hc : CliffordCompatible C CS cl)
    (hskew : ∀ x v s t, H.form x (cl x v s) t = -H.form x s (cl x v t))
    (D : DiracOperator g J CS cl) (t z : LocalSection B (manifoldInterior S) (isOpen_manifoldInterior S)) :
    IsFormalAdjointAt g H CS cl D t z ↔ z = D.localOperator _ _ t := by
  classical
  letI : MeasurableSpace M := borel M
  let μ := Geo0702.Volume.measure g
  let U := manifoldInterior S
  let hU := isOpen_manifoldInterior S
  let Dt := D.localOperator U hU t
  have hDt : IsFormalAdjointAt g H CS cl D t Dt := by
    dsimp only [IsFormalAdjointAt]
    intro s hs hsU
    have hsupp : sectionSupport (restrictSection U hU s).val ∩ sectionSupport t.val ⊆
        Subtype.val ⁻¹' sectionSupport s.val := by
      rw [relativeSupport_eq (restrictSection U hU s)]
      exact inter_subset_left.trans (preimage_mono (support_restrictSection U hU s))
    have hpre : IsCompact (Subtype.val ⁻¹' sectionSupport s.val : Set U) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hs (by simpa [U] using hsU)
    exact integral_green g H C CS cl hC hCS hc hskew D U hU (restrictSection U hU s) t
      (hpre.of_isClosed_subset (isClosed_closure.inter isClosed_closure) hsupp)
      (fun _ ⟨x, _, hx⟩ => hx ▸ x.property)
  refine ⟨fun hz => ?_, fun h => h.symm ▸ hDt⟩
  apply Geo0702.Spin.TestSections.eq_of_test_pairings g H z Dt
  intro s hs hsU
  have h := (hz s hs hsU).2.2.symm.trans (hDt s hs hsU).2.2
  change (∫ x, pairing H (restrictSection U hU s) z x ∂μ) =
    ∫ x, pairing H (restrictSection U hU s) Dt x ∂μ at h
  let p := Specs.Geo0702.Spin.TestSections.pairing H z s
  let q := Specs.Geo0702.Spin.TestSections.pairing H Dt s
  have hpairZ : pairing H (restrictSection U hU s) z = fun x => star (p x) :=
    funext (pairing_test_swap H z s)
  have hpairDt : pairing H (restrictSection U hU s) Dt = fun x => star (q x) :=
    funext (pairing_test_swap H Dt s)
  rw [hpairZ, hpairDt] at h
  have hp : Integrable p μ := Geo0702.Spin.TestSections.pairing_integrable g H z s hs hsU
  have hq : Integrable q μ := Geo0702.Spin.TestSections.pairing_integrable g H Dt s hs hsU
  have hEq : (∫ x, p x ∂μ) = ∫ x, q x ∂μ := by
    apply star_injective
    calc
      star (∫ x, p x ∂μ) = ∫ x, star (p x) ∂μ := (integral_conj (f := p)).symm
      _ = ∫ x, star (q x) ∂μ := h
      _ = star (∫ x, q x ∂μ) := integral_conj (f := q)
  exact ⟨(integral_re hp).trans ((congrArg Complex.re hEq).trans (integral_re hq).symm),
    (integral_im hp).trans ((congrArg Complex.im hEq).trans (integral_im hq).symm)⟩

theorem compatible_dirac : CompatibleDirac.{u,v,w} := by
  intro n k a M _ S ι E _ _ _ B J g H C CS cl hC hCS hc hI hsq hskew
  have smoothClifford : SmoothClifford (B := B) cl := fun U hU X s => by
    obtain ⟨t, ht, _⟩ := hc U hU X s
    exact ⟨t, ht⟩
  let D := makeOperator g J CS cl smoothClifford hCS.1 hI hsq
  have hGreen := integral_green g H C CS cl hC hCS hc hskew D
  exact ⟨D, local_commutator g CS cl D, current g H C CS cl hC hCS hc hskew D, hGreen,
    global_green g H CS cl D hGreen,
    formal_adjoint g H C CS cl hC hCS hc hskew D⟩

set_option maxHeartbeats 1600000 in
theorem marked_dirac : MarkedDirac.{u} := by
  intro n m M Q _ _ S K D g o F P _hn hdim C hC
  letI := F.frames.topology
  obtain ⟨algebraRep, halg, R, hR, e, A, ρ, hρ, α, ω, hω, h⟩ :=
    Geo0702.Spin.SpinConnection.metricSpinConnection F P hdim C hC
  letI := A.addCommGroup
  letI := A.module
  letI := A.topology
  obtain ⟨J, H, rep, cl, CS, hrep, hJ, hH, hcl, hlocal, hmoving, hHerm, _, hcompat⟩ := h
  have hTransport (x : M) (v : TangentSpace S x) :
      (∀ ψ, cl x v (J.mulI x ψ) = J.mulI x (cl x v ψ)) ∧
      cl x v * cl x v = (-g.form x v v) • (1 : Module.End ℝ (A.Fiber x)) := by
    obtain ⟨chart, _, hx⟩ := P.val.bundle.toPrincipalBundle.covers x
    let p := chart.section ⟨x, hx⟩
    have hp : P.val.bundle.proj p = x := chart.section_proj ⟨x, hx⟩
    let b := markedFrame F P p hp
    let z := b.symm v
    let model := Geo0702.Spin.SpinModuleSpec.action n m z
    let fiber := rep x p hp
    have haction (η : SpinFiberModel.{u} m) : cl x v (fiber η) = fiber ⟨model η.down⟩ :=
      hcl x p hp v η
    have hmulI (η : SpinFiberModel.{u} m) :
        J.mulI x (fiber η) = fiber (Complex.I • η) := hJ x p hp η
    constructor
    · intro ψ
      obtain ⟨η, rfl⟩ := fiber.surjective ψ
      simp only [hmulI, haction]
      exact congrArg (fun y => fiber ⟨y⟩) (model.map_smul Complex.I η.down)
    · have hnorm : g.form x v v = inner ℝ z z := by
        have h := markedFrame_isometry F P p hp z z
        change g.form x (b (b.symm v)) (b (b.symm v)) = _ at h
        simpa only [LinearEquiv.apply_symm_apply] using h
      have hmodel : model * model = (-g.form x v v) • 1 := by
        rw [hnorm]
        have h := congrArg algebraRep (Geo0702.Spin.ι_square n z)
        simpa only [map_mul, halg, Algebra.algebraMap_eq_smul_one, map_smul, map_one] using h
      ext ψ
      obtain ⟨η, rfl⟩ := fiber.surjective ψ
      change cl x v (cl x v (fiber η)) = (-g.form x v v) • fiber η
      rw [haction η, haction, ← map_smul]
      exact congrArg (fun y => fiber ⟨y⟩) (LinearMap.congr_fun hmodel η.down)
  have hskew := Geo0702.Spin.Current.markedClifford_skew F P hdim H cl rep hH hcl
  exact ⟨algebraRep, halg, R, hR, e, A, ρ, hρ, α, ω, hω,
    J, H, rep, cl, CS, hrep, hJ, hH, hcl, hlocal, hmoving, hHerm,
    compatible_dirac g H C CS cl hC hHerm hcompat (fun x v => (hTransport x v).1)
      (fun x v => (hTransport x v).2) hskew⟩

open private smooth_comp smooth_to_open from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
private theorem interior_differential_equiv {n : ℕ} {a : ModelKind}
    {M : Type u} [TopologicalSpace M] (S : SmoothManifold n a M) :
    let U := manifoldInterior S
    ∃ (T : SmoothManifold n .euclidean U)
      (_hi : IsSmoothMap T S (Subtype.val : U → M))
      (E : (x : U) → TangentSpace T x ≃ₗ[ℝ] TangentSpace S x.val),
      ∀ x, SmoothManifolds.DifferentialData.IsDifferential T S Subtype.val x
        (E x).toLinearMap := by
  classical
  let U := manifoldInterior S
  let hU := isOpen_manifoldInterior S
  let R := openManifold S U hU
  have hR := (SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2
  obtain ⟨T, hA, hi⟩ := SmoothManifolds.SmoothingHomotopies.interior_euclidean_structure S hU
  have hTR : IsSmoothMap T R id :=
    smooth_to_open (T := T) hU Subtype.val hi Subtype.property
  have hRT : IsSmoothMap R T id := by
    have hmax := T.smoothStructure.property.2 _
      (SmoothManifolds.maximalExtension_isContDiffAtlas T.smoothStructure.property.1)
      (SmoothManifolds.subset_maximalExtension T.smoothStructure.property.1)
    have h := (SmoothManifolds.manifoldContDiff_maximalExtension_iff (⊤ : ℕ∞) _ _
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 U hU)
      T.smoothStructure.property.1 id).mpr hA
    rwa [hmax, ← hR.1] at h
  refine ⟨T, hi, fun x => LinearEquiv.ofBijective
    (SmoothManifolds.differential T S Subtype.val hi x) ?_, fun x =>
      SmoothManifolds.differential_spec T S Subtype.val hi x⟩
  let L := SmoothManifolds.differential T S Subtype.val hi x
  let A := SmoothManifolds.differential T R id hTR x
  let B := SmoothManifolds.differential R T id hRT x
  obtain ⟨e, he⟩ := SmoothManifolds.OrientedTopDegreeResults.LocalTransport.open_inclusion_differential_equiv S U hU R hR.1 hR.2 x
  let K := e.toLinearMap
  have hK : SmoothManifolds.DifferentialData.IsDifferential R S Subtype.val x K := he
  have hBA : B.comp A = LinearMap.id :=
    (SmoothManifolds.differential_exists T T id
      (smooth_comp hTR hRT) x).unique
      (SmoothManifolds.differential_comp T R T id id hTR hRT x A B
        (SmoothManifolds.differential_spec T R id hTR x)
        (SmoothManifolds.differential_spec R T id hRT x))
      (SmoothManifolds.differential_id T x)
  have hKA : K.comp A = L :=
    (SmoothManifolds.differential_exists T S Subtype.val hi x).unique
      (SmoothManifolds.differential_comp T R S id Subtype.val hTR hR.2 x A K
        (SmoothManifolds.differential_spec T R id hTR x) hK)
      (SmoothManifolds.differential_spec T S Subtype.val hi x)
  have hLB : L.comp B = K :=
    (SmoothManifolds.differential_exists R S Subtype.val hR.2 x).unique
      (SmoothManifolds.differential_comp R T S id Subtype.val hRT hi x B L
        (SmoothManifolds.differential_spec R T id hRT x)
        (SmoothManifolds.differential_spec T S Subtype.val hi x))
      hK
  constructor
  · intro v w hvw
    apply (show Function.LeftInverse B A from fun v => LinearMap.congr_fun hBA v).injective
    apply e.injective
    exact (LinearMap.congr_fun hKA v).trans (hvw.trans (LinearMap.congr_fun hKA w).symm)
  · intro v
    obtain ⟨w, hw⟩ := e.surjective v
    exact ⟨B w, (LinearMap.congr_fun hLB w).trans hw⟩

open P202.MetricData (SmoothImmersion)
open private smooth_on_openAtlas from MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Spinors

private def pullFrame {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold n b N}
    {f : N → M} (hf : IsSmoothMap T S f)
    (e : (x : N) → TangentSpace T x ≃ₗ[ℝ] TangentSpace S (f x))
    (he : ∀ x, SmoothManifolds.DifferentialData.IsDifferential T S f x (e x).toLinearMap)
    {U : Set M} {hU : IsOpen U} (s : LocalFrame (tangentBundle S) U hU) :
    LocalFrame (tangentBundle T) (f ⁻¹' U)
      (hU.preimage (continuous_iff_continuousAt.mpr fun x => (hf x).1)) := by
  let V := f ⁻¹' U
  let hV : IsOpen V := hU.preimage (continuous_iff_continuousAt.mpr fun x => (hf x).1)
  let B := tangentBundle S
  let A := tangentBundle T
  let F := (SmoothManifolds.BundleOperations.exists_pullback B T f hf).some
  letI := F.space.topology
  have hd := P202.Geometry.SmoothMetrics.differential_totalMap_smooth f hf
    (fun x => (e x).toLinearMap) he
  have hforward : IsSmoothMap A.totalManifold F.space.bundle.totalManifold
      (fun q => (⟨q.proj, e q.proj q.snd⟩ : Bundle.TotalSpace (Euclidean n)
        (fun x => TangentSpace S (f x)))) :=
    SmoothManifolds.BundleOperations.pullback_smooth_lift B F A.totalManifold
      (fun q => q.proj) (fun q => e q.proj q.snd) A.projection_smooth hd
  have hinv := SmoothManifolds.MetricSplittings.inverse_smooth A F.space.bundle e hforward
  let r : V → U := fun x => ⟨f x.val, x.property⟩
  have hi := (SmoothManifolds.exists_openSubset_smoothManifold T V hV).choose_spec.2.2
  have hr : IsSmoothMap (openManifold T V hV) (openManifold S U hU) r :=
    smooth_to_open hU (fun x : V => f x.val) (smooth_comp hi hf) Subtype.property
  refine ⟨fun j x => (e x.val).symm (s.section_ j (r x)),
    fun x => (s.basis (r x)).map (e x.val).symm,
    fun x j => congrArg (e x.val).symm (s.basis_eq (r x) j), ?_⟩
  intro j
  have hs : IsSmoothMap (openManifold S U hU) B.totalManifold
      (fun x => ⟨x.val, s.section_ j x⟩) := by
    have hm := B.totalManifold.smoothStructure.property.2 _
      (SmoothManifolds.maximalExtension_isContDiffAtlas B.totalManifold.smoothStructure.property.1)
      (SmoothManifolds.subset_maximalExtension B.totalManifold.smoothStructure.property.1)
    have hh := (SmoothManifolds.manifoldContDiff_maximalExtension_iff (⊤ : ℕ∞) _ _
      (SmoothManifolds.openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 U hU)
      B.totalManifold.smoothStructure.property.1 _).mpr (s.smooth j)
    rw [hm, ← (SmoothManifolds.exists_openSubset_smoothManifold S U hU).choose_spec.2.1] at hh
    exact hh
  have hlocal := SmoothManifolds.BundleOperations.pullback_smooth_lift B F
    (openManifold T V hV) Subtype.val (fun x => s.section_ j (r x)) hi (smooth_comp hr hs)
  exact smooth_on_openAtlas hV (smooth_comp hlocal hinv)

set_option maxHeartbeats 1200000 in
private def pullOrientation {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold n b N}
    {f : N → M} (hf : IsSmoothMap T S f)
    (e : (x : N) → TangentSpace T x ≃ₗ[ℝ] TangentSpace S (f x))
    (he : ∀ x, SmoothManifolds.DifferentialData.IsDifferential T S f x (e x).toLinearMap)
    (o : BundleOrientation (tangentBundle S)) : BundleOrientation (tangentBundle T) where
  fiber x := Orientation.map (Fin n) (e x).symm (o.fiber (f x))
  local_positive x := by
    obtain ⟨U, hU, hx, s, hs⟩ := o.local_positive (f x)
    exact ⟨f ⁻¹' U, _, hx, pullFrame hf e he s, fun p => by
      change (Module.Basis.orientation (R := ℝ) (ι := Fin n) (M := TangentSpace T p.val)
        ((s.basis ⟨f p.val, p.property⟩).map (e p.val).symm)) = _
      rw [Module.Basis.orientation_map, hs]⟩

open SmoothManifolds.LieBracketData
open Specs.Geo0702.Core.PrincipalGluing
open private transportChart transportPrincipal transportIso pullFrameFiber pullFrameFiber_eq
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
open private bundleCover bundleCharts transportBundle transported_smooth
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

private def relabelPrincipal {n d : ℕ} {b : ModelKind} {M P Q G : Type u}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace G]
    [Group G] {T : SmoothManifold n b M} {L : SmoothManifold d .euclidean G}
    {H : LieGroupStructure L} (B : SmoothPrincipalBundle T L H P) (e : P ≃ₜ Q) :
    SmoothPrincipalBundle T L H Q := by
  let C := B.toPrincipalBundle
  let C' := transportPrincipal C e
  let F : Charts (bundleCover C) C' :=
    { chart := fun i => transportChart e i.val
      mem_charts := fun i => ⟨i.val, i.property, rfl⟩
      baseSet_eq := fun _ => rfl }
  have hall : C'.charts = range F.chart := by
    ext c
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact F.mem_charts i
  exact transportBundle B (bundleCharts C) F hall (transportIso C e) (fun _ _ _ => rfl)

private def relabelPrincipalIso {n d : ℕ} {b : ModelKind} {M P Q G : Type u}
    [TopologicalSpace M] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace G]
    [Group G] {T : SmoothManifold n b M} {L : SmoothManifold d .euclidean G}
    {H : LieGroupStructure L} (B : SmoothPrincipalBundle T L H P) (e : P ≃ₜ Q) :
    SmoothPrincipalIso B (relabelPrincipal B e) :=
  ⟨transportIso B.toPrincipalBundle e, (transported_smooth B.totalManifold e).1,
    (transported_smooth B.totalManifold e).2⟩

private theorem frameBasis_trans {n : ℕ} {X Y : Type u}
    [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (b : Euclidean n ≃ₗ[ℝ] X) (e : X ≃ₗ[ℝ] Y) :
    frameBasis (b.trans e) = (frameBasis b).map e := by
  rfl

open Geo0702.SpinCoverSpec.MatrixGroup
open Specs.Geo0702.Core.Frames (FramePrincipal)
open scoped Matrix
open Specs.Geo0702.Spin.SpinStructure
open private pullFrameFiber_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames

private theorem fiberEquiv_heq {X : Type u} {V W : X → Type u}
    [∀ x, AddCommGroup (V x)] [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℝ (V x)] [∀ x, Module ℝ (W x)]
    (e : ∀ x, V x ≃ₗ[ℝ] W x) {x y : X} (hxy : x = y)
    (v : V x) (w : V y) (h : HEq (e x v) (e y w)) : HEq v w := by
  subst y
  exact heq_of_eq ((e x).injective (eq_of_heq h))

set_option maxHeartbeats 4500000 in
private theorem pullOrientedFrames {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold n b N}
    {K : SpinCover n} {D : SmoothSpinCover.{u} K}
    {g : RiemannianMetric S} {o : BundleOrientation (tangentBundle S)}
    (F : OrientedFrames D g o) {f : N → M} (hf : IsSmoothMap T S f)
    (e : (x : N) → TangentSpace T x ≃ₗ[ℝ] TangentSpace S (f x))
    (he : ∀ x, SmoothManifolds.DifferentialData.IsDifferential T S f x (e x).toLinearMap)
    (g' : RiemannianMetric T) (hg : ∀ x v w, g'.form x v w = g.form (f x) (e x v) (e x w))
    (o' : BundleOrientation (tangentBundle T))
    (ho : ∀ x, o'.fiber x = Orientation.map (Fin n) (e x).symm (o.fiber (f x)))
    (hc : Continuous f) :
    letI := F.frames.topology
    ∀ (p : SmoothPrincipalPullback F.frames.bundle T f hc),
    ∃ (F' : FramePrincipal (fun h : ULift.{u} (Geo0702.SpinCoverSpec.MatrixGroup.SO n) => (h.down : Geo0702.SpinCoverSpec.MatrixGroup.Mat n))
      g' (IsPositiveFrame o') F.manifold F.group),
    letI := F'.topology
    ∃ ψ : SmoothPrincipalIso p.bundle F'.bundle,
      ∀ y z, HEq (e ((ψ.toHomeomorph y).val.1) ((ψ.toHomeomorph y).val.2.val z))
        (y.val.2.val.2.val z) := by
  classical
  letI := F.frames.topology
  intro p
  let B := F.frames.bundle.toPrincipalBundle
  let src := PullbackTotal B f
  let dst := {v : FrameTotal g' // IsPositiveFrame o' v}
  let forward (x : N) (v : {q : MetricFrame (r := n) (g.form (f x)) //
      IsPositiveFrame o ⟨f x, q⟩}) :
      {q : MetricFrame (r := n) (g'.form x) // IsPositiveFrame o' ⟨x, q⟩} := by
    refine ⟨⟨v.val.val.trans (e x).symm, ?_⟩, ?_⟩
    · intro y z
      simpa only [hg, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using v.val.property y z
    · change (frameBasis (v.val.val.trans (e x).symm)).orientation = o'.fiber x
      rw [frameBasis_trans, Module.Basis.orientation_map, ho]
      exact congrArg (Orientation.map (Fin n) (e x).symm) v.property
  let backward (x : N) (v : {q : MetricFrame (r := n) (g'.form x) //
      IsPositiveFrame o' ⟨x, q⟩}) :
      {q : MetricFrame (r := n) (g.form (f x)) // IsPositiveFrame o ⟨f x, q⟩} := by
    refine ⟨⟨v.val.val.trans (e x), ?_⟩, ?_⟩
    · intro y z
      exact (hg x _ _).symm.trans (v.val.property y z)
    · change (frameBasis (v.val.val.trans (e x))).orientation = o.fiber (f x)
      rw [frameBasis_trans, Module.Basis.orientation_map]
      have h := v.property
      change (frameBasis v.val.val).orientation = o'.fiber x at h
      rw [h, ho]
      exact (Orientation.map (Fin n) (e x)).apply_symm_apply _
  let raw (y : src) := pullFrameFiber (f y.val.1) y.val.2
    (y.property.trans (F.frames.projection y.val.2))
  let eqv : src ≃ dst :=
    { toFun := fun y => ⟨⟨y.val.1, (forward y.val.1 (raw y)).val⟩,
          (forward y.val.1 (raw y)).property⟩
      invFun := fun y => by
        let v := backward y.val.1 ⟨y.val.2, y.property⟩
        let q : {r : FrameTotal g // IsPositiveFrame o r} := ⟨⟨f y.val.1, v.val⟩, v.property⟩
        exact ⟨(y.val.1, q), (F.frames.projection q).symm⟩
      left_inv := by
        intro y
        apply Subtype.ext
        refine Prod.ext (show y.val.1 = y.val.1 from rfl) ?_
        refine Eq.trans ?_ (pullFrameFiber_eq (f y.val.1) y.val.2
          (y.property.trans (F.frames.projection y.val.2)))
        apply Subtype.ext
        refine Sigma.ext (show f y.val.1 = f y.val.1 from rfl) ?_
        apply heq_of_eq
        apply Subtype.ext
        exact LinearEquiv.ext (fun z => (e y.val.1).apply_symm_apply _)
      right_inv := by
        rintro ⟨⟨x, v⟩, hv⟩
        apply Subtype.ext
        refine Sigma.ext (show x = x from rfl) ?_
        apply heq_of_eq
        apply Subtype.ext
        exact LinearEquiv.ext (fun z => (e x).symm_apply_apply _) }
  let t : TopologicalSpace dst := TopologicalSpace.induced eqv.symm inferInstance
  letI := t
  let ψ : src ≃ₜ dst := (eqv.symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm
  let F₀ := relabelPrincipal p.bundle ψ
  let iso := relabelPrincipalIso p.bundle ψ
  have hbase (y : src) : p.bundle.proj y = y.val.1 :=
    congrArg (fun C : PrincipalBundle _ _ src => C.proj y) p.underlying
  have hproj (q : dst) : F₀.proj q = q.val.1 :=
    calc
      F₀.proj q = (ψ.symm q).val.1 := hbase (ψ.symm q)
      _ = (ψ (ψ.symm q)).val.1 := rfl
      _ = q.val.1 := congrArg (fun q : dst => q.val.1) (ψ.apply_symm_apply q)
  have hframe (y : src) (z : Euclidean n) :
      HEq (e ((ψ y).val.1) ((ψ y).val.2.val z)) (y.val.2.val.2.val z) :=
    (heq_of_eq ((e y.val.1).apply_symm_apply _)).trans (pullFrameFiber_apply _ _ _ z)
  refine ⟨⟨t, F₀, hproj, ?_, ?_⟩, iso, hframe⟩
  · intro q k z
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    let y := ψ.symm q
    let y' := p.bundle.action.act y k
    have hy' : y'.val.2 = B.action.act y.val.2 k := by
      exact congrArg (fun C : PrincipalBundle _ _ src => (C.action.act y k).val.2) p.underlying
    have hq : ψ y = q := ψ.apply_symm_apply q
    have hq' : ψ y' = F₀.action.act q k :=
      (iso.equivariant y k).trans (congrArg (fun r => F₀.action.act r k) hq)
    have hsame : y'.val.1 = y.val.1 :=
      (hbase y').symm.trans ((p.bundle.proj_act y k).trans (hbase y))
    have hh := F.frames.action y.val.2 k z
    have ha : HEq (y'.val.2.val.2.val z) (y.val.2.val.2.val ((k.down : Geo0702.SpinCoverSpec.MatrixGroup.Mat n) *ᵥ z)) := by
      rw [hy']
      exact (cast_heq _ _).symm.trans (heq_of_eq hh)
    have h := (hframe y' z).trans (ha.trans (hframe y _).symm)
    have hsame' : (ψ y').val.1 = (ψ y).val.1 := hsame
    have hcast := fiberEquiv_heq
      (V := TangentSpace T) (W := fun x => TangentSpace S (f x))
      e hsame' ((ψ y').val.2.val z) ((ψ y).val.2.val ((k.down : Geo0702.SpinCoverSpec.MatrixGroup.Mat n) *ᵥ z)) h
    rwa [hq, hq'] at hcast
  · intro c hcc
    obtain ⟨d, hd, rfl⟩ := hcc
    -- The transported chart section is the inverse differential of the pulled-back section.
    suffices hlocal : ∀ (C : PrincipalBundle (ULift.{u} (Geo0702.SpinCoverSpec.MatrixGroup.SO n)) N src)
        (hC : C = pullback B f hc)
        (d : Specs.Geo0702.Core.Principal.PrincipalChart C.proj C.action), d ∈ C.charts →
        ∃ b₀ : LocalFrame (tangentBundle T) d.baseSet d.isOpen_baseSet,
          ∀ x z, HEq ((ψ (d.section x)).val.2.val z) ((b₀.basis x).equivFun.symm z) from
      hlocal p.bundle.toPrincipalBundle p.underlying d hd
    intro C hC d hd
    subst C
    obtain ⟨c, hcc, rfl⟩ := hd
    obtain ⟨s, hs⟩ := F.frames.local_frames c hcc
    let sl := pullFrame hf e he s
    refine ⟨sl, ?_⟩
    intro x z
    let x₀ : c.baseSet := ⟨f x.val, x.property⟩
    have hs₀ : f x.val = (c.section x₀).val.1 :=
      (c.section_proj x₀).symm.trans (F.frames.projection (c.section x₀))
    have h := pullFrameFiber_apply (f x.val) (c.section x₀) hs₀ z
    have h' := eq_of_heq (h.trans (hs ⟨f x.val, x.property⟩ z))
    change HEq ((e x.val).symm ((raw ((pullbackChart B f hc c).section x)).val.val z))
      (((s.basis ⟨f x.val, x.property⟩).map (e x.val).symm).equivFun.symm z)
    exact heq_of_eq (congrArg (e x.val).symm h')

open Specs.Geo0702.Spin.Lifts

set_option maxHeartbeats 4000000 in
/-- The Dirac operator on the interior of the given marked spin manifold. -/
theorem marked_interior_dirac : MarkedInteriorDirac.{u} := by
  intro n m a M Q tm tq S K D g o F P hn hdim
  let U := manifoldInterior S
  let f : U → M := Subtype.val
  have hInc := @interior_differential_equiv.{u} n a M tm S
  obtain ⟨T, hf, e, he⟩ := hInc
  have hm : ∃ g' : RiemannianMetric T, ∀ x v w,
      g'.form x v w = g.form (f x) (e x v) (e x w) := by
    let immersion : SmoothImmersion T S f := ⟨hf, fun x => (e x).toLinearMap, he,
      fun x => (e x).injective⟩
    exact ⟨P202.Geometry.SmoothMetrics.pullbackMetric g f immersion, fun _ _ _ => rfl⟩
  obtain ⟨g', hg⟩ := hm
  have hor : ∃ o' : BundleOrientation (tangentBundle T), ∀ x,
      o'.fiber x = Orientation.map (Fin n) (e x).symm (o.fiber (f x)) :=
    ⟨pullOrientation hf e he o, fun _ => rfl⟩
  obtain ⟨o', ho⟩ := hor
  have hRestricted := @Geo0702.Spin.smoothRestriction.{u} n n a .euclidean M
    {z : FrameTotal g // IsPositiveFrame o z} Q tm F.frames.topology tq
    S K D F.manifold F.group F.frames.bundle P U T hf
  obtain ⟨p, q, L, hq, hmark⟩ := hRestricted
  have hFrames :=
    @pullOrientedFrames.{u} n a .euclidean M U tm (@instTopologicalSpaceSubtype M U tm)
      S T K D g o F f hf e he g' hg o' ho (@continuous_subtype_val M tm U) p
  obtain ⟨frames, frameIso, hframe⟩ := hFrames
  letI := F.frames.topology
  letI := frames.topology
  let F' : OrientedFrames D g' o' := ⟨F.manifold, F.group, frames, F.down_smooth, F.up_smooth⟩
  let L' := smoothChangeMarking L.val frameIso
  have hcover (y : {z : FrameTotal g' // IsPositiveFrame o' z}) :
      IsEvenlyCovered L'.mark y (Fin 2) := by
    have h := (L.property (frameIso.toHomeomorph.symm y)).homeomorph_comp frameIso.toHomeomorph
    rwa [frameIso.toHomeomorph.apply_symm_apply] at h
  let P' : SpinStructure F' (PullbackTotal P.val.bundle.toPrincipalBundle f) := ⟨L', hcover⟩
  have hLC := @P202.Geometry.LeviCivita.exists_unique.{u} n .euclidean U
    (@instTopologicalSpaceSubtype M U tm) T g'
  obtain ⟨C, hC, _⟩ := hLC
  refine ⟨T, e, g', o', he, hg, ho, p, q, L, frames, hq, hmark, frameIso,
    P', hframe, rfl, C, hC, ?_⟩
  exact @marked_dirac n m U (PullbackTotal P.val.bundle.toPrincipalBundle f)
    (@instTopologicalSpaceSubtype M U tm) inferInstance T K D g' o' F' P' hn hdim C hC

end Geo0702.Spin.DiracTheorem
