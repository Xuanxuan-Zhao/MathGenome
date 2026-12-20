import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.FlatFrame
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.BundleCurvature
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.FlatLocalEuclidean
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section

namespace Geo0702.Immersion.FlatFrame

open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.FrameData SmoothManifolds.TangentData SmoothManifolds.SectionExtensionData
open P202.ConnectionData P202.LeviCivitaData P202.MetricData P202.TorsionMetricData
open P202.Geometry P202.Geometry.FlatLocalEuclidean
open Specs.Geo0702.Immersion.FlatFrame Specs.Geo0702.Core.BundleCurvature
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

open private connectionForm_of_frame_germ from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.BundleCurvature

universe u v w
variable {n r : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}
  {U : Set M} {hU : IsOpen U}

private theorem coordinate_field_germs (d : TangentIndex S) (p : M)
    (hp : p ∈ (tangentBundle S).baseSet d) :
    ∃ X : Fin n → Field S, ∀ i, ∀ᶠ q in 𝓝 p, (X i).val q = coordinateVector d i q := by
  let D := tangentBundle S
  have ho : IsOpen (D.baseSet d) :=
    D.trivialization_baseSet d ▸ (D.trivialization d).open_baseSet
  obtain ⟨X, hX⟩ := ConnectionForms.local_frame_representative D
    (SmoothManifolds.ConstantRankBundles.trivializationFrame D d) ⟨p, hp⟩
  refine ⟨X, fun i => ?_⟩
  filter_upwards [hX i, ho.mem_nhds hp] with q hq hqd
  rw [hq, SmoothManifolds.SectionExtension.totalSection_of_mem _ q hqd]
  exact LeviCivita.trivializationFrame_section d i ⟨q, hqd⟩

private def chartEntry (C : Connection B) (b : LocalFrame B U hU)
    (d : TangentIndex S) (k : Fin n) (i j : Fin r) : M → ℝ :=
  totalize (fun q : U => connectionForm C b q i j (coordinateVector d k q.val))

private theorem evaluated_form_smooth (C : Connection B) (b : LocalFrame B U hU)
    (d : TangentIndex S) (p : U) (hp : p.val ∈ (tangentBundle S).baseSet d)
    (k : Fin n) (i j : Fin r) :
    SmoothManifolds.FrameData.VectorSmoothAt S.smoothStructure.val (chartEntry C b d k i j) p.val := by
  obtain ⟨X, hX⟩ := coordinate_field_germs d p.val hp
  obtain ⟨e, he⟩ := ConnectionForms.local_frame_representative B b p
  let s := restrictGlobalSection (C.cov (X k) (e j)) U hU
  obtain ⟨f, hf⟩ := ConnectionForms.local_coefficients_representative B b s.val s.property p
  apply (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
  apply SmoothManifolds.ScalarContDiffAt.congr
    ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp (f i).property p.val)
  refine (hf i).trans ?_
  filter_upwards [hU.mem_nhds p.property, (he j).eventually_nhds, hX k] with q hq heq hxq
  simp only [chartEntry, totalize_of_mem _ q hq, coefficients]
  rw [← hxq]
  exact (connectionForm_of_frame_germ C b (e j) ⟨q, hq⟩ j heq (X k) i).symm

private def chartMatrix (C : Connection B) (b : LocalFrame B U hU)
    (d : TangentIndex S) (x : Euclidean n) (k : Fin n) : Matrix (Fin r) (Fin r) ℝ :=
  fun i j => coordinateFunction d (chartEntry C b d k i j) x

private theorem chartMatrix_at (C : Connection B) (b : LocalFrame B U hU)
    (d : TangentIndex S) (q : U) (hq : q.val ∈ d.val.source)
    (k : Fin n) (i j : Fin r) :
    chartMatrix C b d (d.val q.val).val k i j =
      connectionForm C b q i j (coordinateVector d k q.val) := by
  change chartEntry C b d k i j (d.val.symm (d.val q.val)) = _
  rw [d.val.left_inv hq]
  exact totalize_of_mem _ _ q.property

private theorem chartMatrix_smooth (C : Connection B) (b : LocalFrame B U hU)
    (d : TangentIndex S) (hsub : d.val.source ⊆ U) (k : Fin n) :
    ContDiffOn ℝ ∞ (fun x => chartMatrix C b d x k) (euclideanChartDomain d) := by
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  apply coordinateFunction_contDiffOn
  intro q hq
  exact evaluated_form_smooth C b d ⟨q, hsub ((tangentRealization S).baseSet d ▸ hq)⟩ hq k i j

private theorem coordinate_direction (d : TangentIndex S) {q : M}
    (hq : q ∈ (tangentBundle S).baseSet d) (i : Fin n) :
    (tangentBundle S).fiberCoordinates d q hq (coordinateVector d i q) = Pi.single i 1 :=
  ((tangentBundle S).fiberCoordinates d q hq).apply_symm_apply _

private theorem chartMatrix_flat (C : Connection B) (R : Tensor B) (hR : Represents C R)
    (b : LocalFrame B U hU) (d : TangentIndex S) (hsub : d.val.source ⊆ U)
    (hflat : ∀ q ∈ d.val.source, R.val q = 0)
    (k l : Fin n) (x : Euclidean n) (hx : x ∈ euclideanChartDomain d) :
    fderiv ℝ (fun y => chartMatrix C b d y l) x (Pi.single k 1) -
      fderiv ℝ (fun y => chartMatrix C b d y k) x (Pi.single l 1) +
      chartMatrix C b d x k * chartMatrix C b d x l -
      chartMatrix C b d x l * chartMatrix C b d x k = 0 := by
  let q := d.val.symm (euclideanModelPoint x)
  have hq : q ∈ d.val.source := d.val.map_target hx
  have hqb : q ∈ (tangentBundle S).baseSet d := by rwa [(tangentRealization S).baseSet d]
  have hqx : (d.val q).val = x := congrArg Subtype.val (d.val.right_inv hx)
  let z : U := ⟨q, hsub hq⟩
  obtain ⟨X, hX⟩ := coordinate_field_germs d q hqb
  have hbr := LeviCivita.coordinate_bracket_zero d q hqb k l (X k) (X l) (hX k) (hX l)
  have hder (a t : Fin n) (i j : Fin r) :
      scalarDerivative S (totalize (fun y : U => connectionForm C b y i j ((X a).val y.val)))
        q ((X t).val q) =
      fderiv ℝ (fun y => chartMatrix C b d y a i j) x (Pi.single t 1) := by
    have hg : (fun y => chartMatrix C b d (d.val y).val a i j) =ᶠ[𝓝 q]
        totalize (fun y : U => connectionForm C b y i j ((X a).val y.val)) := by
      filter_upwards [hX a, d.val.open_source.mem_nhds hq] with y hy hyD
      rw [totalize_of_mem _ _ (hsub hyD), hy]
      exact chartMatrix_at C b d ⟨y, hsub hyD⟩ hyD a i j
    rw [← hqx, scalarDerivative_eq_fderiv d q hqb _ _ _ (euclideanChartDomain_open d)
      (d.val.map_source hq) (contDiffOn_pi.mp (contDiffOn_pi.mp
        (chartMatrix_smooth C b d hsub a) i) j) hg, (hX t).self_of_nhds, coordinate_direction]
  have hA (a : Fin n) (i j : Fin r) :
      connectionForm C b z i j ((X a).val q) = chartMatrix C b d x a i j := by
    rw [(hX a).self_of_nhds, ← hqx]
    exact (chartMatrix_at C b d z hq a i j).symm
  have hcomponent (a : Fin n) (i j : Fin r) (v : Euclidean n) :
      (fderiv ℝ (fun y => chartMatrix C b d y a) x v) i j =
      fderiv ℝ (fun y => chartMatrix C b d y a i j) x v := by
    have h := ((chartMatrix_smooth C b d hsub a).contDiffAt
      ((euclideanChartDomain_open d).mem_nhds hx)).differentiableAt (by simp)
    have hi := (differentiableAt_pi.mp h) i
    rw [fderiv_apply hi j, fderiv_apply h i]
    rfl
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, hcomponent]
  have hf := Geo0702.BundleCurvature.frame_formula C R hR b (X k) (X l) z i j
  dsimp only at hf
  have hz : R.val z.val = 0 := hflat q hq
  rw [hz] at hf
  simp only [LinearMap.zero_apply, map_zero, Pi.zero_apply] at hf
  have hb : (bracket (X k) (X l)).val z.val = 0 := hbr
  rw [hb, map_zero, sub_zero] at hf
  change 0 = scalarDerivative S _ q ((X k).val q) -
    scalarDerivative S _ q ((X l).val q) +
    ∑ t, (connectionForm C b z i t ((X k).val q) * connectionForm C b z t j ((X l).val q) -
      connectionForm C b z i t ((X l).val q) * connectionForm C b z t j ((X k).val q)) at hf
  simp_rw [hder, hA, Finset.sum_sub_distrib] at hf
  linarith only [hf]


private theorem parallel_section (C : Connection B) (R : Tensor B)
    (hU : IsOpen U) (p : M) (hp : p ∈ U) (hflat : FlatOn C R U) (v₀ : E p) :
    ∃ (V : Set M), IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧
      ∃ s : Section B, s.val p = v₀ ∧
        ∀ q ∈ V, ∀ v : TangentSpace S q, pointDerivative C s.val q v = 0 := by
  obtain ⟨a, ha⟩ := B.covers p
  have haO : IsOpen (B.baseSet a) :=
    B.trivialization_baseSet a ▸ (B.trivialization a).open_baseSet
  let b := SmoothManifolds.ConstantRankBundles.trivializationFrame B a
  obtain ⟨c, hc, hcp⟩ := S.smoothStructure.property.1.1 p
  let A := U ∩ B.baseSet a
  have hA : IsOpen A := hU.inter haO
  let d : TangentIndex S := ⟨c.restr A, SmoothManifolds.Frobenius.chart_restr_mem S c hc A⟩
  have hsource : d.val.source = c.source ∩ A := c.restr_source' A hA
  have hpd : p ∈ d.val.source := hsource ▸ ⟨hcp, hp, ha⟩
  have hsub : d.val.source ⊆ A := fun _ hq => (hsource ▸ hq).2
  let O := euclideanChartDomain d
  obtain ⟨W, f, hW, hpW, _, hf, hinit, hPDE⟩ := LocalParallel.local_parallel_solution
    (chartMatrix C b d) O (euclideanChartDomain_open d)
    (chartMatrix_smooth C b d (fun _ hq => (hsub hq).2))
    (chartMatrix_flat C R hflat.1 b d (fun _ hq => (hsub hq).2)
      (fun q hq => hflat.2 q (hsub hq).1))
    (d.val p).val (d.val.map_source hpd) (B.fiberCoordinates a p ha v₀)
  let V := d.val.source ∩ (fun q => (d.val q).val) ⁻¹' W
  have hV : IsOpen V :=
    (continuous_subtype_val.comp_continuousOn d.val.continuousOn_toFun).isOpen_inter_preimage
      d.val.open_source hW
  have hpV : p ∈ V := ⟨hpd, hpW⟩
  let t (q : M) : E q := (B.trivialization a).symm q (f (d.val q).val)
  have htf (q : V) :
      ((B.trivialization a) ⟨q.val, t q.val⟩).2 = f (d.val q.val).val := by
    have hq : q.val ∈ B.baseSet a := (hsub q.property.1).2
    change B.fiberCoordinates a q.val hq
      ((B.fiberCoordinates a q.val hq).symm _) = _
    exact (B.fiberCoordinates a q.val hq).apply_symm_apply _
  have ht : SmoothManifolds.MapData.ManifoldSmoothOn S.smoothStructure.val
      B.totalManifold.smoothStructure.val
      (fun q => (⟨q, t q⟩ : Bundle.TotalSpace (Euclidean r) E)) V := by
    intro q hq
    apply SmoothManifolds.SectionExtension.smoothAt_of_coordinates B a (hsub hq.1).2
    apply SmoothManifolds.BundleOperations.vectorSmoothAt_of_chart S _ q
      d.val d.property hq.1 W hW hq.2 f hf
    filter_upwards [hV.mem_nhds hq] with y hy
    exact (htf ⟨y, hy⟩).symm
  obtain ⟨s, hs⟩ := ConnectionForms.exists_section_representative B V hV t ht p hpV
  obtain ⟨N, hNs, hN, hpN⟩ := eventually_nhds_iff.mp hs
  refine ⟨N ∩ V, hN.inter hV, ⟨hpN, hpV⟩, fun q hq => (hsub hq.2.1).1, s, ?_, ?_⟩
  · rw [hs.self_of_nhds]
    change (B.fiberCoordinates a p ha).symm (f (d.val p).val) = v₀
    rw [hinit, LinearEquiv.symm_apply_apply]
  intro q hq v
  let y : B.baseSet a := ⟨q, (hsub hq.2.1).2⟩
  let sq := restrictGlobalSection s (B.baseSet a) haO
  let D := pointDerivative C s.val q
  have hcoords (z : B.baseSet a) : (b.basis z).equivFun =
      B.fiberCoordinates a z.val z.property := by
    simp only [b, SmoothManifolds.ConstantRankBundles.trivializationFrame,
      Module.Basis.map_equivFun, Pi.basisFun_equivFun, LinearEquiv.trans_refl,
      LinearEquiv.symm_symm]
  have hcoeff (z : M) (hz : z ∈ N ∩ V) (j : Fin r) :
      coefficients b sq.val ⟨z, (hsub hz.2.1).2⟩ j = f (d.val z).val j := by
    change (b.basis ⟨z, (hsub hz.2.1).2⟩).equivFun (s.val z) j = _
    rw [hcoords, hNs z hz.1]
    exact congrFun (htf ⟨z, hz.2⟩) j
  have hd (k : Fin n) : D (coordinateVector d k q) = 0 := by
    apply (b.basis y).equivFun.injective
    rw [map_zero]
    funext j
    let w := coordinateVector d k q
    have hg : (fun z => f (d.val z).val j) =ᶠ[𝓝 q]
        totalize (fun z : B.baseSet a => coefficients b sq.val z j) := by
      filter_upwards [(hN.inter hV).mem_nhds hq] with z hz
      rw [totalize_of_mem _ _ (hsub hz.2.1).2, hcoeff z hz j]
    have hqb : q ∈ (tangentBundle S).baseSet d := by
      rw [(tangentRealization S).baseSet d]
      exact hq.2.1
    have hdiffer : DifferentiableAt ℝ f (d.val q).val :=
      (hf.contDiffAt (hW.mem_nhds hq.2.2)).differentiableAt (by simp)
    have hscalar := scalarDerivative_eq_fderiv d q hqb _ _ W hW hq.2.2
      (contDiffOn_pi.mp hf j) hg w
    rw [coordinate_direction, fderiv_apply hdiffer j] at hscalar
    have hlocal := ConnectionForms.local_frame_formula B C b sq y w j
    have hsame : pointDerivative C (SmoothManifolds.SectionExtension.totalSection sq.val) q = D := by
      symm
      apply ConnectionForms.pointDerivative_congr B C s.val _ q ⟨s, Eventually.of_forall fun _ => rfl⟩
      filter_upwards [haO.mem_nhds y.property] with z hz
      rw [SmoothManifolds.SectionExtension.totalSection_of_mem _ _ hz]
      rfl
    change (b.basis y).equivFun
      (pointDerivative C (SmoothManifolds.SectionExtension.totalSection sq.val) q w) j = _ at hlocal
    rw [hsame, hscalar] at hlocal
    change (b.basis y).equivFun (D w) j =
      fderiv ℝ f (d.val q).val (Pi.single k 1) j +
      ∑ i, connectionForm C b y j i (coordinateVector d k q) * coefficients b sq.val y i at hlocal
    have hsum :
        (∑ i, connectionForm C b y j i (coordinateVector d k q) * coefficients b sq.val y i) =
          ∑ i, chartMatrix C b d (d.val q).val k j i * f (d.val q).val i := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg₂ (· * ·) (chartMatrix_at C b d y hq.2.1 k j i).symm (hcoeff q hq i)
    rw [hsum] at hlocal
    have heq := congrFun (hPDE (d.val q).val hq.2.2 k) j
    rw [Matrix.neg_mulVec] at heq
    change fderiv ℝ f (d.val q).val (Pi.single k 1) j =
      -(∑ i, chartMatrix C b d (d.val q).val k j i * f (d.val q).val i) at heq
    change (b.basis y).equivFun (D w) j = 0
    rw [hlocal, heq, neg_add_cancel]
  have hqb : q ∈ (tangentBundle S).baseSet d := by
    rw [(tangentRealization S).baseSet d]
    exact hq.2.1
  let e := (tangentBundle S).fiberCoordinates d q hqb
  have hsum : (∑ k : Fin n, e v k • coordinateVector d k q) = v := by
    have he (k : Fin n) : e.symm ((Pi.basisFun ℝ (Fin n)) k) = coordinateVector d k q :=
      e.injective (by rw [LinearEquiv.apply_symm_apply]; simpa only [Pi.basisFun_apply] using (coordinate_direction d hqb k).symm)
    simpa only [map_sum, map_smul, Pi.basisFun_equivFun, LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply, he] using
      congrArg e.symm ((Pi.basisFun ℝ (Fin n)).sum_equivFun (e v))
  change D v = 0
  rw [← hsum, map_sum]
  simp [hd]


private theorem basis_of_sections_near (p : M) (s : Fin r → Section B)
    (b₀ : Module.Basis (Fin r) ℝ (E p)) (hs : ∀ i, (s i).val p = b₀ i) :
    ∀ᶠ q in 𝓝 p, LinearIndependent ℝ (fun i => (s i).val q) := by
  classical
  obtain ⟨a, ha⟩ := B.covers p
  let F (q : M) (i : Fin r) : Euclidean r := ((B.trivialization a) ⟨q, (s i).val q⟩).2
  let A (q : M) : Matrix (Fin r) (Fin r) ℝ := fun i j => F q j i
  have hF (j : Fin r) : ContinuousAt (fun q => F q j) p :=
    (SmoothManifolds.SectionExtension.coordinates_smoothAt B a ha ((s j).property p)).1
  have hA : ContinuousAt A p := continuousAt_pi.mpr fun i =>
    continuousAt_pi.mpr fun j => (continuous_apply i).continuousAt.comp (hF j)
  have hd : ContinuousAt (fun q => (A q).det) p :=
    (continuous_id.matrix_det.continuousAt (x := A p)).comp hA
  let c := b₀.map (B.fiberCoordinates a p ha)
  have hmat : A p = (Pi.basisFun ℝ (Fin r)).toMatrix c := by
    ext i j
    change F p j i = (Pi.basisFun ℝ (Fin r)).equivFun (c j) i
    simp only [Pi.basisFun_equivFun, LinearEquiv.refl_apply, Module.Basis.map_apply, c]
    change B.fiberCoordinates a p ha ((s j).val p) i = _
    rw [hs]
  have hp : (A p).det ≠ 0 := by
    rw [hmat, ← Module.Basis.det_apply]
    exact (Module.Basis.isUnit_det _ _).ne_zero
  have hdet : ∀ᶠ q in 𝓝 p, (A q).det ≠ 0 :=
    hd.eventually_ne hp
  have ho : IsOpen (B.baseSet a) :=
    B.trivialization_baseSet a ▸ (B.trivialization a).open_baseSet
  filter_upwards [ho.mem_nhds ha, hdet] with q hq hdq
  have h := Matrix.linearIndependent_cols_of_det_ne_zero hdq
  exact LinearIndependent.of_comp (B.fiberCoordinates a q hq).toLinearMap h

theorem parallel_frame : ParallelFrame.{u,v,w} := by
  classical
  intro n r M _ S ι E _ _ _ B C R U p hU hp hflat b₀
  choose V hVo hpV hVU s hs hpar using fun i : Fin r => parallel_section C R hU p hp hflat (b₀ i)
  have hnear : ∀ᶠ q in 𝓝 p, q ∈ U ∧
      LinearIndependent ℝ (fun i => (s i).val q) ∧ ∀ i, q ∈ V i := by
    filter_upwards [hU.mem_nhds hp, basis_of_sections_near p s b₀ hs,
      Filter.eventually_all.mpr (fun i => (hVo i).mem_nhds (hpV i))] with q hq hlin hv
    exact ⟨hq, hlin, hv⟩
  obtain ⟨W, hW, hWo, hpW⟩ := eventually_nhds_iff.mp hnear
  let basis (q : W) : Module.Basis (Fin r) ℝ (E q.val) := by
    let a := Classical.choose (B.covers q.val)
    let e := B.fiberCoordinates a q.val (Classical.choose_spec (B.covers q.val))
    letI : FiniteDimensional ℝ (E q.val) := FiniteDimensional.of_injective e.toLinearMap e.injective
    exact basisOfLinearIndependentOfCardEqFinrank' _ (hW q.val q.property).2.1
      (by rw [e.finrank_eq]; simp)
  have hb (q : W) (i : Fin r) : basis q i = (s i).val q.val := by
    simp [basis]
  let b : LocalFrame B W hWo :=
    ⟨fun i q => (s i).val q.val, basis, hb, fun i => (restrictGlobalSection (s i) W hWo).property⟩
  refine ⟨W, hWo, hpW, fun q hq => (hW q hq).1, b, ?_, ?_⟩
  · ext i
    exact (hb ⟨p, hpW⟩ i).trans (hs i)
  · intro q i v
    have hcongr : pointDerivative C (s i).val q.val =
        pointDerivative C (SmoothManifolds.SectionExtension.totalSection (b.section_ i)) q.val := by
      apply ConnectionForms.pointDerivative_congr B C _ _ q.val
        ⟨s i, Eventually.of_forall fun _ => rfl⟩
      filter_upwards [hWo.mem_nhds q.property] with z hz
      exact (SmoothManifolds.SectionExtension.totalSection_of_mem (b.section_ i) z hz).symm
    rw [← hcongr]
    exact hpar i q.val ((hW q.val q.property).2.2 i) v

private theorem constant_pairing_germ (hU : IsOpen U) (C : Connection B)
    (g : (q : M) → LinearMap.BilinForm ℝ (E q))
    (hg : ∀ (s t : Section B), (fun q => g q (s.val q) (t.val q)) ∈
      SmoothManifolds.globalSmoothAlgebra S)
    (hC : BundleData.IsMetricCompatible C g)
    (s t : Section B)
    (hs : ∀ q ∈ U, ∀ v, pointDerivative C s.val q v = 0)
    (ht : ∀ q ∈ U, ∀ v, pointDerivative C t.val q v = 0) :
    IsLocallyConstant (fun q : U => g q.val (s.val q.val) (t.val q.val)) := by
  let f : GlobalSmooth S := ⟨_, hg s t⟩
  have hf := (SmoothManifolds.mem_globalSmoothAlgebra_iff S f.val).mp f.property
  apply SmoothManifolds.LocalPrimitiveHomotopy.locallyConstantOn_of_dFunction_zero
    S f.val hf U hU
  intro p hp
  apply LinearMap.ext
  intro v
  have hd : scalarDerivative S f.val p v = 0 := by
    obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p v
    rw [← hX]
    change scalarDerivative S (fun q => g q (s.val q) (t.val q)) p (X.val p) = 0
    rw [hC X s t p]
    have hsp := hs p hp (X.val p)
    have htp := ht p hp (X.val p)
    rw [ConnectionForms.pointDerivative_global] at hsp htp
    simp [hsp, htp]
  rwa [ConnectionForms.scalarDerivative_representative f.val f p EventuallyEq.rfl] at hd

theorem metric_trivialization : MetricTrivialization.{u,v,w} := by
  classical
  intro n r M _ S ι E _ _ _ B C R U p hU hp hflat g hg hC G T₀ hT₀
  let b₀ := (Pi.basisFun ℝ (Fin r)).map T₀.symm
  have hb₀ : b₀.equivFun = T₀ := by
    simp [b₀, Module.Basis.map_equivFun, Pi.basisFun_equivFun]
  obtain ⟨V, hV, hpV, hVU, b, hb, hpar⟩ := parallel_frame (B := B) C R U p hU hp hflat b₀
  obtain ⟨e, he⟩ := ConnectionForms.local_frame_representative B b (⟨p, hpV⟩ : V)
  have hnear : ∀ᶠ q in 𝓝 p, ∀ i, (e i).val q =
      SmoothManifolds.SectionExtension.totalSection (b.section_ i) q :=
    Filter.eventually_all.mpr he
  obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.mp hnear
  let L := N ∩ V
  have hL : IsOpen L := hNo.inter hV
  have hpL : p ∈ L := ⟨hpN, hpV⟩
  have hepar (i : Fin r) (q : M) (hq : q ∈ L) (v : TangentSpace S q) :
      pointDerivative C (e i).val q v = 0 := by
    have hcongr : pointDerivative C (e i).val q =
        pointDerivative C (SmoothManifolds.SectionExtension.totalSection (b.section_ i)) q := by
      apply ConnectionForms.pointDerivative_congr B C _ _ q
        ⟨e i, Eventually.of_forall fun _ => rfl⟩
      filter_upwards [hNo.mem_nhds hq.1] with y hy
      exact hN y hy i
    rw [hcongr]
    exact hpar ⟨q, hq.2⟩ i v
  have hloc (i j : Fin r) :=
    (constant_pairing_germ hL C g
      (Geo0702.BundleCurvature.pairing_smooth_of_coordinates g hg) hC (e i) (e j)
      (hepar i) (hepar j)).eventually_eq ⟨p, hpL⟩
  obtain ⟨Q, hQ, hQo, hpQ⟩ := eventually_nhds_iff.mp
    (Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (hloc i)))
  let W : Set M := Subtype.val '' Q
  have hW : IsOpen W := hL.isOpenEmbedding_subtypeVal.isOpenMap Q hQo
  have hpW : p ∈ W := ⟨⟨p, hpL⟩, hpQ, rfl⟩
  have hWL : W ⊆ L := by
    rintro q ⟨z, _, rfl⟩
    exact z.property
  have hWV : W ⊆ V := fun _ hq => (hWL hq).2
  let c : LocalFrame B W hW := restrictFrame b hWV
  have hcp : (c.basis ⟨p, hpW⟩).equivFun = T₀ := by
    change (b.basis ⟨p, hpV⟩).equivFun = T₀
    rw [hb, hb₀]
  have hce (q : W) (i : Fin r) : c.basis q i = (e i).val q.val := by
    rw [c.basis_eq, hN q.val (hWL q.property).1 i,
      SmoothManifolds.SectionExtension.totalSection_of_mem _ _ (hWV q.property)]
    rfl
  refine ⟨W, hW, hpW, hWV.trans hVU, c, hcp, ?_, ?_⟩
  · intro q x y
    let T := (c.basis q).equivFun
    have hGram (i j : Fin r) :
        G (Pi.single i 1) (Pi.single j 1) =
          g q.val (T.symm (Pi.single i 1)) (T.symm (Pi.single j 1)) := by
      have hq (i : Fin r) : T.symm (Pi.single i 1) = c.basis q i := by
        exact T.symm_apply_eq.mpr (by simp [T, Finsupp.single_eq_pi_single])
      have hpc (i : Fin r) :
          T₀.symm (Pi.single i 1) = c.basis ⟨p, hpW⟩ i := by
        rw [← hcp]
        exact ((c.basis ⟨p, hpW⟩).equivFun).symm_apply_eq.mpr
          (by simp [Finsupp.single_eq_pi_single])
      obtain ⟨z, hz, hqz⟩ := q.property
      have hconst := hQ z hz i j
      change g z.val ((e i).val z.val) ((e j).val z.val) =
        g p ((e i).val p) ((e j).val p) at hconst
      rw [hq i, hq j, hce q i, hce q j, ← hqz, hconst]
      have hbase := hT₀ (T₀.symm (Pi.single i 1)) (T₀.symm (Pi.single j 1))
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hpc i, hpc j,
        hce, hce] at hbase
      exact hbase
    rw [SmoothMetrics.bilinear_coordinates (LinearEquiv.refl ℝ (Euclidean r)) G,
      SmoothMetrics.bilinear_coordinates T (g q.val)]
    simp only [LinearEquiv.refl_apply, LinearEquiv.refl_symm, hGram]
    rfl
  · intro s q v i
    have hΓ (j : Fin r) : connectionForm C c q i j v = 0 := by
      have hcongr : pointDerivative C (e j).val q.val =
          pointDerivative C (SmoothManifolds.SectionExtension.totalSection (c.section_ j)) q.val := by
        apply ConnectionForms.pointDerivative_congr B C _ _ q.val
          ⟨e j, Eventually.of_forall fun _ => rfl⟩
        filter_upwards [hW.mem_nhds q.property] with y hy
        rw [SmoothManifolds.SectionExtension.totalSection_of_mem _ y hy, ← c.basis_eq]
        exact (hce ⟨y, hy⟩ j).symm
      change (c.basis q).equivFun
        (pointDerivative C (SmoothManifolds.SectionExtension.totalSection (c.section_ j)) q.val v) i = 0
      rw [← hcongr, hepar j q.val (hWL q.property), map_zero, Pi.zero_apply]
    have h := ConnectionForms.local_frame_formula B C c s q v i
    simpa only [hΓ, zero_mul, Finset.sum_const_zero, add_zero, coefficients] using h.symm

end Geo0702.Immersion.FlatFrame
