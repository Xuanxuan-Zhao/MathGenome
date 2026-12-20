import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.BundleCalculus
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0102
import Mathlib.Basic.Complex.BigOperators

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Geo0702.BundleCalculus

open Specs.Geo0702.Core.BundleCalculus

universe u v w z t

theorem local_frame_formula : local_frame_formulaType.{u,v,w} :=
  Geo0701.C0102.local_frame_formula

theorem local_frame_synthesis : local_frame_synthesisType.{u,v,w} :=
  Geo0701.C0102.local_frame_synthesis

theorem connectionForm_smooth : connectionForm_smoothType.{u,v,w} :=
  Geo0701.C0102.connectionForm_smooth

theorem connectionForm_characterization : connectionForm_characterizationType.{u,v,w} :=
  Geo0701.C0102.connectionForm_characterization

theorem local_frame_transformation : local_frame_transformationType.{u,v,w} :=
  Geo0701.C0102.local_frame_transformation

theorem connectionForm_restriction : connectionForm_restrictionType.{u,v,w} :=
  P202.Geometry.ConnectionCalculus.connectionForm_restriction

theorem canonical_pullback_exists_unique : canonical_pullback_exists_uniqueType.{u,v,w} :=
  Geo0701.C0102.canonical_pullback_exists_unique

theorem pullback_frame_exists : pullback_frame_existsType.{u,v,w} :=
  P202.Geometry.ConnectionCalculus.pullback_frame_exists

theorem pullbackSection_smooth : pullbackSection_smoothType.{u,v,w} :=
  Geo0701.C0102.pullbackSection_smooth

theorem dual_bundle_exists : dual_bundle_existsType.{u,v,w} :=
  Geo0701.C0102.dual_bundle_exists

theorem dual_exists_unique : dual_exists_uniqueType.{u,v,w} :=
  Geo0701.C0102.dual_exists_unique

theorem tensor_bundle_exists : tensor_bundle_existsType.{u,v,w,z,t} :=
  Geo0701.C0102.tensor_bundle_exists

theorem tensor_exists_unique : tensor_exists_uniqueType.{u,v,t,w,z} :=
  Geo0701.C0102.tensor_exists_unique

theorem tensorSection_smooth : tensorSection_smoothType.{u,v,w,z,t} :=
  Geo0701.C0102.tensorSection_smooth

theorem evaluation_contraction_smooth : evaluation_contraction_smoothType.{u,v,w} :=
  Geo0701.C0102.evaluation_contraction_smooth

theorem evaluation_contraction_derivative : evaluation_contraction_derivativeType.{u,v,w} :=
  Geo0701.C0102.evaluation_contraction_derivative

theorem dual_pullback_compatibility : dual_pullback_compatibilityType.{u,v,w} :=
  P202.Geometry.InducedConnections.dual_pullback_compatibility

theorem tensor_pullback_compatibility : tensor_pullback_compatibilityType.{u,v,t,w,z} :=
  P202.Geometry.InducedConnections.tensor_pullback_compatibility

theorem mixed_calculus_exists : mixed_calculus_existsType.{u,v,w} :=
  Geo0701.C0102.mixed_calculus_exists

theorem curve_frame_formula : curve_frame_formulaType.{u,v,w} :=
  @Geo0701.C0102.curve_frame_formula

theorem segment_derivative : segment_derivativeType.{u,v,w} :=
  @Geo0701.C0102.segment_derivative

theorem curve_derivative_section : curve_derivative_sectionType.{u,v,w} :=
  @Geo0701.C0102.curve_derivative_section

theorem covariantDerivativeWithin_reparam : covariantDerivativeWithin_reparamType.{u,v,w} :=
  @Geo0701.C0102.covariantDerivativeWithin_reparam

theorem balanced_product_derivative : balanced_product_derivativeType.{u,v,w,z,t} :=
  @Geo0701.C0102.balanced_product_derivative

theorem curve_dual_contraction_c1 : curve_dual_contraction_c1Type.{u,v,w} :=
  @P202.Geometry.InducedConnections.curve_dual_contraction_c1

theorem curve_tensor_product_c1 : curve_tensor_product_c1Type.{u,v,t,w,z} :=
  @P202.Geometry.InducedConnections.curve_tensor_product_c1

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.BundleData SmoothManifolds.FrameData
  SmoothManifolds.BundleOperationsData SmoothManifolds.SectionExtensionData
open P202.ConnectionData P202.InducedConnectionData
open P202.Geometry
open Geo0702.BundleData
open Filter
open scoped Topology

theorem restrict_global : restrict_globalType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B C U hU X s p
  exact ConnectionForms.covOn_global B C U hU X s p

theorem restrict_restrict : restrict_restrictType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B C U V hU hV hUV X s
  apply Subtype.ext
  funext p
  exact ConnectionForms.covOn_restriction B C hUV X s p

theorem pullback_local_formula : pullback_local_formulaType.{u,v,w} := by
  intro n m r a b M N _ _ S T ι E _ _ _ B C F hF P
  letI := P.space.topology
  intro D hD U hU hV e c hc s q v
  have hA := PullbackConnections.frame_rule_of_isPullback B F hF P C D hD U hU hV e c hc
  apply (c.basis q).equivFun.injective
  rw [P202.PullbackData.localFormula, LinearEquiv.apply_symm_apply]
  funext i
  rw [ConnectionForms.local_frame_formula P.space.bundle D c s q v i]
  simp only [hA q v]

theorem dual_pointDerivative : dual_pointDerivativeType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B C D
  letI := D.space.topology
  intro K hK l s p v
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p v
  rw [← hX, ConnectionForms.pointDerivative_global D.space.bundle K,
    ConnectionForms.pointDerivative_global B C]
  exact hK X l s p

theorem tensor_pointDerivative : tensor_pointDerivativeType.{u,v,t,w,z} := by
  intro n r k a M _ S ι κ E G _ _ _ _ _ _ B C A K H
  letI := H.space.topology
  intro D hD s l x hx p v
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p v
  rw [← hX, ConnectionForms.pointDerivative_global H.space.bundle D,
    ConnectionForms.pointDerivative_global B C, ConnectionForms.pointDerivative_global A K]
  exact hD X s l x hx p

theorem evaluation_pointDerivative : evaluation_pointDerivativeType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B C D
  letI := D.space.topology
  intro K hK H
  letI := H.space.topology
  intro L hL s p v
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p v
  rw [← hX, ConnectionForms.pointDerivative_global H.space.bundle L]
  exact InducedConnections.evaluation_contraction_derivative B D C K hK H L hL X s p

theorem evaluation_along_map : evaluation_along_mapType.{u,v,w} := by
  intro n m r a b M N _ _ S T ι E _ _ _ B C D
  letI := D.space.topology
  intro K hK H
  letI := H.space.topology
  intro L hL F hF P
  letI := P.space.topology
  intro L' hL' s q v
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle T) q v
  rw [← hX, ConnectionForms.pointDerivative_global P.space.bundle L']
  obtain ⟨f, e, he⟩ := PullbackConnections.section_germ_expansion H.space.bundle F hF P s q
  let eP := fun j => PullbackConnections.pullSection H.space.bundle F hF P (e j)
  let g := fun j => PullbackConnections.pullScalar F hF
    (InducedConnections.contractionSection B D H (e j))
  let h : GlobalSmooth T := ∑ j, f j * g j
  have hh : h.val =ᶠ[𝓝 q] (fun z => evaluationContraction (s.val z)) := by
    filter_upwards [he] with z hz
    rw [hz]
    simp only [h, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Subalgebra.coe_mul,
      Pi.mul_apply, ConnectionForms.mulSection_apply, map_sum, map_smul]
    rfl
  rw [ConnectionForms.scalarDerivative_representative _ h q hh,
    ← ConnectionForms.act_apply,
    ConnectionForms.locality_section P.space.bundle L' X s _ q he,
    ConnectionForms.finite_expansion P.space.bundle L']
  simp only [h, map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
    ConnectionForms.section_add_apply, ConnectionForms.mulSection_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Derivation.leibniz, map_add]
  have hj := hL' X (e j) (eP j) (fun _ => rfl) q
  change (L'.cov X (eP j)).val q = _ at hj
  have hd := PullbackConnections.scalar_chain F hF
    (InducedConnections.contractionSection B D H (e j)) X q
  change (f j).val q * (act T X (g j)).val q +
    (g j).val q * (act T X (f j)).val q =
    evaluationContraction ((act T X (f j)).val q • (eP j).val q) +
      evaluationContraction ((f j).val q • (L'.cov X (eP j)).val q)
  have hd' := hd.trans (evaluation_pointDerivative B C D K hK H L hL (e j)
    (F q) (SmoothManifolds.differential T S F hF q (X.val q)))
  change (act T X (g j)).val q = _ at hd'
  rw [hd', hj]
  simp only [map_smul, smul_eq_mul]
  rw [add_comm, mul_comm ((act T X (f j)).val q)]
  rfl

theorem complex_pointDerivative : complex_pointDerivativeType.{u,v,w} := by
  intro n k a M _ S ι E _ _ _ B J C hC s p v
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p v
  rw [← hX, ConnectionForms.pointDerivative_global B C,
    ConnectionForms.pointDerivative_global B C, hC X s]
  rfl

theorem complex_local_derivative : complex_local_derivativeType.{u,v,w} := by
  intro n k a M _ S ι E _ _ _ B J C hC U hU s t ht p v
  obtain ⟨s₀, hs₀⟩ := ConnectionForms.exists_section_representative B U hU
    (SmoothManifolds.SectionExtension.totalSection s.val)
    (SmoothManifolds.SectionExtension.totalSection_smooth B hU _ s.property) p.val p.property
  have ht₀ : ∀ᶠ q in 𝓝 p.val, (J.mulISection s₀).val q =
      SmoothManifolds.SectionExtension.totalSection t.val q := by
    filter_upwards [hU.mem_nhds p.property, hs₀] with q hq hq'
    change J.mulI q (s₀.val q) = _
    rw [hq', SmoothManifolds.SectionExtension.totalSection_of_mem _ q hq,
      SmoothManifolds.SectionExtension.totalSection_of_mem _ q hq, ht ⟨q, hq⟩]
  have hd₁ := ConnectionForms.pointDerivative_congr B C _ _ p.val
    ⟨J.mulISection s₀, Eventually.of_forall (fun _ => rfl)⟩ ht₀
  have hd₂ := ConnectionForms.pointDerivative_congr B C _ _ p.val
    ⟨s₀, Eventually.of_forall (fun _ => rfl)⟩ hs₀
  calc
    _ = pointDerivative C (J.mulISection s₀).val p.val v :=
      DFunLike.congr_fun hd₁.symm v
    _ = J.mulI p.val (pointDerivative C s₀.val p.val v) :=
      complex_pointDerivative J C hC s₀ p.val v
    _ = _ := congrArg (J.mulI p.val) (DFunLike.congr_fun hd₂ v)

theorem complex_along_map : complex_along_mapType.{u,v,w} := by
  intro n m k a b M N _ _ S T ι E _ _ _ B J C hC F hF P
  letI := P.space.topology
  intro D hD s
  let hJ (t : Section B) : SmoothSection B (fun p => J.mulI p (t.val p)) :=
    (J.mulISection t).property
  have hpar (X : Field S) (t : Section B) :
      C.cov X (InducedConnections.fiberLinearMapSection B B J.mulI hJ t) =
      InducedConnections.fiberLinearMapSection B B J.mulI hJ (C.cov X t) := hC X t
  have hs := InducedConnections.parallelMap_pullback_smooth B B J.mulI hJ F hF P P s
  refine ⟨hs, ?_⟩
  intro q v
  let t : Section P.space.bundle := ⟨_, hs⟩
  change pointDerivative D t.val q v = _
  obtain ⟨X, hX⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle T) q v
  rw [← hX, ConnectionForms.pointDerivative_global P.space.bundle D,
    ConnectionForms.pointDerivative_global P.space.bundle D]
  exact InducedConnections.parallelMap_pullback_derivative B B J.mulI hJ F hF P P
    C C hpar D D hD hD X s t (fun _ => rfl) q

private def coordinateMulI (k : ℕ) : Euclidean (k + k) →ₗ[ℝ] Euclidean (k + k) where
  toFun := modelI k
  map_add' x y := by
    funext j
    induction j using Fin.addCases <;>
      simp only [modelI, Fin.addCases_left, Fin.addCases_right, Pi.add_apply, neg_add]
  map_smul' a x := by
    funext j
    induction j using Fin.addCases <;>
      simp only [modelI, Fin.addCases_left, Fin.addCases_right, RingHom.id_apply,
        Pi.smul_apply, smul_neg]

private theorem coordinateMulI_left (k : ℕ) (j : Fin k) :
    coordinateMulI k (Pi.single (Fin.castAdd k j) 1) = Pi.single (Fin.natAdd k j) 1 := by
  change modelI k (Pi.single (Fin.castAdd k j) 1) = Pi.single (Fin.natAdd k j) 1
  funext i
  induction i using Fin.addCases <;>
    simp only [modelI, Fin.addCases_left, Fin.addCases_right, Pi.single_apply, Fin.ext_iff,
      Fin.val_castAdd, Fin.val_natAdd] <;>
    split_ifs <;> first | rfl | omega | norm_num

private theorem coordinateMulI_right (k : ℕ) (j : Fin k) :
    coordinateMulI k (Pi.single (Fin.natAdd k j) 1) = -Pi.single (Fin.castAdd k j) 1 := by
  change modelI k (Pi.single (Fin.natAdd k j) 1) = -Pi.single (Fin.castAdd k j) 1
  funext i
  induction i using Fin.addCases <;>
    simp only [modelI, Fin.addCases_left, Fin.addCases_right, Pi.single_apply, Pi.neg_apply,
      Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] <;>
    split_ifs <;> first | rfl | omega | norm_num

/-- Every chart of the given complex structure supplies an adapted frame. -/
theorem complex_chart_frame
    {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E} (J : ComplexStructure B)
    (i : ι) (p : B.baseSet i) (j : Fin k) :
    let e := SmoothManifolds.ConstantRankBundles.trivializationFrame B i
    e.section_ (Fin.natAdd k j) p = J.mulI p.val (e.section_ (Fin.castAdd k j) p) := by
  change (B.fiberCoordinates i p.val p.property).symm
      (Pi.basisFun ℝ (Fin (k + k)) (Fin.natAdd k j)) =
    J.mulI p.val ((B.fiberCoordinates i p.val p.property).symm
      (Pi.basisFun ℝ (Fin (k + k)) (Fin.castAdd k j)))
  rw [Pi.basisFun_apply, Pi.basisFun_apply, B.fiberCoordinates_symm_apply,
    B.fiberCoordinates_symm_apply, J.in_chart i p.val p.property]
  exact congrArg ((B.trivialization i).symm p.val) (coordinateMulI_left k j).symm

theorem complex_frame_matrix : complex_frame_matrixType.{u,v,w} := by
  intro n k a M _ S ι E _ _ _ B J C hC U hU e he p v x
  let coord : E p.val ≃ₗ[ℝ] Euclidean (k + k) := (e.basis p).equivFun
  have hb (i : Fin (k + k)) : coord (e.section_ i p) = Pi.single i 1 := by
    rw [← e.basis_eq]
    funext j
    exact ((e.basis p).equivFun_self i j).trans (by simp [Pi.single_apply, eq_comm])
  have hcoord : coord.toLinearMap.comp (J.mulI p.val) =
      (coordinateMulI k).comp coord.toLinearMap := by
    apply (e.basis p).ext
    intro i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.basis_eq]
    induction i using Fin.addCases with
    | left j => rw [← he p j, hb, hb, coordinateMulI_left]
    | right j =>
      rw [hb, coordinateMulI_right, he p j, J.square, map_neg, hb]
  let A := connectionMatrix C e p v
  have hcol (j : Fin k) : A.col (Fin.natAdd k j) =
      coordinateMulI k (A.col (Fin.castAdd k j)) := by
    have hD := complex_local_derivative J C hC
      ⟨e.section_ (Fin.castAdd k j), e.smooth _⟩
      ⟨e.section_ (Fin.natAdd k j), e.smooth _⟩ (fun q => he q j) p v
    change coord (pointDerivative C (SmoothManifolds.SectionExtension.totalSection
      (e.section_ (Fin.natAdd k j))) p.val v) =
        coordinateMulI k (coord (pointDerivative C (SmoothManifolds.SectionExtension.totalSection
          (e.section_ (Fin.castAdd k j))) p.val v))
    rw [hD]
    exact DFunLike.congr_fun hcoord _
  have hI (y : Euclidean (k + k)) : coordinateMulI k (coordinateMulI k y) = -y := by
    change modelI k (modelI k y) = -y
    funext i
    induction i using Fin.addCases <;>
      simp only [modelI, Fin.addCases_left, Fin.addCases_right, Pi.neg_apply]
  have hA : A.mulVecLin.comp (coordinateMulI k) = (coordinateMulI k).comp A.mulVecLin := by
    apply (Pi.basisFun ℝ (Fin (k + k))).ext
    intro i
    simp only [LinearMap.comp_apply, Pi.basisFun_apply, Matrix.mulVecLin_apply]
    induction i using Fin.addCases with
    | left j => rw [coordinateMulI_left, Matrix.mulVec_single_one, Matrix.mulVec_single_one, hcol]
    | right j =>
      rw [coordinateMulI_right, Matrix.mulVec_neg, Matrix.mulVec_single_one,
        Matrix.mulVec_single_one, hcol, hI]
  exact DFunLike.congr_fun hA x

theorem complex_local_frame_formula : complex_local_frame_formulaType.{u,v,w} := by
  intro n k a M _ S ι E _ _ _ B J C hC U hU e he s p v i
  let A := connectionMatrix C e p v
  have hcol (j : Fin k) : A.col (Fin.natAdd k j) =
      coordinateMulI k (A.col (Fin.castAdd k j)) := by
    have hj := complex_frame_matrix J C hC e he p v (Pi.single (Fin.castAdd k j) 1)
    change A.mulVec (coordinateMulI k (Pi.single (Fin.castAdd k j) 1)) =
      coordinateMulI k (A.mulVec (Pi.single (Fin.castAdd k j) 1)) at hj
    simpa only [coordinateMulI_left, Matrix.mulVec_single_one] using hj
  have hRe (j : Fin k) : A (Fin.castAdd k i) (Fin.natAdd k j) =
      -A (Fin.natAdd k i) (Fin.castAdd k j) := by
    have h := congrFun (hcol j) (Fin.castAdd k i)
    change A (Fin.castAdd k i) (Fin.natAdd k j) =
      modelI k (A.col (Fin.castAdd k j)) (Fin.castAdd k i) at h
    simpa only [modelI, Fin.addCases_left, Matrix.col, Matrix.transpose_apply] using h
  have hIm (j : Fin k) : A (Fin.natAdd k i) (Fin.natAdd k j) =
      A (Fin.castAdd k i) (Fin.castAdd k j) := by
    have h := congrFun (hcol j) (Fin.natAdd k i)
    change A (Fin.natAdd k i) (Fin.natAdd k j) =
      modelI k (A.col (Fin.castAdd k j)) (Fin.natAdd k i) at h
    simpa only [modelI, Fin.addCases_right, Matrix.col, Matrix.transpose_apply] using h
  let x := coefficients e s.val
  have hreal := ConnectionForms.local_frame_formula B C e s p v (Fin.castAdd k i)
  have himag := ConnectionForms.local_frame_formula B C e s p v (Fin.natAdd k i)
  dsimp only
  apply Complex.ext
  · simp only [Complex.add_re, Complex.re_sum, Complex.mul_re]
    rw [hreal, Fin.sum_univ_add]
    change _ + ((∑ j : Fin k, A (Fin.castAdd k i) (Fin.castAdd k j) * x p (Fin.castAdd k j)) +
      ∑ j : Fin k, A (Fin.castAdd k i) (Fin.natAdd k j) * x p (Fin.natAdd k j)) = _
    simp only [hRe, neg_mul, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rfl
  · simp only [Complex.add_im, Complex.im_sum, Complex.mul_im]
    rw [himag, Fin.sum_univ_add]
    change _ + ((∑ j : Fin k, A (Fin.natAdd k i) (Fin.castAdd k j) * x p (Fin.castAdd k j)) +
      ∑ j : Fin k, A (Fin.natAdd k i) (Fin.natAdd k j) * x p (Fin.natAdd k j)) = _
    simp only [hIm, Finset.sum_add_distrib]
    rw [add_comm (∑ j : Fin k, A (Fin.natAdd k i) (Fin.castAdd k j) * x p (Fin.castAdd k j))]

end Geo0702.BundleCalculus
