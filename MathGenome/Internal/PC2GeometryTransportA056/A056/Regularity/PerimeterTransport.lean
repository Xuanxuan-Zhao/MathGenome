import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.PerimeterTransport
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_VARIFOLD
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PerimeterSurface

import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_DE_GIORGI
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace ContDiff
namespace A056.PerimeterTransport
open PerimeterTransportSpec
variable {n m : ℕ} {U W s : Set (E n)} {μ : Measure U} {ν : U → E n}

lemma polarExists (ho : IsOpen U) (hb : IsBVLoc U (characteristic s)) :
    ∃ (μ : Measure U) (ν : U → E n), IsOutwardPolar s μ ν := by
  obtain ⟨D,hD⟩ := (bvVariation_theorem ho hb.1).1.mp hb
  obtain ⟨hr,⟨σ,hm,hu,hσ⟩,_⟩ := (bvVariation_theorem ho hb.1).2.1 D hD
  have := hr.2.1
  refine ⟨D.variation,-σ,hm.neg.aemeasurable,hu.mono fun x hx => by simpa using hx,
    D,hD,rfl,fun W A hA => ?_⟩
  have : IsFiniteMeasure (D.variation.restrict W.val) :=
    isFiniteMeasure_restrict.mpr (measure_mono subset_closure |>.trans_lt
      W.property.2.measure_lt_top).ne
  rw [hσ,withDensityᵥ_apply (BV.unitInt hm (ae_restrict_of_ae hu)) hA,
    Measure.restrict_restrict hA]
  simp only [Pi.neg_apply,integral_neg,neg_neg]

lemma cutPolar (ho : IsOpen U) (hp : IsOutwardPolar s μ ν) :
    HasLocallyFinitePerimeter U (s ∩ U) ∧ IsOutwardPolar (s ∩ U) μ ν := by
  obtain ⟨ha,hu,D,hg,he,hD⟩ := hp
  have hn : NullMeasurableSet (s ∩ U) (euclideanVolume n) := by
    obtain ⟨O,hO,hh⟩ := Surface.cover ho
    rw [← hO,inter_iUnion]
    refine NullMeasurableSet.iUnion fun i => ?_
    obtain ⟨hi,hk,hsub⟩ := hh i
    have h := (hg.1 _ hk hsub).aemeasurable.nullMeasurableSet_preimage
      (measurableSet_singleton (1 : ℝ))
    rw [show characteristic s ⁻¹' {1} = s by
      ext x
      by_cases hx : x ∈ s <;> simp [characteristic,hx]] at h
    exact (nullMeasurableSet_restrict hi.measurableSet.nullMeasurableSet).mp
      (h.mono_ac (Measure.restrict_mono_set _ subset_closure).absolutelyContinuous)
  have hp' : IsOutwardPolar (s ∩ U) μ ν := by
    refine ⟨ha,hu,D,⟨PerimeterScaling.charLoc hn,?_⟩,he,hD⟩
    intro X hX W hw
    rw [hg.2 X hX W hw,distributionalGradient,distributionalGradient]
    congr 1
    exact setIntegral_congr_fun ho.measurableSet fun x hx => by rw [PerimeterLimit.cutEq hx]
  exact ⟨(PerimeterScaling.consequences ho inter_subset_right hn hp').1,hp'⟩

lemma localTangent {S O : Set (E n)} {x : E n} {P : G n m}
    (ho : IsOpen O) (hx : x ∈ O) (ht : HasApproxTangent S x P) :
    HasApproxTangent (S ∩ O) x P := by
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), (S ∩ O) ∩ Metric.ball x r = S ∩ Metric.ball x r := by
    filter_upwards [Surface.small ho hx] with r hr
    rw [inter_assoc,inter_eq_self_of_subset_right hr]
  constructor
  · unfold setUpperDensity
    rw [limsup_congr (show setDensityRatio m (S ∩ O) x =ᶠ[𝓝[>] 0] setDensityRatio m S x by
      filter_upwards [he] with r h using by simp only [setDensityRatio,h])]
    exact ht.1
  · intro a ha
    apply (ht.2 a ha).congr'
    filter_upwards [he] with r h using by rw [h]
theorem similarity_conditional : similarity := by
  intro n U ho b Q r hr
  let f := fun x => b + r • Q x
  let g := fun y => r⁻¹ • Q.symm (y - b)
  have gf (x) : g (f x) = x := by simp [f,g,inv_smul_smul₀ hr.ne']
  have fg (y) : f (g y) = y := by simp [f,g,smul_inv_smul₀ hr.ne']
  have cf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have cg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have hw : IsOpen (f '' U) := by
    rw [show f '' U = g ⁻¹' U from Set.ext fun y =>
      ⟨by rintro ⟨x,hx,rfl⟩; exact show g (f x) ∈ U by rwa [gf],
        fun hy => ⟨g y,hy,fg y⟩⟩]
    exact ho.preimage cg.continuous
  refine ⟨⟨(f,g),ho,hw,mapsTo_image _ _,?_,⟨fun x _ => gf x,fun y _ => fg y⟩,
    (cf.of_le (by simp)).contDiffOn,(cg.of_le (by simp)).contDiffOn⟩,
    rfl,cf.contDiffOn,cg.contDiffOn,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact show g (f x) ∈ U by rwa [gf]
  intro x hx v
  let A := Q.toLinearIsometry.toContinuousLinearMap
  let B := Q.symm.toLinearIsometry.toContinuousLinearMap
  have df : HasFDerivAt f (r • A) x := (A.hasFDerivAt.const_smul r).const_add b
  have dg : HasFDerivAt g (r⁻¹ • B) (f x) :=
    (B.hasFDerivAt.comp _ ((hasFDerivAt_id (𝕜 := ℝ) (f x)).sub_const b)).const_smul r⁻¹
  change (|(fderiv ℝ f x).det| • (fderiv ℝ g (f x)).adjoint) v = _
  rw [df.fderiv,dg.fderiv,map_smulₛₗ,starRingEnd_apply,star_trivial,
    show B.adjoint = A from Q.symm.adjoint_eq_symm]
  have hd : |(r • A).det| = r ^ n := by
    change |LinearMap.det (r • Q.toLinearIsometry.toLinearMap)| = _
    rw [LinearMap.det_smul,abs_mul,abs_pow,abs_of_pos hr,
      ← LinearMap.normDet_eq_abs_det,LinearIsometry.normDet_eq_one,mul_one]
    simp [E]
  rw [hd,smul_apply,smul_apply,smul_smul]
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ k => rw [pow_succ,mul_inv_cancel_right₀ hr.ne']; rfl

lemma projection {P : G n m} {v : E n} (hu : ‖v‖ = 1)
    (he : (planeSubspace P : Set (E n)) = {z | ⟪z,v⟫ = 0}) (z : E n) :
    P.val z = z - ⟪v,z⟫ • v := by
  rw [plane_projection]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change _ ∈ (planeSubspace P : Set (E n))
    rw [he,mem_ofPred,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      hu,real_inner_comm v z]
    simp
  · intro w hw
    have hw' : ⟪w,v⟫ = 0 := show w ∈ {z | ⟪z,v⟫ = 0} from he ▸
      (show w ∈ (planeSubspace P : Set (E n)) from hw)
    rw [sub_sub_cancel,real_inner_smul_left,real_inner_comm w v,hw',mul_zero]

lemma boundaryPresentation (dg : deGiorgiSpec) (ho : IsOpen U) (hn : n = m+1)
    (hp : IsOutwardPolar s μ ν) :
    μ.map Subtype.val = (H m).restrict (reducedBoundary μ ν) ∧
    ∃ (T : E n → G n m) (R : Varifold U m),
      R.Represents (reducedBoundary μ ν) (fun _ => 1) T ∧ R.weight = μ ∧
      (∀ᵐ x ∂μ, x.val ∈ reducedBoundary μ ν ∧ ν x = reducedNormal μ ν x.val ∧
        HasApproxTangent (reducedBoundary μ ν) x.val (T x.val) ∧
        ∀ v, (T x.val).val v = v - ⟪ν x,v⟫ • ν x) := by
  classical
  subst n
  have := ho.locallyCompactSpace
  have := (PerimeterLimit.radon ho hp).2.1
  obtain ⟨hs,hp'⟩ := cutPolar ho hp
  obtain ⟨hr,ht,he,_⟩ := dg ho hs hp'
  simp only [Nat.add_sub_cancel] at hr ht he
  refine ⟨he,?_⟩
  let S := reducedBoundary μ ν
  have hsub : S ⊆ U := fun _ hx => hx.1.choose
  have hS : MeasurableSet S := (reducedBorel ho hs hp').1
  obtain ⟨T₀,_,_⟩ := VarifoldTheory.tangents (Nat.le_succ m) hS.nullMeasurableSet hr
  let good := fun (x : E (m+1)) (P : G (m+1) m) =>
    HasApproxTangent S x P ∧ (planeSubspace P : Set (E (m+1))) =
      {z | ⟪z,reducedNormal μ ν x⟫ = 0}
  let T := fun x => if h : ∃ P, good x P then h.choose else T₀ x
  have ha : ∀ᵐ x ∂(H m).restrict S, good x (T x) := by
    filter_upwards [ht] with x hx
    obtain ⟨P,h₁,h₂,_⟩ := hx
    have h : ∃ P, good x P := ⟨P,h₁,h₂⟩
    exact show good x (if h : ∃ P, good x P then h.choose else T₀ x) by
      rw [dite_eq_left h]; exact h.choose_spec
  have hc : HasChartTangents S T := by
    obtain ⟨O,hO,hcov⟩ := Surface.cover ho
    refine ⟨fun i => S ∩ O i,?_,fun i => ⟨inter_subset_left,?_,?_⟩⟩
    · rw [← inter_iUnion,hO,inter_eq_self_of_subset_left hsub,sdiff_self,measure_empty]
    · have hf := Surface.finite (μ := μ) ho (hcov i).2.1 (hcov i).2.2
      rw [he,Measure.restrict_apply (hcov i).1.measurableSet,inter_comm] at hf
      exact hf
    · have hz := ae_iff.mp ha
      rw [Measure.restrict_apply' hS] at hz
      apply measure_mono_null _ hz
      intro x hx
      exact ⟨fun hg => hx.2 (localTangent (hcov i).1 hx.1.2 hg.1),hx.1.1⟩
  have hem := MeasurableEmbedding.subtype_coe ho.measurableSet
  have hw : surfaceWeight m S (fun _ : U => 1) = μ := by
    unfold surfaceWeight surfaceMeasure
    rw [show (H m).restrict S = μ.map Subtype.val from he.symm,hem.comap_map]
    simp only [ENNReal.ofReal_one]
    exact withDensity_one
  obtain ⟨R,hR⟩ := VarifoldTheory.realization (θ := fun _ : U => 1) ho (Nat.le_succ m)
    hsub hS.nullMeasurableSet hr hc aemeasurable_const (Eventually.of_forall fun _ => one_pos)
    (by rw [hw]; infer_instance)
  refine ⟨T,R,hR,hR.weight_eq.trans hw,?_⟩
  have hgood : ∀ᵐ x ∂μ, good x.val (T x.val) := hem.ae_map_iff.mp (he.symm ▸ ha)
  filter_upwards [hgood,Surface.carried ho hp,hp.2.1] with x hx hy hu
  refine ⟨hy.1,hy.2,hx.1,projection hu ?_⟩
  rw [hy.2]
  exact hx.2

theorem existence_conditional (dg : deGiorgiSpec) : existence := by
  intro m U s ho _ hb
  obtain ⟨μ,ν,hp⟩ := polarExists ho hb
  obtain ⟨_,T,R,hR,hw,ha⟩ := boundaryPresentation dg ho (m := m) rfl hp
  refine ⟨R,rfl,ν,(fun x => T x.val),hw.symm ▸ hp,?_,?_,?_⟩
  · have hm := hR.1.graph_aemeasurable
    rw [← hR.weight_eq] at hm
    exact hm.snd
  · rw [hw]
    exact ha.mono fun x h => h.2.2.2
  · rw [hR.2,tangentGraphMeasure,← hR.weight_eq]

theorem structureLaw_conditional (dg : deGiorgiSpec) : structureLaw := by
  rintro n m U s V ⟨hn,ν,P,hp,hm,he,hval⟩
  obtain ⟨hs,T,R,hR,hw,ha⟩ := boundaryPresentation dg V.property.1 hn hp
  have pres : V.Represents (reducedBoundary V.weight ν) (fun _ => 1) T := by
    refine ⟨hR.1,?_⟩
    rw [hval,tangentGraphMeasure,← hR.weight_eq,hw]
    apply Measure.map_congr
    filter_upwards [ha,he] with x hx hy
    refine Prod.ext rfl (Subtype.ext (ContinuousLinearMap.ext fun z => ?_))
    exact (hy z).trans (hx.2.2.2 z).symm
  refine ⟨⟨_,_,_,pres,Eventually.of_forall fun x => ⟨1,by simp⟩⟩,?_,ν,T,hp,pres,hs,ha⟩
  obtain ⟨_,_,D,hg,hd,_⟩ := hp
  exact ⟨D,hg,hd⟩

lemma sylvester {L K : Type} [AddCommGroup L] [AddCommGroup K] [Module ℝ L] [Module ℝ K]
    [FiniteDimensional ℝ L] [FiniteDimensional ℝ K] (a : L →ₗ[ℝ] K) (b : K →ₗ[ℝ] L) :
    LinearMap.det (LinearMap.id + a.comp b) = LinearMap.det (LinearMap.id + b.comp a) := by
  classical
  let l := Module.finBasis ℝ L
  let k := Module.finBasis ℝ K
  rw [← LinearMap.det_toMatrix k,← LinearMap.det_toMatrix l,map_add,map_add,
    LinearMap.toMatrix_id,LinearMap.toMatrix_id,LinearMap.toMatrix_comp _ l,
    LinearMap.toMatrix_comp _ k,Matrix.det_one_add_mul_comm]

lemma inverseDeriv (F : C1Diffeomorphism U W) {x : E n} (hx : x ∈ U) :
    (fderiv ℝ F.val.2 (F.val.1 x)).comp (fderiv ℝ F.val.1 x) = ContinuousLinearMap.id ℝ _ := by
  obtain ⟨⟨f,g⟩,hu,hw,hf,hg,hi,df,dg⟩ := F
  have he : g ∘ f =ᶠ[𝓝 x] id := Filter.mem_of_superset (hu.mem_nhds hx) fun _ h => hi.1 h
  have e := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x ((dg.differentiableOn one_ne_zero).differentiableAt (hw.mem_nhds (hf hx)))
    ((df.differentiableOn one_ne_zero).differentiableAt (hu.mem_nhds hx)), fderiv_id] at e
  exact e

-- Sylvester reduces the Gram determinant on the hyperplane to an ambient
-- determinant. Factoring out A* A leaves a rank-one perturbation of the identity.
open LinearMap in
lemma gramNormal (A B : E n →ₗ[ℝ] E n) (h : B.comp A = LinearMap.id)
    (S : Submodule ℝ (E n)) (v : E n) (hv : ‖v‖ = 1)
    (hp : ∀ z, S.starProjection z = z - ⟪v,z⟫ • v) :
    (A.comp S.subtype).normDet = |A.det| * ‖B.adjoint v‖ := by
  let M := A.adjoint.comp A
  let p := S.orthogonalProjectionOnto.toLinearMap
  let i := S.subtype
  let w := B.comp B.adjoint v
  let u := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (w - v)
  let q := (innerSL ℝ v).toLinearMap
  have ha : A.comp B = LinearMap.id := by
    have hi : Function.Injective A := Function.LeftInverse.injective (g := B)
      fun z => DFunLike.congr_fun h z
    ext1 y
    obtain ⟨z,rfl⟩ := LinearMap.surjective_of_injective hi y
    exact congrArg A (DFunLike.congr_fun h z)
  have hw : M w = v := by
    change A.adjoint ((A.comp B) (B.adjoint v)) = _
    rw [ha,id_apply,← comp_apply,← adjoint_comp,h,adjoint_id,id_apply]
  have eq : LinearMap.id + ((M - LinearMap.id).comp i).comp p =
      M.comp (LinearMap.id + u.comp q) := by
    ext1 z
    have hi : i (p z) = z - ⟪v,z⟫ • v := hp z
    change z + (M (i (p z)) - i (p z)) = M (z + ⟪v,z⟫ • (w - v))
    rw [hi,map_sub,map_smul,map_add,map_smul,map_sub,hw,smul_sub]
    abel
  have eq' : LinearMap.id + p.comp ((M - LinearMap.id).comp i) =
      (A.comp S.subtype).adjoint.comp (A.comp S.subtype) := by
    have hi : i.adjoint = p := by
      change S.subtypeL.toLinearMap.adjoint = _
      rw [ContinuousLinearMap.adjoint_toLinearMap,Submodule.adjoint_subtypeL]
    rw [adjoint_comp]
    ext1 z
    change z + p (M (i z) - i z) = i.adjoint (M (i z))
    have hz : p (i z) = z := Subtype.ext (Submodule.starProjection_eq_self_iff.mpr z.property)
    rw [hi,map_sub,hz,add_sub_cancel]
  have hd : LinearMap.det (LinearMap.id + u.comp q) = ‖B.adjoint v‖ ^ 2 := by
    rw [sylvester,LinearMap.det_ring]
    change 1 + ⟪v,(1 : ℝ) • (w - v)⟫ = _
    rw [one_smul,inner_sub_right,real_inner_self_eq_norm_sq,hv]
    have e : ⟪v,w⟫ = ‖B.adjoint v‖ ^ 2 := by
      change ⟪v,B (B.adjoint v)⟫ = _
      rw [← adjoint_inner_left,real_inner_self_eq_norm_sq]
    rw [e,one_pow,add_sub_cancel]
  have sqDet {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
      (L : D →ₗ[ℝ] E n) : L.normDet ^ 2 = LinearMap.det (L.adjoint.comp L) := L.normDet_sq
  rw [← sq_eq_sq₀ (normDet_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _)),
    sqDet,← eq',← sylvester,eq,det_comp,hd,mul_pow,← normDet_eq_abs_det,sqDet]

theorem jacobian_conditional : jacobian := by
  intro n m U W F x P v hv hp
  let A := fderiv ℝ F.val.1 x.val
  let B := fderiv ℝ F.val.2 (F.val.1 x.val)
  have h : B.toLinearMap.comp A.toLinearMap = LinearMap.id :=
    congrArg ContinuousLinearMap.toLinearMap (inverseDeriv F x.property)
  have he := gramNormal A.toLinearMap B.toLinearMap h (planeSubspace P) v hv
    (by rw [← plane_projection]; exact hp)
  rw [ContinuousLinearMap.adjoint_toLinearMap] at he
  rw [normalMap,smul_apply,norm_smul,Real.norm_eq_abs,abs_abs,planeJacobian,
    GramVolumes.column_eq]
  exact he.symm

abbrev EndE (n : ℕ) := E n →L[ℝ] E n

-- Differentiate the determinant in basis columns. Pulling each replacement
-- column back through B gives one diagonal entry of B D(u).
lemma jacobi {A : E n → EndE n} {x : E n} {D : E n →L[ℝ] EndE n}
    (h : HasFDerivAt A D x) (B : EndE n) (hi : (A x).comp B = ContinuousLinearMap.id ℝ _) :
    ∃ d : E n →L[ℝ] ℝ, HasFDerivAt (fun z => |(A z).det|) d x ∧
      ∀ u, d u = |(A x).det| * LinearMap.trace ℝ (E n) (B.comp (D u)).toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ |>.toBasis
  let V := fun y i => A y (b i)
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin n => E n) ℝ :=
    ⟨b.det.toMultilinearMap,b.continuous_toMatrix.matrix_det⟩
  let R := ContinuousLinearMap.pi (fun i => D.flip (b i))
  have hv : HasFDerivAt V R x := by
    apply hasFDerivAt_pi.mpr
    intro i
    simpa using h.clm_apply (hasFDerivAt_const (b i) x (𝕜 := ℝ))
  have hdet : (fun y => (A y).det) = L ∘ V := by
    funext y
    change _ = b.det ((A y).toLinearMap ∘ b)
    rw [b.det_comp,b.det_self,mul_one]
  let d := (L.linearDeriv (V x)).comp R
  have hd : HasFDerivAt (fun y => (A y).det) d x := by
    rw [hdet]
    exact (L.hasFDerivAt _).comp x hv
  have formula (u : E n) : d u =
      (A x).det * LinearMap.trace ℝ (E n) (B.comp (D u)).toLinearMap := by
    unfold d
    rw [ContinuousLinearMap.comp_apply,ContinuousMultilinearMap.linearDeriv_apply,
      LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    let w := B (D u (b i))
    have ev : Function.update (V x) i (R u i) =
        (A x).toLinearMap ∘ Function.update (⇑b) i w := by
      funext j
      by_cases hj : j = i
      · subst j
        simp only [Function.update_self,Function.comp_apply]
        exact (DFunLike.congr_fun hi (D u (b i))).symm
      · simp only [Function.update_of_ne hj,Function.comp_apply]; rfl
    rw [ev]
    change b.det ((A x).toLinearMap ∘ _) = _ * LinearMap.toMatrix b b _ i i
    rw [b.det_comp,LinearMap.toMatrix_apply]
    congr 1
    have ec : b.det.toMultilinearMap.toLinearMap b i = b.coord i := by
      apply b.ext
      intro j
      by_cases hj : j = i
      · subst j
        simp [b.det_self]
      · rw [MultilinearMap.toLinearMap_apply]
        change b.det _ = _
        rw [b.det.map_eq_zero_of_eq _ (i := j) (j := i) (by simp [hj]) hj]
        simp [Ne.symm hj]
    exact DFunLike.congr_fun ec w
  have ne : (A x).det ≠ 0 := by
    have e := congrArg (fun f : EndE n => f.toLinearMap.det) hi
    change LinearMap.det ((A x).toLinearMap.comp B.toLinearMap) = LinearMap.det LinearMap.id at e
    rw [LinearMap.det_comp,LinearMap.det_id] at e
    exact left_ne_zero_of_mul_eq_one e
  rcases lt_or_gt_of_ne ne with hn|hp
  · refine ⟨-d,hd.neg.congr_of_eventuallyEq ?_,fun u => ?_⟩
    · filter_upwards [hd.continuousAt.eventually (gt_mem_nhds hn)] with z hz using abs_of_neg hz
    · rw [neg_apply,formula,abs_of_neg hn,neg_mul]
  · refine ⟨d,hd.congr_of_eventuallyEq ?_,fun u => ?_⟩
    · filter_upwards [hd.continuousAt.eventually (lt_mem_nhds hp)] with z hz using abs_of_pos hz
    · rw [formula,abs_of_pos hp]

lemma rightInverseDeriv (F : C1Diffeomorphism U W) {x : E n} (hx : x ∈ U) :
    (fderiv ℝ F.val.1 x).comp (fderiv ℝ F.val.2 (F.val.1 x)) = ContinuousLinearMap.id ℝ _ := by
  let A := fderiv ℝ F.val.1 x
  let B := fderiv ℝ F.val.2 (F.val.1 x)
  have h : Function.LeftInverse B A := fun z => DFunLike.congr_fun (inverseDeriv F hx) z
  ext1 y
  obtain ⟨z,rfl⟩ := LinearMap.surjective_of_injective (f := A.toLinearMap) h.injective y
  exact congrArg A (h z)

lemma traceFormula (A B C D L : EndE n)
    (h : B.comp A = ContinuousLinearMap.id ℝ _)
    (e : A.comp L + D = C.comp A) :
    LinearMap.trace ℝ (E n) L.toLinearMap +
      LinearMap.trace ℝ (E n) (B.comp D).toLinearMap = LinearMap.trace ℝ (E n) C.toLinearMap := by
  rw [← map_add]
  have h' : L.toLinearMap + (B.comp D).toLinearMap =
      (B.comp C).toLinearMap.comp A.toLinearMap := by
    ext1 z
    have he := congrArg B (DFunLike.congr_fun e z)
    change B (A (L z) + D z) = B (C (A z)) at he
    rw [map_add,← ContinuousLinearMap.comp_apply,h] at he
    exact he
  rw [h',LinearMap.trace_comp_comm']
  congr 1
  ext1 z
  have ha : Function.LeftInverse B A := fun t => DFunLike.congr_fun h t
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective (f := A.toLinearMap) ha.injective (C z)
  change A (B (C z)) = C z
  rw [← hy]
  exact congrArg A (ha y)

-- Differentiate A Z = Y ∘ f. Hessian symmetry identifies the extra trace
-- in the product rule with the derivative of the Jacobian divided by its value.
theorem piola_conditional : piola := by
  intro n U W F hf hg Y hY x hx
  let f := F.val.1
  let A := fderiv ℝ f
  let B := fun z => fderiv ℝ F.val.2 (f z)
  let Z := fun z => B z (Y (f z))
  let D := fderiv ℝ A x
  let L := fderiv ℝ Z x
  let C := fderiv ℝ Y (f x)
  have ho := F.property.1
  have cf := hf.contDiffAt (ho.mem_nhds hx)
  have cg := hg.contDiffAt (F.property.2.1.mem_nhds (F.property.2.2.1 hx))
  have df : HasFDerivAt f (A x) x := (cf.differentiableAt (by simp)).hasFDerivAt
  have da : HasFDerivAt A D x :=
    ((cf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have db : DifferentiableAt ℝ B x :=
    ((cg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).comp x df.differentiableAt
  have dy : HasFDerivAt (Y ∘ f) (C.comp (A x)) x :=
    (hY.1.differentiable one_ne_zero _).hasFDerivAt.comp x df
  have dz : HasFDerivAt Z L x := (db.clm_apply dy.differentiableAt).hasFDerivAt
  have he : (fun z => A z (Z z)) =ᶠ[𝓝 x] Y ∘ f := by
    filter_upwards [ho.mem_nhds hx] with z hz
    exact DFunLike.congr_fun (rightInverseDeriv F hz) (Y (f z))
  have eq := ((da.clm_apply dz).congr_of_eventuallyEq he.symm).unique dy
  have symm : D.flip (Z x) = D (Z x) := by
    ext1 z
    exact cf.isSymmSndFDerivAt (by simp) z (Z x)
  rw [symm] at eq
  have ht := traceFormula _ _ _ _ _ (inverseDeriv F hx) eq
  obtain ⟨d,hd,hd'⟩ := jacobi da (B x) (rightInverseDeriv F hx)
  have hfun : (fun z => (normalMap F z).adjoint (Y (F.val.1 z))) =
      (fun z => |(A z).det|) • Z := by
    funext z
    simp [normalMap,A,Z,B,f]
  rw [hfun,divergence,(hd.smul dz).fderiv]
  change LinearMap.trace ℝ (E n) (|(A x).det| • L.toLinearMap + d.toLinearMap.smulRight (Z x)) =
    |(A x).det| * LinearMap.trace ℝ (E n) C.toLinearMap
  rw [map_add,map_smul,LinearMap.trace_smulRight,smul_eq_mul]
  change _ + d (Z x) = _
  rw [hd',← mul_add]
  exact congrArg (|(A x).det| * ·) ht

variable (F : C1Diffeomorphism U W)

lemma detNe {x : E n} (hx : x ∈ U) : (fderiv ℝ F.val.1 x).det ≠ 0 := by
  have e := congrArg (fun f : EndE n => f.toLinearMap.det) (rightInverseDeriv F hx)
  change LinearMap.det ((fderiv ℝ F.val.1 x).toLinearMap.comp
    (fderiv ℝ F.val.2 (F.val.1 x)).toLinearMap) = LinearMap.det LinearMap.id at e
  rw [LinearMap.det_comp,LinearMap.det_id] at e
  exact left_ne_zero_of_mul_eq_one e

lemma absDetSmooth (hf : ContDiffOn ℝ ∞ F.val.1 U) {x : E n} (hx : x ∈ U) :
    ContDiffAt ℝ 1 (fun z => |(fderiv ℝ F.val.1 z).det|) x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ |>.toBasis
  let V := fun y i => fderiv ℝ F.val.1 y (b i)
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin n => E n) ℝ :=
    ⟨b.det.toMultilinearMap,b.continuous_toMatrix.matrix_det⟩
  have h : ContDiffAt ℝ 1 (fun z => (fderiv ℝ F.val.1 z).det) x := by
    have he : (fun z => (fderiv ℝ F.val.1 z).det) = L ∘ V := by
      funext z
      change _ = b.det ((fderiv ℝ F.val.1 z).toLinearMap ∘ b)
      rw [b.det_comp,b.det_self,mul_one]
    rw [he]
    exact L.contDiffAt.comp x (contDiffAt_pi.mpr fun i =>
      ((hf.contDiffAt (F.property.1.mem_nhds hx)).fderiv_right (by simp)).clm_apply contDiffAt_const)
  rcases lt_or_gt_of_ne (detNe F hx) with hn|hp
  · apply h.neg.congr_of_eventuallyEq
    filter_upwards [h.continuousAt.eventually (gt_mem_nhds hn)] with z hz using abs_of_neg hz
  · apply h.congr_of_eventuallyEq
    filter_upwards [h.continuousAt.eventually (lt_mem_nhds hp)] with z hz using abs_of_pos hz

lemma pullAction (hf : ContDiffOn ℝ ∞ F.val.1 U) (hg : ContDiffOn ℝ ∞ F.val.2 W)
    (s : Set (E n)) (Y : E n → E n) (hy : IsBVTest W Y) :
    ∃ X, IsBVTest U X ∧
      (∀ x ∈ U, X x = (normalMap F x).adjoint (Y (F.val.1 x))) ∧
      BV.action (characteristic (F.val.1 '' (s ∩ U))) Y = BV.action (characteristic s) X := by
  classical
  obtain ⟨ho,hw,hm,hm',hi,_⟩ := F.property
  have bij := hi.bijOn hm hm'
  let Z := fun x => (normalMap F x).adjoint (Y (F.val.1 x))
  let X := U.indicator Z
  have he (x) (hx : x ∈ U) : X =ᶠ[𝓝 x] Z := by
    filter_upwards [ho.mem_nhds hx] with y hy using indicator_of_mem hy _
  have hk := hy.2.1.isCompact.image_of_continuousOn (hg.continuousOn.mono hy.2.2)
  have hs : tsupport X ⊆ F.val.2 '' tsupport Y := by
    apply closure_minimal _ hk.isClosed
    intro x hx
    have hu : x ∈ U := by
      by_contra hn
      exact hx (indicator_of_notMem hn _)
    refine ⟨F.val.1 x,?_,hi.1 hu⟩
    by_contra hn
    apply hx
    rw [(he x hu).eq_of_nhds]
    simp [Z,image_eq_zero_of_notMem_tsupport hn]
  have hsub : tsupport X ⊆ U := hs.trans (image_subset_iff.mpr fun _ hy' => hm' (hy.2.2 hy'))
  refine ⟨X,⟨contDiff_iff_contDiffAt.mpr ?_,hk.of_isClosed_subset isClosed_closure hs,hsub⟩,
    fun x hx => (he x hx).eq_of_nhds,?_⟩
  · intro x
    by_cases hx : x ∈ U
    · apply ContDiffAt.congr_of_eventuallyEq _ (he x hx)
      have cf : ContDiffAt ℝ 1 F.val.1 x := (hf.contDiffAt (ho.mem_nhds hx)).of_le (by simp)
      have cg := (hg.contDiffAt (hw.mem_nhds (hm hx))).fderiv_right (m := 1) (by simp)
      simp only [Z,normalMap,map_smulₛₗ,starRingEnd_apply,star_trivial,
        ContinuousLinearMap.adjoint_adjoint,smul_apply]
      exact (absDetSmooth F hf hx).smul
        ((cg.comp x cf).clm_apply (hy.1.contDiffAt.comp x cf))
    · apply (contDiffAt_const (c := (0 : E n))).congr_of_eventuallyEq
      have hn : x ∉ tsupport X := mt (@hsub x) hx
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy'
        using image_eq_zero_of_notMem_tsupport hy'
  · have df := fun x hx => ((hf.differentiableOn (by simp)).differentiableAt
        (ho.mem_nhds (show x ∈ U from hx))).hasFDerivAt.hasFDerivWithinAt (s := U)
    rw [← BV.action_eq _ hy.2.2,← BV.action_eq _ hsub]
    have cov := integral_image_eq_integral_abs_det_fderiv_smul (euclideanVolume n)
      ho.measurableSet df bij.injOn
      (fun y => characteristic (F.val.1 '' (s ∩ U)) y * divergence Y y)
    rw [bij.image_eq] at cov
    rw [cov]
    apply setIntegral_congr_fun ho.measurableSet
    intro x hx
    have hc : characteristic (F.val.1 '' (s ∩ U)) (F.val.1 x) = characteristic s x := by
      have iff : F.val.1 x ∈ F.val.1 '' (s ∩ U) ↔ x ∈ s :=
        ⟨by rintro ⟨y,hy,e⟩; exact bij.injOn hy.2 hx e ▸ hy.1,
          fun h => ⟨x,⟨h,hx⟩,rfl⟩⟩
      by_cases h : x ∈ s <;> simp [characteristic,iff,h]
    have hd : divergence X x = divergence Z x := by rw [divergence,divergence,(he x hx).fderiv_eq]
    dsimp only
    rw [hd,hc,show divergence Z x = _ from piola_conditional F hf hg Y hy x hx,smul_eq_mul,
      mul_left_comm]

def baseHomeo : U ≃ₜ W where
  toFun x := ⟨F.val.1 x,F.property.2.2.1 x.property⟩
  invFun y := ⟨F.val.2 y,F.property.2.2.2.1 y.property⟩
  left_inv x := Subtype.ext (F.property.2.2.2.2.1.1 x.property)
  right_inv y := Subtype.ext (F.property.2.2.2.2.1.2 y.property)
  continuous_toFun := F.property.2.2.2.2.2.1.continuousOn.domRestrict.subtype_mk _
  continuous_invFun := F.property.2.2.2.2.2.2.continuousOn.domRestrict.subtype_mk _

lemma normalContinuous : Continuous (fun x : U => normalMap F x) := by
  have ca := (F.property.2.2.2.2.2.1.continuousOn_fderiv_of_isOpen F.property.1 le_rfl).domRestrict
  have cb := (F.property.2.2.2.2.2.2.continuousOn_fderiv_of_isOpen F.property.2.1 le_rfl).domRestrict
  exact (ContinuousLinearMap.continuous_det.comp ca).abs.smul
    (ContinuousLinearMap.adjoint.continuous.comp (cb.comp (baseHomeo F).continuous))

lemma normalPlane (x : U) (P : G n m) (v : E n) (hv : ‖v‖ = 1)
    (hp : ∀ z, P.val z = z - ⟪v,z⟫ • v) :
    let a := normalMap F x v
    let w := ‖a‖⁻¹ • a
    a ≠ 0 ∧ ‖w‖ = 1 ∧
      ∀ z, (planeImage (fderiv ℝ F.val.1 x) P).val z = z - ⟪w,z⟫ • w := by
  let A := fderiv ℝ F.val.1 x
  let B := fderiv ℝ F.val.2 (F.val.1 x)
  let a := normalMap F x v
  let w := ‖a‖⁻¹ • a
  have hi : Function.LeftInverse B A := fun z => DFunLike.congr_fun (inverseDeriv F x.property) z
  have hdet := abs_pos.mpr (detNe F x.property)
  have ev (z) : ⟪a,A z⟫ = |A.det| * ⟪v,z⟫ := by
    change ⟪|A.det| • B.adjoint v,A z⟫ = _
    rw [real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left,hi z]
  have ha : a ≠ 0 := by
    intro he
    have hh := ev v
    rw [he,inner_zero_left,real_inner_self_eq_norm_sq,hv,one_pow,mul_one] at hh
    exact hdet.ne hh
  have hn := norm_pos_iff.mpr ha
  have hw : ‖w‖ = 1 := by simp [w,norm_smul,hn.ne']
  refine ⟨ha,hw,projection hw ?_⟩
  rw [GrassmannPush.image_space _ _ hi.injective]
  ext z
  obtain ⟨y,rfl⟩ := LinearMap.surjective_of_injective (f := A.toLinearMap) hi.injective z
  change A y ∈ (planeSubspace P).map A.toLinearMap ↔ ⟪A y,w⟫ = 0
  rw [real_inner_comm w,show w = _ from rfl,real_inner_smul_left,ev]
  rw [mul_eq_zero,inv_eq_zero,or_iff_right hn.ne',mul_eq_zero,or_iff_right hdet.ne']
  have iff : y ∈ planeSubspace P ↔ ⟪v,y⟫ = 0 := by
    rw [← Submodule.starProjection_eq_self_iff,← plane_projection,hp,sub_eq_self,
      smul_eq_zero,or_iff_left (norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero))]
  exact ⟨by rintro ⟨t,ht,e⟩; exact iff.mp (hi.injective e ▸ ht),fun h => ⟨y,iff.mpr h,rfl⟩⟩

lemma normalMeas (h : AEMeasurable ν μ) :
    AEMeasurable (fun x : U => normalMap F x (ν x)) μ := by
  have hc : Continuous (fun p : U × E n => normalMap F p.1 p.2) :=
    ((normalContinuous F).comp continuous_fst).clm_apply continuous_snd
  have hm : AEMeasurable (fun x : U => (x,ν x)) μ := aemeasurable_id.prodMk h
  have hm' := hc.measurable.comp_aemeasurable hm
  exact hm'

-- Push the graph and the weighted base together, using a.e. measurable fields.
lemma graphPush (V : Varifold U m) (T : U → G n m) (hT : AEMeasurable T V.weight)
    (he : V.val = V.weight.map (fun x => (x,T x)))
    (a : U → E n) (ha : AEMeasurable a V.weight)
    (hj : ∀ᵐ x ∂V.weight, ‖a x‖ = planeJacobian (fderiv ℝ F.val.1 x) (T x)) :
    let f := baseHomeo F
    let M := (V.weight.withDensity (fun x => ENNReal.ofReal ‖a x‖)).map f
    let S := fun y : W => planeImage (fderiv ℝ F.val.1 (f.symm y)) (T (f.symm y))
    AEMeasurable S M ∧ V.push F = M.map (fun y => (y,S y)) := by
  let f := baseHomeo F
  let b := fun x => ENNReal.ofReal ‖a x‖
  let M := (V.weight.withDensity b).map f
  let S := fun y : W => planeImage (fderiv ℝ F.val.1 (f.symm y)) (T (f.symm y))
  let G₀ := fun x : U => (x,T x)
  let H₀ := fun y : W => (y,S y)
  have hG : AEMeasurable G₀ V.weight := aemeasurable_id.prodMk hT
  obtain ⟨hc,hj'⟩ := GrassmannPush.bundle_continuous (m := m) F
  have eq : H₀ ∘ f = bundleMap F ∘ G₀ := by
    funext x
    refine Prod.ext rfl ?_
    change planeImage (fderiv ℝ F.val.1 (f.symm (f x))) (T (f.symm (f x))) = _
    rw [f.symm_apply_apply]
    rfl
  have hm : AEMeasurable (H₀ ∘ f) V.weight := eq.symm ▸ hc.measurable.comp_aemeasurable hG
  have hH : AEMeasurable H₀ M :=
    f.measurableEmbedding.aemeasurable_map_iff.mpr
      (hm.mono_ac (withDensity_absolutelyContinuous _ _))
  refine ⟨hH.snd,Measure.ext_of_lintegral _ fun φ hφ => ?_⟩
  change (∫⁻ z, φ z ∂V.push F) = ∫⁻ z, φ z ∂M.map H₀
  erw [GrassmannPush.push_test V F φ hφ,he,
    lintegral_map' ((hφ.comp hc.measurable).mul hj'.measurable.ennreal_ofReal).aemeasurable hG,
    lintegral_map' hφ.aemeasurable hH]
  have hm' : AEMeasurable (fun y => φ (H₀ y)) M := hφ.comp_aemeasurable hH
  erw [show M = (V.weight.withDensity b).map f from rfl,lintegral_map' hm' f.measurable.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul₀ ha.norm.ennreal_ofReal (hφ.comp_aemeasurable hm)]
  apply lintegral_congr_ae
  filter_upwards [hj] with x hx
  change φ ((bundleMap F ∘ G₀) x) * ENNReal.ofReal (planeJacobian (fderiv ℝ F.val.1 x) (T x)) =
    ENNReal.ofReal ‖a x‖ * φ ((H₀ ∘ f) x)
  rw [eq,hx,mul_comm]

lemma imagePolar (hf : ContDiffOn ℝ ∞ F.val.1 U) (hg : ContDiffOn ℝ ∞ F.val.2 W)
    (hs : NullMeasurableSet s (euclideanVolume n)) (hp : IsOutwardPolar s μ ν)
    {M : Measure W} (hr : IsRadon M) {w : W → E n} (hw : AEMeasurable w M)
    (hu : ∀ᵐ y ∂M, ‖w y‖ = 1)
    (hm : M = (μ.withDensity (fun x : U => ENNReal.ofReal ‖normalMap F x (ν x)‖)).map (baseHomeo F))
    (he : ∀ᵐ x : U ∂μ, ‖normalMap F x (ν x)‖ • w (baseHomeo F x) = normalMap F x (ν x)) :
    HasLocallyFinitePerimeter W (F.val.1 '' (s ∩ U)) ∧
      IsOutwardPolar (F.val.1 '' (s ∩ U)) M w := by
  obtain ⟨ho,hW,hfU,hgW,hi,_⟩ := F.property
  have hn : NullMeasurableSet (F.val.1 '' (s ∩ U)) (euclideanVolume n) :=
    nullMeasurable_image_of_fderivWithin _ (hs.inter ho.measurableSet.nullMeasurableSet)
      (f' := fderiv ℝ F.val.1) (fun x hx =>
        ((hf.differentiableOn (by simp)).differentiableAt
          (ho.mem_nhds hx.2)).hasFDerivAt.hasFDerivWithinAt)
      (hi.1.injOn.mono inter_subset_right)
  suffices h : IsOutwardPolar (F.val.1 '' (s ∩ U)) M w from
    ⟨(PerimeterScaling.consequences hW
      (image_subset_iff.mpr fun _ hx => hfU hx.2) hn h).1,h⟩
  apply (PerimeterScaling.outward_iff hW hn hr hw hu).mpr
  intro Y hY
  obtain ⟨X,hX,eq,hact⟩ := pullAction F hf hg s Y hY
  have flux := (PerimeterScaling.outward_iff ho hs (PerimeterLimit.radon ho hp)
    hp.1 hp.2.1).mp hp
  rw [hact,flux X hX,hm,(baseHomeo F).measurableEmbedding.integral_map,
    integral_withDensity_eq_integral_toReal_smul₀ (normalMeas F hp.1).norm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [eq x x.property,ContinuousLinearMap.adjoint_inner_left,ENNReal.toReal_ofReal (norm_nonneg _),
    smul_eq_mul,← real_inner_smul_right,hx]
  rfl

theorem transport_conditional : transport := by
  intro n m U W s F hf hg hs V hv ν hp
  obtain ⟨hn,ν₀,T,hp₀,hT,hproj,he⟩ := hv
  have := (GrassmannPush.weight_radon V).2.1
  have hvv : ν₀ =ᵐ[V.weight] ν := by
    have e := (Reduced.independence V.property.1 hp₀ ν hp).2
    filter_upwards [Surface.carried V.property.1 hp₀,Surface.carried V.property.1 hp] with x hx hy
    exact hx.2.trans ((congrFun e x.val).trans hy.2.symm)
  have ht : ∀ᵐ x ∂V.weight, ∀ z, (T x).val z = z - ⟪ν x,z⟫ • ν x := by
    filter_upwards [hvv,hproj] with x hx hy using hx ▸ hy
  let f := baseHomeo F
  let a := fun x : U => normalMap F x (ν x)
  let w := fun y : W => ‖a (f.symm y)‖⁻¹ • a (f.symm y)
  let S := fun y : W => planeImage (fderiv ℝ F.val.1 (f.symm y)) (T (f.symm y))
  let R : Varifold W m := ⟨V.push F,F.property.2.1,V.property.2.1,GrassmannPush.push_radon V F⟩
  have ha : AEMeasurable a V.weight := normalMeas F hp.1
  have hj : ∀ᵐ x ∂V.weight, ‖a x‖ = planeJacobian (fderiv ℝ F.val.1 x) (T x) := by
    filter_upwards [hp.2.1,ht] with x hx hy using jacobian_conditional F x (T x) (ν x) hx hy
  obtain ⟨hm,hpush⟩ := graphPush F V T hT he a ha hj
  let b := fun x => ENNReal.ofReal ‖a x‖
  have hM : R.weight = (V.weight.withDensity b).map f := by
    change (V.push F).map Prod.fst = _
    erw [hpush,AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      (aemeasurable_id.prodMk hm)]
    exact Measure.map_id
  have hac := withDensity_absolutelyContinuous V.weight b
  have hw : AEMeasurable w R.weight := by
    rw [hM,f.measurableEmbedding.aemeasurable_map_iff]
    simp only [Function.comp_def,w,f.symm_apply_apply]
    exact (ha.norm.inv.smul ha).mono_ac hac
  have hplane : ∀ᵐ y ∂R.weight, ‖w y‖ = 1 ∧
      ∀ z, (S y).val z = z - ⟪w y,z⟫ • w y := by
    rw [hM,f.measurableEmbedding.ae_map_iff]
    apply hac.ae_le
    filter_upwards [hp.2.1,ht] with x hx hy
    simp only [w,S,f.symm_apply_apply]
    exact (normalPlane F x (T x) (ν x) hx hy).2
  have heq : ∀ᵐ x ∂V.weight, ‖a x‖ • w (f x) = a x := by
    filter_upwards [hp.2.1,ht] with x hx hy
    simp only [w,f.symm_apply_apply]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr (normalPlane F x (T x) (ν x) hx hy).1) _
  obtain ⟨hfin,hw'⟩ := imagePolar F hf hg hs hp (GrassmannPush.weight_radon R) hw
    (hplane.mono fun _ h => h.1) hM heq
  refine ⟨hfin,R,w,⟨hn,w,S,hw',?_,hplane.mono fun _ h => h.2,?_⟩,rfl,hw',hM,heq⟩
  · rw [hM]
    exact hm
  · rw [hM]
    exact hpush

end A056.PerimeterTransport

theorem _root_.«A056».«PerimeterTransport».«existence» : _root_.«A056».«PerimeterTransportSpec».«existence» :=
  @_root_.«A056».«PerimeterTransport».«existence_conditional» (@_root_.«A056».«deGiorgi»)
theorem _root_.«A056».«PerimeterTransport».«jacobian» : _root_.«A056».«PerimeterTransportSpec».«jacobian» :=
  @_root_.«A056».«PerimeterTransport».«jacobian_conditional»
theorem _root_.«A056».«PerimeterTransport».«piola» : _root_.«A056».«PerimeterTransportSpec».«piola» :=
  @_root_.«A056».«PerimeterTransport».«piola_conditional»
theorem _root_.«A056».«PerimeterTransport».«similarity» : _root_.«A056».«PerimeterTransportSpec».«similarity» :=
  @_root_.«A056».«PerimeterTransport».«similarity_conditional»
theorem _root_.«A056».«PerimeterTransport».«structureLaw» : _root_.«A056».«PerimeterTransportSpec».«structureLaw» :=
  @_root_.«A056».«PerimeterTransport».«structureLaw_conditional» (@_root_.«A056».«deGiorgi»)
theorem _root_.«A056».«PerimeterTransport».«transport» : _root_.«A056».«PerimeterTransportSpec».«transport» :=
  @_root_.«A056».«PerimeterTransport».«transport_conditional»
