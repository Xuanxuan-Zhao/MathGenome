import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.OpenIsometryDerivative
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.VectorFieldDerivations

set_option autoImplicit false

namespace Geo0701

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.PartitionData
open P202.Geometry.KillingHopf.Transport
open Filter
open scoped Topology

universe u v w

variable {n m l : ℕ} {M : Type u} {N : Type v} {Q : Type w}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Q]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {U : SmoothManifold l .euclidean Q}

private def localGermPullback (f : M → N) (p : M)
    (hf : ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f p) :
    SmoothGerm T (f p) →ₐ[ℝ] SmoothGerm S p where
  toFun h := ⟨germPullbackRaw f p hf.1 h.val, by
    obtain ⟨r, hr, he⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff T (f p) h.val).mp h.property
    rw [he]
    exact Algebra.subset_adjoin ⟨r ∘ f, scalar_comp_at hf hr, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero (germPullbackRaw f p hf.1))
  map_one' := Subtype.ext (map_one (germPullbackRaw f p hf.1))
  map_add' h k := Subtype.ext (map_add (germPullbackRaw f p hf.1) h.val k.val)
  map_mul' h k := Subtype.ext (map_mul (germPullbackRaw f p hf.1) h.val k.val)
  commutes' r := Subtype.ext ((germPullbackRaw f p hf.1).commutes r)

private theorem localGermPullback_rep (f : M → N) (p : M)
    (hf : ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f p)
    (h : SmoothGerm T (f p)) (r : N → ℝ) (hr : Germ.ofFun r = h.val) :
    (localGermPullback f p hf h).val = Germ.ofFun (r ∘ f) := by
  change germPullbackRaw f p hf.1 h.val = _
  rw [← hr]
  rfl

private def localTangentPush (f : M → N) (p : M)
    (hf : ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f p) :
    TangentSpace S p →ₗ[ℝ] TangentSpace T (f p) where
  toFun v := ⟨v.val.comp (localGermPullback f p hf).toLinearMap, by
    intro h k
    change v.val (localGermPullback f p hf (h * k)) = _
    rw [map_mul, v.property]
    have heval (j : SmoothGerm T (f p)) :
        germEvaluation S p (localGermPullback f p hf j) = germEvaluation T (f p) j := by
      change (germPullbackRaw f p hf.1 j.val).value = j.val.value
      induction j.val using Germ.inductionOn with | _ r => rfl
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, heval]⟩
  map_add' v w := by
    apply Subtype.ext
    apply LinearMap.ext
    intro h
    rfl
  map_smul' r v := by
    apply Subtype.ext
    apply LinearMap.ext
    intro h
    rfl

theorem crossDifferentialAt_existsUnique :
    Specs.OpenIsometryDerivative.crossDifferentialAt_existsUniqueType.{u, v} := by
  intro n m M N _ _ S T f p hf
  have hPush : CrossDifferential S T f p (localTangentPush f p hf) := by
    intro v h k r hr hk
    change v.val (localGermPullback f p hf h) = v.val k
    congr 1
    exact Subtype.ext ((localGermPullback_rep f p hf h r hr).trans hk)
  refine ⟨localTangentPush f p hf, hPush, ?_⟩
  intro L hL
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  obtain ⟨r, _, hr⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff T (f p) h.val).mp h.property
  let k := localGermPullback f p hf h
  have hk := (localGermPullback_rep f p hf h r hr.symm).symm
  exact (hL v h k r hr.symm hk).trans (hPush v h k r hr.symm hk).symm

theorem crossDifferentialAt_jacobian :
    Specs.OpenIsometryDerivative.crossDifferentialAt_jacobianType.{u, v} := by
  intro n m M N _ _ S T f p hf L hL e d he hd hp hfp E F hE hF V H hV hpV hH heH v
  obtain ⟨K⟩ := SmoothManifolds.TangentBundle.fiberCoordinates_exists S
  have hKE := SmoothManifolds.TangentBundle.chartCoordinates_unique
    (K.isCoordinates e he p hp) hE
  obtain ⟨ys, hys, hF⟩ := hF
  have hHd : DifferentiableAt ℝ H (e p).val :=
    (hH.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)
  ext i
  let k := localGermPullback f p hf (ys i)
  have hk : Germ.ofFun ((fun z => (d z).val i) ∘ f) = k.val :=
    (localGermPullback_rep f p hf (ys i) _ (hys i).symm).symm
  have hkH : GermChartExtension S p e k (fun z => H z i) :=
    ⟨⟨V, hV, hpV, (contDiffOn_pi.mp hH) i⟩,
      (Germ.coe_eq.mpr (heH.mono (fun _ hy => congrFun hy i))).trans hk⟩
  calc
    F (L v) i = (L v).val (ys i) := hF _ _
    _ = v.val k := hL v (ys i) k _ (hys i).symm hk
    _ = fderiv ℝ (fun z => H z i) (e p).val (E v) := by
      simpa only [hKE] using
        SmoothManifolds.VectorFields.tangent_action_coordinates S K p e he hp v k _ hkH
    _ = (fderiv ℝ H (e p).val (E v)) i := by
      rw [fderiv_apply hHd]
      rfl

theorem crossDifferentialAt_comp :
    Specs.OpenIsometryDerivative.crossDifferentialAt_compType.{u, v, w} := by
  intro n m l M N Q _ _ _ S T U f g p hg L K hL hK v h k r hr hk
  let j := localGermPullback g (f p) hg h
  have hj := (localGermPullback_rep g (f p) hg h r hr).symm
  exact (hK (L v) h j r hr hj).trans (hL v j k (r ∘ g) hj hk)

private theorem tangentCast_apply {p q : M} (h : p = q)
    (v : TangentSpace S p) (k : SmoothGerm S q) :
    (cast (congrArg (TangentSpace S) h) v).val k =
      v.val (cast (congrArg (SmoothGerm S) h.symm) k) := by
  subst q
  rfl

private theorem germCast_rep {p q : M} (h : p = q) (k : SmoothGerm S p)
    (r : M → ℝ) (hr : Germ.ofFun r = k.val) :
    Germ.ofFun r = (cast (congrArg (SmoothGerm S) h) k).val := by
  subst q
  exact hr

theorem crossDifferentialAt_inverse :
    Specs.OpenIsometryDerivative.crossDifferentialAt_inverseType.{u, v} := by
  intro n m M N _ _ S T f j p hf hj hleft hright L K hL hK
  have hp : j (f p) = p := hleft.eq_of_nhds
  constructor
  · intro v
    apply Subtype.ext
    apply LinearMap.ext
    intro h
    obtain ⟨r, _, hr⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff S p h.val).mp h.property
    change (cast (congrArg (TangentSpace S) hp) (K (L v))).val h = v.val h
    rw [tangentCast_apply hp]
    apply crossDifferentialAt_comp f j p hj L K hL hK v _ h r
    · exact germCast_rep hp.symm h r hr.symm
    · exact (Germ.coe_eq.mpr (hleft.fun_comp r)).trans hr.symm
  · intro v
    apply Subtype.ext
    apply LinearMap.ext
    intro h
    obtain ⟨r, _, hr⟩ := (SmoothManifolds.mem_smoothGermAlgebra_iff T (f p) h.val).mp h.property
    let k := localGermPullback f p hf h
    have hk := (localGermPullback_rep f p hf h r hr.symm).symm
    change (L (cast (congrArg (TangentSpace S) hp) (K v))).val h = v.val h
    rw [hL _ h k r hr.symm hk, tangentCast_apply hp]
    exact hK v _ h (r ∘ f) (germCast_rep hp.symm k (r ∘ f) hk)
      ((Germ.coe_eq.mpr (hright.fun_comp r)).trans hr.symm)

private theorem crossDifferential_linearChart
    (f : M → N) (p : M) (q : N) (hfq : f p = q)
    (e : ModelChart n .euclidean M) (d : ModelChart m .euclidean N)
    (he : e ∈ S.smoothStructure.val) (hd : d ∈ T.smoothStructure.val)
    (hp : p ∈ e.source) (hq : q ∈ d.source)
    (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n)
    (F : TangentSpace T q ≃ₗ[ℝ] Euclidean m)
    (hE : IsChartCoordinates S p e E) (hF : IsChartCoordinates T q d F)
    (A : Euclidean n →ₗ[ℝ] Euclidean m)
    (hrep : ∀ᶠ y in 𝓝 p, f y ∈ d.source ∧ A (e y).val = (d (f y)).val) :
    ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f p ∧
      CrossDifferential S T f p
        (cast (congrArg (fun z => TangentSpace S p →ₗ[ℝ] TangentSpace T z) hfq.symm)
          (F.symm.toLinearMap.comp (A.comp E.toLinearMap))) := by
  subst q
  let D : Euclidean n →L[ℝ] Euclidean m := A.toContinuousLinearMap
  let k : M → ModelSpace m .euclidean := fun y => ⟨D (e y).val, Set.mem_univ _⟩
  have hk : k =ᶠ[𝓝 p] fun y => d (f y) :=
    hrep.mono fun _ hy => Subtype.ext hy.2
  have hkinv : (fun y => d.symm (k y)) =ᶠ[𝓝 p] f := by
    filter_upwards [hk, hrep] with y hy hdy
    rw [hy, d.left_inv hdy.1]
  have hkc : ContinuousAt k p := by
    apply tendsto_subtype_rng.mpr
    exact D.continuous.continuousAt.comp
      (continuous_subtype_val.continuousAt.comp (e.continuousAt hp))
  have hfc : ContinuousAt f p := by
    have hkt : k p ∈ d.target := by rw [hk.eq_of_nhds]; exact d.map_source hq
    exact ((d.continuousAt_symm hkt).comp hkc).congr hkinv
  have hf : ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f p :=
    (SmoothManifolds.manifoldContDiffAt_iff_oneChart _
      _ _ S.smoothStructure.property.1 T.smoothStructure.property.1 f p).mpr
      ⟨hfc, e, he, d, hd, hp, hq, Set.univ, isOpen_univ, Set.mem_univ _, D,
        D.contDiff.contDiffOn, hrep.mono fun _ hy => hy.2⟩
  obtain ⟨L, hL, _⟩ := crossDifferentialAt_existsUnique (S := S) (T := T) f p hf
  refine ⟨hf, ?_⟩
  have hEq : L = F.symm.toLinearMap.comp (A.comp E.toLinearMap) := by
    apply LinearMap.ext
    intro v
    apply F.injective
    have h := crossDifferentialAt_jacobian f p hf L hL e d he hd hp hq E F hE hF
      Set.univ D isOpen_univ (Set.mem_univ _) D.contDiff.contDiffOn
      (hrep.mono fun _ hy => hy.2) v
    rw [D.hasFDerivAt.fderiv] at h
    simpa only [D, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using h
  rw [← hEq]
  exact hL

theorem crossDifferentialAt_linearInverseCharts :
    Specs.OpenIsometryDerivative.crossDifferentialAt_linearInverseChartsType.{u, v} := by
  intro n m M N _ _ S T f j p q hf hj e d he hd hp hq E F hE hF A hforward hbackward
  obtain ⟨hfs, hdf⟩ := crossDifferential_linearChart f p q hf e d he hd hp hq
    E F hE hF A.toLinearMap hforward
  obtain ⟨hjs, hdj⟩ := crossDifferential_linearChart j q p hj d e hd he hq hp
    F E hF hE A.symm.toLinearMap hbackward
  exact ⟨hfs, hjs, hdf, hdj⟩

end Geo0701
