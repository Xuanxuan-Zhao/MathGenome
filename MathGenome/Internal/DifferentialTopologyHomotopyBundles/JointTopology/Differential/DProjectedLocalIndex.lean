import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DProjectedLocalIndex
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DNormalInvariant
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.NormalIndex
open SmoothManifolds BundleData BundleOperationsData SectionData DoubleData NormalFrame
  Filter Topology Module OrientationData OrientationResults
open scoped ContDiff
open private spanning from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSectionGeneral
open private chartPositive from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DNormalFrameSign
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
variable {m : ℕ}

private lemma quotientBij {V W Q : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Q] [Module ℝ Q]
    (b : Basis (Fin m ⊕ Fin m) ℝ W) (p : Basis (Fin m) ℝ V)
    (A L : V →ₗ[ℝ] W) (P : W →ₗ[ℝ] Q) (hs : Function.Surjective P)
    (hk : LinearMap.ker P = LinearMap.range A) (ha : Function.Injective A) :
    Function.Bijective (P.comp L) ↔ zeroSign b p A L ≠ 0 := by
  constructor
  · intro h
    rcases zeroSign_unit_of_bijective_projection P A hk b p L ha h with h|h <;> simp [h]
  intro h
  have mat : joinFrames (LinearMap.toMatrix p b A) (LinearMap.toMatrix p b L) =
      LinearMap.toMatrix (p.prod p) b (A.coprod L) := by
    ext i j
    cases j <;> simp [joinFrames,LinearMap.toMatrix_apply,LinearMap.coprod_apply]
  unfold zeroSign orderedSign at h
  rw [mat] at h
  have unit : IsUnit (LinearMap.toMatrix (p.prod p) b (A.coprod L)).det :=
    isUnit_iff_ne_zero.mpr fun e => h (by rw [e]; simp)
  have bij : Function.Bijective (A.coprod L) := (LinearEquiv.ofIsUnitDet unit).bijective
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have mem : L v ∈ LinearMap.range A := hk ▸ (show L v ∈ LinearMap.ker P from hv)
    obtain ⟨w,hw⟩ := mem
    have eq : A.coprod L (w,0) = A.coprod L (0,v) := by simp [LinearMap.coprod_apply,hw]
    exact (congrArg Prod.snd (bij.1 eq)).symm
  intro q
  obtain ⟨y,rfl⟩ := hs q
  obtain ⟨⟨v,w⟩,rfl⟩ := bij.2 y
  have hv : P (A v) = 0 := by rw [← LinearMap.mem_ker,hk]; exact ⟨v,rfl⟩
  exact ⟨w,by simp [LinearMap.coprod_apply,hv]⟩

variable {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold (m+m) .euclidean N} {f : M → N}
  (B : NormalBundle S T f) (p : BundleDefs.NormalSection B)
  (e : TangentIndex T) (he : e.val.source = Set.univ)
  (x : M) (c : TangentIndex S) (hx : x ∈ c.val.source)
local notation "X" => ModelData.Euclidean m
local notation "Y" => ModelData.Euclidean (m+m)

private lemma inChart (hf : IsSmooth S T f) (R : X → Y)
    (hR : ContDiffAt ℝ ∞ R (c.val x).val)
    (hr : ∀ᶠ y in 𝓝 x, R (c.val y).val = (e.val (f y)).val)
    (v : TangentSpace S x) :
    ambient B x e he (B.differential x v) =
      fderiv ℝ R (c.val x).val (coord c x hx v) := by
  have der : FiniteRegularityData.chartDerivative c.val e.val f x =
      fderiv ℝ R (c.val x).val :=
    FiniteRegularity.coordinateDerivative_eq c.val _ x hx _
      ⟨R,(hR.differentiableAt (by simp)).hasFDerivAt,hr⟩
  rw [coord_eq c x B.sourceTangent.fiberCoordinates hx,← der]
  exact FiniteRegularity.smooth_jacobian_coordinateDerivative S T f hf x
    (B.differential x) (B.isDifferential x) c.val e.val c.property e.property hx
    (by rw [he]; trivial) _ _ (B.sourceTangent.fiberCoordinates.isCoordinates ..)
    (B.ambientTangent.fiberCoordinates.isCoordinates ..) v

private def cartLift (K : X → Y) (hc : x ∈ c.val.source) :=
  (ambient B x e he).symm.toLinearMap.comp
    ((fderiv ℝ K (c.val x).val).toLinearMap.comp (coord c x hc).toLinearMap)

private lemma sameClass (hf : IsSmooth S T f) (R K : X → Y) (w : Y)
    (hR : ∀ᶠ u in 𝓝 (c.val x).val, ContDiffAt ℝ ∞ R u)
    (hr : ∀ᶠ y in 𝓝 x, R (c.val y).val = (e.val (f y)).val)
    (hw : ∀ᶠ u in 𝓝 (c.val x).val, w - K u ∈ Set.range (fderiv ℝ R u))
    (hc : x ∈ c.val.source) :
    ∀ᶠ y in 𝓝 x, project B e he (K (c.val y).val) y = project B e he w y := by
  have ct : ContinuousAt (fun y => (c.val y).val) x :=
    continuous_subtype_val.continuousAt.comp (c.val.continuousAt hc)
  filter_upwards [ct.eventually hR,ct.eventually hw,c.val.open_source.eventually_mem hc,
    hr.eventually_nhds] with y hy hyw hyc hyr
  obtain ⟨u,hu⟩ := hyw
  let E := ambient B y e he
  change proj B y (E.symm _) = proj B y (E.symm _)
  symm
  rw [← sub_eq_zero,← map_sub,← map_sub E.symm w,← LinearMap.mem_ker,NormalFrame.ker]
  refine ⟨(coord c y hyc).symm u,?_⟩
  apply E.injective
  rw [LinearEquiv.apply_symm_apply,inChart B e he y c hyc hf R hy hyr,
    LinearEquiv.apply_symm_apply]
  exact hu

private lemma localFrame (hf : IsSmooth S T f) (R K : X → Y) (w : Y)
    (hp : p.val = project B e he w)
    (hR : ∀ᶠ u in 𝓝 (c.val x).val, ContDiffAt ℝ ∞ R u)
    (hr : ∀ᶠ y in 𝓝 x, R (c.val y).val = (e.val (f y)).val)
    (hK : ContDiffAt ℝ ∞ K (c.val x).val) (hk : K (c.val x).val = 0)
    (hw : ∀ᶠ u in 𝓝 (c.val x).val, w - K u ∈ Set.range (fderiv ℝ R u))
    (hc : x ∈ c.val.source) :
    letI := (normal B).topology
    let D := (normal B).bundle
    ∀ i (hi : x ∈ D.baseSet i), ∃ F : X → ModelData.Euclidean ((m+m)-m),
      ContDiffAt ℝ ∞ F (c.val x).val ∧
      (fun y => F (c.val y).val) =ᶠ[𝓝 x] (fun y => (D.trivialization i ⟨y,p.val y⟩).2) ∧
      ∀ v, fderiv ℝ F (c.val x).val (coord c x hc v) =
        D.fiberCoordinates i x hi (proj B x (cartLift B e he x c K hc v)) := by
  let := (normal B).topology
  intro D i hi
  obtain ⟨A,hA⟩ := spanning B e he
  obtain ⟨U,ho,hu,G,hG,hg⟩ := (hA i x hi).1.2 c.val c.property hc
  have dg := hG.contDiffAt (ho.mem_nhds hu)
  refine ⟨fun t => G t (K t),dg.clm_apply hK,?_,?_⟩
  · have op : IsOpen (D.baseSet i) :=
      D.trivialization_baseSet i ▸ (D.trivialization i).open_baseSet
    filter_upwards [hg,op.eventually_mem hi,sameClass B e he x c hf R K w hR hr hw hc]
      with y hy hyi eq
    rw [hy,(hA i y hyi).2.2,eq,hp]
  intro v
  have df := (dg.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hK.differentiableAt (by simp)).hasFDerivAt
  rw [df.fderiv]
  simp only [ContinuousLinearMap.comp_apply,
    hk,map_zero,add_zero,show G (c.val x).val = _ from hg.self_of_nhds]
  exact (hA i x hi).2.2 _

private lemma cartMatrix {V W : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (C : V ≃ₗ[ℝ] X) (E : W ≃ₗ[ℝ] Y)
    (A : V →ₗ[ℝ] W) (H : X →ₗ[ℝ] Y) (h : ∀ v, E (A v) = H (C v)) :
    LinearMap.toMatrix ((Pi.basisFun ℝ (Fin m)).map C.symm)
      (((Pi.basisFun ℝ (Fin (m+m))).map E.symm).reindex finSumFinEquiv.symm) A =
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin m))
      ((Pi.basisFun ℝ (Fin (m+m))).reindex finSumFinEquiv.symm) H := by
  ext i j
  rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,Basis.repr_reindex_apply,
    Basis.repr_reindex_apply,Basis.map_apply]
  change (Pi.basisFun ℝ (Fin (m+m))).repr (E (A (C.symm _))) _ = _
  rw [h,LinearEquiv.apply_symm_apply]

private lemma sameChartSign (o : DetData.SmoothOrientation T)
    (U V : TangentBundleData.FiberCoordinates T) (z : e.val.source) :
    chartSign U o.val e.val e.property z = chartSign V o.val e.val e.property z := by
  have h : coordinateRayEquiv U e.val e.property z = coordinateRayEquiv V e.val e.property z := by
    ext b
    rw [coordinateRayEquiv_apply,coordinateRayEquiv_apply]
    congr 1
    rw [coordinateVector_independent U V]
  unfold chartSign
  rw [h]

private lemma frameTest (L : TangentSpace S x →ₗ[ℝ] BundleDefs.NormalFiber B x)
    (hz : p.val x = 0) :
    letI := (normal B).topology
    let D := (normal B).bundle
    (∀ i (hi : x ∈ D.baseSet i), ∃ F : X → ModelData.Euclidean ((m+m)-m),
      ContDiffAt ℝ ∞ F (c.val x).val ∧
      (fun y => F (c.val y).val) =ᶠ[𝓝 x] (fun y => (D.trivialization i ⟨y,p.val y⟩).2) ∧
      ∀ v, fderiv ℝ F (c.val x).val (coord c x hx v) = D.fiberCoordinates i x hi (L v)) →
    ((∃ i, x ∈ D.baseSet i ∧ ∃ d ∈ S.smoothStructure.val, x ∈ d.source ∧
      ∃ F : X → ModelData.Euclidean ((m+m)-m), ContDiffAt ℝ ∞ F (d x).val ∧
        (fun y => F (d y).val) =ᶠ[𝓝 x] (fun y => (D.trivialization i ⟨y,p.val y⟩).2) ∧
        Function.Surjective (fderiv ℝ F (d x).val)) ↔ Function.Bijective L) ∧
    (Function.Bijective L → IsZeroDerivative B p x L) := by
  let := (normal B).topology
  intro D H
  have germs (i : M) (hi : x ∈ D.baseSet i) (j : Fin ((m+m)-m)) :
      ∃ g : SmoothGerm S x, g.val = Germ.ofFun (fun y => (D.trivialization i ⟨y,p.val y⟩).2 j) ∧
        ∀ v : TangentSpace S x, v.val g = D.fiberCoordinates i x hi (L v) j := by
    obtain ⟨F,hF,he,hd⟩ := H i hi
    obtain ⟨g,hg,hv⟩ := coordinateGerms x c.val c.property hx _ (p.property i x hi)
      (fderiv ℝ F (c.val x).val) ⟨F,(hF.differentiableAt (by simp)).hasFDerivAt,he⟩ j
    exact ⟨g,hg,fun v => (hv v).trans (congrFun (hd v) j)⟩
  refine ⟨⟨?_,?_⟩,fun h => ⟨hz,h,germs⟩⟩
  · rintro ⟨i,hi,d,hd,hy,F,hF,he,hs⟩
    let A := fderiv ℝ F (d x).val
    let C := coordinateDerivationEquiv S x d hd hy
    let E := D.fiberCoordinates i x hi
    have inj : Function.Injective A :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := A.toLinearMap) (by simp [ModelData.Euclidean])).mpr hs
    have eq : L = E.symm.toLinearMap.comp (A.toLinearMap.comp C.toLinearMap) := by
      apply LinearMap.ext
      intro v
      apply E.injective
      change E (L v) = E (E.symm (A (C v)))
      rw [LinearEquiv.apply_symm_apply]
      funext j
      obtain ⟨g,hg,hv⟩ := germs i hi j
      obtain ⟨g',hg',hv'⟩ := coordinateGerms x d hd hy _ (p.property i x hi) A
        ⟨F,(hF.differentiableAt (by simp)).hasFDerivAt,he⟩ j
      have eqg : g = g' := Subtype.ext (hg.trans hg'.symm)
      exact (hv v).symm.trans ((congrArg v.val eqg).trans (hv' v))
    rw [eq]
    exact E.symm.bijective.comp ((show Function.Bijective A from ⟨inj,hs⟩).comp C.bijective)
  · intro h
    obtain ⟨i,hi⟩ := D.covers x
    obtain ⟨F,hF,he,hd⟩ := H i hi
    refine ⟨i,hi,c.val,c.property,hx,F,hF,he,?_⟩
    intro y
    obtain ⟨v,rfl⟩ := ((D.fiberCoordinates i x hi).surjective.comp h.2) y
    exact ⟨_,hd v⟩

theorem projectedLocalIndex : projectedLocalIndexType.{u} := by
  intro m a M N _ _ S T hm e he o U
  let z : N → e.val.source := fun y => ⟨y,by rw [he]; trivial⟩
  let γ := fun y => signValue (chartSign U o.val e.val e.property (z y))
  have unit (y : N) : γ y = 1 ∨ γ y = -1 := by
    unfold γ signValue
    split <;> simp
  refine ⟨γ,unit,?_,?_⟩
  · intro y
    have hz : Continuous z := continuous_id.subtype_mk _
    have h := chartSign_locallyConstant U o.val o.property e.val e.property
    filter_upwards [hz.continuousAt.eventually (h.eventually_eq (z y))] with v hv
    exact congrArg signValue hv
  intro f hf B p w hp x hz d hd hx R K t hR hr hK hk hw D J
  let c : TangentIndex S := ⟨d,hd⟩
  let C := coord c x hx
  let E := ambient B x e he
  let L := cartLift B e he x c K hx
  let b := (Pi.basisFun ℝ (Fin (m+m))).map E.symm
  let q := (Pi.basisFun ℝ (Fin m)).map C.symm
  have mat : zeroSign (m := m) (V := TangentSpace S x) (W := TangentSpace T (f x))
      (b.reindex finSumFinEquiv.symm) q (B.differential x) L = J := by
    have h₁ := cartMatrix (m := m) (V := TangentSpace S x) (W := TangentSpace T (f x)) C E (B.differential x) (fderiv ℝ R t).toLinearMap
      (inChart B e he x c hx hf.1 R hR.self_of_nhds hr)
    have h₂ := cartMatrix (m := m) (V := TangentSpace S x) (W := TangentSpace T (f x)) C E L (fderiv ℝ K t).toLinearMap (fun v =>
      E.apply_symm_apply (fderiv ℝ K t (C v)))
    unfold zeroSign
    unfold b q
    rw [h₁,h₂]
    rfl
  have bij := quotientBij (m := m) (V := TangentSpace S x) (W := TangentSpace T (f x))
    (b.reindex finSumFinEquiv.symm) q (B.differential x) L (proj B x)
    (sur B x) (NormalFrame.ker B x) (B.injective x)
  rw [mat] at bij
  have test := frameTest B p x c hx ((proj B x).comp L) hz
    (localFrame B p e he x c hf.1 R K w hp hR hr hK hk hw hx)
  refine ⟨test.1.trans bij,?_⟩
  intro hj
  obtain ⟨b',hb',hdet⟩ := chartPositive B o hm e he (f x)
  refine ⟨_,L,q,b',test.2 (bij.mpr hj),rfl,hb',?_⟩
  have det : b.det b' = γ (f x) :=
    hdet.trans (congrArg signValue (sameChartSign e o B.ambientTangent.fiberCoordinates U (z (f x))))
  rw [ambientChange (m := m) (V := TangentSpace S x) (W := TangentSpace T (f x))
    b b' q (B.differential x) L,det] at mat
  rw [← mat]
  rcases unit (f x) with h|h
  · simp [h]
  · simp [h,Real.sign_of_neg (show (-1 : ℝ) < 0 by norm_num)]

end JointTopology.NormalIndex
