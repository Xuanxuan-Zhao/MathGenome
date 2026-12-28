import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C2_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDegreeFiber
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DSard
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Degree.RegularFibers

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
open CategoryTheory Filter Topology
open P202Specs.LocalOrientation P202Specs.CompactOrientation P202Specs.RelativeSingularChains
open SmoothManifolds ModelData OrientationData DegreeData TangentBundleData
open OrientationProductData OrientationResults DifferentialData MapClassData
open JointTopology.DiskSpec JointTopology.ChartSignSpec JointTopology.OrientationSpec
namespace JointTopology.SignedDegree
open JointTopology.Orientation
variable {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {S : JointTopology.Manifold n .euclidean X} {T : JointTopology.Manifold n .euclidean Y}

def translate (c : Chart n X) (x : c.source) : E n ≃ₜ Coordinate n where
  toFun z := shift c x (frame n z)
  invFun w := (frame n).symm (w.val - (c x.val).val)
  left_inv z := by simp [shift]
  right_inv w := by apply Subtype.ext; simp [shift]
  continuous_toFun := ((frame n).continuous.add continuous_const).subtype_mk _
  continuous_invFun := (frame n).symm.continuous.comp (continuous_subtype_val.sub continuous_const)

def coord (c : Chart n X) (x : c.source) : LocalDegree.Chart n x.val where
  e := (translate c x).toOpenPartialHomeomorph.trans c.symm
  mem := by
    refine ⟨trivial,?_⟩
    change shift c x (frame n 0) ∈ c.target
    rw [map_zero]
    exact (domain c x).origin
  center := by
    change c.symm (shift c x (frame n 0)) = _
    rw [show shift c x (frame n 0) = c x.val from Subtype.ext (by simp [shift])]
    exact c.left_inv x.property

lemma signed {s : SignedCharts S} {o : LocalChoice ℤ n X} (ho : Matches ℤ s o)
    (c : Chart n X) (hc : c ∈ S.smoothStructure.val) (x : c.source) :
    LocalDegree.Signed ℤ (coord c x) (unitSign (s.sign c hc x)) (o x.val) := by
  let F := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  let p := coord c x
  let a := unitSign (s.sign c hc x)
  obtain ⟨w,hw,hw'⟩ := ho c hc x
  let := S.topologicalManifold.hausdorff
  obtain ⟨z,⟨hz,_⟩,_⟩ := LocalDegree.generator ℤ n X
    x.val p a
  obtain ⟨v,hv,rfl⟩ := hz
  refine ⟨v,hv,?_⟩
  have hg : Germ (frame n) (frame n) :=
    ⟨map_zero _, (frame n).contDiff.contDiffAt, (frame n).hasFDerivAt⟩
  have ht := DChartSign.transition ℤ n _ _ _ _ hg p.domain (domain c x) X x.val
    (p.param p.domain Set.Subset.rfl) (inverseChart c x)
    (by
      filter_upwards with z u hu b hb
      change c.symm (shift c x (frame n u.val)) = c.symm (shift c x b.val)
      rw [hu,hb])
    (LocalDegree.frame n) (frame n) a a v (F.map (chartIso c x).hom w) hv
    (by rw [← ModuleCat.comp_apply,← Functor.map_comp]; exact hw')
  have he := ht.1
  have iden : ((LocalDegree.frame n).trans (frame n)).trans (frame n).symm =
      ContinuousLinearEquiv.refl ℝ (E n) := by ext z; simp [LocalDegree.frame]
  have hs : a.val * a.val = 1 := by
    unfold a unitSign
    split <;> simp
  rw [iden,hs,← ModuleCat.comp_apply,← Functor.map_comp] at he
  have hsign : LinearSignSpec.sign (ContinuousLinearEquiv.refl ℝ (E n)) = 1 := by
    unfold LinearSignSpec.sign
    change (if 0 < (LinearEquiv.det (LinearEquiv.refl ℝ (E n))).val then (1 : ℤ) else -1) = 1
    simp
  rw [hsign,mul_one,one_smul] at he
  simp only [inverseChart,Iso.hom_inv_id_assoc] at he
  exact he.trans hw

lemma mapped {r : DetData.SmoothOrientation S} {s : SignedCharts S}
    (hr : RepresentsSignedCharts r.val s) (K : FiberCoordinates S)
    (c : Chart n X) (hc : c ∈ S.smoothStructure.val) (x : c.source) :
    Module.Ray.map (determinantMap n (K.equiv c hc x.val x.property)) (r.val x.val) =
      standardRayEquiv n (s.sign c hc x) := by
  obtain ⟨_,h⟩ := hr K c hc x
  rw [← h,← coordinateRayEquiv_apply]
  exact map_coordinateRayEquiv K c hc x _

open scoped Classical in
lemma sign_calc (a b : Bool) (A : ModelData.Euclidean n ≃L[ℝ] ModelData.Euclidean n) :
    (if Module.Ray.map (determinantMap n A.toLinearEquiv) (standardRayEquiv n a) =
        standardRayEquiv n b then (1 : ℤ) else -1) =
    (unitSign a).val * (unitSign b).val *
      LinearSignSpec.sign (((frame n).trans A).trans (frame n).symm) := by
  unfold LinearSignSpec.sign
  rw [show LinearEquiv.det (((frame n).trans A).trans (frame n).symm).toLinearEquiv =
    LinearEquiv.det A.toLinearEquiv from LinearEquiv.det_conj _ (frame n).toLinearEquiv.symm,
    LinearEquiv.coe_det,OrientationProducts.topExterior_ray_map]
  have neg (i : Bool) : -standardRayEquiv n i = standardRayEquiv n (!i) := by
    cases i <;> simp [standardRayEquiv,raySignEquiv]
  by_cases h : 0 < A.toLinearEquiv.toLinearMap.det <;>
    cases a <;> cases b <;> simp [h,neg,unitSign]

lemma chart_germ (c : Chart n X) (x : c.source) (f : C(X,Y))
    (d : Chart n Y) (hy : f x.val ∈ d.source)
    (H : ModelData.Euclidean n → ModelData.Euclidean n) (hH : ContDiffAt ℝ 1 H (c x.val).val)
    (eq : (fun y => H (c y).val) =ᶠ[𝓝 x.val] (fun y => (d (f y)).val))
    (A : ModelData.Euclidean n ≃L[ℝ] ModelData.Euclidean n)
    (hA : A.toContinuousLinearMap = fderiv ℝ H (c x.val).val) :
    Germ (fun z => (coord d ⟨f x.val,hy⟩).e.symm (f ((coord c x).e z)))
      (((frame n).trans A).trans (frame n).symm) := by
  let p := coord c x
  let g := fun z => (frame n).symm (H (frame n z + (c x.val).val) - (d (f x.val)).val)
  have he : (fun z => (coord d ⟨f x.val,hy⟩).e.symm (f (p.e z))) =ᶠ[𝓝 0] g := by
    have ht := p.e.continuousAt p.mem
    rw [ContinuousAt,p.center] at ht
    filter_upwards [ht.eventually eq,p.e.open_source.mem_nhds p.mem] with z hz hm
    change H (c (p.e z)).val = (d (f (p.e z))).val at hz
    change (frame n).symm ((d (f (p.e z))).val - _) = _
    rw [← hz,show c (p.e z) = shift c x (frame n z) from c.right_inv hm.2]
    rfl
  have h0 : ContDiffAt ℝ 1 H (frame n 0 + (c x.val).val) := by simpa using hH
  refine ⟨he.eq_of_nhds.trans (by simp [g,eq.eq_of_nhds]),?_,?_⟩
  · apply ContDiffAt.congr_of_eventuallyEq _ he
    exact (frame n).symm.contDiff.contDiffAt.comp 0
      ((h0.comp 0 ((frame n).contDiff.contDiffAt.add contDiffAt_const)).sub contDiffAt_const)
  · have hd := (h0.differentiableAt one_ne_zero).hasFDerivAt.comp (0 : E n)
      ((frame n).hasFDerivAt.add_const (c x.val).val)
    rw [map_zero,zero_add,← hA] at hd
    exact ((frame n).symm.hasFDerivAt.comp 0 (hd.sub_const (d (f x.val)).val)).congr_of_eventuallyEq he

variable {r : DetData.SmoothOrientation S} {t : DetData.SmoothOrientation T}
    {o : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth S)}
    {p : P202Specs.LocalOrientation.Orientation ℤ (forgetSmooth T)}

lemma point (ho : Aligned r o) (hp : Aligned t p) (f : C(X,Y)) (hf : IsSmooth S T f)
    (y : Y) (hy : IsRegularValue S T f y) (x : f ⁻¹' {y})
    (L : TangentSpace S x.val →ₗ[ℝ] TangentSpace T (f x.val))
    (hL : IsDifferential S T f x.val L) :
    (∃ (u : LocalDegree.Chart n x.val) (v : LocalDegree.Chart n y) (A : E n ≃L[ℝ] E n),
      Germ (fun z => v.e.symm (f (u.e z))) A) ∧
    DegreeFiber.Coefficient ℤ f y x (o.val x.val) (p.val y)
      (differentialSign (f := f) r t x.val L) := by
  rcases x with ⟨x,hx⟩
  change f x = y at hx
  subst y
  obtain ⟨s,hs,ho⟩ := ho
  obtain ⟨q,hq,hp⟩ := hp
  obtain ⟨c,hc,hu⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨d,hd,hv⟩ := T.smoothStructure.property.1.1 (f x)
  obtain ⟨K⟩ := TangentBundle.fiberCoordinates_exists S
  obtain ⟨J⟩ := TangentBundle.fiberCoordinates_exists T
  let U := K.equiv c hc x hu
  let V := J.equiv d hd (f x) hv
  have hb := DegreeResults.regular_differential_bijective S T f hf x (hy x rfl) L hL
  let D := LinearEquiv.ofBijective L hb
  let A := (U.symm.trans (D.trans V)).toContinuousLinearEquiv
  obtain ⟨W,hW,hw,H,hH,eq⟩ := (hf x).2 c hc d hd hu hv
  have hA : A.toContinuousLinearMap = fderiv ℝ H (c x).val := by
    apply ContinuousLinearMap.ext
    intro z
    exact (differential_jacobian S T f hf x L hL c d hc hd hu hv U V
      (K.isCoordinates c hc _ _) (J.isCoordinates d hd _ _) W H hW hw hH eq (U.symm z)).trans
        (by rw [LinearEquiv.apply_symm_apply])
  let u := coord c ⟨x,hu⟩
  let v := coord d ⟨f x,hv⟩
  let B := ((frame n).trans A).trans (frame n).symm
  have hg := chart_germ c ⟨x,hu⟩ f d hv H
    ((hH.contDiffAt (hW.mem_nhds hw)).of_le (by simp)) eq A hA
  refine ⟨⟨u,v,B,hg⟩,?_⟩
  have hsign : differentialSign (f := f) r t x L =
      (unitSign (s.sign c hc ⟨x,hu⟩)).val * (unitSign (q.sign d hd ⟨f x,hv⟩)).val *
        LinearSignSpec.sign B := by
    classical
    unfold differentialSign
    rw [dite_eq_left hb,if_congr (OrientationProducts.determinantRay_eq_iff U V D
      (r.val x) (t.val (f x))) rfl rfl]
    unfold U V
    rw [mapped (r := r) hs K c hc ⟨x,hu⟩, mapped (r := t) hq J d hd ⟨f x,hv⟩]
    exact sign_calc _ _ A
  let := S.topologicalManifold.hausdorff
  let := T.topologicalManifold.hausdorff
  let F := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  have loc := LocalDegree.localDegree ℤ n X Y x (f x) u v f rfl f.continuous.continuousAt B hg
  obtain ⟨P,h,k,hk⟩ := loc.1
  obtain ⟨hi,g,⟨eg,act⟩,_⟩ := loc.2 P h k hk
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (F.map (u.param P h))).mp inferInstance (o.val x)
  refine ⟨u,P,h,k,hk,z,hz,?_⟩
  have e := (act _ _ _ _ (signed ho c hc ⟨x,hu⟩) (signed hp d hd ⟨f x,hv⟩)).1
  rw [← eg,ModuleCat.comp_apply,hz]
  exact e.trans (by rw [hsign,← Int.cast_smul_eq_zsmul ℤ, Int.cast_id])

variable [CompactSpace X] [CompactSpace Y] [ConnectedSpace Y]

lemma sum_eq (f : C(X,Y)) (d : ℤ) (hd : Homological o p f d)
    (y : Y) (hr : DegreeFiber.Regular n f y) (h : (f ⁻¹' {y}).Finite)
    (g : X → ℤ) (hg : ∀ x : f ⁻¹' {y},
      DegreeFiber.Coefficient ℤ f y x (o.val x.val) (p.val y) (g x.val)) :
    d = ∑ x ∈ h.toFinset, g x := by
  letI := h.fintype
  obtain ⟨a,ha,_⟩ := (ordinary ℤ n X _ o isCompact_univ).2
  obtain ⟨b,hb,_⟩ := (ordinary ℤ n Y _ p isCompact_univ).2
  have e := (DegreeFiber.formula ℤ n X Y _ _ o p f y hr).2.2 (fun x => g x.val)
    hg a b ha hb d
  exact (e.mp (hd a b ha hb)).trans (DegreeResults.finite_set_sum _ h g)

theorem comparison : comparisonType := by
  classical
  intro n X Y _ _ S T _ _ _ r t f
  obtain ⟨s,hs,o,ho⟩ := conversion ℤ n X S r
  obtain ⟨q,hq,p,hp⟩ := conversion ℤ n Y T t
  refine ⟨⟨o,s,hs,ho⟩,⟨p,q,hq,hp⟩,?_⟩
  intro o p ho hp
  refine ⟨degree ℤ n X Y _ _ o p f,?_⟩
  intro d hd
  constructor
  · intro h
    unfold Function.Surjective at h
    push Not at h
    obtain ⟨y,hy⟩ := h
    have empty : f ⁻¹' {y} = ∅ := Set.eq_empty_of_forall_notMem fun x => hy x
    have no (x : f ⁻¹' {y}) : False := hy x.val x.property
    have fin : (f ⁻¹' {y}).Finite := empty ▸ Set.finite_empty
    simpa using sum_eq f d hd y (fun x => (no x).elim) fin (fun _ => 0) (fun x => (no x).elim)
  intro hf
  choose L hL using fun x => (differential_exists S T f hf x).exists
  have fib : FiberFormula f r t d := by
    intro y hy
    have hr : DegreeFiber.Regular n f y :=
      fun x => (point ho hp f hf y hy x (L x.val) (hL x.val)).1
    have fin := (DegreeFiber.formula ℤ n X Y _ _ o p f y hr).1
    refine ⟨fin,?_⟩
    intro K hK
    exact sum_eq f d hd y hr fin (fun x => differentialSign (f := f) r t x (K x))
      (fun x => (point ho hp f hf y hy x (K x.val) (hK x.val)).2)
  refine ⟨fib,?_⟩
  intro hX
  obtain ⟨I,hI,_⟩ := GlobalIntegrationResults.exists_integral S r
  obtain ⟨J,hJ,_⟩ := GlobalIntegrationResults.exists_integral T t
  obtain ⟨e,he,_⟩ := DegreeResults.degree_exists S T f hf (intrinsicBoundary_euclidean S)
    (intrinsicBoundary_euclidean T) r t I J hI hJ
  obtain ⟨y,hy⟩ := (DSard.regularValues_dense S T f hf).nonempty
  obtain ⟨_,h₁⟩ := fib y hy
  obtain ⟨_,h₂⟩ := he.2 y hy
  have ed : d = e := (h₁ L hL).trans (h₂ L hL).symm
  exact ⟨I,J,hI,hJ,ed.symm ▸ he⟩
end JointTopology.SignedDegree
