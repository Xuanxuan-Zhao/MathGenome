import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.IntersectionFundamental
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Covering
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.CoveringTopology
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.IntersectionFundamental
open IntersectionSpec IndexGeometry.TOP08.Geometry P202Specs.LocalOrientation P202.LocalOrientation
open P202Specs.RelativeSingularChains JointTopology.Homotopy.HCover.Spec
open JointTopology.DiskSpec (Represents push)
open JointTopology.OrientationSpec
open CategoryTheory Filter Topology Set SmoothManifolds.CoveringTopology
open scoped Manifold ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
open private representative from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation

variable {M : Space} [ConnectedSpace M] {b : M}

lemma covering (b : M) : IsCoveringMap (down (b:=b)) :=
  P202.Topology.covering_to_library (((Covering.manifold M.model M).2.2.2 b).2.1.1)

lemma opened (b : M) : IsOpen (interiorLift b) :=
  (M.model.isOpen_interior (n:=∞) (by simp)).preimage (covering b).continuous

/-- Restricting support keeps the original chain as representative. -/
lemma restrict_rep {X : Type} [TopologicalSpace X] {K : Set X} {x : X} (hx : x ∈ K)
    {n : ℕ} {c : Cn X n} {u : SupportedGroup ℤ X K n}
    (h : Represents ℤ (supportedPair X K) c u) :
    Represents ℤ (localPair X x) c (restrictPoint ℤ hx n u) := by
  have hp := JointTopology.DiskProduct.represents_push ℤ (pointMap hx) h
  unfold push pointMap at hp
  dsimp only at hp
  rw [P202.SingularChains.chainMap_id] at hp
  exact hp

/-- Excision for the compact support and each singleton identifies the two
local-value conditions. Only the homology class is unique. -/
theorem compactOfOrientation (h : IntersectionFundamentalSpec.interiorOrientation) :
    IntersectionFundamentalSpec.compactClass := by
  intro M _ b o K hK hsub
  let U := interiorLift b
  have : T2Space (Total b) := hausdorff_of_covering (covering b)
  obtain ⟨A,s,hs⟩ := h M b o
  let L : Set U := Subtype.val ⁻¹' K
  have hL : IsCompact L := by
    apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
    rwa [Set.image_preimage_eq_of_subset (show K ⊆ range (Subtype.val : U → Total b) by simpa using hsub)]
  obtain ⟨g,hg,hu⟩ := P202.CompactOrientation.compactClass ℤ M.dim U A s L hL
  let F := relativeHomologyFunctor ℤ ℤ M.dim
  let i := openSupportInclusion U K
  have : IsIso (F.map i) := openSupportInclusion_isIso ℤ U (opened b) K hK.isClosed hsub _
  have sq (x : U) (hx : x.val ∈ K) (a : SupportedGroup ℤ U L M.dim) :
      restrictPoint ℤ hx M.dim (F.map i a) =
        F.map (P202Specs.LocalOrientation.openLocalInclusion U x) (restrictPoint ℤ (show x ∈ L from hx) M.dim a) := by
    change F.map (pointMap hx) (F.map i a) = F.map _ (F.map _ a)
    rw [← ModuleCat.comp_apply,← Functor.map_comp,openSupportInclusion_point_square,
      Functor.map_comp,ModuleCat.comp_apply]
  obtain ⟨c,hc⟩ := representative (F.map i g)
  refine ⟨F.map i g,⟨c,hc,?_⟩,?_⟩
  · intro x hx
    let y : U := ⟨x,hsub hx⟩
    apply (hs y c).mpr
    rw [← hg y hx, ← sq y hx]
    exact restrict_rep hx hc
  · rintro u ⟨d,hd,hd'⟩
    obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective (F.map i)).mp inferInstance u
    apply congrArg (fun z => F.map i z)
    apply hu a
    intro x hx
    have : IsIso (F.map (P202Specs.LocalOrientation.openLocalInclusion U x)) :=
      openLocalInclusion_isIso ℤ U (opened b) x _
    apply (ModuleCat.mono_iff_injective (F.map (P202Specs.LocalOrientation.openLocalInclusion U x))).mp inferInstance
    rw [← sq x hx]
    obtain ⟨_,e⟩ := restrict_rep (x:=x.val) hx hd
    obtain ⟨_,e'⟩ := (hs x d).mp (hd' x.val hx)
    exact e.symm.trans e'

lemma ambientChart (x : interiorLift b) :
    ∃ e : OpenPartialHomeomorph (Total b) (E M.dim), x.val ∈ e.source ∧
      ∀ y, e y = extChartAt M.model (down x.val) (down y) := by
  let a := down x.val
  let c := extChartAt M.model a
  let d : OpenPartialHomeomorph M (E M.dim) :=
    { toPartialEquiv := (c.symm.restr (interior c.target)).symm
      open_source := (continuousOn_extChartAt a).isOpen_inter_preimage
        (isOpen_extChartAt_source a) isOpen_interior
      open_target := by
        change IsOpen (c.target ∩ interior c.target)
        rw [inter_eq_self_of_subset_right interior_subset]
        exact isOpen_interior
      continuousOn_toFun := (continuousOn_extChartAt a).mono inter_subset_left
      continuousOn_invFun := (continuousOn_extChartAt_symm a).mono inter_subset_left }
  obtain ⟨p,hp,he⟩ := (covering b).isLocalHomeomorph x.val
  refine ⟨p.trans d,⟨hp,?_⟩,fun y => congrArg c (congrFun he y).symm⟩
  change p x.val ∈ d.source
  rw [← he]
  exact ⟨mem_extChartAt_source a,M.model.isInteriorPoint_iff.mp x.property⟩

section Charts
variable {n : ℕ} {X : Type} [TopologicalSpace X]
open JointTopology.Orientation JointTopology.DLinearSign

abbrev asChart (e : OpenPartialHomeomorph X (E n)) : Chart n X :=
  e.transHomeomorph (Homeomorph.Set.univ (E n)).symm

abbrev H (n : ℕ) := relativeHomologyFunctor ℤ ℤ (n : ℤ)

def liftGen (c : Chart n X) (x : c.source) :=
  have := centered_iso c x ℤ
  inv ((H n).map (centered c x)) (framed ℤ (frame n))

lemma centered_lift (c : Chart n X) (x : c.source) :
    (H n).map (centered c x) (liftGen c x) = framed ℤ (frame n) := by
  have := centered_iso c x ℤ
  unfold liftGen
  rw [← ModuleCat.comp_apply,IsIso.inv_hom_id,ModuleCat.id_apply]

def value (c : Chart n X) (x : c.source) : LocalGroup ℤ X x.val n :=
  (H n).map (chartInclusion c x) (liftGen c x)

lemma weight_iff (e : OpenPartialHomeomorph X (E n)) {x : X} (hx : x ∈ e.source)
    (m : ℤ) (c : Cn X n) :
    Weight c x e m ↔ Represents ℤ (localPair X x) c (m • value (asChart e) ⟨x,hx⟩) := by
  let d := asChart e
  let y : d.source := ⟨x,hx⟩
  let t : localPair e.source y ⟶ localPair (E n) 0 :=
    ⟨TopCat.ofHom ⟨fun z : e.source => e z.val - e x,
      e.continuousOn.domRestrict.sub continuous_const⟩,
      fun z hz he => hz (Subtype.ext (e.injOn z.property hx (sub_eq_zero.mp he)))⟩
  let j := P202Specs.LocalOrientation.openLocalInclusion e.source y
  let k : localPair e.source y ≅ chartLocalPair d y :=
    ⟨⟨𝟙 _,fun _ h he => h (Subtype.ext he)⟩,⟨𝟙 _,fun _ h he => h (congrArg Subtype.val he)⟩,
      PairMap.ext _ _ rfl,PairMap.ext _ _ rfl⟩
  have et : t = k.hom ≫ centered d y := PairMap.ext _ _ rfl
  have ej : j = k.hom ≫ chartInclusion d y := PairMap.ext _ _ rfl
  let v := (H n).map k.inv (m • liftGen d y)
  have ht : (H n).map t v = m • framed ℤ (frame n) := by
    unfold v
    rw [et,← ModuleCat.comp_apply,← Functor.map_comp,Iso.inv_hom_id_assoc,
      map_zsmul,centered_lift]
  have hj : (H n).map j v = m • value d y := by
    unfold v value
    rw [ej,← ModuleCat.comp_apply,← Functor.map_comp,Iso.inv_hom_id_assoc,map_zsmul]
  constructor
  · rintro ⟨_,z,u,hu,hz,he⟩
    have hu' := oriented_eq ℤ (frame n) 1 hu
    simp only [Units.val_one,one_smul] at hu'
    have : IsIso ((H n).map t) := by
      have : IsIso ((H n).map (centered d y)) := centered_iso d y ℤ
      have : IsIso ((H n).map k.hom) := ((H n).mapIso k).isIso_hom
      rw [et,Functor.map_comp]
      infer_instance
    have ez : z = v := by
      apply (ModuleCat.mono_iff_injective ((H n).map t)).mp inferInstance
      exact he.trans (by rw [hu',ht])
    rw [← hj,← ez]
    exact hz
  · intro h
    refine ⟨hx,v,framed ℤ (frame n),?_,?_,ht⟩
    · have ho := oriented ℤ (frame n) 1
      simp only [Units.val_one,one_smul] at ho
      exact ho
    · rw [← hj] at h
      exact h
end Charts

section Frames
omit [ConnectedSpace M]
variable {p q n : ℕ}
abbrev mat (A : E p →L[ℝ] E q) := LinearMap.toMatrix' A.toLinearMap

theorem mat_comp (A : E p →L[ℝ] E q) (B : E n →L[ℝ] E p) :
    mat (A.comp B) = mat A * mat B :=
  LinearMap.toMatrix'_comp A.toLinearMap B.toLinearMap
abbrev triv (a : M) := trivializationAt (E M.dim) (GEO12.Tangent M) a
def coord (a x : M) : E M.dim →L[ℝ] E M.dim := (triv a).continuousLinearMapAt ℝ x

theorem coord_unit {a x : M} (hx : x ∈ (triv a).baseSet) :
    (mat (coord a x)).det ≠ 0 := by
  let B : E M.dim →L[ℝ] E M.dim := (triv a).symmL ℝ x
  have eq : (coord a x).comp B = ContinuousLinearMap.id ℝ _ := by
    apply ContinuousLinearMap.ext
    intro v
    exact (triv a).continuousLinearMapAt_symmL (R:=ℝ) hx v
  have e : (mat (coord a x)).det * (mat B).det = 1 := by
    rw [← Matrix.det_mul,← mat_comp,eq]
    change (LinearMap.toMatrix' (LinearMap.id (R:=ℝ) (M:=E M.dim))).det = 1
    rw [LinearMap.toMatrix'_id,Matrix.det_one]
  exact left_ne_zero_of_mul (by rw [e]; exact one_ne_zero)

def chartFrame (a x : M) : GEO12.Frame M x :=
  if hx : x ∈ (triv a).baseSet then
    (triv a).basisAt (Pi.basisFun ℝ (Fin M.dim)) hx else Pi.basisFun ℝ (Fin M.dim)

theorem chartFrameOn (a : M) : GEO12.FrameOn M (triv a).baseSet (chartFrame a) := by
  intro i
  let b := Pi.basisFun ℝ (Fin M.dim)
  have h : GEO12.VectorFieldOn M (triv a).baseSet ((triv a).localFrame b i) :=
    (triv a).contMDiffOn_localFrame_baseSet ∞ b i
  apply ContMDiffOn.congr h
  intro x hx
  simp only [chartFrame,(triv a).localFrame_apply_of_mem_baseSet b hx,b]
  split
  · rfl
  · contradiction

theorem coord_matrix {a x : M} (hx : x ∈ (triv a).baseSet) :
    (chartFrame a x).toMatrix (Pi.basisFun ℝ (Fin M.dim)) = mat (coord a x) := by
  ext i j
  rw [chartFrame]
  split
  case isFalse => contradiction
  rw [Module.Basis.toMatrix_apply,mat,LinearMap.toMatrix'_apply]
  simp only [Bundle.Trivialization.basisAt,Module.Basis.map_repr,Pi.basisFun_apply,
    LinearEquiv.symm_symm]
  rw [LinearEquiv.trans_apply,Pi.basisFun_repr]
  exact congrFun ((triv a).continuousLinearMapAt_apply_of_mem (R:=ℝ) hx (Pi.single j 1)).symm i


theorem sign_mul {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    sign (r*s) = sign r * sign s := by
  rcases lt_or_gt_of_ne hr with h|h <;> rcases lt_or_gt_of_ne hs with k|k
  · simp [sign,h.not_gt,k.not_gt,mul_pos_of_neg_of_neg h k]
  · simp [sign,h.not_gt,k,(mul_neg_of_neg_of_pos h k).not_gt]
  · simp [sign,h,k.not_gt,(mul_neg_of_pos_of_neg h k).not_gt]
  · simp [sign,h,k,mul_pos h k]

def frameSign (o : GEO12.Orientation M) (a x : M) : ℤ :=
  sign (o.sign x (chartFrame a x))

theorem chartSign_eq (o : GEO12.Orientation M) {a x : M} (hx : x ∈ (triv a).baseSet) :
    chartSign o x = sign (mat (coord a x)).det * frameSign o a x := by
  have hn : o.sign x (chartFrame a x) ≠ 0 := by
    intro e
    have q := o.unit x (chartFrame a x)
    simp [e] at q
  change sign (o.sign x (Pi.basisFun ℝ (Fin M.dim))) = _
  erw [o.change x (chartFrame a x) (Pi.basisFun ℝ (Fin M.dim)),coord_matrix hx,sign_mul _ hn]
  · congr 1
    unfold sign
    split <;> norm_num
  · split <;> norm_num

theorem sign_stable {Z : Type} [TopologicalSpace Z] {x : Z} {f : Z → ℝ}
    (c : ContinuousAt f x) (ne : f x ≠ 0) :
    ∀ᶠ y in 𝓝 x, f y ≠ 0 ∧ sign (f y) = sign (f x) := by
  rcases lt_or_gt_of_ne ne with h|h
  · filter_upwards [c (gt_mem_nhds h)] with y hy
    exact ⟨ne_of_lt hy,by simp [sign,(not_lt.mpr (le_of_lt (show f y < 0 from hy))),h.not_gt]⟩
  filter_upwards [c (lt_mem_nhds h)] with y hy
  exact ⟨ne_of_gt hy,by simp [sign,show 0 < f y from hy,h]⟩

theorem frameSign_stable (o : GEO12.Orientation M) (a : M) :
    ∀ᶠ x in 𝓝 a, x ∈ (triv a).baseSet ∧ frameSign o a x = frameSign o a a := by
  have ha : a ∈ (triv a).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hn := (triv a).open_baseSet.mem_nhds ha
  have c := (o.continuous _ (triv a).open_baseSet _ (chartFrameOn a)).continuousAt hn
  have ne : o.sign a (chartFrame a a) ≠ 0 := by
    intro e
    have h := o.unit a (chartFrame a a)
    simp [e] at h
  filter_upwards [hn,sign_stable c ne] with y hy e
  exact ⟨hy,e.2⟩

end Frames

open JointTopology.Orientation JointTopology.DLinearSign
open JointTopology.ChartSignSpec (Germ)
abbrev incl {X : Type} [TopologicalSpace X] {U : Set X} (x : U) :=
  P202Specs.LocalOrientation.openLocalInclusion U x

/-- Compare a full-space chart with a chart on an open subspace by the
derivative of their transition germ, using the ordered cube in both charts. -/
lemma transport {X : Type} [TopologicalSpace X] {U : Set X} {n : ℕ}
    (hU : IsOpen U) (x : U) (c : Chart n X) (d : Chart n U) (hc : x.val ∈ c.source) (hd : x ∈ d.source)
    (f : E n → E n) (A : E n ≃L[ℝ] E n)
    (hf : ContDiffAt ℝ 1 f (c x.val).val)
    (ha : HasFDerivAt f A.toContinuousLinearMap (c x.val).val)
    (he : ∀ᶠ y in 𝓝 x, f (c y.val).val = (d y).val) :
    value c ⟨x.val,hc⟩ =
      sign A.toLinearEquiv.toLinearMap.det • (H n).map (incl x) (value d ⟨x,hd⟩) := by
  let a : c.source := ⟨x.val,hc⟩
  let b : d.source := ⟨x,hd⟩
  let g := fun z : E n => f (z + (c x.val).val) - (d x).val
  have hg : Germ g A := by
    have h0 : ContDiffAt ℝ 1 f (0 + (c x.val).val) := by rwa [zero_add]
    refine ⟨by simp [g,he.self_of_nhds],(h0.comp 0 (contDiffAt_id.add contDiffAt_const)).sub
      contDiffAt_const,?_⟩
    have ha' : HasFDerivAt f A.toContinuousLinearMap (0 + (c x.val).val) := by rwa [zero_add]
    have h := (ha'.comp (0 : E n) ((hasFDerivAt_id _).add_const (c x.val).val)).sub_const (d x).val
    simp only [ContinuousLinearMap.comp_id] at h
    exact h
  have hp : ∀ᶠ z in 𝓝 (0 : E n), ∀ u : (domain c a).cut.excised.space, u.val = z →
      ∀ v : (domain d b).cut.excised.space, v.val = g z →
      (inverseChart c a).map u = (inverseChart d b ≫ incl x).map v := by
    have ht : Continuous (shift c a) := (continuous_id.add continuous_const).subtype_mk _
    have h0 : shift c a 0 = c x.val := Subtype.ext (zero_add _)
    have hu : U ∈ 𝓝 x.val := by
      exact hU.mem_nhds x.property
    have ht' : Tendsto (fun z => c.symm (shift c a z)) (𝓝 0) (𝓝 x.val) := by
      have h := (c.symm.continuousAt (show shift c a 0 ∈ c.target by rw [h0]; exact c.map_source hc)).comp
        ht.continuousAt
      simp only [ContinuousAt,Function.comp_apply,h0,c.left_inv hc] at h
      exact h
    have hq : ∀ᶠ w in 𝓝 x.val, ∀ y : U, y.val = w → y ∈ d.source ∧ f (c w).val = (d y).val := by
      rw [← hU.isOpenEmbedding_subtypeVal.map_nhds_eq x, Filter.eventually_map]
      filter_upwards [d.open_source.mem_nhds hd,he] with z hz ez y eq
      obtain rfl : y = z := Subtype.ext eq
      exact ⟨hz,ez⟩
    filter_upwards [ht'.eventually hq,ht' hu,ht.continuousAt.preimage_mem_nhds
      (c.open_target.mem_nhds (by rw [h0]; exact c.map_source hc))] with z hz hzU hz' u eu v ev
    let y : U := ⟨c.symm (shift c a z),hzU⟩
    obtain ⟨hy,eq⟩ := hz y rfl
    rw [c.right_inv hz'] at eq
    have e : shift d b (g z) = d y := Subtype.ext ((sub_add_cancel _ _).trans eq)
    change c.symm (shift c a u.val) = (d.symm (shift d b v.val)).val
    rw [eu,ev,e,d.left_inv hy]
  have orient {Y : Type} [TopologicalSpace Y] (l : Chart n Y) (w : l.source) :
      JointTopology.LinearSignSpec.Oriented ℤ (frame n) 1
        ((H n).map (domain l w).cut.inclusion ((H n).map (chartIso l w).hom (liftGen l w))) := by
    rw [← ModuleCat.comp_apply,← Functor.map_comp]
    change JointTopology.LinearSignSpec.Oriented ℤ _ _ ((H n).map (centered l w) _)
    rw [centered_lift]
    simpa using oriented ℤ (frame n) 1
  have e := (JointTopology.DChartSign.transition ℤ n _ _ g A hg (domain c a) (domain d b)
    X x.val (inverseChart c a) (inverseChart d b ≫ incl x) hp (frame n) (frame n)
    1 1 _ _ (orient c a) (orient d b)).1
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← Functor.map_comp,← Functor.map_comp] at e
  simp only [inverseChart,Category.assoc,Iso.hom_inv_id_assoc,Units.val_one,one_mul] at e
  unfold JointTopology.LinearSignSpec.sign at e
  rw [show LinearEquiv.det (((frame n).trans A).trans (frame n).symm).toLinearEquiv =
    LinearEquiv.det A.toLinearEquiv from LinearEquiv.det_conj _ (frame n).toLinearEquiv.symm,
    LinearEquiv.coe_det,Functor.map_comp,ModuleCat.comp_apply] at e
  exact e

/-- The tangent trivialization supplies the derivative and its determinant
converts the preferred chart sign to the sign in the fixed frame at a. -/
lemma compare (o : GEO12.Orientation M) (a : M) (x : interiorLift b)
    (d : Chart M.dim (interiorLift b)) (hd : x ∈ d.source)
    (ed : ∀ y, (d y).val = extChartAt M.model a (down y.val))
    (hx : down x.val ∈ (triv a).baseSet)
    (e : OpenPartialHomeomorph (Total b) (E M.dim)) (he : x.val ∈ e.source)
    (ee : ∀ᶠ z in 𝓝 x.val, e z = extChartAt M.model (down x.val) (down z)) :
    chartSign o (down x.val) • value (asChart e) ⟨x.val,he⟩ =
      (H M.dim).map (incl x) (frameSign o a (down x.val) • value d ⟨x,hd⟩) := by
  let z := down x.val
  let f := extChartAt M.model a ∘ (extChartAt M.model z).symm
  have hz : z ∈ (extChartAt M.model z).source := mem_extChartAt_source z
  have hz' : z ∈ (extChartAt M.model a).source := by
    rw [extChartAt_source]
    exact hx
  have hn := range_mem_nhds_isInteriorPoint (show M.model.IsInteriorPoint z from x.property)
  have hf : ContDiffAt ℝ 1 f (extChartAt M.model z z) := by
    apply ContDiffWithinAt.contDiffAt _ hn
    apply contDiffWithinAt_ext_coord_change
    refine ⟨(extChartAt M.model z).map_source hz,?_⟩
    change (extChartAt M.model z).symm (extChartAt M.model z z) ∈ (extChartAt M.model a).source
    rwa [(extChartAt M.model z).left_inv hz]
  have ha : HasFDerivAt f (coord a z) (extChartAt M.model z z) := by
    unfold coord triv
    rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I:=M.model)
      (b₀:=a) (b:=z) hx]
    exact (hasFDerivWithinAt_tangentCoordChange (I:=M.model) (x:=z) (y:=a)
      ⟨hz,hz'⟩).hasFDerivAt hn
  have hdet : IsUnit (coord a z).toLinearMap.det := by
    rw [← LinearMap.det_toMatrix']
    exact isUnit_iff_ne_zero.mpr (coord_unit hx)
  let A := (LinearMap.equivOfIsUnitDet hdet).toContinuousLinearEquiv
  have hA : A.toLinearEquiv.toLinearMap = (coord a z).toLinearMap :=
    LinearMap.coe_equivOfIsUnitDet hdet
  have hAc : A.toContinuousLinearMap = coord a z :=
    ContinuousLinearMap.ext fun y => DFunLike.congr_fun hA y
  have eq : ((asChart e) x.val).val = extChartAt M.model z z := ee.self_of_nhds
  have ht := transport (opened b) x (asChart e) d he hd f A (by rw [eq]; exact hf)
    (by rw [eq,hAc]; exact ha) (by
      filter_upwards [continuous_subtype_val.continuousAt.eventually ee,
        ((covering b).continuous.comp continuous_subtype_val).continuousAt
          (extChartAt_source_mem_nhds (I:=M.model) z)] with y hy hy'
      change f (e y.val) = _
      rw [ed,hy]
      exact congrArg (extChartAt M.model a) ((extChartAt M.model z).left_inv hy'))
  rw [ht,hA,← LinearMap.det_toMatrix',chartSign_eq o hx,smul_smul,map_zsmul]
  congr 1
  unfold mat sign
  split <;> simp

lemma local_iff (o : GEO12.Orientation M) (a : M) (x : interiorLift b)
    (d : Chart M.dim (interiorLift b)) (hd : x ∈ d.source)
    (ed : ∀ y, (d y).val = extChartAt M.model a (down y.val))
    (hx : down x.val ∈ (triv a).baseSet) (c : Cn (Total b) M.dim) :
    localFund o c x.val ↔ Represents ℤ (localPair (Total b) x.val) c
      ((H M.dim).map (incl x) (frameSign o a (down x.val) • value d ⟨x,hd⟩)) := by
  constructor
  · rintro ⟨e,ee,hw⟩
    have he := hw.choose
    rw [← compare o a x d hd ed hx e he ee]
    exact (weight_iff e he _ c).mp hw
  · intro h
    obtain ⟨e,he,ee⟩ := ambientChart x
    have he' := Eventually.of_forall ee (f:=𝓝 x.val)
    rw [← compare o a x d hd ed hx e he he'] at h
    exact ⟨e,he',(weight_iff e he _ c).mpr h⟩

section Balls
variable {n : ℕ} {X : Type} [TopologicalSpace X] (A : Manifold n X)

include A in
lemma value_gen (d : Chart n X) (x : d.source) : IsGenerator ℤ (value d x) := by
  let f := (H n).map (chartInclusion d x)
  let t := (H n).map (centered d x)
  have : IsIso f := chartExcision ℤ n X A d x n
  have : IsIso t := centered_iso d x ℤ
  let e := LinearEquiv.ofBijective f.hom
    ⟨(ModuleCat.mono_iff_injective f).mp inferInstance,(ModuleCat.epi_iff_surjective f).mp inferInstance⟩
  let l := LinearEquiv.ofBijective t.hom
    ⟨(ModuleCat.mono_iff_injective t).mp inferInstance,(ModuleCat.epi_iff_surjective t).mp inferInstance⟩
  apply (generator_map_iff ℤ e _).mpr
  apply (generator_map_iff ℤ l _).mp
  change IsGenerator ℤ ((H n).map (centered d x) (liftGen d x))
  rw [centered_lift]
  obtain ⟨u,⟨hu,hg⟩,_⟩ := generators ℤ n _ (frame n) 1
  rw [oriented_eq ℤ (frame n) 1 hu,Units.val_one,one_smul] at hg
  exact hg

/-- Moving the coordinate origin inside a ball preserves the centered class. -/
lemma ballValues (B : CoordinateBall A) (m : ℤ) (x : X) (hx : x ∈ B.interior)
    (g : SupportedGroup ℤ X B.closed n)
    (hg : restrictPoint ℤ (B.interior_subset_closed hx) n g = m • value B.chart ⟨x,hx.1⟩)
    (y : X) (hy : y ∈ B.interior) :
    restrictPoint ℤ (B.interior_subset_closed hy) n g = m • value B.chart ⟨y,hy.1⟩ := by
  let i := openSupportInclusion B.chart.source B.closed
  have : IsIso ((H n).map i) := openSupportInclusion_isIso ℤ B.chart.source
    B.chart.open_source B.closed (ball_closed_closed B) (fun _ h => h.1) n
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective ((H n).map i)).mp inferInstance g
  have sq (w : X) (hw : w ∈ B.interior) :
      (H n).map (chartInclusion B.chart ⟨w,hw.1⟩) ((H n).map (onBall B w hw) z) =
      restrictPoint ℤ (B.interior_subset_closed hw) n g := by
    have eq : onBall B w hw ≫ chartInclusion B.chart ⟨w,hw.1⟩ =
        i ≫ pointMap (B.interior_subset_closed hw) := PairMap.ext _ _ rfl
    rw [← ModuleCat.comp_apply,← Functor.map_comp,eq,Functor.map_comp,ModuleCat.comp_apply,hz]
    rfl
  let a : B.chart.source := ⟨x,hx.1⟩
  let t : B.chart.source := ⟨y,hy.1⟩
  have ex : (H n).map (onBall B x hx) z = m • liftGen B.chart a := by
    have : IsIso ((H n).map (chartInclusion B.chart a)) := chartExcision ℤ n X A _ _ n
    apply (ModuleCat.mono_iff_injective ((H n).map (chartInclusion B.chart a))).mp inferInstance
    rw [map_zsmul]
    exact (sq x hx).trans hg
  have ey : (H n).map (onBall B y hy) z = m • liftGen B.chart t := by
    have : IsIso ((H n).map (centered B.chart t)) := centered_iso _ _ ℤ
    apply (ModuleCat.mono_iff_injective ((H n).map (centered B.chart t))).mp inferInstance
    have ht := (P202.PrismHomotopy.relativeHomology ℤ ℤ (ballHomotopy B x y hx hy) n).1
    rw [Functor.map_comp,Functor.map_comp] at ht
    have eq : (H n).map (centered B.chart t) ((H n).map (onBall B y hy) z) =
        (H n).map (centered B.chart a) ((H n).map (onBall B x hx) z) :=
      congrArg (fun f => f z) ht.symm
    rw [eq,ex,map_zsmul,map_zsmul,centered_lift,centered_lift]
  rw [← sq y hy,ey,map_zsmul]
  rfl

lemma smallBall (d : Chart n X) (hd : d ∈ A.atlas) (x : X) (hx : x ∈ d.source)
    {P : X → Prop} (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ B : CoordinateBall A, B.chart = d ∧ x ∈ B.interior ∧ ∀ y ∈ B.interior, P y := by
  have ht := d.symm.continuousAt (d.map_source hx)
  have h : ∀ᶠ z in 𝓝 (d x), P (d.symm z) := ht.eventually (by rwa [d.left_inv hx])
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (d.open_target.mem_nhds (d.map_source hx)) h)
  let B : CoordinateBall A := ⟨d,hd,d x,r,hr,fun _ h => (hs h).1⟩
  refine ⟨B,rfl,⟨hx,Metric.mem_ball_self hr⟩,?_⟩
  intro y hy
  have h' : P (d.symm (d y)) := (hs (B.interior_subset_closed hy).2).2
  rwa [d.left_inv hy.1] at h'
end Balls

lemma insideChart (x : interiorLift b) :
    ∃ d : Chart M.dim (interiorLift b), x ∈ d.source ∧
      ∀ y, (d y).val = extChartAt M.model (down x.val) (down y.val) := by
  obtain ⟨e,he,ee⟩ := ambientChart x
  let U : TopologicalSpace.Opens (Total b) := ⟨interiorLift b,opened b⟩
  have h : Nonempty U := ⟨x⟩
  refine ⟨asChart (e.subtypeRestr h),?_,fun y => ee y.val⟩
  change x ∈ (e.subtypeRestr h).source
  rw [OpenPartialHomeomorph.subtypeRestr_source]
  exact he

theorem interiorOrientation : IntersectionFundamentalSpec.interiorOrientation := by
  intro M _ b o
  have : T2Space (Total b) := hausdorff_of_covering (covering b)
  have : SimplyConnectedSpace (Total b) := ((Covering.manifold M.model M).2.2.2 b).1
  have : SecondCountableTopology (Total b) :=
    secondCountable_covering_of_preconnected (covering b)
  choose d hd ed using fun x : interiorLift b => insideChart x
  let A : Manifold M.dim (interiorLift b) :=
    ⟨inferInstance,inferInstance,univ,fun x => ⟨d x,mem_univ _,hd x⟩⟩
  let p := fun x : interiorLift b => down x.val
  let s : LocalChoice ℤ M.dim (interiorLift b) := fun x =>
    frameSign o (p x) (p x) • value (d x) ⟨x,hd x⟩
  have hs (x : interiorLift b) (c : Cn (Total b) M.dim) :
      localFund o c x.val ↔ Represents ℤ (localPair (Total b) x.val) c
        ((H M.dim).map (incl x) (s x)) :=
    local_iff o (p x) x (d x) (hd x) (ed x)
      (FiberBundle.mem_baseSet_trivializationAt _ _ _) c
  have gen (x : interiorLift b) : IsGenerator ℤ (s x) := by
    have h := value_gen A (d x) ⟨x,hd x⟩
    unfold s frameSign sign
    split
    · simpa only [one_smul] using h
    · have hn := (generator_smul_unit ℤ (-1) _).mpr h
      simp only [Units.val_neg,Units.val_one,neg_one_smul,neg_one_zsmul] at hn ⊢
      exact hn
  refine ⟨A,⟨s,gen,?_⟩,hs⟩
  intro x
  have hp : Continuous p := (covering b).continuous.comp continuous_subtype_val
  have hnear : ∀ᶠ y in 𝓝 x, p y ∈ (triv (p x)).baseSet ∧
      frameSign o (p x) (p y) = frameSign o (p x) (p x) :=
    hp.continuousAt.eventually (frameSign_stable o (p x))
  obtain ⟨B,he,hx,hB⟩ := smallBall A (d x) (mem_univ _) x (hd x) hnear
  have eq (y : interiorLift b) (hy : y ∈ B.interior) :
      s y = frameSign o (p x) (p x) • value B.chart ⟨y,hy.1⟩ := by
    obtain ⟨hy',hy''⟩ := hB y hy
    have ed' : ∀ w, (B.chart w).val = extChartAt M.model (p x) (down w.val) := by
      rw [he]
      exact ed x
    have : IsIso ((H M.dim).map (incl y)) := openLocalInclusion_isIso ℤ _ (opened b) y _
    apply (ModuleCat.mono_iff_injective ((H M.dim).map (incl y))).mp inferInstance
    obtain ⟨c,hc⟩ := representative ((H M.dim).map (incl y) (s y))
    have hr := (local_iff o (p x) y B.chart hy.1 ed' hy' c).mp ((hs y c).mpr hc)
    rw [← hy'']
    obtain ⟨_,e⟩ := hc
    obtain ⟨_,e'⟩ := hr
    exact e.symm.trans e'
  let l := LinearEquiv.ofBijective (restrictPoint ℤ (B.interior_subset_closed hx) M.dim)
    ((ballRestriction ℤ M.dim _ A B).2 x hx)
  obtain ⟨g,hg⟩ := l.surjective (s x)
  refine ⟨B,hx,g,(generator_map_iff ℤ l g).mp ?_,?_⟩
  · rw [hg]
    exact gen x
  · intro y hy
    exact (ballValues A B _ x hx g (hg.trans (eq x hx)) y hy).trans (eq y hy).symm

theorem compactClass : IntersectionFundamentalSpec.compactClass :=
  compactOfOrientation interiorOrientation

end IndexGeometry.TOP08.IntersectionFundamental
