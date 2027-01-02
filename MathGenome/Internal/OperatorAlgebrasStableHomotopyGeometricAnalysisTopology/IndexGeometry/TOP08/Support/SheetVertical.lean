import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SheetVertical
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DChartSign
noncomputable section
namespace IndexGeometry.TOP08.SheetVertical
open GEO12 IndexGeometry.TOP08.Geometry JointTopology.Homotopy.HCover.Spec IntersectionSpec
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open JointTopology
open scoped Manifold ContDiff Topology Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open IntersectionSheets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}
open DiskProduct P202Specs.SingularChains
open DiskSpec hiding E
open private interpolate interpolate_nonzero end_ne represents_unique rep_zsmul from
  MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct
def centeredCube (k : ℕ) (t : ℝ) (x : Cube k) : E k :=
  fun i => t * (2 * (x i : ℝ) - 1)

lemma centered_ne {t : ℝ} (ht : 0 < t) {x : Cube k} (hx : x ∈ (cube k).subspace) :
    centeredCube k t x ≠ 0 := by
  obtain ⟨i,hi⟩ := hx
  exact fun e => mul_ne_zero ht.ne' (end_ne (x:=x i) hi) (congrFun e i)

def toModel (k : ℕ) {t : ℝ} (ht : 0 < t) : cube k ⟶ localPair (E k) 0 :=
  ⟨TopCat.ofHom ⟨centeredCube k t,by unfold centeredCube; fun_prop⟩,
    fun _ hx => centered_ne ht hx⟩

lemma model_cube {t : ℝ} (ht : 0 < t) {u : LocalGroup ℤ (E k) 0 k}
    (hu : LinearSignSpec.Oriented ℤ (coords k) 1 u) :
    (relativeHomologyFunctor ℤ ℤ k).map (toModel k ht) (boxClass ℤ k) = u := by
  obtain ⟨f,hf⟩ := radial k
  let g : cube k ⟶ punctured k :=
    toModel k ht ≫ LinearSignSpec.induced (coords k).symm
  have H : P202Specs.PrismHomotopy.PairHomotopy g (f ≫ intoLocal k) := by
    refine ⟨interpolate _ _,?_⟩
    intro r z
    obtain ⟨i,hi⟩ := z.property
    obtain ⟨b,hb,h⟩ := hf.2 z.val
    exact interpolate_nonzero _ _ _ _ i t b _ ht hb (end_ne hi) rfl (h i)
  have e : toModel k ht = g ≫ LinearSignSpec.induced (coords k) := rfl
  rw [e,CategoryTheory.Functor.map_comp,(P202.PrismHomotopy.relativeHomology ℤ ℤ H _).1,
    ← CategoryTheory.Functor.map_comp]
  have rep := hu f hf
  simp only [LinearSignSpec.orientedChain,Units.val_one,one_smul] at rep
  exact represents_unique ℤ (represents_push ℤ _ (DLinearSign.boxRep ℤ k)) rep rfl


lemma small_cube (V : Set (E k)) (hV : V ∈ 𝓝 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t ≤ ε → ∀ x : Cube k, centeredCube k t x ∈ V := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨ε/2,half_pos hε,?_⟩
  intro t ht hle x
  apply h
  rw [Metric.mem_ball,dist_zero_right]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply le_trans _ hle
  rw [pi_norm_le_iff_of_nonneg ht.le]
  intro i
  rw [centeredCube,Real.norm_eq_abs,abs_mul,abs_of_pos ht]
  exact mul_le_of_le_one_right ht.le (abs_le.mpr
    ⟨by linarith [(x i).property.1],by linarith [(x i).property.2]⟩)

def cubeIn (U : ChartSignSpec.Patch (E k)) {t : ℝ} (ht : 0 < t)
    (small : ∀ x, centeredCube k t x ∈ U.carrier) : cube k ⟶ U.cut.excised :=
  ⟨TopCat.ofHom ⟨fun x => ⟨centeredCube k t x,not_not.mpr (small x)⟩,
    (toModel k ht).map.hom.continuous.subtype_mk _⟩,fun _ hx => centered_ne ht hx⟩

lemma cubeIn_class (U : ChartSignSpec.Patch (E k)) {t : ℝ} (ht : 0 < t)
    (small : ∀ x, centeredCube k t x ∈ U.carrier)
    {u : LocalGroup ℤ (E k) 0 k} (hu : LinearSignSpec.Oriented ℤ (coords k) 1 u) :
    (relativeHomologyFunctor ℤ ℤ k).map U.cut.inclusion
      ((relativeHomologyFunctor ℤ ℤ k).map (cubeIn U ht small) (boxClass ℤ k)) = u := by
  rw [← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp]
  exact model_cube ht hu

def chartPatch (e : OpenPartialHomeomorph X (E k)) {x : X} (hx : x ∈ e.source) :
    ChartSignSpec.Patch (E k) where
  carrier := {v | v + e x ∈ e.target}
  isOpen := e.open_target.preimage (continuous_id.add continuous_const)
  origin := by simpa using e.map_source hx

def chartBack (e : OpenPartialHomeomorph X (E k)) {x : X} (hx : x ∈ e.source) :
    (chartPatch e hx).cut.excised ⟶ localPair e.source ⟨x,hx⟩ := by
  let U := chartPatch e hx
  let f := fun v : U.cut.excised.space => (id (α := E k) v.val) + e x
  have hf (v : U.cut.excised.space) : f v ∈ e.target := not_not.mp v.property
  have cf : Continuous f := continuous_subtype_val.add continuous_const
  refine ⟨TopCat.ofHom ⟨fun v => ⟨e.symm (f v), e.map_target (hf v)⟩,
    (e.continuousOn_symm.comp_continuous cf hf).subtype_mk _⟩,?_⟩
  intro v hv eq
  have he : e.symm (f v) = x := congrArg Subtype.val eq
  have a := e.right_inv (hf v)
  rw [he] at a
  exact hv (add_right_cancel (a.symm.trans (zero_add _).symm))

def chartForward (e : OpenPartialHomeomorph X (E k)) {x : X} (hx : x ∈ e.source) :
    localPair e.source ⟨x,hx⟩ ⟶ (chartPatch e hx).cut.excised := by
  have hv (y : e.source) : e y.val - e x ∈ (chartPatch e hx).carrier := by
    change e y.val - e x + e x ∈ e.target
    rw [sub_add_cancel]
    exact e.map_source y.property
  exact ⟨TopCat.ofHom ⟨fun y => ⟨e y.val - e x,not_not.mpr (hv y)⟩,
    (e.continuousOn.domRestrict.sub continuous_const).subtype_mk _⟩,
    fun y hy he => hy (Subtype.ext (e.injOn y.property hx (sub_eq_zero.mp he)))⟩

lemma forward_back (e : OpenPartialHomeomorph X (E k)) {x : X} (hx : x ∈ e.source) :
    chartForward e hx ≫ chartBack e hx = 𝟙 _ := by
  apply PairMap.ext
  ext y
  apply Subtype.ext
  change e.symm (e y.val - e x + e x) = y.val
  rw [sub_add_cancel,e.left_inv y.property]


def chartInclude (e : OpenPartialHomeomorph X (E k)) {x : X} (hx : x ∈ e.source) :
    localPair e.source ⟨x,hx⟩ ⟶ localPair X x :=
  ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩, fun _ h he => h (Subtype.ext he)⟩

def chartCube (e : OpenPartialHomeomorph X (E k)) {x : X} (hx : x ∈ e.source)
    {t : ℝ} (ht : 0 < t) (small : ∀ v, centeredCube k t v ∈ (chartPatch e hx).carrier) :
    cube k ⟶ localPair X x :=
  cubeIn _ ht small ≫ chartBack e hx ≫ chartInclude e hx

theorem weight_cube {e : OpenPartialHomeomorph X (E k)} {x : X} {c : Cn X k} {m : ℤ}
    (he : Weight c x e m) {t : ℝ} (ht : 0 < t)
    (small : ∀ v, centeredCube k t v ∈ (chartPatch e he.choose).carrier) :
    Same ℤ (localPair X x) c (m • push ℤ (chartCube e he.choose ht small) (boxChain ℤ k)) := by
  obtain ⟨hx,d,u,hu,hc,hd⟩ := he
  let F := relativeHomologyFunctor ℤ ℤ k
  let U := chartPatch e hx
  let r := cubeIn U ht small
  let j := chartInclude e hx
  have iso : IsIso (F.map U.cut.inclusion) := DChartSign.patchIso ℤ U k
  have hf : F.map (chartForward e hx) d = m • F.map r (boxClass ℤ k) := by
    apply (ModuleCat.mono_iff_injective (F.map U.cut.inclusion)).mp inferInstance
    rw [map_zsmul,← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp]
    have eq : F.map U.cut.inclusion (F.map r (boxClass ℤ k)) = u := cubeIn_class U ht small hu
    rw [eq]
    exact hd
  have hb : d = m • F.map (r ≫ chartBack e hx) (boxClass ℤ k) := by
    have eq := congrArg (fun a => F.map (chartBack e hx) a) hf
    dsimp only at eq
    rw [← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,forward_back,
      CategoryTheory.Functor.map_id,map_zsmul,← ModuleCat.comp_apply,
      ← CategoryTheory.Functor.map_comp] at eq
    exact eq
  refine ⟨F.map j d,hc,?_⟩
  change Represents ℤ (localPair X x) (m • push ℤ (chartCube e hx ht small) (boxChain ℤ k)) (F.map j d)
  rw [hb,map_zsmul,← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp]
  exact rep_zsmul ℤ m (represents_push ℤ _ (DLinearSign.boxRep ℤ k))
open private decompose from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DiskProduct

def slice (z : X) : C(Y,X × Y) := ⟨fun y => (z,y),continuous_const.prodMk continuous_id⟩

lemma avoid [T2Space Y] (f : C(X,Y)) (x : X)
    (τ : Cn (X × Y) k →ₗ[ℤ] ℤ)
    (supp : ∀ z, τ (((chainMap ℤ ℤ (supportedPair (X × Y) {w | f w.1 = w.2}).inclusion).f k).hom z) = 0)
    (u : Chains ℤ (localPair Y (f x)).sub k) :
    ∀ᶠ z in 𝓝 x, τ (imageChain (slice z)
      (((chainMap ℤ ℤ (localPair Y (f x)).inclusion).f k).hom u)) = 0 := by
  let P := localPair Y (f x)
  let S := supportedPair (X × Y) {w | f w.1 = w.2}
  induction u using Finsupp.induction_linear with
  | zero => simp [imageChain]
  | add a b ha hb =>
    filter_upwards [ha,hb] with z h g
    simp only [imageChain,map_add] at *
    rw [h,g,add_zero]
  | single σ n =>
    let a : C(Convexity.StdSimplex ℝ (Fin (k+1)), Y) := P.inclusion.hom.comp (simplexEquiv P.sub k σ)
    have hx : f x ∉ Set.range a := by
      rintro ⟨t,ht⟩
      exact (simplexEquiv P.sub k σ t).property ht
    filter_upwards [f.continuous.continuousAt.preimage_mem_nhds
      ((isCompact_range a.continuous).isClosed.isOpen_compl.mem_nhds hx)] with z hz
    let b := (slice z).comp a
    have hb : ∀ t, b t ∈ S.subspace := fun t he => hz ⟨t,Eq.symm he⟩
    let c := (simplexEquiv S.sub k).symm ⟨fun t => ⟨b t,hb t⟩, b.continuous.subtype_mk _⟩
    have eq : (TopCat.toSSet.map (TopCat.ofHom (slice (Y:=Y) z))).app
          (Opposite.op (SimplexCategory.mk k))
          ((TopCat.toSSet.map P.inclusion).app (Opposite.op (SimplexCategory.mk k)) σ) =
        (TopCat.toSSet.map S.inclusion).app (Opposite.op (SimplexCategory.mk k)) c := by
      apply (simplexEquiv S.space k).injective
      unfold c
      erw [P202.SingularChains.simplexEquiv_postcomp,P202.SingularChains.simplexEquiv_postcomp]
    have h := supp (Finsupp.single c n)
    unfold imageChain
    rw [P202.SingularChains.chainMap_single,P202.SingularChains.chainMap_single,eq]
    rw [P202.SingularChains.chainMap_single] at h
    exact h

lemma compare [T2Space Y] (f : C(X,Y)) (x : X)
    (τ : Cn (X × Y) k →ₗ[ℤ] ℤ)
    (closed : ∀ z, τ (boundary ℤ ℤ (TopCat.of (X × Y)) k z) = 0)
    (supp : ∀ z, τ (((chainMap ℤ ℤ (supportedPair (X × Y) {w | f w.1 = w.2}).inclusion).f k).hom z) = 0)
    {a b : Cn Y k} (same : Same ℤ (localPair Y (f x)) a b) :
    ∀ᶠ z in 𝓝 x, τ (imageChain (slice z) a) = τ (imageChain (slice z) b) := by
  obtain ⟨c,w,⟨u,rfl⟩,eq⟩ := decompose ℤ same
  filter_upwards [avoid f x τ supp u] with z hz
  have he := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
    (P202.SingularChains.chainMap_boundary ℤ ℤ (TopCat.ofHom (slice (Y:=Y) z)) k)) c
  change boundary ℤ ℤ (TopCat.of (X × Y)) k (imageChain (slice z) c) =
    imageChain (slice z) (boundary ℤ ℤ (TopCat.of Y) k c) at he
  apply sub_eq_zero.mp
  unfold imageChain at *
  erw [← map_sub,← map_sub,eq,map_add,map_add,← he,closed,hz,add_zero]

def reflMap (k : ℕ) : E k ≃L[ℝ] E k := ContinuousLinearEquiv.neg ℝ

lemma reflSign (k : ℕ) :
    LinearSignSpec.sign (((coords k).trans (reflMap k)).trans (coords k).symm) = (-1)^k := by
  have dt : (LinearEquiv.det (((coords k).trans (reflMap k)).trans
      (coords k).symm).toLinearEquiv).val = (-1 : ℝ)^k := by
    rw [LinearEquiv.coe_det]
    refine (LinearMap.det_conj (reflMap k).toLinearEquiv.toLinearMap
      (coords k).symm.toLinearEquiv).trans ?_
    have e : (reflMap k).toLinearEquiv.toLinearMap =
        (-1 : ℝ) • (1 : E k →ₗ[ℝ] E k) := by ext; simp [reflMap]
    rw [e,LinearMap.det_smul]
    simp
  unfold LinearSignSpec.sign
  rw [dt]
  change DLinearSign.sg ((-1 : ℝ)^k) = (-1)^k
  clear dt
  induction k with
  | zero => simp [DLinearSign.sg]
  | succ k ih =>
    rw [pow_succ,DLinearSign.sg_mul (by simp) (by simp),ih,pow_succ]
    simp [DLinearSign.sg]

lemma far {t : ℝ} (ht : 0 < t) {v : Cube k} (hv : v ∈ (cube k).subspace)
    {a : E k} (ha : ‖a‖ < t) : a - centeredCube k t v ≠ 0 := by
  intro eq
  rw [sub_eq_zero.mp eq] at ha
  obtain ⟨i,hi⟩ := hv
  have h := lt_of_le_of_lt (norm_le_pi_norm (centeredCube k t v) i) ha
  rcases hi with hi|hi <;> norm_num [centeredCube,hi,abs_of_pos ht] at h

def shifted {t : ℝ} (ht : 0 < t) {a : E k} (ha : ‖a‖ < t) :
    cube k ⟶ localPair (E k) 0 :=
  ⟨TopCat.ofHom ⟨fun v => a - centeredCube k t v,continuous_const.sub
    (toModel k ht).map.hom.continuous⟩,fun _ hv => far ht hv ha⟩

lemma shift_class {t : ℝ} (ht : 0 < t) {a : E k} (ha : ‖a‖ < t)
    {u : LocalGroup ℤ (E k) 0 k} (hu : LinearSignSpec.Oriented ℤ (coords k) 1 u) :
    (relativeHomologyFunctor ℤ ℤ k).map (shifted ht ha) (boxClass ℤ k) =
      (-1 : ℤ)^k • u := by
  let L := reflMap k
  have H : P202Specs.PrismHomotopy.PairHomotopy
      (toModel k ht ≫ LinearSignSpec.induced L) (shifted ht ha) := by
    refine ⟨⟨⟨fun z => (z.1 : ℝ) • a - centeredCube k t z.2,?_⟩,?_,?_⟩,?_⟩
    · change Continuous (fun z : unitInterval × Cube k => (z.1 : ℝ) • a - centeredCube k t z.2)
      unfold centeredCube
      fun_prop
    · intro x
      change (0 : ℝ) • a - centeredCube k t x = -centeredCube k t x
      simp
    · intro x
      change (1 : ℝ) • a - centeredCube k t x = a - centeredCube k t x
      simp
    · intro s v
      apply far ht v.property (a := (s : ℝ) • a)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg s.property.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) s.property.2) ha
  have act := DLinearSign.action ℤ k _ _ (coords k) (coords k) (reflMap k) 1 1 u u hu hu
  rw [← (P202.PrismHomotopy.relativeHomology ℤ ℤ H k).1,CategoryTheory.Functor.map_comp,
    ModuleCat.comp_apply,model_cube ht hu]
  simpa only [Units.val_one,one_mul,reflSign] using act

theorem degree : SheetVerticalSpec.degree := by
  intro M _ b _ X _ _ _ f _ K _ _ v _ τ closed supp o fund θ orient eval x hx
  obtain ⟨W,hW,Q,hQ,pull⟩ := orient x
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨e,he,hw⟩ := fund (f x) hx
  let y := f x
  let n := M.dim
  let m := chartSign o (down y)
  have hy : y ∈ e.source := hw.choose
  let A : E n → E n := fun a => a + e y
  have ca : Continuous A := continuous_id.add continuous_const
  have h0 : A 0 ∈ e.target := by simpa [A] using e.map_source hy
  let L := fun a => e.symm (A a)
  have cl : ContinuousAt L 0 := (e.symm.continuousAt h0).comp ca.continuousAt
  have hl : L 0 = y := by simp [L,A,e.left_inv hy]
  let B := {a | A a ∈ e.target ∧ L a ∈ V ∧
    e (L a) = extChartAt M.model (down y) (down (L a))}
  have hB : B ∈ 𝓝 0 := by
    refine Filter.inter_mem (ca.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds h0)) ?_
    have h : V ∩ {w | e w = extChartAt M.model (down y) (down w)} ∈ 𝓝 y :=
      Filter.inter_mem hV he
    exact cl.preimage_mem_nhds (hl.symm ▸ h : V ∩ {w | e w = extChartAt M.model (down y) (down w)} ∈ 𝓝 (L 0))
  obtain ⟨t,ht,sm⟩ := small_cube B hB
  have small := sm t ht le_rfl
  have inside : ∀ a, centeredCube n t a ∈ (chartPatch e hw.choose).carrier :=
    fun a => (small a).1
  let r := chartCube e hw.choose ht inside
  have val (a : Cube n) : e (r.map a) = centeredCube n t a + e y :=
    e.right_inv (small a).1
  have ce : ContinuousAt (fun z => e (f z) - e y) x :=
    ((e.continuousAt hy).comp f.continuous.continuousAt).sub continuousAt_const
  have near : ∀ᶠ z in 𝓝 x, ‖e (f z) - e y‖ < t :=
    ce.norm.eventually (gt_mem_nhds (by simpa [y] using ht))
  have same := weight_cube hw ht inside
  have eq := compare f x τ closed supp same
  filter_upwards [hU,near,f.continuous.continuousAt.eventually he,eq] with z hz ha hez hv
  let D := shifted ht ha
  have dif (a : Cube n) : D.map a = e (f z) - e (r.map a) := by
    change e (f z) - e y - centeredCube n t a = _
    rw [val]
    abel
  let S := supportedPair (X × Total b) (graphSet f)
  let j : cube n ⟶ S :=
    ⟨r.map ≫ TopCat.ofHom (slice z),by
      intro a h bad
      have h' : f z = r.map a := bad
      exact D.mapsTo h ((dif a).trans (sub_eq_zero.mpr (congrArg e h')))⟩
  have mem (a : (cube n).space) : j.map a ∈ W :=
    hUV (show (z,r.map a) ∈ U ×ˢ V from ⟨hz,(small a).2.1⟩)
  have dif' (a : (cube n).space) :
      D.map a = extChartAt M.model (down (f x)) (down (f (j.map a).1)) -
        extChartAt M.model (down (f x)) (down (j.map a).2) := by
    rw [dif,hez]
    exact congrArg (_ - ·) (small a).2.2
  have hp := pull _ j D mem dif' (boxClass ℤ n)
  obtain ⟨d,u,hu,_,_⟩ := hw.choose_spec
  rw [shift_class ht ha hu,map_zsmul,hQ u hu] at hp
  have hrep := represents_push ℤ j (DLinearSign.boxRep ℤ n)
  have hj := (eval _ _ hrep).trans hp
  have push_eq : imageChain (slice z) (push ℤ r (boxChain ℤ n)) =
      push ℤ j (boxChain ℤ n) := by
    unfold push
    change _ = (chainMap ℤ ℤ (r.map ≫ TopCat.ofHom (slice z))).f n (boxChain ℤ n)
    rw [P202.SingularChains.chainMap_comp]
    rfl
  change (-1 : ℤ)^n • τ (imageChain (slice z) v) = 1
  rw [hv]
  change (-1 : ℤ)^n • τ (imageChain (slice z) (m • push ℤ r (boxChain ℤ n))) = 1
  have hs : imageChain (slice z) (m • push ℤ r (boxChain ℤ n)) =
      m • imageChain (slice z) (push ℤ r (boxChain ℤ n)) := map_zsmul _ _ _
  rw [hs,push_eq,map_zsmul,hj]
  change (-1 : ℤ)^n • m • (-1 : ℤ)^n • m = 1
  simp only [zsmul_eq_mul,Int.cast_id]
  have hm : m*m = 1 := by unfold m chartSign; split <;> norm_num
  calc
    _ = ((-1 : ℤ)^n * (-1)^n) * (m*m) := by ring
    _ = 1 := by rw [hm,← mul_pow]; simp

end IndexGeometry.TOP08.SheetVertical
