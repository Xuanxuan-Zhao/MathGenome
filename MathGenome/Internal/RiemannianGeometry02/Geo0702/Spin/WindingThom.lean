import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.WindingThom
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.FibreGenerator
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.BasicFundamentalGroups
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.HurewiczOne

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory HomologicalComplex
open scoped unitInterval Simplicial
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.SpheresDisks
open P202Specs.Topology P202Specs.Topology.BasicFundamentalGroups
open Geo0702.FibreGenerator.Spec
open P202.SpheresDisks

namespace Geo0702.WindingThom
open Spec

set_option backward.isDefEq.respectTransparency false in
private theorem boundaryChain_cycle (t : Triangle) :
    (K.obj complexPair.sub).d 1 0 (boundaryChain t) = 0 := by
  change ((K.map t.restrict).f 1 ≫ (K.obj complexPair.sub).d 1 0)
    (orientedBoundaryZ ℤ ℤ 1 1) = 0
  rw [HomologicalComplex.Hom.comm, ModuleCat.comp_apply]
  have h := orientedBoundaryZ_cycle ℤ ℤ 1 (1 : ℤ)
  change (K.obj (simplexPair 2).sub).d 1 0 (orientedBoundaryZ ℤ ℤ 1 1) = 0 at h
  rw [h, map_zero]

theorem connectingBoundary : connectingBoundary_type := by
  obtain ⟨h, -, hnat⟩ := P202.RelativeSingularChains.ordinary_les ℤ ℤ
  obtain ⟨hΔ, hformula⟩ := simplexConnecting ℤ ℤ 1
  obtain ⟨hz, hb, hformula⟩ := hformula 1
  refine ⟨h complexPair, fun t => ⟨hz, boundaryChain_cycle t, ?_⟩⟩
  have hcomm := (hnat (simplexPair 2) complexPair t).2.2 2 1 (by decide)
  let z := classOf ℤ (ordinary ℤ ℤ (simplexPair 2)) 2 relativeChain hz
  have hcomm' := congrArg (fun f => f z) hcomm
  simp only [ConcreteCategory.comp_apply] at hcomm'
  have hfirst : P202Specs.ChainLES.connecting (h complexPair) 2 1 (by decide)
       (relativeClass t hz) =
      homologyMap (K.map t.restrict) 1
        (P202Specs.ChainLES.connecting hΔ 2 1 (by decide) z) := hcomm'.symm
  refine hfirst.trans ?_
  have hz' : P202Specs.ChainLES.connecting hΔ 2 1 (by decide) z =
      classOf ℤ (K.obj (simplexPair 2).sub) 1 (orientedBoundaryZ ℤ ℤ 1 1) hb := hformula
  rw [hz']
  exact P202.MayerVietoris.classOf_map (K.map t.restrict) 1
    (orientedBoundaryZ ℤ ℤ 1 1) hb (boundaryChain_cycle t)

open P202Specs.HurewiczOne P202.HurewiczOne

private theorem pathSimplex_edge (t : Triangle) (i : Fin 3) :
    pathSimplex (edge t i) = (TopCat.toSSet.map t.restrict).app _ (boundarySimplex i) := by
  apply (simplexEquiv complexPair.sub 1).injective
  rw [simplexEquiv_path, P202.SingularChains.simplexEquiv_postcomp]
  apply ContinuousMap.ext
  intro x
  change t.restrict (boundaryFace i
    (Convexity.StdSimplex.homeomorphI.symm (Convexity.StdSimplex.homeomorphI x))) =
      t.restrict (simplexEquiv _ _ (boundarySimplex i) x)
  rw [Homeomorph.symm_apply_apply]
  simp [boundarySimplex]

private theorem boundaryChain_coordinates (t : Triangle) :
    (ordinaryNonnegativeIso ℤ ℤ complexPair.sub 1).hom (boundaryChain t) =
      pathChain (edge t 0) - pathChain (edge t 1) + pathChain (edge t 2) := by
  have h := congrArg
    (fun f => f (orientedBoundary ℤ 1 1))
    (P202.CupProduct.ordinary_chainMap_degree ℤ t.restrict 1)
  simp only [ConcreteCategory.comp_apply] at h
  rw [show (ordinaryNonnegativeIso ℤ ℤ complexPair.sub 1).hom (boundaryChain t) =
    ((chainMap ℤ ℤ t.restrict).f 1) (orientedBoundary ℤ 1 1) from by
      change (ordinaryNonnegativeIso ℤ ℤ complexPair.sub 1).hom
        (((ordinaryFunctor ℤ ℤ).map t.restrict).f 1
          ((ordinaryNonnegativeIso ℤ ℤ (simplexPair 2).sub 1).inv
            (orientedBoundary ℤ 1 1))) = _
      refine (congrArg (fun x => (ordinaryNonnegativeIso ℤ ℤ complexPair.sub 1).hom x) h).trans ?_
      exact (ordinaryNonnegativeIso ℤ ℤ complexPair.sub 1).toLinearEquiv.apply_symm_apply _]
  change ((chainMap ℤ ℤ t.restrict).f 1).hom (orientedBoundary ℤ 1 1) = _
  unfold orientedBoundary pathChain
  let F : Chains ℤ (simplexPair 2).sub 1 →ₗ[ℤ] Chains ℤ complexPair.sub 1 :=
    ((chainMap ℤ ℤ t.restrict).f 1).hom
  change F (∑ i : Fin 3, (-1 : ℤ) ^ i.val • Finsupp.single (boundarySimplex i) 1) = _
  rw [map_sum]
  have hsingle (i : Fin 3) : F (Finsupp.single (boundarySimplex i) 1) =
      Finsupp.single (pathSimplex (edge t i)) 1 :=
    (P202.SingularChains.chainMap_single ℤ ℤ t.restrict 1 (boundarySimplex i) 1).trans
      (congrArg (fun s => Finsupp.single s (1 : ℤ)) (pathSimplex_edge t i).symm)
  simp only [map_zsmul, hsingle, Fin.sum_univ_three]
  norm_num [sub_eq_add_neg]

private theorem boundaryLoop_edgeClass (t : Triangle) :
    edgeClass (boundaryLoop t) =
      edgeProjection complexPair.sub (show Chains ℤ complexPair.sub 1 from
        (ordinaryNonnegativeIso ℤ ℤ complexPair.sub 1).hom (boundaryChain t)) := by
  rw [boundaryChain_coordinates, map_add, map_sub]
  change @edgeClass complexPair.sub _ _
    (((edge t 2).trans (edge t 0)).trans (edge t 1).symm) = _
  have h := @edgeClass_trans complexPair.sub _ _ _ ((edge t 2).trans (edge t 0)) (edge t 1).symm
  have h' := @edgeClass_trans complexPair.sub _ _ _ (edge t 2) (edge t 0)
  have h'' := @edgeClass_symm complexPair.sub _ _ (edge t 1)
  refine h.trans ?_
  rw [h', h'']
  change edgeClass (edge t 2) + edgeClass (edge t 0) + -edgeClass (edge t 1) =
    edgeClass (edge t 0) - edgeClass (edge t 1) + edgeClass (edge t 2)
  abel


private theorem cycleClass_of_coordinates (X : TopCat)
    (z : (K.obj X).X 1) (hz : (K.obj X).d 1 0 z = 0)
    (c : Chains ℤ X 1) (hc : boundary ℤ ℤ X 0 c = 0)
    (h : (ordinaryNonnegativeIso ℤ ℤ X 1).hom z = c) :
    classOf ℤ (K.obj X) 1 z hz = cycleClass X c hc := by
  let C := complex ℤ ℤ X
  let E := C.extend (degreeEmbedding 0)
  let J := C.extendHomologyIso (degreeEmbedding 0) (j := 1) (j' := 1) (by rfl)
  let Jc := C.extendCyclesIso (degreeEmbedding 0) (j := 1) (j' := 1) (by rfl)
  let S := C.sc' 2 1 0
  let f : C.sc 1 ≅ S := C.isoSc' 2 1 0 (by simp) (by simp)
  let w : E.cycles 1 := E.cyclesMk z 0 ((ComplexShape.down ℤ).next_eq' (by decide)) hz
  let F := Jc.hom ≫ ShortComplex.cyclesMap f.hom ≫ S.moduleCatCyclesIso.hom
  have hw : F w = (⟨c, hc⟩ : OneCycles X) := by
    apply Subtype.ext
    change (F ≫ S.moduleCatLeftHomologyData.i) w = c
    have hf : f.hom.τ₂ = 𝟙 _ := rfl
    have hi : F ≫ S.moduleCatLeftHomologyData.i =
        E.iCycles 1 ≫ (ordinaryNonnegativeIso ℤ ℤ X 1).hom := by
      simp only [F, Category.assoc, ShortComplex.moduleCatCyclesIso_hom_i,
        ShortComplex.cyclesMap_i, hf, Category.comp_id]
      exact C.extendCyclesIso_hom_iCycles (degreeEmbedding 0) (j := 1) (j' := 1) (by rfl)
    rw [hi, ConcreteCategory.comp_apply]
    exact (congrArg (fun x => (ordinaryNonnegativeIso ℤ ℤ X 1).hom x)
      (E.i_cyclesMk z 0 _ hz)).trans h
  apply (homologyQuotientEquiv X).injective
  rw [cycleClass, LinearEquiv.apply_symm_apply]
  change (E.homologyπ 1 ≫ J.hom ≫ (ShortComplex.homologyMapIso f).hom ≫
    S.moduleCatHomologyIso.hom) w = _
  have hf : E.homologyπ 1 ≫ J.hom ≫ (ShortComplex.homologyMapIso f).hom ≫
      S.moduleCatHomologyIso.hom = F ≫ S.moduleCatLeftHomologyData.π := by
    have hJ : E.homologyπ 1 ≫ J.hom = Jc.hom ≫ C.homologyπ 1 :=
      C.homologyπ_extendHomologyIso_hom (degreeEmbedding 0) (j := 1) (j' := 1) (by rfl)
    rw [← Category.assoc (E.homologyπ 1), hJ]
    simp only [F, ShortComplex.homologyMapIso_hom, Category.assoc]
    change Jc.hom ≫ (C.sc 1).homologyπ ≫ ShortComplex.homologyMap f.hom ≫
      S.moduleCatHomologyIso.hom = _
    simp only [ShortComplex.homologyπ_naturality_assoc, ShortComplex.π_moduleCatCyclesIso_hom]
  rw [hf, ConcreteCategory.comp_apply, hw]
  rfl

private theorem boundaryClass_eq_loop (t : Triangle) :
    classOf ℤ (K.obj complexPair.sub) 1 (boundaryChain t) (boundaryChain_cycle t) =
      hurewiczFunction (corner t 0) (loopClass (boundaryLoop t)) := by
  let c : Chains ℤ complexPair.sub 1 :=
    (ordinaryNonnegativeIso ℤ ℤ complexPair.sub 1).hom (boundaryChain t)
  have hc : boundary ℤ ℤ complexPair.sub 0 c = 0 := by
    have h := congrArg (fun f => f c)
      (P202.SingularChains.ordinary_boundary ℤ ℤ complexPair.sub 0)
    simp only [ConcreteCategory.comp_apply] at h
    change (ordinaryNonnegativeIso ℤ ℤ complexPair.sub 0).hom
      ((K.obj complexPair.sub).d 1 0 ((ordinaryNonnegativeIso ℤ ℤ complexPair.sub 1).inv c))
       = boundary ℤ ℤ complexPair.sub 0 c at h
    have hc' : (ordinaryNonnegativeIso ℤ ℤ complexPair.sub 1).inv c = boundaryChain t :=
      (ordinaryNonnegativeIso ℤ ℤ complexPair.sub 1).toLinearEquiv.symm_apply_apply _
    rw [hc', boundaryChain_cycle, map_zero] at h
    exact h.symm
  rw [cycleClass_of_coordinates complexPair.sub _ _ c hc rfl, hurewiczFunction_loop]
  apply homologyToEdge_injective
  simp only [homologyToEdge_cycleClass]
  exact (boundaryLoop_edgeClass t).symm


private def referenceWeights : InteriorWeights 2 where
  tail := fun _ => 1 / 3
  pos := by intro; norm_num
  sum_lt := by norm_num [Fin.sum_univ_two]

private def referenceTriangle : Triangle :=
  enclosingSimplex Complex.basisOneI referenceWeights

private theorem reference_coordinates (x : P202.Cellular.StandardSimplex 2) :
    (referenceTriangle.map x).re = x.weights 1 - 1 / 3 ∧
    (referenceTriangle.map x).im = x.weights 2 - 1 / 3 := by
  let z : ℂ := referenceTriangle.map x
  have h (j : Fin 2) : Complex.basisOneI.repr z j = x.weights j.succ - 1 / 3 :=
    congrFun (Complex.basisOneI.equivFun.apply_symm_apply
      (fun i => x.weights i.succ - referenceWeights.tail i)) j
  have h0 := h 0
  have h1 := h 1
  simp only [Complex.coe_basisOneI_repr, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact ⟨h0, h1⟩

private theorem reference_edge_coordinates (i : Fin 3) (s : unitInterval) :
    let w := faceInclusion i (Convexity.StdSimplex.homeomorphI.symm s)
    ((edge referenceTriangle i s).val).re = w.weights 1 - 1 / 3 ∧
    ((edge referenceTriangle i s).val).im = w.weights 2 - 1 / 3 :=
  reference_coordinates _

private theorem reference_slit₂ (s : unitInterval) :
    ((edge referenceTriangle 2 s).val) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  right
  rw [(reference_edge_coordinates 2 s).2, faceInclusion_weight]
  norm_num [Fin.succAbove]

private theorem reference_slit₀ (s : unitInterval) :
    ((edge referenceTriangle 0 s).val) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  let x := Convexity.StdSimplex.homeomorphI.symm s
  have hs := x.total_of_fintype
  rw [Fin.sum_univ_two] at hs
  have h₀ := (reference_edge_coordinates 0 s).1
  have h₁ := (reference_edge_coordinates 0 s).2
  change _ = (faceInclusion 0 x).weights 1 - _ at h₀
  change _ = (faceInclusion 0 x).weights 2 - _ at h₁
  rw [faceInclusion_weight] at h₀ h₁
  norm_num [Fin.succAbove] at h₀ h₁
  by_cases hi : ((edge referenceTriangle 0 s).val).im = 0
  · left
    linarith
  · exact Or.inr hi

private theorem reference_slit₁ (s : unitInterval) :
    -((edge referenceTriangle 1 s).val) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.neg_re, (reference_edge_coordinates 1 s).1, faceInclusion_weight]
  norm_num [Fin.succAbove]

private theorem reference_corner₀ :
    (corner referenceTriangle 0).val.im < 0 := by
  change (referenceTriangle.map (Convexity.StdSimplex.single 0)).im < 0
  rw [(reference_coordinates _).2]
  norm_num [Convexity.StdSimplex.single]

private theorem reference_corner₂ :
    0 < (corner referenceTriangle 2).val.im := by
  change 0 < (referenceTriangle.map (Convexity.StdSimplex.single 2)).im
  rw [(reference_coordinates _).2]
  norm_num [Convexity.StdSimplex.single]

private def argPath {x y : complexPair.sub} (p : Path x y)
    (hp : ∀ s, (p s).val ∈ Complex.slitPlane) :
    Path x.val.arg y.val.arg where
  toFun s := (p s).val.arg
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have h : ContinuousAt (fun u : unitInterval => (p u).val) s :=
      (continuous_subtype_val.comp p.continuous).continuousAt
    exact (Complex.continuousAt_arg (hp s)).comp_of_eq h rfl
  source' := by rw [p.source]
  target' := by rw [p.target]

private theorem exp_arg_radial (z : complexPair.sub) :
    Circle.exp z.val.arg = radial z := by
  apply Subtype.ext
  change Complex.exp (z.val.arg * Complex.I) = z.val / (‖z.val‖ : ℂ)
  have hz : (‖z.val‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property)
  apply (eq_div_iff hz).mpr
  rw [mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z.val

private theorem exp_arg_neg (z : complexPair.sub) :
    Circle.exp ((-z.val).arg + Real.pi) = radial z := by
  let nz : complexPair.sub := ⟨-z.val, neg_ne_zero.mpr z.property⟩
  have h := exp_arg_radial nz
  rw [Circle.exp_add]
  change Circle.exp nz.val.arg * Circle.exp Real.pi = _
  rw [h]
  apply Subtype.ext
  simp only [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, mul_neg, mul_one]
  change -(-z.val / (‖-z.val‖ : ℂ)) = z.val / (‖z.val‖ : ℂ)
  rw [norm_neg, neg_div, neg_neg]

private def lastArgPath :
    Path (corner referenceTriangle 2).val.arg
      ((corner referenceTriangle 0).val.arg + 2 * Real.pi) where
  toFun s := (-((edge referenceTriangle 1).symm s).val).arg + Real.pi
  continuous_toFun := by
    apply Continuous.add _ continuous_const
    apply continuous_iff_continuousAt.mpr
    intro s
    have h : ContinuousAt (fun u : unitInterval => -((edge referenceTriangle 1).symm u).val) s :=
      ((continuous_subtype_val.comp (edge referenceTriangle 1).symm.continuous).neg).continuousAt
    have hs : -((edge referenceTriangle 1).symm s).val ∈ Complex.slitPlane :=
      reference_slit₁ (unitInterval.symm s)
    exact (Complex.continuousAt_arg hs).comp_of_eq h rfl
  source' := by
    rw [Path.source]
    change (-((corner referenceTriangle 2).val)).arg + Real.pi = _
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos reference_corner₂]
    ring
  target' := by
    rw [Path.target]
    change (-((corner referenceTriangle 0).val)).arg + Real.pi = _
    rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg reference_corner₀]
    ring

private def referenceArgPath :
    Path (corner referenceTriangle 0).val.arg
      ((corner referenceTriangle 0).val.arg + 2 * Real.pi) :=
  ((argPath (edge referenceTriangle 2) reference_slit₂).trans
    (argPath (edge referenceTriangle 0) reference_slit₀)).trans lastArgPath

private theorem referenceArgPath_exp (s : unitInterval) :
    Circle.exp (referenceArgPath s) = radial (boundaryLoop referenceTriangle s) := by
  unfold referenceArgPath boundaryLoop
  simp only [Path.trans_apply]
  split <;> rename_i h
  · split
    · exact exp_arg_radial _
    · exact exp_arg_radial _
  · exact exp_arg_neg ((edge referenceTriangle 1).symm _)

private theorem reference_winding (e : Pi1 Circle 1 ≃* Multiplicative ℤ)
    (he : ∀ (a : SourcePath (1 : Circle) 1) (L : C(unitInterval, ℝ)),
      (∀ s, circleCover (L s) = a s) → L 0 = 0 →
      ((e (loopClass a)).toAdd : ℝ) = L 1) :
    (e (loopClass (normalizedLoop referenceTriangle))).toAdd = 1 := by
  let A := (corner referenceTriangle 0).val.arg
  let L : C(unitInterval, ℝ) := ⟨fun s => (referenceArgPath s - A) / (2 * Real.pi),
    (referenceArgPath.continuous.sub continuous_const).div_const _⟩
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hL (s : unitInterval) : circleCover (L s) = normalizedLoop referenceTriangle s := by
    change Circle.exp (2 * Real.pi * ((referenceArgPath s - A) / (2 * Real.pi))) =
      radial (boundaryLoop referenceTriangle s) / radial (corner referenceTriangle 0)
    have hh : 2 * Real.pi * ((referenceArgPath s - A) / (2 * Real.pi)) = referenceArgPath s - A := by
      field_simp
    rw [hh, Circle.exp_sub, referenceArgPath_exp, exp_arg_radial]
  have h0 : L 0 = 0 := by
    change (referenceArgPath 0 - A) / (2 * Real.pi) = 0
    rw [referenceArgPath.source, sub_self, zero_div]
  have h1 : L 1 = 1 := by
    change (referenceArgPath 1 - A) / (2 * Real.pi) = 1
    rw [referenceArgPath.target, add_sub_cancel_left, div_self hp]
  exact_mod_cast (he _ L hL h0).trans h1


private theorem ordinary_cycle_of_coordinates (X : TopCat) (c : Chains ℤ X 1)
    (hc : boundary ℤ ℤ X 0 c = 0) :
    (K.obj X).d 1 0 ((ordinaryNonnegativeIso ℤ ℤ X 1).inv c) = 0 := by
  have h := congrArg (fun f => f c) (P202.SingularChains.ordinary_boundary ℤ ℤ X 0)
  simp only [ConcreteCategory.comp_apply] at h
  change (ordinaryNonnegativeIso ℤ ℤ X 0).hom
    ((K.obj X).d 1 0 ((ordinaryNonnegativeIso ℤ ℤ X 1).inv c)) = boundary ℤ ℤ X 0 c at h
  apply (ordinaryNonnegativeIso ℤ ℤ X 0).toLinearEquiv.injective
  have hzero : (ordinaryNonnegativeIso ℤ ℤ X 0).hom 0 = 0 :=
    (ordinaryNonnegativeIso ℤ ℤ X 0).hom.hom.map_zero
  exact h.trans (hc.trans hzero.symm)

private theorem map_loop_class {X Y : TopCat} (f : X ⟶ Y)
    {x : X} {y : Y} (hy : y = f x) (p : Path x x) :
    (homologyFunctor ℤ ℤ 1).map f (hurewiczFunction x (loopClass p)) =
      hurewiczFunction y (loopClass ((p.map f.hom.continuous).cast hy hy)) := by
  let q := (p.map f.hom.continuous).cast hy hy
  let c := pathChain p
  let z := (ordinaryNonnegativeIso ℤ ℤ X 1).inv c
  let hz := ordinary_cycle_of_coordinates X c (loop_is_cycle x p)
  let z' := (K.map f).f 1 z
  have hz' : (K.obj Y).d 1 0 z' = 0 := by
    change ((K.map f).f 1 ≫ (K.obj Y).d 1 0) z = 0
    rw [HomologicalComplex.Hom.comm, ConcreteCategory.comp_apply, hz, map_zero]
  have hq : (ordinaryNonnegativeIso ℤ ℤ Y 1).hom z' = pathChain q := by
    have h := congrArg (fun g => g c) (P202.CupProduct.ordinary_chainMap_degree ℤ f 1)
    simp only [ConcreteCategory.comp_apply] at h
    refine (congrArg (fun a => (ordinaryNonnegativeIso ℤ ℤ Y 1).hom a) h).trans ?_
    have hs : (TopCat.toSSet.map f).app _ (pathSimplex p) = pathSimplex q := by
      apply (simplexEquiv Y 1).injective
      rw [P202.SingularChains.simplexEquiv_postcomp, simplexEquiv_path, simplexEquiv_path]
      apply ContinuousMap.ext
      intro s
      rfl
    refine ((ordinaryNonnegativeIso ℤ ℤ Y 1).toLinearEquiv.apply_symm_apply _).trans ?_
    exact (P202.SingularChains.chainMap_single ℤ ℤ f 1 (pathSimplex p) 1).trans
      (congrArg (fun s => Finsupp.single s (1 : ℤ)) hs)
  have hc : (ordinaryNonnegativeIso ℤ ℤ X 1).hom z = c :=
    (ordinaryNonnegativeIso ℤ ℤ X 1).toLinearEquiv.apply_symm_apply _
  have hm := P202.MayerVietoris.classOf_map (K.map f) 1 z hz hz'
  change (homologyFunctor ℤ ℤ 1).map f (classOf ℤ (K.obj X) 1 z hz) =
    classOf ℤ (K.obj Y) 1 z' hz' at hm
  rw [cycleClass_of_coordinates X z hz c (loop_is_cycle x p) hc,
    cycleClass_of_coordinates Y z' hz' (pathChain q) (loop_is_cycle y q) hq] at hm
  exact hm

private theorem normalizing_homology (t : Triangle) :
    (homologyFunctor ℤ ℤ 1).map (TopCat.ofHom (normalizingMap t)) =
      (homologyFunctor ℤ ℤ 1).map (TopCat.ofHom radial) := by
  let p := PathConnectedSpace.somePath (radial (corner t 0)) (1 : Circle)
  let H : TopCat.Homotopy (TopCat.ofHom (normalizingMap t)) (TopCat.ofHom radial) :=
    { toFun := fun s => radial s.2 / p s.1
      continuous_toFun := (radial.continuous.comp continuous_snd).div'
        (p.continuous.comp continuous_fst)
      map_zero_left := by intro z; change radial z / p 0 = _; rw [p.source]; rfl
      map_one_left := by intro z; change radial z / p 1 = radial z; rw [p.target, div_one] }
  exact (P202.PrismHomotopy.homology ℤ ℤ H 1).1

private theorem boundaryClass_to_circle (t : Triangle) :
    (homologyFunctor ℤ ℤ 1).map (TopCat.ofHom radial)
      (classOf ℤ (K.obj complexPair.sub) 1 (boundaryChain t) (boundaryChain_cycle t)) =
    hurewiczFunction (1 : Circle) (loopClass (normalizedLoop t)) := by
  rw [← normalizing_homology t, boundaryClass_eq_loop]
  exact map_loop_class (TopCat.ofHom (normalizingMap t)) (div_self' _).symm (boundaryLoop t)

theorem evaluation_eq_winding : evaluation_eq_winding_type := by
  obtain ⟨e, he⟩ := P202.Topology.windingNumber
  let T := TopCat.of Circle
  obtain ⟨u, hu⟩ := P202.HurewiczOne.hurewiczOne T (1 : Circle)
  let w := ((Abelianization.lift e.toMonoidHom).toAdditiveLeft).comp u.symm.toAddMonoidHom
  let W : homology ℤ ℤ T 1 →ₗ[ℤ] ℤ :=
    { toAddHom := w
      map_smul' := fun n x => map_intCast_smul w ℤ ℤ n x }
  have hW (p : Path (1 : Circle) 1) :
      W (hurewiczFunction (1 : Circle) (loopClass p)) = (e (loopClass p)).toAdd := by
    obtain ⟨hp, hup⟩ := hu p
    change W (cycleClass T (pathChain p) hp) = _
    rw [← hup]
    change (Abelianization.lift e.toMonoidHom
      (u.symm (u (Additive.ofMul (Abelianization.of (loopClass p))))).toMul).toAdd = _
    rw [u.symm_apply_apply]
    exact congrArg Multiplicative.toAdd (Abelianization.lift_apply_of e.toMonoidHom (loopClass p))
  obtain ⟨h, hboundary⟩ := connectingBoundary
  let D : relativeHomology ℤ ℤ complexPair 2 →ₗ[ℤ] ℤ :=
    W.comp (((homologyFunctor ℤ ℤ 1).map (TopCat.ofHom radial)).hom.comp
      (P202Specs.ChainLES.connecting h 2 1 (by decide)).hom)
  have hD (t : Triangle) (hz) :
      D (relativeClass t hz) = (e (loopClass (normalizedLoop t))).toAdd := by
    obtain ⟨hz', hb, ht⟩ := hboundary t
    have hh : P202Specs.ChainLES.connecting h 2 1 (by decide) (relativeClass t hz) =
      classOf ℤ (K.obj complexPair.sub) 1 (boundaryChain t) (boundaryChain_cycle t) := ht
    change W (((homologyFunctor ℤ ℤ 1).map (TopCat.ofHom radial))
      (P202Specs.ChainLES.connecting h 2 1 (by decide) (relativeClass t hz))) = _
    rw [hh, boundaryClass_to_circle, hW]
  let g := Geo0702.FibreGenerator.enclosingClass ℤ Complex.basisOneI referenceWeights
  have hz : (ordinary ℤ ℤ (simplexPair 2)).d 2 1 relativeChain = 0 :=
    relativeAffineChain_cycle ℤ ℤ 2 1
  have hg : g = relativeClass referenceTriangle hz := by
    dsimp only [g, Geo0702.FibreGenerator.enclosingClass, relativeClass, referenceTriangle]
    rw [affineClassLinear_apply]
    rfl
  have hgD : D g = 1 := by rw [hg, hD, reference_winding e he]
  let G : ℤ →ₗ[ℤ] relativeHomology ℤ ℤ complexPair 2 :=
    ((relativeHomologyFunctor ℤ ℤ 2).map referenceTriangle).hom.comp (affineClassLinear ℤ ℤ 2)
  have hsurj : Function.Surjective G := by
    have : IsIso ((relativeHomologyFunctor ℤ ℤ 2).map referenceTriangle) :=
      Geo0702.FibreGenerator.enclosingSimplex_homologyIsIso ℤ Complex.basisOneI referenceWeights 2
    exact (asIso ((relativeHomologyFunctor ℤ ℤ 2).map referenceTriangle)).toLinearEquiv.surjective.comp
      (P202.SpheresDisks.SimplexOrientation.affineClassLinear_ring_bijective ℤ 2).2
  refine ⟨e, he, fun t c hc => ⟨hz, ?_⟩⟩
  have hcG : Geo0702.Cohomology.Spec.relativeEval ℤ complexPair 2 c g = 1 :=
    (Geo0702.FibreGenerator.evaluatesTo_iff ℤ _ _ _ _).mp (hc referenceWeights)
  rw [← hD t hz]
  obtain ⟨m, hm⟩ := hsurj (relativeClass t hz)
  rw [← hm]
  have hmG : G m = m • g := by
    change G m = m • G 1
    simpa only [zsmul_eq_mul, mul_one, Int.cast_id] using (map_zsmul G m (1 : ℤ))
  rw [hmG]
  calc
    _ = m • Geo0702.Cohomology.Spec.relativeEval ℤ complexPair 2 c g :=
      map_zsmul (Geo0702.Cohomology.Spec.relativeEval ℤ complexPair 2 c) m g
    _ = m • D g := by rw [hcG, hgD]
    _ = _ := (map_zsmul D m g).symm

end Geo0702.WindingThom
