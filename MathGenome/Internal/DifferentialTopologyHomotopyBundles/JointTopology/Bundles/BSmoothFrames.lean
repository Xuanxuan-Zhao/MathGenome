import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FramePrincipalUpgrade
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FrameAssociated
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FrameGram
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FrameMatrixModels
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FrameOrthogonalCharts
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FrameSubbundleGluing
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.FrameSumIsomorphism
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Induced
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C1_2
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothFrames
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.VCompare
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleOperations
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleMetrics

noncomputable section
namespace JointTopology.Bundles.SmoothFrames
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames
open SmoothManifolds.BundleOperations SmoothManifolds.BundleMetrics

theorem realOperations : realOperationsType :=
  ⟨@exists_smoothFiberMetric, @exists_directSum, @Comparison.sum, @exists_dual,
    @Comparison.dual, @Comparison.metric⟩

theorem real : realType := by
  intro n r X _ S ι E _ _ _ B P
  obtain ⟨h, hh⟩ := P.total
  let A : Lift S P.V := {
    dim := r
    index := ι
    E := E
    B := B
    e := fun x => (P.e x).toAddEquiv
    total := h
    over := hh
    model := P.model.symm.trans P.V.standard.toLinearEquiv
    adapted := by
      intro i x hx
      have hc : x ∈ (P.chart i).baseSet := by rwa [P.domain]
      let := P.atlas i
      refine ⟨coordinates P.V (P.chart i) x hc, fun v => ?_⟩
      rw [← P.coords i x hx v, LinearEquiv.trans_apply, P.model.symm_apply_apply]
      rfl }
  refine ⟨A, ?_, h, hh, ?_, ?_⟩
  · intro g
    obtain ⟨m, hm⟩ := Comparison.metric B P g
    refine ⟨m, ?_, hm⟩
    intro i j k
    change SmoothOnBase S (fun x => m.inner x (P.e x _) (P.e x _)) _
    simp only [hm]
    exact g.smooth i j k
  all_goals
    change IsSmooth B.totalManifold B.totalManifold (h.symm ∘ h)
    rw [show h.symm ∘ h = id by funext z; exact h.symm_apply_apply z]
    exact SmoothManifolds.manifoldContDiff_id _ _ B.totalManifold.smoothStructure.property.1

open SmoothManifolds.FrameData Geo0702.BundleData Filter Topology
section Hermitian

variable {n k : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
  {ι : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean (k+k)) E)]
  {B : BundleDefs.VectorBundle S (k+k) ι E} (J : SmoothData.SmoothComplexStructure B)

private theorem gram (g : SmoothData.SmoothMetric B) (i : ι) (v w : Euclidean (k+k))
    {p : X} (hp : p ∈ B.baseSet i) :
    VectorSmoothAt S.smoothStructure.val (fun x => g.form x
      ((B.trivialization i).symm x v) ((B.trivialization i).symm x w)) p := by
  let a := fun (x : X) (j : Fin (k+k)) => (B.trivialization i).symm x (Pi.single j 1)
  have h : VectorSmoothAt S.smoothStructure.val (fun x =>
      ∑ j, ∑ l, v j * (w l * g.form x (a x j) (a x l))) p := by
    apply VectorSmoothAt.sum
    intro j
    apply VectorSmoothAt.sum
    intro l
    exact VectorSmoothAt.postcomp (h := fun t : ℝ => v j * (w l * t))
      (g.smooth i j l p hp) (contDiff_const.mul (contDiff_const.mul contDiff_id))
  apply h.congr
  have ho : IsOpen (B.baseSet i) := B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
  filter_upwards [ho.mem_nhds hp] with x hx
  have expand (u : Euclidean (k+k)) : (B.trivialization i).symm x u = ∑ j, u j • a x j := by
    let := B.linear i
    have hx' : x ∈ (B.trivialization i).baseSet := by rwa [B.trivialization_baseSet]
    let e := ((B.trivialization i).linearEquivAt ℝ x hx').symm
    change e u = ∑ j, u j • e (Pi.single j 1)
    rw [← show ∑ j, u j • e (Pi.single j 1) = e u by
      simp_rw [← map_smul, ← map_sum]
      congr 1
      ext j
      simp [Finset.sum_apply, Pi.single_apply]]
  rw [expand v, expand w]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum, mul_left_comm]
  exact Finset.sum_comm

private def hermForm (g : SmoothData.SmoothMetric B) (x : X) :
    E x →ₗ[ℝ] E x →ₗ[ℝ] ℂ :=
  let b := g.form x + (g.form x).compl₁₂ (J.mulI x) (J.mulI x)
  b.compr₂ Complex.ofRealLI.toLinearMap +
    (b.compl₂ (J.mulI x)).compr₂ (Complex.I • Complex.ofRealLI.toLinearMap)

private theorem hermForm_apply (g : SmoothData.SmoothMetric B) (x : X) (u v : E x) :
    hermForm J g x u v =
      ↑(g.form x u v + g.form x (J.mulI x u) (J.mulI x v)) +
      Complex.I * ↑(g.form x u (J.mulI x v) - g.form x (J.mulI x u) v) := by
  simp [hermForm, J.square, sub_eq_add_neg]

set_option maxHeartbeats 800000 in
theorem hermitian (J : SmoothData.SmoothComplexStructure B) :
    Nonempty (SmoothData.SmoothHermitianMetric J) := by
  obtain ⟨g⟩ := exists_smoothFiberMetric B
  refine ⟨⟨hermForm J g, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x u v
    rw [hermForm_apply, hermForm_apply, g.symmetric x v u,
      g.symmetric x (J.mulI x v) (J.mulI x u), g.symmetric x v (J.mulI x u),
      g.symmetric x (J.mulI x v) u]
    simp
    ring
  · intro x u hu
    have h : J.mulI x u ≠ 0 := by
      intro hz
      have hs := J.square x u
      rw [hz, map_zero] at hs
      exact hu (neg_eq_zero.mp hs.symm)
    rw [hermForm_apply]
    simpa using add_pos (g.positive x u hu) (g.positive x _ h)
  · intro x u v
    rw [hermForm_apply, hermForm_apply, J.square]
    simp [mul_add, ← mul_assoc]
    ring
  · intro x u v
    rw [hermForm_apply, hermForm_apply, J.square]
    simp [mul_add, ← mul_assoc]
    ring
  · intro i j l p hp
    let u : Euclidean (k+k) := Pi.single j 1
    let v : Euclidean (k+k) := Pi.single l 1
    have h := ((gram g i u v hp).prod (gram g i (modelI k u) (modelI k v) hp)).prod
      ((gram g i u (modelI k v) hp).prod (gram g i (modelI k u) v hp))
    let f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun z =>
      ↑(z.1.1 + z.1.2) + Complex.I * ↑(z.2.1 - z.2.2)
    have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
      (Complex.ofRealLI.contDiff.comp (contDiff_fst.fst.add contDiff_fst.snd)).add
        (contDiff_const.mul (Complex.ofRealLI.contDiff.comp
          (contDiff_snd.fst.sub contDiff_snd.snd)))
    apply (h.postcomp hf).congr
    have ho : IsOpen (B.baseSet i) := B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
    filter_upwards [ho.mem_nhds hp] with x hx
    rw [hermForm_apply, J.in_chart i x hx, J.in_chart i x hx]

end Hermitian

section Isomorphism
open Specs.Geo0702.Core.Principal FrameEquivalence
variable {n r : ℕ} {K G X P Q : Type} [RCLike K] [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Q]
  {S : Manifold n .euclidean X} {V W : VBundle K X}
  {ρ : G →* GeneralLinear K r} {C : MatrixModel ρ}
  {B : Principal C S P} {F : Principal C S Q}
  {A : Lift S V} {D : Lift S W} {m : Option V.Metric} {l : Option W.Metric}
  {J : Link ρ B.toPrincipalBundle V m} {I : Link ρ F.toPrincipalBundle W l}

theorem smoothOfEvaluation (hJ : Evaluates (B := B) A J) (hI : Evaluates (B := F) D I)
    (f : P → Q) (g : V.Total → W.Total) (hg : Carries A D g)
    (he : ∀ p v, g (J.ev p v) = I.ev (f p) v) :
    IsSmooth B.totalManifold F.totalManifold f := by
  apply (hI.2 B.totalManifold f).1.mpr
  intro v
  have hid : IsSmooth B.totalManifold B.totalManifold id :=
    SmoothManifolds.manifoldContDiff_id _ _ B.totalManifold.smoothStructure.property.1
  have hv := (hJ.2 B.totalManifold id).1.mp hid v
  unfold Plot at hv ⊢
  unfold Carries at hg
  have hc := SmoothManifolds.manifoldContDiff_comp _ _ _ _
    A.B.totalManifold.smoothStructure.property.1.1 _ _ hv hg
  simp only [Function.comp_def, id_eq, Homeomorph.apply_symm_apply, he] at hc
  exact hc

def backward (i : VIso m l) (z : W.Total) : V.Total := ⟨z.1,(i.equiv z.1).symm z.2⟩

theorem restrictIsos (hJ : Evaluates (B := B) A J) (hI : Evaluates (B := F) D I)
    (e : PrincipalIso B.toPrincipalBundle F.toPrincipalBundle ≃ VIso m l)
    (he : ∀ i p v, (e i).map (J.ev p v) = I.ev (i.toHomeomorph p) v)
    (forward : ∀ i : SmoothPrincipalIso B F,
      Carries A D (e i.toPrincipalIso).map ∧ Carries D A (backward (e i.toPrincipalIso))) :
    ∃ E : SmoothPrincipalIso B F ≃ SmoothVIso A D m l, ∀ i p v,
      (E i).val.map (J.ev p v) = I.ev (i.toHomeomorph p) v := by
  let t : SmoothPrincipalIso B F → SmoothVIso A D m l :=
    fun i => ⟨e i.toPrincipalIso,forward i⟩
  have ht : Function.Bijective t := by
    constructor
    · intro i j hij
      have hh : i.toPrincipalIso = j.toPrincipalIso := e.injective (congrArg Subtype.val hij)
      cases i
      cases j
      cases hh
      rfl
    · rintro ⟨u, hu, hv⟩
      obtain ⟨i,rfl⟩ := e.surjective u
      have hi := smoothOfEvaluation hJ hI i.toHomeomorph _ hu (he i)
      have hk : ∀ q v, backward (e i) (I.ev q v) = J.ev (i.toHomeomorph.symm q) v := by
        intro q v
        obtain ⟨p,rfl⟩ := i.toHomeomorph.surjective q
        rw [← he i, i.toHomeomorph.symm_apply_apply]
        unfold backward VIso.map
        dsimp only
        rw [LinearEquiv.symm_apply_apply]
      have hj := smoothOfEvaluation hI hJ i.toHomeomorph.symm _ hv hk
      exact ⟨⟨i,hi,hj⟩,rfl⟩
  exact ⟨Equiv.ofBijective t ht,fun i => he i.toPrincipalIso⟩
end Isomorphism
section ComplexPresentation
open Bundle Comparison
open scoped Bundle
open private identify expansion csum from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.VCompare

variable {n k : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
  {ι : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (Euclidean (k+k)) E)]
  {B : BundleDefs.VectorBundle S (k+k) ι E} (J : SmoothData.SmoothComplexStructure B)

private def combine (k : ℕ) : Euclidean (k+k) ≃ₗ[ℝ] Std ℂ k where
  toFun u j := ⟨u (Fin.castAdd k j),u (Fin.natAdd k j)⟩
  invFun v := Fin.addCases (fun j => (v j).re) (fun j => (v j).im)
  left_inv u := by
    funext j
    induction j using Fin.addCases <;> simp only [Fin.addCases_left, Fin.addCases_right]
  right_inv v := by funext j; simp only [Fin.addCases_left, Fin.addCases_right]
  map_add' _ _ := rfl
  map_smul' r v := by funext j; apply Complex.ext <;> simp

private theorem combine_I (v : Euclidean (k+k)) :
    combine k (modelI k v) = Complex.I • combine k v := by
  funext j
  apply Complex.ext
  · change modelI k v (Fin.castAdd k j) = (Complex.I * combine k v j).re
    rw [Complex.I_mul_re, modelI, Fin.addCases_left]; rfl
  · change modelI k v (Fin.natAdd k j) = (Complex.I * combine k v j).im
    rw [Complex.I_mul_im, modelI, Fin.addCases_right]; rfl

private def coord (B : BundleDefs.VectorBundle S (k+k) ι E)
    (i : ι) (x : X) (h : x ∈ B.baseSet i) : E x ≃ₗ[ℝ] Std ℂ k :=
  letI := B.linear i
  ((B.trivialization i).linearEquivAt ℝ x (by rwa [B.trivialization_baseSet])).trans (combine k)

private theorem coord_I (i : ι) (x : X) (h : x ∈ B.baseSet i) (v : E x) :
    coord B i x h (J.mulI x v) = Complex.I • coord B i x h v := by
  obtain ⟨z,rfl⟩ := (coord B i x h).symm.surjective v
  rw [LinearEquiv.apply_symm_apply]
  change coord B i x h (J.mulI x ((B.trivialization i).symm x ((combine k).symm z))) = _
  rw [J.in_chart i x h]
  let := B.linear i
  have hx : x ∈ (B.trivialization i).baseSet := by rwa [B.trivialization_baseSet]
  let a := (B.trivialization i).linearEquivAt ℝ x hx
  change combine k (a (a.symm _)) = _
  rw [a.apply_symm_apply, combine_I, LinearEquiv.apply_symm_apply]

private def complexChange (i j : ι) (x : X) (hi : x ∈ B.baseSet i) (hj : x ∈ B.baseSet j)
    (J : SmoothData.SmoothComplexStructure B) : Std ℂ k →L[ℂ] Std ℂ k :=
  let f := (coord B i x hi).symm.trans (coord B j x hj)
  let g : Std ℂ k →ₗ[ℂ] Std ℂ k := {
    toFun := f
    map_add' := f.map_add
    map_smul' := by
      intro z v
      change f (z • v) = z • f v
      have hi' : f (Complex.I • v) = Complex.I • f v := by
        obtain ⟨u,rfl⟩ := (coord B i x hi).surjective v
        simp only [← coord_I J i x hi, f, LinearEquiv.trans_apply,
          LinearEquiv.symm_apply_apply, coord_I J j x hj]
      have split (w : Std ℂ k) : z • w = z.re • w + z.im • (Complex.I • w) := by
        rw [← Complex.coe_smul, ← Complex.coe_smul z.im, smul_smul, ← add_smul, Complex.re_add_im]
      rw [split, map_add, map_smul, map_smul, hi', ← split] }
  g.toContinuousLinearMap

set_option backward.isDefEq.respectTransparency false in
private def complexCore (J : SmoothData.SmoothComplexStructure B) :
    VectorBundleCore ℂ X (Std ℂ k) ι := by
  classical
  let c := fun (i j : ι) (x : X) => if h : x ∈ B.baseSet i ∩ B.baseSet j then
    complexChange i j x h.1 h.2 J else 0
  have app (i j : ι) (x : X) (hi : x ∈ B.baseSet i) (hj : x ∈ B.baseSet j) (v) :
      c i j x v = coord B j x hj ((coord B i x hi).symm v) := by
    dsimp [c]
    rw [dite_eq_left (show x ∈ B.baseSet i ∩ B.baseSet j from ⟨hi,hj⟩)]
    rfl
  refine {
    baseSet := B.baseSet
    isOpen_baseSet := fun i => B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
    indexAt := fun x => (B.covers x).choose
    mem_baseSet_at := fun x => (B.covers x).choose_spec
    coordChange := c
    coordChange_self := fun i x hi v => (app i i x hi hi v).trans (LinearEquiv.apply_symm_apply _ _)
    coordChange_comp := ?_
    continuousOn_coordChange := ?_ }
  swap
  · rintro i j l x ⟨⟨hi,hj⟩,hl⟩ v
    rw [app j l x hj hl, app i j x hi hj, app i l x hi hl, LinearEquiv.symm_apply_apply]
  · intro i j
    refine continuousOn_clm_apply.mpr fun v => ?_
    refine ContinuousOn.congr (f := fun x => combine k
      (coordinateMap B j x ((B.trivialization i).symm x ((combine k).symm v)))) ?_ ?_
    · rintro x ⟨hi,hj⟩
      exact ((combine k).toContinuousLinearEquiv.continuous.continuousAt.comp
        (transitionVector_smoothAt B i j _ x hi hj).1).continuousWithinAt
    · rintro x ⟨hi,hj⟩
      dsimp only
      rw [app i j x hi hj, coordinateMap_of_mem B j x hj]
      rfl

private theorem hermCont (g : SmoothData.SmoothHermitianMetric J) (P : Presentation B) :
    Continuous (fun z : (P.V.sum P.V).Total =>
      g.form z.1 ((P.e z.1).symm z.2.2) ((P.e z.1).symm z.2.1)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨i,hi⟩ := B.covers p.1
  let d := (P.chart i).prod (P.chart i)
  have hi' : p.1 ∈ (P.chart i).baseSet := by rwa [P.domain]
  have hd : p.1 ∈ d.baseSet := ⟨hi',hi'⟩
  have hb := d.continuousAt_proj (d.mem_source.mpr hd)
  have hz := (d.continuousAt (d.mem_source.mpr hd)).snd
  let a := fun (z : (P.V.sum P.V).Total) => P.model (d z).2.1
  let b := fun (z : (P.V.sum P.V).Total) => P.model (d z).2.2
  let u := fun (x : X) (j : Fin (k+k)) => (B.trivialization i).symm x (Pi.single j 1)
  have h : ContinuousAt (fun z : (P.V.sum P.V).Total =>
      ∑ j, ∑ l, a z j • (b z l • g.form z.1 (u z.1 l) (u z.1 j))) p := by
    apply csum
    intro j
    apply csum
    intro l
    have ha : ContinuousAt a p := P.model.toContinuousLinearEquiv.continuous.continuousAt.comp hz.fst
    have hc : ContinuousAt b p := P.model.toContinuousLinearEquiv.continuous.continuousAt.comp hz.snd
    exact ((continuous_apply j).continuousAt.comp ha).smul
      (((continuous_apply l).continuousAt.comp hc).smul ((g.smooth i l j p.1 hi).1.comp hb))
  apply h.congr
  filter_upwards [hb.preimage_mem_nhds (d.open_baseSet.mem_nhds hd)] with z hz'
  have hx : z.1 ∈ B.baseSet i := by rw [← P.domain]; exact hz'.1
  rw [expansion B P i _ hx, expansion B P i _ hx]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  rfl

private theorem transportHermitian (V : VBundle ℂ X)
    (e : ∀ x, E x ≃ₗ[ℝ] V.underlyingReal.E x)
    (he : ∀ x v, e x (J.mulI x v) = Complex.I • (show V.E x from e x v))
    (g : SmoothData.SmoothHermitianMetric J)
    (hc : Continuous (fun z : (V.sum V).Total =>
      g.form z.1 ((e z.1).symm z.2.2) ((e z.1).symm z.2.1))) :
    ∃ m : V.Metric, ∀ x u v, m.inner x (e x u) (e x v) = g.form x v u := by
  refine ⟨{ inner := fun x u v => g.form x ((e x).symm v) ((e x).symm u)
            symm := fun x u v => (g.conjugate_symm x _ _).symm
            add := fun x u v w => by
              rw [show (e x).symm (v + w) = _ from map_add (e x).symm v w, map_add]
              rfl
            smul := ?_
            pos := fun x u hu => g.positive x _ (fun h => hu ((e x).symm.injective
              (h.trans (map_zero (e x).symm).symm)))
            continuous := hc }, fun x u v => by simp⟩
  intro x u z v
  obtain ⟨w,rfl⟩ := (e x).surjective v
  have h : z • (show V.E x from e x w) = e x (z.re • w + z.im • J.mulI x w) := by
    rw [map_add, map_smul, map_smul, he]
    change z • (show V.E x from e x w) = (z.re : ℂ) • (show V.E x from e x w) +
      (z.im : ℂ) • (Complex.I • (show V.E x from e x w))
    rw [smul_smul, ← add_smul, Complex.re_add_im]
  rw [h, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, g.linear_i,
    Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
theorem complex : complexType := by
  intro n k X _ S ι E _ _ _ B J
  refine ⟨hermitian J, ?_⟩
  let Z := complexCore J
  let V : VBundle ℂ X := {
    F := Std ℂ k
    E := Z.Fiber
    addE := fun _ => inferInstanceAs (IsTopologicalAddGroup (Std ℂ k))
    smulE := fun _ => inferInstanceAs (ContinuousSMul ℂ (Std ℂ k)) }
  let a := fun x => coord B (Z.indexAt x) x (Z.mem_baseSet_at x)
  let e : ∀ x, E x ≃ₗ[ℝ] V.underlyingReal.E x := fun x =>
    { toFun := a x
      invFun := (a x).symm
      left_inv := (a x).symm_apply_apply
      right_inv := (a x).apply_symm_apply
      map_add' := (a x).map_add
      map_smul' := by
        intro r v
        change a x (r • v) = (r : ℂ) • a x v
        rw [map_smul, Complex.coe_smul] }
  have he : ∀ x v, e x (J.mulI x v) = Complex.I • (show V.E x from e x v) :=
    fun x v => coord_I J _ _ (Z.mem_baseSet_at x) v
  have atlas (i : ι) : MemTrivializationAtlas (Z.localTriv i) := ⟨i,rfl⟩
  have coords (i : ι) (x : X) (hx : x ∈ B.baseSet i) (v : E x) :
      (Z.localTriv i ⟨x,e x v⟩).2 = coord B i x hx v := by
    have h : x ∈ B.baseSet (Z.indexAt x) ∩ B.baseSet i := ⟨Z.mem_baseSet_at x,hx⟩
    change Z.coordChange (Z.indexAt x) i x (a x v) = _
    unfold Z complexCore
    dsimp only
    rw [dite_eq_left (show x ∈ B.baseSet (B.covers x).choose ∩ B.baseSet i from h)]
    change coord B i x hx ((a x).symm (a x v)) = _
    rw [LinearEquiv.symm_apply_apply]
  have reCoords (i : ι) (x : X) (hx : x ∈ B.baseSet i) (v : E x) :
      (combine k).symm (Z.localTriv i ⟨x,e x v⟩).2 = (B.trivialization i ⟨x,v⟩).2 := by
    rw [coords i x hx]
    exact (combine k).symm_apply_apply _
  obtain ⟨h, hh⟩ := identify B V.underlyingReal e (fun i =>
    ⟨Z.localTriv i, V.underlyingReal.vector.trivialization_linear' (Z.localTriv i), rfl, (combine k).symm, reCoords i⟩)
  let P : Presentation B := {
    V := V.underlyingReal
    e := e
    chart := Z.localTriv
    atlas := atlas
    domain := fun _ => rfl
    model := (combine k).symm
    coords := reCoords
    total := ⟨h,hh⟩ }
  let A : Lift S V := {
    dim := k+k
    index := ι
    E := E
    B := B
    e := fun x => (e x).toAddEquiv
    total := h
    over := hh
    model := (combine k).trans (V.standard.toLinearEquiv.restrictScalars ℝ)
    adapted := by
      intro i x hx
      refine ⟨((Z.localTriv i).linearEquivAt ℂ x hx).trans V.standard.toLinearEquiv, fun v => ?_⟩
      exact congrArg V.standard (coords i x hx v) }
  refine ⟨V,A,e,?_,he,?_,h,hh,?_,?_⟩
  · change Module.finrank ℂ (Fin k → ℂ) = k
    rw [Module.finrank_pi, Fintype.card_fin]
  · intro g
    obtain ⟨m,hm⟩ := transportHermitian J V e he g (hermCont J g P)
    refine ⟨m,?_,hm⟩
    intro i j l
    change SmoothOnBase S (fun x => m.inner x (e x _) (e x _)) _
    simp only [hm]
    exact g.smooth i l j
  all_goals
    change IsSmooth B.totalManifold B.totalManifold (h.symm ∘ h)
    rw [show h.symm ∘ h = id by funext z; exact h.symm_apply_apply z]
    exact SmoothManifolds.manifoldContDiff_id _ _ B.totalManifold.smoothStructure.property.1
end ComplexPresentation

section Sums
open Bundle SmoothManifolds.BundleOperationsData
open scoped Bundle
variable {n : ℕ} {X K : Type} [TopologicalSpace X] [RCLike K] {S : Manifold n .euclidean X}
  {V W : VBundle K X} (A : Lift S V) (D : Lift S W)
  (R : DirectSumBundle A.B D.B)

local notation "SumSpace" => TotalSpace (Euclidean (A.dim + D.dim)) (fun x => A.E x × D.E x)

set_option backward.isDefEq.respectTransparency false in
private theorem sumTopology :
    letI := R.space.topology
    ∃ h : SumSpace ≃ₜ (V.sum W).Total, ∀ x u, h ⟨x,u⟩ = ⟨x,(A.e x u.1,D.e x u.2)⟩ := by
  let := R.space.topology
  obtain ⟨P,_⟩ := Comparison.present A.B _ (LinearEquiv.refl ℝ (Euclidean A.dim))
  obtain ⟨Q,_⟩ := Comparison.present D.B _ (LinearEquiv.refl ℝ (Euclidean D.dim))
  obtain ⟨p,hp⟩ := P.total
  obtain ⟨q,hq⟩ := Q.total
  obtain ⟨s,hs⟩ := Comparison.sum A.B D.B P Q R
  let f : SumSpace ≃ (V.sum W).Total :=
    { toFun z := ⟨z.1,(A.e z.1 z.2.1,D.e z.1 z.2.2)⟩
      invFun z := ⟨z.1,((A.e z.1).symm z.2.1,(D.e z.1).symm z.2.2)⟩
      left_inv := by rintro ⟨x,u,v⟩; simp
      right_inv := by rintro ⟨x,u,v⟩; simp }
  let t := (p.symm.trans A.total).prodCongr (q.symm.trans D.total)
  have h := t.isInducing.comp ((FiberBundle.Prod.isInducing_diag P.V.F P.V.E Q.V.F Q.V.E).comp
    s.isInducing)
  have hf : IsInducing f := by
    apply (FiberBundle.Prod.isInducing_diag V.F V.E W.F W.E).of_comp_iff.mp
    convert h using 1
    funext z
    obtain ⟨x,u,v⟩ := z
    dsimp only [Function.comp_apply]
    erw [hs x (u,v)]
    change ((⟨x,A.e x u⟩ : V.Total),(⟨x,D.e x v⟩ : W.Total)) =
      (A.total (p.symm ⟨x,P.e x u⟩),D.total (q.symm ⟨x,Q.e x v⟩))
    rw [← hp, ← hq, p.symm_apply_apply, q.symm_apply_apply, A.over, D.over]
  exact ⟨f.toHomeomorphOfIsInducing hf,fun _ _ => rfl⟩

private theorem splitCoordinates :
    letI := R.space.topology
    ∀ i x, x ∈ R.space.bundle.baseSet i → ∀ v : A.E x × D.E x,
    (sumCoordinates A.dim D.dim).symm (R.space.bundle.trivialization i ⟨x,v⟩).2 =
      ((A.B.trivialization i.1 ⟨x,v.1⟩).2,(D.B.trivialization i.2 ⟨x,v.2⟩).2) := by
  let := R.space.topology
  intro i x hx v
  apply (sumCoordinates A.dim D.dim).injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  induction j using Fin.addCases with
  | left j => rw [sumCoordinates_left]; exact R.coordinates_left i x hx v j
  | right j => rw [sumCoordinates_right]; exact R.coordinates_right i x hx v j

private theorem sumProjections :
    letI := R.space.topology
    IsSmooth R.space.bundle.totalManifold A.B.totalManifold
      (fun z : SumSpace => ⟨z.1,z.2.1⟩) ∧
    IsSmooth R.space.bundle.totalManifold D.B.totalManifold
      (fun z : SumSpace => ⟨z.1,z.2.2⟩) := by
  let := R.space.topology
  let U := R.space.bundle
  constructor <;> intro z
  all_goals
    obtain ⟨i,hi⟩ := U.covers z.1
    have hi' : z.1 ∈ A.B.baseSet i.1 ∩ D.B.baseSet i.2 := by
      rw [← R.baseSet]; exact hi
    have hc := (SmoothManifolds.Frames.trivializationCoordinates_smoothAt U i z hi).postcomp
      (sumCoordinates A.dim D.dim).symm.toContinuousLinearEquiv.contDiff
    have ho : IsOpen (U.baseSet i) := U.trivialization_baseSet i ▸ (U.trivialization i).open_baseSet
  · apply SmoothManifolds.Frames.smoothAt_from_trivialization A.B
      U.totalManifold.smoothStructure.property.1 i.1 hi'.1 (U.projection_smooth z)
      (hc.postcomp contDiff_fst) (fun _ => rfl)
    filter_upwards [(U.projection_smooth z).1.preimage_mem_nhds (ho.mem_nhds hi)] with y hy
    exact (congrArg Prod.fst (splitCoordinates A D R i y.1 hy y.2)).symm
  · apply SmoothManifolds.Frames.smoothAt_from_trivialization D.B
      U.totalManifold.smoothStructure.property.1 i.2 hi'.2 (U.projection_smooth z)
      (hc.postcomp contDiff_snd) (fun _ => rfl)
    filter_upwards [(U.projection_smooth z).1.preimage_mem_nhds (ho.mem_nhds hi)] with y hy
    exact (congrArg Prod.snd (splitCoordinates A D R i y.1 hy y.2)).symm


set_option backward.isDefEq.respectTransparency false in
private def sumBundle (h : letI := R.space.topology; SumSpace ≃ₜ (V.sum W).Total)
    (hh : ∀ x u, h ⟨x,u⟩ = ⟨x,(A.e x u.1,D.e x u.2)⟩) :
    Lift S (V.sum W) := by
  letI := R.space.topology
  let L : (Std K V.rank × Std K W.rank) ≃ₗ[K] Std K (V.sum W).rank :=
    (V.standard.toLinearEquiv.symm.prodCongr W.standard.toLinearEquiv.symm).trans
      (V.sum W).standard.toLinearEquiv
  refine {
    dim := A.dim + D.dim
    index := A.index × D.index
    E := fun x => A.E x × D.E x
    B := R.space.bundle
    e := fun x => (A.e x).prodCongr (D.e x)
    total := h
    over := hh
    model := ((sumCoordinates A.dim D.dim).symm.trans (A.model.prodCongr D.model)).trans
      (L.restrictScalars ℝ)
    adapted := ?_ }
  intro i x hx
  have hi := hx
  rw [R.baseSet] at hi
  obtain ⟨a,ha⟩ := A.adapted i.1 x hi.1
  obtain ⟨b,hb⟩ := D.adapted i.2 x hi.2
  refine ⟨(a.prodCongr b).trans L, fun v => ?_⟩
  simp only [LinearEquiv.trans_apply, splitCoordinates A D R i x hx, LinearEquiv.prodCongr_apply,
    ← ha, ← hb]
  rfl

private theorem sumRegular (h : letI := R.space.topology; SumSpace ≃ₜ (V.sum W).Total)
    (hh : ∀ x u, h ⟨x,u⟩ = ⟨x,(A.e x u.1,D.e x u.2)⟩) :
    SumLift A D (sumBundle A D R h hh) := by
  let := R.space.topology
  have hh' (z : SumSpace) : h z = ⟨z.1,(A.e z.1 z.2.1,D.e z.1 z.2.2)⟩ := hh z.1 z.2
  constructor
  · change IsSmooth R.space.bundle.totalManifold A.B.totalManifold
      (A.total.symm ∘ (fun z : (V.sum W).Total => (⟨z.1,z.2.1⟩ : V.Total)) ∘ h)
    convert (sumProjections A D R).1 using 1
    funext z
    dsimp only [Function.comp_apply]
    erw [hh' z]
    exact (congrArg A.total.symm (A.over z.1 z.2.1).symm).trans (A.total.symm_apply_apply _)
  · change IsSmooth R.space.bundle.totalManifold D.B.totalManifold
      (D.total.symm ∘ (fun z : (V.sum W).Total => (⟨z.1,z.2.2⟩ : W.Total)) ∘ h)
    convert (sumProjections A D R).2 using 1
    funext z
    dsimp only [Function.comp_apply]
    erw [hh' z]
    exact (congrArg D.total.symm (D.over z.1 z.2.2).symm).trans (D.total.symm_apply_apply _)

theorem smoothSum : ∃ U : Lift S (V.sum W), SumLift A D U := by
  obtain ⟨R⟩ := exists_directSum A.B D.B
  obtain ⟨t,ht⟩ := sumTopology A D R
  exact ⟨_,sumRegular A D R t ht⟩
end Sums

section Complexification
open Bundle SmoothManifolds.BundleOperationsData
variable {n : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
  {V : VBundle ℝ X} (A : Lift S V) (R : DirectSumBundle A.B A.B)

/-- The Whitney sum uses independent charts on the two factors. To make
the complex structure constant we restrict the indices to the diagonal. -/
private def diagonal :
    letI := R.space.topology
    BundleDefs.VectorBundle S (A.dim+A.dim) A.index (fun x => A.E x × A.E x) :=
  letI := R.space.topology
  let U := R.space.bundle
  { baseSet := fun i => U.baseSet (i,i)
    covers := fun x => by
      obtain ⟨i,hi⟩ := A.B.covers x
      refine ⟨i,?_⟩
      dsimp [U]
      rw [R.baseSet]
      exact ⟨hi,hi⟩
    trivialization := fun i => U.trivialization (i,i)
    trivialization_baseSet := fun i => U.trivialization_baseSet (i,i)
    linear := fun i => U.linear (i,i)
    coordinates := U.coordinates
    totalManifold := U.totalManifold
    chart_mem := fun i => U.chart_mem (i,i)
    projection_smooth := U.projection_smooth
    zero_smooth := U.zero_smooth
    add_smooth := fun i => U.add_smooth (i,i)
    smul_smooth := fun i => U.smul_smooth (i,i) }

private def rotate :
    letI := R.space.topology
    SmoothData.SmoothComplexStructure (diagonal A R) := by
  letI := R.space.topology
  refine {
    mulI := fun x => (-LinearMap.snd ℝ (A.E x) (A.E x)).prod (LinearMap.fst ℝ (A.E x) (A.E x))
    square := fun x u => rfl
    in_chart := ?_ }
  intro i x hx z
  let U := R.space.bundle
  let := U.linear (i,i)
  let := A.B.linear i
  have hx' : x ∈ U.baseSet (i,i) := hx
  have hi : x ∈ A.B.baseSet i := by rw [R.baseSet] at hx'; exact hx'.1
  let a := (A.B.trivialization i).linearEquivAt ℝ x (by rwa [A.B.trivialization_baseSet])
  let d := (U.trivialization (i,i)).linearEquivAt ℝ x (by rwa [U.trivialization_baseSet])
  change (-(d.symm z).2,(d.symm z).1) = d.symm (modelI A.dim z)
  have hl (v : A.E x × A.E x) (j : Fin A.dim) :
      d v (Fin.castAdd A.dim j) = a v.1 j := R.coordinates_left (i,i) x hx' v j
  have hr (v : A.E x × A.E x) (j : Fin A.dim) :
      d v (Fin.natAdd A.dim j) = a v.2 j := R.coordinates_right (i,i) x hx' v j
  apply d.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  induction j using Fin.addCases with
  | left j =>
    rw [hl, map_neg, Pi.neg_apply, ← hr (d.symm z), LinearEquiv.apply_symm_apply,
      modelI, Fin.addCases_left]
  | right j =>
    rw [hr, ← hl (d.symm z), LinearEquiv.apply_symm_apply, modelI, Fin.addCases_right]

def realFiber (x : X) : A.E x ≃ₗ[ℝ] V.E x where
  toAddEquiv := A.e x
  map_smul' := by
    intro c v
    obtain ⟨i,hi⟩ := A.B.covers x
    obtain ⟨a,ha⟩ := A.adapted i x hi
    let := A.B.linear i
    let d := (A.B.trivialization i).linearEquivAt ℝ x (by rwa [A.B.trivialization_baseSet])
    apply a.injective
    change a (A.e x (c • v)) = a (c • A.e x v)
    rw [ha, map_smul, ha]
    change A.model (d (c • v)) = c • A.model (d v)
    rw [map_smul, map_smul]

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
theorem complexification : complexificationType := by
  intro n X _ S V A
  obtain ⟨R⟩ := exists_directSum A.B A.B
  let := R.space.topology
  obtain ⟨h,hh⟩ := sumTopology A A R
  let U := sumBundle A A R h hh
  let J := rotate A R
  obtain ⟨_,W,D,b,hr,hb,_,t,ht,hf,hg⟩ := complex J
  let a := fun x => (realFiber A x).prodCongr (realFiber A x)
  let e : ∀ x, (V.sum V).E x ≃ₗ[ℝ] W.underlyingReal.E x :=
    fun x => (a x).symm.trans (b x)
  let f := fun z : (V.sum V).Total => (⟨z.1,e z.1 z.2⟩ : W.Total)
  let g := fun z : W.Total => (⟨z.1,(e z.1).symm z.2⟩ : (V.sum V).Total)
  have ef : f = t ∘ h.symm := by
    funext z
    obtain ⟨⟨x,u⟩,rfl⟩ := h.surjective z
    rw [Function.comp_apply, h.symm_apply_apply, ht, hh]
    change (⟨x,b x ((a x).symm (a x u))⟩ : W.Total) = _
    rw [LinearEquiv.symm_apply_apply]
  have eg : g = h ∘ t.symm := by
    funext z
    obtain ⟨⟨x,u⟩,rfl⟩ := t.surjective z
    rw [Function.comp_apply, t.symm_apply_apply, ht, hh]
    change (⟨x,a x ((b x).symm (b x u))⟩ : (V.sum V).Total) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have cf : Continuous f := ef.symm ▸ (t.continuous.comp h.symm.continuous)
  have cg : Continuous g := eg.symm ▸ (h.continuous.comp t.symm.continuous)
  let L : (V.sum V).Iso W.underlyingReal := ⟨e,cf,cg⟩
  refine ⟨W,D,U,L,sumRegular A A R h hh,?_,?_,?_,?_⟩
  · rw [hr]
    have he := A.model.finrank_eq
    simpa [Euclidean, Std, Module.finrank_pi] using he
  · intro x v w
    change b x ((a x).symm (-w,v)) = Complex.I • (show W.E x from b x ((a x).symm (v,w)))
    rw [← hb]
    change b x ((realFiber A x).symm (-w), (realFiber A x).symm v) = _
    rw [map_neg]
    rfl
  · change IsSmooth (diagonal A R).totalManifold D.B.totalManifold (D.total.symm ∘ f ∘ h)
    rw [ef, Function.comp_assoc, show h.symm ∘ h = id by funext z; exact h.symm_apply_apply z]
    exact hf
  · change IsSmooth D.B.totalManifold (diagonal A R).totalManifold (h.symm ∘ g ∘ D.total)
    rw [eg, ← Function.comp_assoc, ← Function.comp_assoc, show h.symm ∘ h = id by
      funext z; exact h.symm_apply_apply z]
    exact hg
end Complexification

section Metrics
open SmoothManifolds
open FrameEquivalence.Construction
variable {n : ℕ} {X K : Type} [TopologicalSpace X] [RCLike K] {S : JointTopology.Manifold n .euclidean X}
  {V : VBundle K X} (A : Lift S V)
  {ρ : A.index → X → ℝ} (hρ : IsSmoothPartition S.smoothStructure.val ρ)

private def localVector (i : A.index) (x : X) (u : V.E x) : Std K V.rank :=
  A.model (coordinateMap A.B i x ((A.e x).symm u))

private theorem vectorChart (i : A.index) (x : X) (hx : x ∈ A.B.baseSet i) :
    ∃ a : V.E x ≃ₗ[K] Std K V.rank, ∀ v, localVector A i x v = a v := by
  obtain ⟨a,ha⟩ := A.adapted i x hx
  refine ⟨a,fun v => ?_⟩
  rw [localVector, coordinateMap_of_mem A.B i x hx, ← ha, AddEquiv.apply_symm_apply]

private def average (hρ : IsSmoothPartition S.smoothStructure.val ρ) (x : X) (u v : V.E x) : K :=
  ∑ i ∈ activeCharts ρ hρ.2.2.1 x,
    ρ i x • pairing (localVector A i x u) (localVector A i x v)

private theorem averageSmooth (hsub : IsSubordinate A.B.baseSet ρ)
    {m : ℕ} {Y : Type} [TopologicalSpace Y] {b : ModelKind}
    (T : JointTopology.Manifold m b Y) (p : Y → X) (hp : IsSmooth T S p)
    (u v : ∀ y, A.E (p y)) (y : Y)
    (hu : ∀ i, p y ∈ A.B.baseSet i → VectorSmoothAt T.smoothStructure.val
      (fun z => coordinateMap A.B i (p z) (u z)) y)
    (hv : ∀ i, p y ∈ A.B.baseSet i → VectorSmoothAt T.smoothStructure.val
      (fun z => coordinateMap A.B i (p z) (v z)) y) :
    VectorSmoothAt T.smoothStructure.val
      (fun z => average A hρ (p z) (A.e _ (u z)) (A.e _ (v z))) y := by
  classical
  let c := fun i z => A.model (coordinateMap A.B i (p z) (u z))
  let d := fun i z => A.model (coordinateMap A.B i (p z) (v z))
  let f := fun i z => ρ i (p z) • pairing (c i z) (d i z)
  have smooth (i) : VectorSmoothAt T.smoothStructure.val (f i) y := by
    by_cases hy : p y ∈ ModelData.sectionSupport (ρ i)
    · have h := hsub i hy
      have hc : VectorSmoothAt T.smoothStructure.val (c i) y :=
        (hu i h).postcomp A.model.toContinuousLinearEquiv.contDiff
      have hd : VectorSmoothAt T.smoothStructure.val (d i) y :=
        (hv i h).postcomp A.model.toContinuousLinearEquiv.contDiff
      have hw : VectorSmoothAt S.smoothStructure.val (ρ i) (p y) :=
        (scalarContDiffAt_iff _ _ _ _).mp (hρ.1 i _)
      have ht : VectorSmoothAt T.smoothStructure.val
          (fun z => pairing (c i z) (d i z)) y := by
        unfold pairing
        apply VectorSmoothAt.sum
        intro j
        have h1 := (hc.postcomp (ContinuousLinearMap.proj (R := ℝ) j).contDiff).postcomp
          (RCLike.conjCLE : K ≃L[ℝ] K).contDiff
        have h2 := hd.postcomp (ContinuousLinearMap.proj (R := ℝ) j).contDiff
        exact (h1.prod h2).postcomp (contDiff_fst.mul contDiff_snd)
      exact ((hw.comp S.smoothStructure.property.1.1 (hp y)).prod ht).postcomp
        (contDiff_fst.smul contDiff_snd)
    · apply (VectorSmoothAt.const _ (0 : K) y).congr
      filter_upwards [(hp y).1.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds hy)] with z hz
      have h : ρ i (p z) = 0 := by
        by_contra hn
        exact hz (subset_closure hn)
      simp [f,h]
  obtain ⟨U,hU,fin⟩ := hρ.2.2.1 (p y)
  let s := fin.toFinset
  have H : VectorSmoothAt T.smoothStructure.val (fun z => ∑ i : s, f i.val z) y :=
    VectorSmoothAt.sum (fun i => smooth i.val)
  apply H.congr
  filter_upwards [(hp y).1.preimage_mem_nhds hU] with z hz
  rw [Finset.sum_coe_sort (s := s) (f := fun i => f i z)]
  simp only [average,localVector,AddEquiv.symm_apply_apply]
  symm
  change ∑ i ∈ activeCharts ρ hρ.2.2.1 (p z), f i z = ∑ i ∈ s, f i z
  apply Finset.sum_subset
  · intro i hi
    exact fin.mem_toFinset.mpr ⟨p z,(mem_activeCharts _ _ _ _).mp hi,hz⟩
  · intro i _ hi
    have h : ρ i (p z) = 0 := by
      by_contra hn
      exact hi ((mem_activeCharts _ _ _ _).mpr (subset_closure hn))
    simp [f,h]

private theorem averageContinuous (hsub : IsSubordinate A.B.baseSet ρ) :
    Continuous (fun z : (V.sum V).Total => average A hρ z.1 z.2.1 z.2.2) := by
  obtain ⟨R⟩ := exists_directSum A.B A.B
  let := R.space.topology
  obtain ⟨t,ht⟩ := sumTopology A A R
  let U := R.space.bundle
  let Y := Bundle.TotalSpace (ModelData.Euclidean (A.dim + A.dim)) (fun x => A.E x × A.E x)
  have aux (u : ∀ z : Y, A.E z.1)
      (hu : IsSmooth U.totalManifold A.B.totalManifold (fun z : Y => ⟨z.1,u z⟩))
      (z : Y) (i : A.index) (hi : z.1 ∈ A.B.baseSet i) :
      VectorSmoothAt U.totalManifold.smoothStructure.val (fun w => coordinateMap A.B i w.1 (u w)) z := by
    have h := (SmoothManifolds.Frames.trivializationCoordinates_smoothAt A.B i ⟨z.1,u z⟩ hi).comp
      (g := fun w : Y => (⟨w.1,u w⟩ : Bundle.TotalSpace (ModelData.Euclidean A.dim) A.E)) (x := z)
      A.B.totalManifold.smoothStructure.property.1.1 (hu z)
    apply h.congr
    have ho : IsOpen (A.B.baseSet i) :=
      A.B.trivialization_baseSet i ▸ (A.B.trivialization i).open_baseSet
    filter_upwards [(U.projection_smooth z).1.preimage_mem_nhds (ho.mem_nhds hi)] with w hw
    exact (coordinateMap_of_mem A.B i _ hw _).symm
  have hc : Continuous (fun z : Y => average A hρ z.1 (A.e _ z.2.1) (A.e _ z.2.2)) :=
    continuous_iff_continuousAt.mpr fun z =>
      (averageSmooth A hρ hsub U.totalManifold Bundle.TotalSpace.proj U.projection_smooth
        (fun w => w.2.1) (fun w => w.2.2) z
        (aux _ (sumProjections A A R).1 z) (aux _ (sumProjections A A R).2 z)).1
  convert hc.comp t.symm.continuous using 1
  funext z
  obtain ⟨⟨x,v⟩,rfl⟩ := t.surjective z
  rw [Function.comp_apply, t.symm_apply_apply, ht]

set_option maxHeartbeats 700000 in
theorem metrics : metricsType := by
  intro K _ n X _ S V A
  obtain ⟨ρ,hρ,hsub⟩ := exists_smooth_partition S A.B.baseSet
    (fun i => A.B.trivialization_baseSet i ▸ (A.B.trivialization i).open_baseSet) A.B.covers
  have chart (x) (i) (hi : i ∈ activeCharts ρ hρ.2.2.1 x) :=
    vectorChart A i x (hsub i ((mem_activeCharts _ _ _ _).mp hi))
  refine ⟨{ inner := average A hρ
            symm := ?_
            add := ?_
            smul := ?_
            pos := ?_
            continuous := averageContinuous A hρ hsub },?_⟩
  · intro x u v
    unfold average
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [star_smul, star_trivial, pairing, star_sum, star_mul, star_star]
  · intro x u v w
    unfold average
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨a,ha⟩ := chart x i hi
    simp only [ha, map_add, pairing, Pi.add_apply, mul_add, Finset.sum_add_distrib, smul_add]
  · intro x u c v
    unfold average
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨a,ha⟩ := chart x i hi
    simp only [ha, map_smul, pairing, Pi.smul_apply, smul_eq_mul, RCLike.real_smul_eq_coe_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro x u hu
    unfold average
    rw [map_sum]
    have hp (i) (hi : i ∈ activeCharts ρ hρ.2.2.1 x) :
        0 < RCLike.re (pairing (localVector A i x u) (localVector A i x u)) := by
      obtain ⟨a,ha⟩ := chart x i hi
      rw [ha]
      exact pairingPos _ (by simpa using hu)
    apply Finset.sum_pos'
    · intro i hi
      rw [RCLike.smul_re]
      exact mul_nonneg (hρ.2.1 i x) (hp i hi).le
    · have hn : ∃ i, ρ i x ≠ 0 := by
        by_contra! hz
        have h := hρ.2.2.2 x
        simp [hz] at h
      obtain ⟨i,hi⟩ := hn
      have hm := (mem_activeCharts ρ hρ.2.2.1 i x).mpr (subset_closure hi)
      refine ⟨i,hm,?_⟩
      rw [RCLike.smul_re]
      exact mul_pos (lt_of_le_of_ne (hρ.2.1 i x) hi.symm) (hp i hm)
  · intro i j l x hx
    exact averageSmooth A hρ hsub S id (manifoldContDiff_id _ _ S.smoothStructure.property.1)
      (fun y => (A.B.trivialization i).symm y (Pi.single j 1))
      (fun y => (A.B.trivialization i).symm y (Pi.single l 1)) x
      (fun a => transitionVector_smoothAt A.B i a _ x hx)
      (fun a => transitionVector_smoothAt A.B i a _ x hx)
end Metrics

section Moving
open Specs.Geo0702.Core.Principal FrameEquivalence SmoothManifolds.QuotientBundles
open private smooth_comp smooth_to_open smooth_of_restrictions from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing

variable {n r t : ℕ} {K G X P Q Y : Type} [RCLike K] [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace Y]
  {S : Manifold n .euclidean X} {V W : VBundle K X}
  {ρ : G →* GeneralLinear K r} {C : MatrixModel ρ}
  {B : Principal C S P} {F : Principal C S Q}
  {A : Lift S V} {D : Lift S W} {m : Option V.Metric} {l : Option W.Metric}
  {J : Link ρ B.toPrincipalBundle V m} {I : Link ρ F.toPrincipalBundle W l}
  {T : Manifold t .euclidean Y}

private theorem invTotal (A : Lift S V) (x : X) (v : V.E x) :
    A.total.symm ⟨x,v⟩ = ⟨x,(A.e x).symm v⟩ := by
  apply A.total.injective
  rw [Homeomorph.apply_symm_apply, A.over, AddEquiv.apply_symm_apply]

theorem plotBase (A : Lift S V) {w : Y → V.Total} (hw : Plot A T w) :
    IsSmooth T S (fun z => (w z).1) := by
  have h := smooth_comp (f := A.total.symm ∘ w) hw A.B.projection_smooth
  convert h using 1
  funext z
  dsimp only [Function.comp_apply]
  exact (congrArg Bundle.TotalSpace.proj (invTotal A (w z).1 (w z).2)).symm

private def vectorCoord (A : Lift S V) (i : A.index) (w : V.Total) :=
  (A.B.trivialization i (A.total.symm w)).2

private theorem vectorCoord_smooth {w : Y → V.Total} (hw : Plot A T w) (i : A.index)
    (y : Y) (hi : (w y).1 ∈ A.B.baseSet i) :
    VectorSmoothAt T.smoothStructure.val (fun z => vectorCoord A i (w z)) y := by
  apply VectorSmoothAt.comp (g := A.total.symm ∘ w)
    (f := fun q => (A.B.trivialization i q).2)
    A.B.totalManifold.smoothStructure.property.1.1 _ (hw y)
  apply SmoothManifolds.Frames.trivializationCoordinates_smoothAt
  change (A.total.symm (w y)).1 ∈ _
  obtain ⟨⟨x,u⟩,hu⟩ := A.total.surjective (w y)
  rw [← hu,Homeomorph.symm_apply_apply]
  rw [← hu,A.over] at hi
  exact hi

private theorem chartLinear (i : A.index) (x : X) (hx : x ∈ A.B.baseSet i)
    (a : Std K r ≃ₗ[K] V.E x) (d : Euclidean A.dim ≃ₗ[ℝ] Std K r) :
    ∃ L : Euclidean A.dim ≃L[ℝ] Euclidean A.dim, ∀ z,
      vectorCoord A i ⟨x,a (d z)⟩ = L z := by
  obtain ⟨b,hb⟩ := A.adapted i x hx
  refine ⟨((d.trans ((a.trans b).restrictScalars ℝ)).trans A.model.symm).toContinuousLinearEquiv,
    fun z => ?_⟩
  change vectorCoord A i ⟨x,a (d z)⟩ = A.model.symm (b (a (d z)))
  generalize a (d z) = v
  obtain ⟨u,rfl⟩ := (A.e x).surjective v
  rw [vectorCoord, ← A.over, Homeomorph.symm_apply_apply, hb, LinearEquiv.symm_apply_apply]

private theorem columns (L : Euclidean n ≃L[ℝ] Euclidean n) :
    columnOperator (fun j => L (Pi.single j 1)) = L.toContinuousLinearMap := by
  ext v j
  rw [columnOperator_apply]
  have h : (∑ i, v i • (Pi.single i 1 : Euclidean n)) = v := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  simp_rw [← map_smul, ← map_sum, h]
  rfl

set_option maxHeartbeats 700000 in
theorem movingCoordinatesOfColumns {B : PrincipalBundle G X P} (J : Link ρ B V m)
    (p : Y → P) (hp : ∀ v, Plot A T (fun z => J.ev (p z) v))
    (w : Y → V.Total) (hw : Plot A T w) (h : ∀ y, B.proj (p y) = (w y).1) :
    ∃ v : Y → Std K r, SmoothOnBase T v Set.univ ∧ ∀ y, J.ev (p y) (v y) = w y := by
  choose a ha _ using fun y => J.linear _ (p y) (h y)
  let v := fun y => (a y).symm (w y).2
  have hv (y) : J.ev (p y) (v y) = w y := by rw [ha]; simp [v]
  refine ⟨v,?_,hv⟩
  intro y _
  obtain ⟨i,hi⟩ := A.B.covers (w y).1
  obtain ⟨d⟩ : Nonempty (Euclidean A.dim ≃ₗ[ℝ] Std K r) := by rw [← J.rank]; exact ⟨A.model⟩
  let c := fun z (j : Fin A.dim) => vectorCoord A i (J.ev (p z) (d (Pi.single j 1)))
  have hc : VectorSmoothAt T.smoothStructure.val (fun z => columnOperator (c z)) y := by
    apply columnOperator_smooth
    intro j
    apply vectorCoord_smooth (hp _)
    rw [ha]
    exact hi
  have eq (z) (hz : (w z).1 ∈ A.B.baseSet i) :
      ∃ L : Euclidean A.dim ≃L[ℝ] Euclidean A.dim,
        columnOperator (c z) = L.toContinuousLinearMap ∧ vectorCoord A i (w z) = L (d.symm (v z)) := by
    obtain ⟨L,hL⟩ := chartLinear (A := A) i _ hz (a z) d
    refine ⟨L,?_,?_⟩
    · simp only [c,ha,hL]
      exact columns L
    · rw [← hL,LinearEquiv.apply_symm_apply]
      exact congrArg (vectorCoord A i) ((ha z (v z)).symm.trans (hv z)).symm
  obtain ⟨L,hL,_⟩ := eq y hi
  have inv : (columnOperator (c y)).IsInvertible := by
    rw [hL]; exact ContinuousLinearMap.isInvertible_equiv
  apply (((hc.inverse inv).clm_apply (vectorCoord_smooth hw i y hi)).postcomp
    d.toContinuousLinearEquiv.contDiff).congr
  have ho : IsOpen (A.B.baseSet i) :=
    A.B.trivialization_baseSet i ▸ (A.B.trivialization i).open_baseSet
  have hb : ContinuousAt (fun z => (w z).1) y := (plotBase A hw y).1
  filter_upwards [hb.preimage_mem_nhds (ho.mem_nhds hi)] with z hz
  obtain ⟨M,hM,he⟩ := eq z hz
  change d ((columnOperator (c z)).inverse (vectorCoord A i (w z))) = v z
  rw [hM, ContinuousLinearMap.inverse_equiv, he]
  exact (congrArg d (M.symm_apply_apply _)).trans (d.apply_symm_apply _)

theorem movingCoordinates (hJ : Evaluates (B := B) A J)
    (p : Y → P) (hp : IsSmooth T B.totalManifold p)
    (w : Y → V.Total) (hw : Plot A T w) (h : ∀ y, B.proj (p y) = (w y).1) :
    ∃ v : Y → Std K r, SmoothOnBase T v Set.univ ∧ ∀ y, J.ev (p y) (v y) = w y :=
  movingCoordinatesOfColumns J p ((hJ.2 T p).1.mp hp) w hw h

set_option maxHeartbeats 700000 in
/-- Descent from equivariant evaluation to a map on vectors, tested on the
whole source bundle using local principal sections. -/
theorem smoothDescent (hJ : Evaluates (B := B) A J) (hI : Evaluates (B := F) D I)
    (f : P → Q) (hf : IsSmooth B.totalManifold F.totalManifold f)
    (g : V.Total → W.Total) (he : ∀ p v, g (J.ev p v) = I.ev (f p) v) :
    Carries A D g := by
  let M := A.B.totalManifold
  let U := fun c : B.charts => Bundle.TotalSpace.proj (E := A.E) (F := Euclidean A.dim) ⁻¹' c.val.baseSet
  have hU (c : B.charts) : IsOpen (U c) :=
    c.val.isOpen_baseSet.preimage (continuous_iff_continuousAt.mpr fun z => (A.B.projection_smooth z).1)
  have cover (z) : ∃ c, z ∈ U c := by
    obtain ⟨c,hc,hz⟩ := B.covers z.1
    exact ⟨⟨c,hc⟩,hz⟩
  unfold Carries
  apply smooth_of_restrictions U hU cover
  intro c
  let T := openManifold M (U c) (hU c)
  have hi : IsSmooth T M Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold M (U c) (hU c)).choose_spec.2.2
  let p := fun z : U c => c.val.section ⟨z.val.1,z.property⟩
  let w := fun z : U c => A.total z.val
  have hp : IsSmooth T B.totalManifold p := by
    have hbase : IsSmooth T S (fun z : U c => z.val.1) :=
      smooth_comp hi A.B.projection_smooth
    have H := smooth_to_open c.val.isOpen_baseSet _ hbase (fun z => z.property)
    exact smooth_comp H (Geo0702.Holonomy.Induced.smooth_chart_section B c _ c.val.isOpen_baseSet rfl)
  have hw : Plot A T w := by
    unfold Plot
    simp only [Function.comp_def, w, Homeomorph.symm_apply_apply]
    exact hi
  have base (z : U c) : B.proj (p z) = (w z).1 := by
    have hz := A.over z.val.1 z.val.2
    change B.proj (c.val.section _) = (A.total ⟨z.val.1,z.val.2⟩).1
    rw [hz]
    exact c.val.section_proj _
  obtain ⟨v,hv,ev⟩ := movingCoordinates hJ p hp w hw base
  have H := (hI.2 T (fun z => f (p z))).2 (smooth_comp hp hf) v hv
  have eq (z) : I.ev (f (p z)) (v z) = g (w z) := (he _ _).symm.trans (congrArg g (ev z))
  unfold Plot at H
  simp only [eq] at H
  exact H

theorem smoothIsos {b : Bool} (h : Correspondence ρ b)
    (hm : m.isSome = b) (hl : l.isSome = b)
    (hJ : Evaluates (B := B) A J) (hI : Evaluates (B := F) D I) :
    ∃ E : SmoothPrincipalIso B F ≃ SmoothVIso A D m l, ∀ i p v,
      (E i).val.map (J.ev p v) = I.ev (i.toHomeomorph p) v := by
  obtain ⟨e,he⟩ := (h.2 hm J).2.1 hl I
  apply restrictIsos hJ hI e he
  intro i
  refine ⟨smoothDescent hJ hI _ i.smooth_toFun _ (he i.toPrincipalIso),
    smoothDescent hI hJ _ i.smooth_invFun _ ?_⟩
  intro q v
  obtain ⟨p,rfl⟩ := i.toHomeomorph.surjective q
  rw [← he i.toPrincipalIso, i.toHomeomorph.symm_apply_apply]
  unfold backward VIso.map
  dsimp only
  rw [LinearEquiv.symm_apply_apply]
end Moving

section BaseChange
open Bundle SmoothManifolds.BundleOperationsData Specs.Geo0702.Core.Principal FrameEquivalence
open private smooth_comp smooth_to_open smooth_of_restrictions smooth_pair smooth_pullback_bundle from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
variable {n r t d : ℕ} {K G X P Y Z : Type} [RCLike K] [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Y] [TopologicalSpace Z]
  {S : Manifold n .euclidean X} {V : VBundle K X}
  {ρ : G →* GeneralLinear K r} {C : MatrixModel ρ} {B : Principal C S P}
  {m : Option V.Metric} {J : Link ρ B.toPrincipalBundle V m}
  {T : Manifold t .euclidean Y} {H : Manifold d .euclidean Z}
  (f : C(Y,X)) (hf : IsSmooth T S f)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem principalLift (p : Z → PullbackTotal B.toPrincipalBundle f)
    (hy : IsSmooth H T (fun z => (p z).val.1))
    (hp : IsSmooth H B.totalManifold (fun z => (p z).val.2)) :
    IsSmooth H (smooth_pullback_bundle B f f.continuous hf).bundle.totalManifold p := by
  let R := (smooth_pullback_bundle B f f.continuous hf).bundle
  let U (i : B.charts) := (fun z => f (p z).val.1) ⁻¹' i.val.baseSet
  have hU (i : B.charts) : IsOpen (U i) :=
    i.val.isOpen_baseSet.preimage (f.continuous.comp
      (continuous_iff_continuousAt.mpr fun z => (hy z).1))
  have cover (z) : ∃ i, z ∈ U i := by
    obtain ⟨i,hi,hz⟩ := B.covers (f (p z).val.1)
    exact ⟨⟨i,hi⟩,hz⟩
  apply smooth_of_restrictions U hU cover
  intro i
  let N := openManifold H (U i) (hU i)
  have hι : IsSmooth N H Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold H (U i) (hU i)).choose_spec.2.2
  let c := pullbackChart B.toPrincipalBundle f f.continuous i.val
  have hc : c ∈ R.charts := ⟨i.val,i.property,rfl⟩
  obtain ⟨L,_,hL⟩ := R.smooth_charts c hc
  have h1 := smooth_to_open c.isOpen_baseSet _ (smooth_comp hι hy) (fun z => z.property)
  have h2 := Geo0702.Holonomy.Induced.smooth_group_coordinate B i _
    (smooth_comp hι hp) (fun z => by rw [← (p z.val).property]; exact z.property)
  have hh := smooth_pair L _ _ h1 h2
  have ht := (SmoothManifolds.exists_openSubset_smoothManifold R.totalManifold
    (R.proj ⁻¹' c.baseSet) (c.isOpen_baseSet.preimage R.continuous_proj)).choose_spec.2.2
  have e := smooth_comp (smooth_comp hh hL) ht
  convert e using 1
  funext z
  exact (congrArg Subtype.val (c.trivialization.symm_apply_apply
    ⟨p z.val,z.property⟩)).symm

variable (A : Lift S V) (R : PullbackBundle A.B T f)
local notation "PB" => TotalSpace (Euclidean A.dim) (fun y => A.E (f y))

set_option backward.isDefEq.respectTransparency false in
include hf in
private theorem pullTopology :
    letI := R.space.topology
    ∃ h : PB ≃ₜ (V.pullback f).Total, ∀ y u, h ⟨y,u⟩ = ⟨y,A.e (f y) u⟩ := by
  let := R.space.topology
  obtain ⟨P,_⟩ := Comparison.present A.B _ (LinearEquiv.refl ℝ (Euclidean A.dim))
  obtain ⟨p,hp⟩ := P.total
  obtain ⟨s,hs⟩ := Comparison.pull A.B P T f hf R
  let e : PB ≃ (V.pullback f).Total :=
    { toFun z := ⟨z.1,A.e (f z.1) z.2⟩
      invFun z := ⟨z.1,(A.e (f z.1)).symm z.2⟩
      left_inv := by rintro ⟨y,v⟩; simp
      right_inv := by rintro ⟨y,v⟩; simp }
  let t := (Homeomorph.refl Y).prodCongr (p.symm.trans A.total)
  have h := t.isInducing.comp ((inducing_pullbackTotalSpaceEmbedding P.V.F P.V.E f).comp s.isInducing)
  have he : IsInducing e := by
    apply (inducing_pullbackTotalSpaceEmbedding V.F V.E f).of_comp_iff.mp
    convert h using 1
    funext z
    obtain ⟨y,v⟩ := z
    dsimp only [Function.comp_apply]
    erw [hs y v]
    change (y,(⟨f y,A.e (f y) v⟩ : V.Total)) =
      (y,A.total (p.symm ⟨f y,P.e (f y) v⟩))
    rw [← hp,p.symm_apply_apply,A.over]
  exact ⟨e.toHomeomorphOfIsInducing he,fun _ _ => rfl⟩

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
include hf in
private theorem vectorLift (l : Option (V.pullback f).Metric) (hm : Regular A m)
    (hl : ∀ y u v, form l y u v = form m (f y) u v) :
    ∃ D : Lift T (V.pullback f), Regular D l ∧ CarriesPull A f D ∧
    ∀ {d : ℕ} {Z : Type} [TopologicalSpace Z] (H : Manifold d .euclidean Z)
      (w : Z → (V.pullback f).Total), Plot D H w ↔
      IsSmooth H T (fun z => (w z).1) ∧ Plot A H (Operations.lift V f ∘ w) := by
  obtain ⟨R⟩ := exists_pullback A.B T f hf
  let := R.space.topology
  obtain ⟨h,hh⟩ := pullTopology f hf A R
  let D : Lift T (V.pullback f) := {
    dim := A.dim
    index := A.index
    E := fun y => A.E (f y)
    B := R.space.bundle
    e := fun y => A.e (f y)
    total := h
    over := hh
    model := A.model
    adapted := by
      intro i y hy
      rw [R.baseSet] at hy
      obtain ⟨a,ha⟩ := A.adapted i (f y) hy
      exact ⟨a,fun v => (ha v).trans (congrArg A.model (R.coordinates i y hy v).symm)⟩ }
  have eq (z : PB) : A.total.symm (Operations.lift V f (D.total z)) = ⟨f z.1,z.2⟩ := by
    obtain ⟨y,u⟩ := z
    change A.total.symm (Operations.lift V f (h ⟨y,u⟩)) = _
    rw [hh]
    exact (congrArg A.total.symm (A.over _ _).symm).trans (A.total.symm_apply_apply _)
  have hD : CarriesPull A f D := by
    change IsSmooth R.space.bundle.totalManifold A.B.totalManifold
      (fun z => A.total.symm (Operations.lift V f (D.total z)))
    simp only [eq]
    exact R.canonical_smooth
  refine ⟨D,?_,hD,?_⟩
  · intro i j k y hy
    change y ∈ R.space.bundle.baseSet i at hy
    rw [R.baseSet] at hy
    have he (z : Y) (hz : f z ∈ A.B.baseSet i) (v : Euclidean A.dim) :
        (R.space.bundle.trivialization i).symm z v = (A.B.trivialization i).symm (f z) v := by
      let a := A.B.fiberCoordinates i (f z) hz
      let b := R.space.bundle.fiberCoordinates i z (by rw [R.baseSet]; exact hz)
      apply a.injective
      change a (b.symm v) = a (a.symm v)
      rw [LinearEquiv.apply_symm_apply]
      exact (R.coordinates i z hz _).symm.trans (b.apply_symm_apply _)
    have h0 : VectorSmoothAt S.smoothStructure.val _ (f y) := hm i j k (f y) hy
    apply (h0.comp S.smoothStructure.property.1.1 (hf y)).congr
    have ho : IsOpen (A.B.baseSet i) :=
      A.B.trivialization_baseSet i ▸ (A.B.trivialization i).open_baseSet
    filter_upwards [(hf y).1.preimage_mem_nhds (ho.mem_nhds hy)] with z hz
    change _ = form l z (A.e _ ((R.space.bundle.trivialization i).symm z _))
      (A.e _ ((R.space.bundle.trivialization i).symm z _))
    rw [hl,he z hz,he z hz]
  · intro d Z _ H w
    constructor
    · intro hw
      refine ⟨plotBase D hw,?_⟩
      have h1 := smooth_comp (f := D.total.symm ∘ w)
        (g := A.total.symm ∘ Operations.lift V f ∘ D.total) hw hD
      simp only [Function.comp_def, Homeomorph.apply_symm_apply] at h1
      exact h1
    · rintro ⟨hb,hv⟩
      let u := fun z => (A.e (f (w z).1)).symm (w z).2
      have h1 : IsSmooth H A.B.totalManifold (fun z => ⟨f (w z).1,u z⟩) := by
        unfold Plot at hv
        convert hv using 1
        funext z
        exact (invTotal A _ _).symm
      unfold Plot
      convert pullback_smooth_lift A.B R H _ u hb h1 using 1
      funext z
      exact invTotal D _ _

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem equivalenceOfAssociated {b : Bool} (hc : Correspondence ρ b)
    (assoc : ∀ {n : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
      {S : Manifold n .euclidean X} (B : Principal C S P),
      ∃ (V : VBundle K X) (A : Lift S V) (m : Option V.Metric),
        m.isSome = b ∧ ∃ J : Link ρ B.toPrincipalBundle V m, Evaluates (B := B) A J) :
    Equivalence C b := by
  intro n X P _ _ S B
  refine ⟨assoc B,?_⟩
  intro V A m hm J hJ
  refine ⟨J.quotient,?_,?_⟩
  · intro Q _ F W D l hl I hI
    exact smoothIsos hc hm hl hJ hI
  intro t Y _ T f hf
  let U := smooth_pullback_bundle B f f.continuous hf
  obtain ⟨l,hl,formEq,I,hI⟩ := J.changeBase hm f
  obtain ⟨D,hD,canon,test⟩ := vectorLift f hf A l hJ.1 formEq
  refine ⟨U,D,l,hl,formEq,canon,I,⟨hD,?_⟩,hI⟩
  intro d Z _ H p
  have eq (v : Z → Std K r) :
      Operations.lift V f ∘ (fun z => I.ev (p z) (v z)) =
        fun z => J.ev (p z).val.2 (v z) := funext fun z => hI _ _
  have first (v : Z → Std K r) :
      (fun z => (I.ev (p z) (v z)).1) = fun z => (p z).val.1 :=
    funext fun z => I.base _ _
  have forward (hp : IsSmooth H U.bundle.totalManifold p)
      (v : Z → Std K r) (hv : SmoothOnBase H v Set.univ) :
      Plot D H (fun z => I.ev (p z) (v z)) := by
    apply (test H _).mpr
    rw [eq, first]
    exact ⟨smooth_comp (f := p) (g := U.bundle.proj) hp U.bundle.smooth_proj,
      (hJ.2 H _).2 (smooth_comp (f := p) (g := fun q => q.val.2) hp U.smooth_totalMap) v hv⟩
  refine ⟨⟨fun hp v => forward hp (fun _ => v) (fun z _ => VectorSmoothAt.const _ v z),?_⟩,forward⟩
  intro hw
  apply principalLift f hf
  · rw [← first (fun _ => 0)]
    exact ((test H _).mp (hw 0)).1
  · apply (hJ.2 H _).1.mpr
    intro v
    rw [← eq (fun _ => v)]
    exact ((test H _).mp (hw v)).2
end BaseChange

section AssociatedCharts
open Specs.Geo0702.Core.Principal FrameEquivalence
variable {n r : ℕ} {K G X P : Type} [RCLike K] [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace P] {S : Manifold n .euclidean X}
  {ρ : G →* GeneralLinear K r} {C : MatrixModel ρ} {B : Principal C S P}
  {V : VBundle K X} {m : Option V.Metric} (J : Link ρ B.toPrincipalBundle V m)

set_option maxHeartbeats 700000 in
/-- In section coordinates the metric coefficients are the fixed standard
pairings, with no differentiability assumption on an initial topological metric. -/
theorem liftOfSectionCharts {s : ℕ} (e : Std K r ≃ₗ[ℝ] Euclidean s)
    [∀ x, Module ℝ (V.E x)] [TopologicalSpace (Bundle.TotalSpace (Euclidean s) V.E)]
    (D : BundleDefs.VectorBundle S s B.charts V.E)
    (h : Bundle.TotalSpace (Euclidean s) V.E ≃ₜ V.Total)
    (over : ∀ x v, h ⟨x,v⟩ = ⟨x,v⟩)
    (dom : ∀ i, D.baseSet i = i.val.baseSet)
    (rep : ∀ (i : B.charts) (x : i.val.baseSet) v,
      J.ev (i.val.section x) v = ⟨x.val,(D.trivialization i).symm x.val (e v)⟩)
    (test : ∀ {t : ℕ} {Z : Type} [TopologicalSpace Z] (T : Manifold t .euclidean Z)
        (p : Z → P), (IsSmooth T B.totalManifold p ↔
          ∀ v, IsSmooth T D.totalManifold (fun z => h.symm (J.ev (p z) v))) ∧
        (IsSmooth T B.totalManifold p → ∀ v : Z → Std K r, SmoothOnBase T v Set.univ →
          IsSmooth T D.totalManifold (fun z => h.symm (J.ev (p z) (v z))))) :
    ∃ A : Lift S V, Evaluates (B := B) A J := by
  have data (i : B.charts) (x : X) (hx : x ∈ D.baseSet i) :
      ∃ a : Std K r ≃ₗ[K] V.E x,
        (∀ u, a (e.symm u) = (D.trivialization i).symm x u) ∧
        ∀ v w, form m x (a v) (a w) = standardForm m.isSome v w := by
    let y : i.val.baseSet := ⟨x,by rwa [← dom]⟩
    obtain ⟨a,ha,hform⟩ := J.linear x _ (i.val.section_proj y)
    refine ⟨a,fun u => ?_,hform⟩
    have he := (ha (e.symm u)).symm.trans (rep i y (e.symm u))
    rw [LinearEquiv.apply_symm_apply] at he
    exact Bundle.TotalSpace.mk_inj.mp he
  obtain ⟨d⟩ : Nonempty (Std K r ≃ₗ[K] Std K V.rank) := by
    rw [J.rank]; exact ⟨LinearEquiv.refl _ _⟩
  let A : Lift S V := {
    dim := s
    index := B.charts
    E := V.E
    B := D
    e := fun x => AddEquiv.refl (V.E x)
    total := h
    over := over
    model := e.symm.trans (d.restrictScalars ℝ)
    adapted := by
      intro i x hx
      obtain ⟨a,ha,_⟩ := data i x hx
      refine ⟨a.symm.trans d,fun v => ?_⟩
      have eq := ha (D.trivialization i ⟨x,v⟩).2
      have hd : x ∈ (D.trivialization i).baseSet := by rwa [D.trivialization_baseSet]
      rw [Bundle.Trivialization.symm_apply_apply_mk _ hd] at eq
      exact congrArg d ((a.symm_apply_eq).mpr eq.symm) }
  refine ⟨A,?_,@test⟩
  intro i j k x hx
  apply (VectorSmoothAt.const S.smoothStructure.val
    (standardForm m.isSome (e.symm (Pi.single j 1)) (e.symm (Pi.single k 1))) x).congr
  have ho : IsOpen (D.baseSet i) := D.trivialization_baseSet i ▸ (D.trivialization i).open_baseSet
  filter_upwards [ho.mem_nhds hx] with y hy
  obtain ⟨a,ha,hform⟩ := data i y hy
  change _ = form m y ((D.trivialization i).symm y _) ((D.trivialization i).symm y _)
  rw [← ha, ← ha, hform]
end AssociatedCharts

section Assembly
open FrameEquivalence
private theorem assemble {K G : Type} [RCLike K] [Group G] [TopologicalSpace G]
    {r : ℕ} {ρ : G →* GeneralLinear K r} {b : Bool}
    (ad : FrameMatrixModels.admits ρ) (h : Correspondence ρ b) :
    ∃ C : MatrixModel ρ, Equivalence C b := by
  obtain ⟨d,L,⟨H⟩,test⟩ := ad
  let C : MatrixModel ρ := ⟨d,L,H,@test⟩
  refine ⟨C,equivalenceOfAssociated h ?_⟩
  intro n X P _ _ S B
  obtain ⟨V,m,hm,⟨J⟩⟩ := h.1 B.toPrincipalBundle
  let : ∀ x, Module ℝ (V.E x) := fun x => Module.compHom _ (algebraMap ℝ K)
  obtain ⟨s,e,top,D,w,hw,dom,rep,ht⟩ := FrameAssociated.result B ρ C.test J
  let := top
  obtain ⟨A,hA⟩ := liftOfSectionCharts (B := B) J e D w hw dom rep ht
  exact ⟨V,A,m,hm,J,hA⟩

theorem frames : framesType := by
  intro K _ r
  have h := (frameEquivalence K).1 r
  have g := FrameMatrixModels.result K r
  exact ⟨assemble g.1 h.1,assemble g.2 h.2⟩
end Assembly


section FrameCharts
open Specs.Geo0702.Core.Principal FrameEquivalence SmoothManifolds.QuotientBundles
open private smooth_comp smooth_to_open smooth_of_restrictions smooth_pair from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
open private chart_action from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Induced

variable {n r t : ℕ} {K G X P Y : Type} [RCLike K] [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace Y]
  {S : Manifold n .euclidean X} {V : VBundle K X}
  {ρ : G →* GeneralLinear K r} {C : MatrixModel ρ}
  {A : Lift S V} {m : Option V.Metric}
  {B : PrincipalBundle G X P} {T : Manifold t .euclidean Y}

theorem plotOfCoords (w : Y → V.Total) (hb : IsSmooth T S (fun y => (w y).1))
    (hc : ∀ y, ∃ i, (w y).1 ∈ A.B.baseSet i ∧
      VectorSmoothAt T.smoothStructure.val (fun z => vectorCoord A i (w z)) y) :
    Plot A T w := by
  intro y
  obtain ⟨i,hi,he⟩ := hc y
  refine SmoothManifolds.Frames.smoothAt_from_trivialization A.B
    T.smoothStructure.property.1 i hi (hb y) he ?_ (Eventually.of_forall fun _ => rfl)
  intro z
  exact congrArg Bundle.TotalSpace.proj (invTotal A (w z).1 (w z).2)

set_option maxHeartbeats 700000 in
theorem jointOfColumns (J : Link ρ B V m)
    (p : Y → P) (hp : ∀ v, Plot A T (fun z => J.ev (p z) v))
    (v : Y → Std K r) (hv : SmoothOnBase T v Set.univ) :
    Plot A T (fun z => J.ev (p z) (v z)) := by
  apply plotOfCoords
  · simp only [J.base]
    have h := plotBase A (hp 0)
    simp only [J.base] at h
    exact h
  intro y
  obtain ⟨i,hi⟩ := A.B.covers (B.proj (p y))
  refine ⟨i,by rw [J.base]; exact hi,?_⟩
  obtain ⟨d⟩ : Nonempty (Euclidean A.dim ≃ₗ[ℝ] Std K r) := by rw [← J.rank]; exact ⟨A.model⟩
  let c := fun z (j : Fin A.dim) => vectorCoord A i (J.ev (p z) (d (Pi.single j 1)))
  have hc : VectorSmoothAt T.smoothStructure.val (fun z => columnOperator (c z)) y := by
    apply columnOperator_smooth
    intro j
    apply vectorCoord_smooth (hp _)
    rw [J.base]
    exact hi
  apply (hc.clm_apply (VectorSmoothAt.postcomp (hv y (Set.mem_univ _)) d.symm.toContinuousLinearEquiv.contDiff)).congr
  have ho : IsOpen (A.B.baseSet i) :=
    A.B.trivialization_baseSet i ▸ (A.B.trivialization i).open_baseSet
  have hb : ContinuousAt (fun z => B.proj (p z)) y := by
    have h := plotBase A (hp 0)
    simp only [J.base] at h
    exact (h y).1
  filter_upwards [hb.preimage_mem_nhds (ho.mem_nhds hi)] with z hz
  obtain ⟨a,ha,_⟩ := J.linear _ (p z) rfl
  obtain ⟨L,hL⟩ := chartLinear (A := A) i _ hz a d
  have h : columnOperator (c z) = L.toContinuousLinearMap := by
    simp only [c, ha, hL]
    exact columns L
  change (columnOperator (c z)) (d.symm (v z)) = _
  rw [h,ha]
  exact (hL (d.symm (v z))).symm.trans (by rw [LinearEquiv.apply_symm_apply])

theorem smoothChange (C : MatrixModel ρ) (J : Link ρ B V m)
    (p q : Y → P) (hp : ∀ v, Plot A T (fun z => J.ev (p z) v))
    (hq : ∀ v, Plot A T (fun z => J.ev (q z) v))
    (g : Y → G) (hg : ∀ z, B.action.act (p z) (g z) = q z) :
    IsSmooth T C.L g := by
  apply (C.test T g).mpr
  intro v
  obtain ⟨u,hu,he⟩ := movingCoordinatesOfColumns J p hp _ (hq v) (fun y => by
    rw [J.base, ← hg, B.proj_act])
  have h (z) : u z = ρ (g z) v := by
    apply J.inj (p z)
    rw [he, ← J.act, hg]
  rwa [show (fun z => ρ (g z) v) = u from (funext h).symm]


theorem Plot.comp {d : ℕ} {Z : Type} [TopologicalSpace Z] {N : Manifold d .euclidean Z}
    {w : Y → V.Total} (hw : Plot A T w) {f : Z → Y} (hf : IsSmooth N T f) :
    Plot A N (fun z => w (f z)) :=
  smooth_comp (g := A.total.symm ∘ w) hf hw

private def SmoothColumns (A : Lift S V) (J : Link ρ B V m)
    (c : PrincipalChart B.proj B.action) : Prop :=
  ∀ v, Plot A (openManifold S c.baseSet c.isOpen_baseSet) (fun z => J.ev (c.section z) v)

private theorem chartTransition (C : MatrixModel ρ) (J : Link ρ B V m)
    (i j : PrincipalChart B.proj B.action)
    (hi : SmoothColumns A J i) (hj : SmoothColumns A J j) :
    IsSmooth (openManifold S (i.baseSet ∩ j.baseSet)
        (i.isOpen_baseSet.inter j.isOpen_baseSet)) C.L (i.transition j) := by
  let U := i.baseSet ∩ j.baseSet
  have ho : IsOpen U := i.isOpen_baseSet.inter j.isOpen_baseSet
  have H : IsSmooth (openManifold S U ho) S Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold S U ho).choose_spec.2.2
  apply smoothChange (A := A) C J (fun z : U => i.section ⟨z.val,z.property.1⟩)
    (fun z : U => j.section ⟨z.val,z.property.2⟩)
  · exact fun v => (hi v).comp (smooth_to_open i.isOpen_baseSet _ H (fun z => z.property.1))
  · exact fun v => (hj v).comp (smooth_to_open j.isOpen_baseSet _ H (fun z => z.property.2))
  · exact fun z => (Geo0702.sectionTransition B i j z).symm

open FrameEquivalence.Construction in
private theorem chartOfSection (B : PrincipalBundle G X P) (U : Set X)
    (s : U → P) (hs : Continuous s) (hb : ∀ z, B.proj (s z) = z.val) :
    ∃ e : (B.proj ⁻¹' U) ≃ₜ (U × G),
      (∀ z, (e z).1.val = B.proj z.val) ∧
      (∀ (z : B.proj ⁻¹' U) (g : G) (h : B.proj (B.action.act z.val g) ∈ U),
        (e ⟨B.action.act z.val g,h⟩).2 = (e z).2 * g) ∧
      ∀ z, (e.symm (z,1)).val = s z := by
  let a : B.proj ⁻¹' U → U := fun z => ⟨B.proj z.val,z.property⟩
  have ha : Continuous a := (B.continuous_proj.comp continuous_subtype_val).subtype_mk _
  let b (w : U × G) : B.proj ⁻¹' U := ⟨B.action.act (s w.1) w.2,by
    change B.proj _ ∈ U
    rw [B.proj_act,hb]
    exact w.1.property⟩
  have ab (w) : a (b w) = w.1 := Subtype.ext ((B.proj_act _ _).trans (hb _))
  let g (z) := delta B (s (a z)) z.val
  have hg (z) : B.action.act (s (a z)) (g z) = z.val := act B _ _ (hb (a z))
  let e : (B.proj ⁻¹' U) ≃ₜ (U × G) :=
    { toFun := fun z => (a z, g z)
      invFun := b
      left_inv := fun z => Subtype.ext (hg z)
      right_inv := fun w => Prod.ext (ab w) (uniq B _ _ _ (by rw [ab]))
      continuous_toFun := ha.prodMk (deltaCont B _ _ (hs.comp ha) continuous_subtype_val
        (fun z => hb (a z)))
      continuous_invFun := (B.continuous_action.comp
        ((hs.comp continuous_fst).prodMk continuous_snd)).subtype_mk _ }
  refine ⟨e,fun z => rfl,?_,fun z => B.action.act_one (s z)⟩
  intro z k h
  let w : B.proj ⁻¹' U := ⟨B.action.act z.val k,h⟩
  have eq : a w = a z := Subtype.ext (B.proj_act _ _)
  change delta B (s (a w)) w.val = g z * k
  apply uniq
  rw [eq,← B.action.act_mul,hg]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem plotCriterion (D : Principal C S P) (J : Link ρ D.toPrincipalBundle V m)
    (hc : ∀ c ∈ D.charts, SmoothColumns A J c) (p : Y → P)
    (hb : IsSmooth T S (D.proj ∘ p)) :
    IsSmooth T D.totalManifold p ↔ ∀ v, Plot A T (fun y => J.ev (p y) v) := by
  let U (c : D.charts) := (D.proj ∘ p) ⁻¹' c.val.baseSet
  have ho (c) : IsOpen (U c) := c.val.isOpen_baseSet.preimage
    (continuous_iff_continuousAt.mpr fun z => (hb z).1)
  have cover (z) : ∃ c, z ∈ U c := by
    obtain ⟨c,hc,hz⟩ := D.covers (D.proj (p z))
    exact ⟨⟨c,hc⟩,hz⟩
  let N (c) := openManifold T (U c) (ho c)
  have incl (c) : IsSmooth (N c) T Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold T (U c) (ho c)).choose_spec.2.2
  let f (c : D.charts) (z : U c) : c.val.baseSet := ⟨D.proj (p z.val),z.property⟩
  have hf (c) : IsSmooth (N c) (openManifold S _ c.val.isOpen_baseSet) (f c) :=
    smooth_to_open c.val.isOpen_baseSet _ (smooth_comp (incl c) hb) (fun z => z.property)
  let s (c : D.charts) (z : U c) := c.val.section (f c z)
  let g (c : D.charts) (z : U c) := (c.val.trivialization ⟨p z.val,z.property⟩).2
  have he (c) (z : U c) : D.action.act (s c z) (g c z) = p z.val :=
    (chart_action (D := D) c _ z.property).symm
  have hs (c : D.charts) (v) : Plot A (N c) (fun z => J.ev (s c z) v) :=
    (hc _ c.property v).comp (hf c)
  constructor
  · intro hp v
    unfold Plot
    apply smooth_of_restrictions U ho cover
    intro c
    have hg : IsSmooth (N c) C.L (g c) := Geo0702.Holonomy.Induced.smooth_group_coordinate D c _
      (smooth_comp (incl c) hp) (fun z => z.property)
    have h := jointOfColumns J (s c) (hs c) _ ((C.test (N c) _).mp hg v)
    unfold Plot at h
    simp only [← J.act,he] at h
    exact h
  · intro hp
    apply smooth_of_restrictions U ho cover
    intro c
    have hg := smoothChange C J (s c) (fun z => p z.val) (hs c)
      (fun v => (hp v).comp (incl c)) (g c) (he c)
    have h := smooth_comp (hf c) (Geo0702.Holonomy.Induced.smooth_chart_section D c _
      c.val.isOpen_baseSet rfl)
    have H := smooth_comp (smooth_pair D.actionProduct (s c) (g c) h hg) D.smooth_action
    convert H using 1
    exact funext fun z => (he c z).symm

private theorem evalCriterion (D : Principal C S P) (J : Link ρ D.toPrincipalBundle V m)
    (hm : Regular A m) (hc : ∀ c ∈ D.charts, SmoothColumns A J c) :
    Evaluates (B := D) A J := by
  refine ⟨hm,?_⟩
  intro t Z _ T p
  have h (hp : IsSmooth T D.totalManifold p) :=
    (plotCriterion D J hc p (smooth_comp (f := p) (g := D.proj) hp D.smooth_proj)).mp hp
  refine ⟨⟨h,?_⟩,fun hp => jointOfColumns J p (h hp)⟩
  intro hp
  have hb := plotBase A (hp 0)
  simp only [J.base] at hb
  exact (plotCriterion D J hc p hb).mpr hp

private theorem upgradeCharts (C : MatrixModel ρ) (J : Link ρ B V m)
    (hm : Regular A m) (hc : ∀ c ∈ B.charts, SmoothColumns A J c) :
    ∃ D : Principal C S P, D.proj = B.proj ∧ D.action.act = B.action.act ∧
      ∃ I : Link ρ D.toPrincipalBundle V m, Evaluates (B := D) A I ∧ I.ev = J.ev := by
  obtain ⟨D,hD⟩ := FramePrincipalUpgrade.result S C.H B
    (fun i hi j hj => chartTransition C J i j (hc _ hi) (hc _ hj))
  subst B
  exact ⟨D,rfl,rfl,J,evalCriterion D J hm hc,rfl⟩

private theorem upgrade (C : MatrixModel ρ) (M : Model ρ m.isSome) (J : Link ρ B V m)
    (hm : Regular A m)
    (hs : ∀ x : X, ∃ (U : Set X) (ho : IsOpen U), x ∈ U ∧ ∃ s : U → P,
      (∀ z, B.proj (s z) = z.val) ∧
      ∀ v, Plot A (openManifold S U ho) (fun z => J.ev (s z) v)) :
    ∃ D : Principal C S P, D.proj = B.proj ∧ D.action.act = B.action.act ∧
      ∃ I : Link ρ D.toPrincipalBundle V m, Evaluates (B := D) A I ∧ I.ev = J.ev := by
  have cover (x) : ∃ c : PrincipalChart B.proj B.action, SmoothColumns A J c ∧ x ∈ c.baseSet := by
    obtain ⟨U,ho,hx,s,hb,hp⟩ := hs x
    have cont : Continuous s := by
      apply J.detect M
      · exact continuous_subtype_val.congr fun z => (hb z).symm
      intro v
      have h : Continuous (A.total.symm ∘ fun z => J.ev (s z) v) :=
        continuous_iff_continuousAt.mpr fun z => (hp v z).1
      exact (A.total.continuous.comp h).congr fun z => A.total.apply_symm_apply _
    obtain ⟨e,h1,h2,he⟩ := chartOfSection B U s cont hb
    refine ⟨⟨U,ho,e,h1,h2⟩,?_,hx⟩
    intro v
    change Plot A (openManifold S U ho) (fun z => J.ev (e.symm (z,1)).val v)
    simp_rw [he]
    exact hp v
  let R : PrincipalBundle G X P := { B with charts := {c | SmoothColumns A J c}, covers := cover }
  let I : Link ρ R V m := ⟨J.rank,J.ev,J.cont,J.act,J.linear⟩
  exact upgradeCharts C I hm (fun _ h => h)
end FrameCharts

section Orthonormal
open Specs.Geo0702.Core.Principal FrameEquivalence

variable {n t : ℕ} {K X Y : Type} [RCLike K] [TopologicalSpace X] [TopologicalSpace Y]
  {S : Manifold n .euclidean X} {T : Manifold t .euclidean Y}
  {V : VBundle K X} (A : Lift S V)

private def raw (i : A.index) (x : X) (u : Euclidean A.dim) : V.E x :=
  A.e x ((A.B.trivialization i).symm x u)

private theorem rawModel (i : A.index) (x : X) (hx : x ∈ A.B.baseSet i) :
    ∃ a : Std K V.rank ≃ₗ[K] V.E x, ∀ v, raw A i x v = a (A.model v) := by
  obtain ⟨a,ha⟩ := A.adapted i x hx
  have h : x ∈ (A.B.trivialization i).baseSet := by rwa [A.B.trivialization_baseSet]
  refine ⟨a.symm,fun v => ?_⟩
  rw [eq_comm, LinearEquiv.symm_apply_eq, raw, ha, Bundle.Trivialization.apply_mk_symm _ h]

private theorem raw_expand (i : A.index) (x : X) (hx : x ∈ A.B.baseSet i)
    (u : Euclidean A.dim) :
    raw A i x u = ∑ j, (u j : K) • raw A i x (Pi.single j 1) := by
  obtain ⟨a,ha⟩ := rawModel A i x hx
  have h : (∑ j, u j • (Pi.single j 1 : Euclidean A.dim)) = u := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have he (j : Fin A.dim) :
      (u j : K) • a (A.model (Pi.single j 1)) = a (A.model (u j • Pi.single j 1)) := by
    rw [map_smul A.model, RCLike.real_smul_eq_coe_smul (K := K), map_smul]
  simp_rw [ha,he,← map_sum,h]

private theorem raw_pair (m : V.Metric) (i : A.index) (x : X) (hx : x ∈ A.B.baseSet i)
    (u v : Euclidean A.dim) :
    m.inner x (raw A i x u) (raw A i x v) =
      ∑ j, (v j : K) * star (∑ l, (u l : K) *
        m.inner x (raw A i x (Pi.single j 1)) (raw A i x (Pi.single l 1))) := by
  have right (a : V.E x) (w : Euclidean A.dim) :
      m.inner x a (raw A i x w) = ∑ j, (w j : K) * m.inner x a (raw A i x (Pi.single j 1)) := by
    let L : V.E x →ₗ[K] K := ⟨⟨m.inner x a, m.add x a⟩, m.smul x a⟩
    change L (raw A i x w) = _
    rw [raw_expand A i x hx w, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul L _ _
  rw [right]
  exact Finset.sum_congr rfl fun j _ => by rw [← right,m.symm]

private theorem raw_smooth {m : V.Metric} (hm : Regular A (some m))
    (i : A.index) (p : Y → X) (hp : IsSmooth T S p)
    (u v : Y → Euclidean A.dim) (y : Y) (hy : p y ∈ A.B.baseSet i)
    (hu : VectorSmoothAt T.smoothStructure.val u y)
    (hv : VectorSmoothAt T.smoothStructure.val v y) :
    VectorSmoothAt T.smoothStructure.val
      (fun z => m.inner (p z) (raw A i (p z) (u z)) (raw A i (p z) (v z))) y := by
  have scalar {w : Y → Euclidean A.dim} (hw : VectorSmoothAt T.smoothStructure.val w y)
      (j : Fin A.dim) : VectorSmoothAt T.smoothStructure.val (fun z => (w z j : K)) y :=
    (hw.postcomp (ContinuousLinearMap.proj (R := ℝ) j).contDiff).postcomp
      (RCLike.ofRealCLM (K := K)).contDiff
  refine VectorSmoothAt.congr (f := fun z =>
    ∑ j, (v z j : K) * star (∑ l, (u z l : K) *
      m.inner (p z) (raw A i (p z) (Pi.single j 1)) (raw A i (p z) (Pi.single l 1)))) ?_ ?_
  · apply VectorSmoothAt.sum
    intro j
    refine ((scalar hv j).prod ?_).postcomp contDiff_mul
    refine VectorSmoothAt.postcomp (h := (RCLike.conjCLE : K ≃L[ℝ] K)) ?_
      (RCLike.conjCLE : K ≃L[ℝ] K).contDiff
    apply VectorSmoothAt.sum
    intro l
    have hs : VectorSmoothAt S.smoothStructure.val (fun x =>
        m.inner x (raw A i x (Pi.single j 1)) (raw A i x (Pi.single l 1))) (p y) :=
      hm i j l _ hy
    exact ((scalar hu l).prod (hs.comp S.smoothStructure.property.1.1 (hp y))).postcomp contDiff_mul
  · have ho : IsOpen (A.B.baseSet i) :=
      A.B.trivialization_baseSet i ▸ (A.B.trivialization i).open_baseSet
    filter_upwards [(hp y).1.preimage_mem_nhds (ho.mem_nhds hy)] with z hz
    exact (raw_pair A m i _ hz _ _).symm

theorem innerPlot {m : V.Metric} (hm : Regular A (some m))
    (p : Y → X) (u v : ∀ y, V.E (p y))
    (hu : Plot A T (fun y => ⟨p y,u y⟩)) (hv : Plot A T (fun y => ⟨p y,v y⟩)) :
    SmoothOnBase T (fun z => m.inner (p z) (u z) (v z)) Set.univ := by
  intro y _
  obtain ⟨i,hi⟩ := A.B.covers (p y)
  have hp : IsSmooth T S p := plotBase A hu
  apply (raw_smooth A hm i p hp _ _ y hi (vectorCoord_smooth hu i y hi)
    (vectorCoord_smooth hv i y hi)).congr
  have ho : IsOpen (A.B.baseSet i) :=
    A.B.trivialization_baseSet i ▸ (A.B.trivialization i).open_baseSet
  filter_upwards [(hp y).1.preimage_mem_nhds (ho.mem_nhds hi)] with z hz
  have hz' : p z ∈ (A.B.trivialization i).baseSet := by rwa [A.B.trivialization_baseSet]
  simp only [vectorCoord,raw,invTotal,Bundle.Trivialization.symm_apply_apply_mk _ hz',
    AddEquiv.apply_symm_apply]

private def chartVec (i : A.index) (x : X) (v : Std K V.rank) :=
  raw A i x (A.model.symm v)

private theorem chartIso (i : A.index) (x : X) (hx : x ∈ A.B.baseSet i) :
    ∃ a : Std K V.rank ≃ₗ[K] V.E x, ∀ v, chartVec A i x v = a v := by
  obtain ⟨a,ha⟩ := rawModel A i x hx
  exact ⟨a,fun v => by rw [chartVec, ha, LinearEquiv.apply_symm_apply]⟩

private theorem chartPlot (i : A.index) (p : Y → X) (hp : IsSmooth T S p)
    (h : ∀ z, p z ∈ A.B.baseSet i) (v : Y → Std K V.rank)
    (hv : SmoothOnBase T v Set.univ) :
    Plot A T (fun z => ⟨p z,chartVec A i (p z) (v z)⟩) := by
  apply plotOfCoords _ hp
  intro y
  refine ⟨i,h y,?_⟩
  apply (VectorSmoothAt.postcomp (hv y (Set.mem_univ _))
    A.model.symm.toContinuousLinearEquiv.contDiff).congr
  apply Eventually.of_forall
  intro z
  have hz : p z ∈ (A.B.trivialization i).baseSet := by
    rw [A.B.trivialization_baseSet]; exact h z
  simp only [vectorCoord,chartVec,raw,invTotal,AddEquiv.symm_apply_apply,
    Bundle.Trivialization.apply_mk_symm _ hz]
  rfl

private theorem gramChange (i : A.index) {m : Option V.Metric} (hm : Regular A m) :
    ∃ b : X → GeneralLinear K V.rank,
      (∀ x ∈ A.B.baseSet i, ∀ v w,
        form m x (chartVec A i x (b x v)) (chartVec A i x (b x w)) =
          standardForm m.isSome v w) ∧
      ∀ v, SmoothOnBase S (fun x => b x v) (A.B.baseSet i) := by
  cases m with
  | none => exact ⟨fun _ => 1,fun _ _ _ _ => rfl, fun v x _ => VectorSmoothAt.const _ v x⟩
  | some m =>
    let g := fun x u v => m.inner x (chartVec A i x u) (chartVec A i x v)
    have ho : IsOpen (A.B.baseSet i) :=
      A.B.trivialization_baseSet i ▸ (A.B.trivialization i).open_baseSet
    refine FrameGram.result S (A.B.baseSet i) ho g (fun x _ _ _ => m.symm x _ _) ?_ ?_ ?_ ?_
    · intro x hx u v w
      obtain ⟨a,ha⟩ := chartIso A i x hx
      simp only [g,ha,map_add,m.add]
    · intro x hx u c v
      obtain ⟨a,ha⟩ := chartIso A i x hx
      simp only [g,ha,map_smul,m.smul]
    · intro x hx u hu
      obtain ⟨a,ha⟩ := chartIso A i x hx
      apply m.pos
      rw [ha]
      exact (map_ne_zero_iff a a.injective).mpr hu
    intro u v x hx
    have h : IsSmooth S S id :=
      SmoothManifolds.manifoldContDiff_id _ _ S.smoothStructure.property.1
    exact raw_smooth A hm i id h _ _ x hx (VectorSmoothAt.const _ (A.model.symm u) x)
      (VectorSmoothAt.const _ (A.model.symm v) x)

theorem localFrames {m : Option V.Metric} (hm : Regular A m) (x : X) :
    ∃ (U : Set X) (ho : IsOpen U), x ∈ U ∧
      ∃ a : ∀ z : U, Std K V.rank ≃ₗ[K] V.E z.val,
        (∀ z v w, form m z.val (a z v) (a z w) = standardForm m.isSome v w) ∧
        ∀ v, Plot A (openManifold S U ho) (fun z => ⟨z.val,a z v⟩) := by
  obtain ⟨i,hi⟩ := A.B.covers x
  let U := A.B.baseSet i
  have ho : IsOpen (A.B.baseSet i) := A.B.trivialization_baseSet i ▸ (A.B.trivialization i).open_baseSet
  choose a ha using fun z : U => chartIso A i z.val z.property
  obtain ⟨b,hb,hc⟩ := gramChange A i hm
  refine ⟨U,ho,hi,fun z => (b z.val).trans (a z),?_,?_⟩
  · intro z v w
    simp only [LinearEquiv.trans_apply,← ha]
    exact hb _ z.property v w
  intro v
  have H : IsSmooth (openManifold S U ho) S Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold S U ho).choose_spec.2.2
  simp only [LinearEquiv.trans_apply,← ha]
  apply chartPlot A i _ H (fun z => z.property)
  intro z _
  exact VectorSmoothAt.comp (f := fun y => b y v) (g := Subtype.val)
    S.smoothStructure.property.1.1 (hc v z.val z.property) (H z)

theorem tautological : tautologicalType := by
  intro K _ n X _ S V A
  obtain ⟨⟨B,hB,hact,J,hJ⟩,ortho⟩ := (frameEquivalence K).2 V
  constructor
  · intro C
    have hm : Regular A none := fun _ _ _ x _ => VectorSmoothAt.const _ (0 : K) x
    obtain ⟨D,hD,ha,I,hI,he⟩ := upgrade (m := none) C (generalModel K V.rank) J hm (by
      intro x
      obtain ⟨U,ho,hx,a,_,hv⟩ := localFrames A hm x
      refine ⟨U,ho,hx,fun z => ⟨z.val,a z⟩,fun z => ?_,fun v => ?_⟩
      · rw [hB]
      · simp only [hJ]; exact hv v)
    exact ⟨D,hD.trans hB,ha.trans hact,I,hI,fun p v => by rw [he,hJ]⟩
  intro m hm C
  obtain ⟨F,hF,hact',L,hL⟩ := ortho m
  obtain ⟨D,hD,ha,I,hI,he⟩ := upgrade (m := some m) C (orthoModel K V.rank) L hm (by
    intro x
    obtain ⟨U,ho,hx,a,hm',hv⟩ := localFrames A hm x
    refine ⟨U,ho,hx,fun z => ⟨⟨z.val,a z⟩,hm' z⟩,fun z => ?_,fun v => ?_⟩
    · rw [hF]
    · simp only [hL]; exact hv v)
  exact ⟨D,hD.trans hF,ha.trans hact',I,hI,fun p v => by rw [he,hL]⟩
end Orthonormal


section Dual
open Bundle FrameEquivalence
open scoped Bundle
variable {n : ℕ} {K X : Type} [RCLike K] [TopologicalSpace X]
  {S : Manifold n .euclidean X} {V : VBundle K X}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem dualRank (V : VBundle K X) : V.dual.rank = V.rank := by
  let e : (V.F →ₗ[K] K) ≃ₗ[K] (V.F →L[K] K) := LinearMap.toContinuousLinearMap
  exact e.symm.finrank_eq.trans (Module.finrank_linearMap_self K K V.F)

private theorem conjugateModel (V : VBundle K X) :
    ∃ d : Std K V.rank ≃ₗ[ℝ] Std K V.dual.rank,
      ∀ (c : K) v, d (c • v) = star c • d v := by
  rw [dualRank]
  refine ⟨LinearEquiv.piCongrRight (fun _ => (RCLike.conjCLE : K ≃L[ℝ] K).toLinearEquiv),?_⟩
  intro c v
  funext j
  change star (c * v j) = star c * star (v j)
  rw [star_mul,mul_comm]

/-- The real additive equivalence to the dual is conjugate linear over K. -/
private theorem riesz (m : V.Metric) (x : X) :
    ∃ R : V.E x ≃+ V.dual.E x,
      (∀ v w, (show V.E x →L[K] K from R v) w = m.inner x v w) ∧
      ∀ (c : K) v, R (c • v) = star c • R v := by
  let L : V.E x →+ (V.E x →L[K] K) :=
    { toFun := fun v => LinearMap.toContinuousLinearMap
        (⟨⟨m.inner x v,m.add x v⟩,m.smul x v⟩ : V.E x →ₗ[K] K)
      map_zero' := by
        apply ContinuousLinearMap.ext
        intro w
        change m.inner x 0 w = 0
        rw [← m.symm]
        have h := m.smul x w 0 0
        simp at h
        rw [h,star_zero]
      map_add' := by
        intro u v
        apply ContinuousLinearMap.ext
        intro w
        change m.inner x (u+v) w = m.inner x u w + m.inner x v w
        rw [← m.symm x w, m.add, star_add, m.symm, m.symm] }
  have hc (c : K) (v) : L (c • v) = star c • L v := by
    apply ContinuousLinearMap.ext
    intro w
    change m.inner x (c • v) w = star c * m.inner x v w
    rw [← m.symm x w,m.smul,star_mul,m.symm,mul_comm]
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v h
    by_contra hv
    have h0 : m.inner x v v = 0 := DFunLike.congr_fun h v
    have hp := m.pos x v hv
    simp [h0] at hp
  have hs : Function.Surjective L := by
    let e := trivializationAt V.F V.E x
    let a := coordinates V e x (FiberBundle.mem_baseSet_trivializationAt _ _ _)
    let d : Std K V.rank ≃ₗ[ℝ] Std K V.rank :=
      LinearEquiv.piCongrRight (fun _ => (RCLike.conjCLE : K ≃L[ℝ] K).toLinearEquiv)
    have hd (c : K) (v) : d (c • v) = star c • d v := by
      funext j
      change star (c * v j) = star c * star (v j)
      rw [star_mul,mul_comm]
    let f : Std K V.rank →ₗ[K] (V.E x →L[K] K) :=
      { toFun := fun v => L (a.symm (d v))
        map_add' := by intros; simp only [map_add]
        map_smul' := by intros; simp only [hd,map_smul,hc,star_star,RingHom.id_apply] }
    let b : (V.E x →ₗ[K] K) ≃ₗ[K] (V.E x →L[K] K) := LinearMap.toContinuousLinearMap
    have dim := a.symm.finrank_eq.trans ((Module.finrank_linearMap_self K K (V.E x)).symm.trans
      b.finrank_eq)
    have hf : Function.Injective f := hi.comp (a.symm.injective.comp d.injective)
    intro w
    obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hf w
    exact ⟨a.symm (d u),hu⟩
  exact ⟨AddEquiv.ofBijective L ⟨hi,hs⟩,fun _ _ => rfl,hc⟩

private theorem rieszContinuous (m : V.Metric) (R : ∀ x, V.E x ≃+ V.dual.E x)
    (hR : ∀ x v w, (show V.E x →L[K] K from R x v) w = m.inner x v w) :
    Continuous (fun z : V.Total => (⟨z.1,R z.1 z.2⟩ : V.dual.Total)) := by
  have hp : Continuous V.proj := FiberBundle.continuous_proj V.F V.E
  apply localCont
  intro z
  let e := trivializationAt V.F V.E z.1
  let : MemTrivializationAtlas (Trivial.trivialization X K) := ⟨rfl⟩
  let d := e.continuousLinearMap (RingHom.id K) (Trivial.trivialization X K)
  let U := V.proj ⁻¹' e.baseSet
  let p (w : U) := w.val.1
  have h : Continuous p := hp.comp continuous_subtype_val
  let a (w : U) : V.dual.Total := ⟨p w,R _ w.val.2⟩
  refine ⟨U,e.open_baseSet.preimage hp,FiberBundle.mem_baseSet_trivializationAt _ _ _,?_⟩
  have hc : Continuous (fun w => (d (a w)).2) := by
    apply continuous_clm_apply.mpr
    intro v
    have hv : Continuous (fun w : U => (⟨p w,e.symm (p w) v⟩ : V.Total)) :=
      e.continuousOn_symm.comp_continuous (h.prodMk continuous_const)
        (fun w => ⟨w.property,Set.mem_univ _⟩)
    apply (inner_cont V m (x := p) (v := fun w => w.val.2) continuous_subtype_val hv).congr
    intro w
    change m.inner _ _ _ = (Trivial.trivialization X K).continuousLinearMapAt K (p w)
      ((show V.E (p w) →L[K] K from R _ w.val.2) (e.symmL K (p w) v))
    rw [Trivialization.continuousLinearMapAt_apply_of_mem K _ (Set.mem_univ _),
      e.symmL_apply (show p w ∈ e.baseSet from w.property)]
    exact (hR _ _ _).symm
  apply continuous_iff_continuousAt.mpr
  intro w
  exact d.continuousAt_of_comp_left (f := a) (x := w) h.continuousAt
    ⟨w.property,Set.mem_univ _⟩ (h.prodMk hc).continuousAt

private def dualChart (d : Std K V.rank ≃ₗ[ℝ] Std K V.dual.rank)
    (hd : ∀ (c : K) v, d (c • v) = star c • d v) (x : X)
    (R : V.E x ≃+ V.dual.E x) (hc : ∀ (c : K) v, R (c • v) = star c • R v)
    (a : V.E x ≃ₗ[K] Std K V.rank) : V.dual.E x ≃ₗ[K] Std K V.dual.rank where
  toAddEquiv := (R.symm.trans a.toAddEquiv).trans d.toAddEquiv
  map_smul' := by
    intro c v
    have h : R.symm (c • v) = star c • R.symm v := by
      apply R.injective
      rw [R.apply_symm_apply,hc,star_star,R.apply_symm_apply]
    change d (a (R.symm (c • v))) = c • d (a (R.symm v))
    rw [h,map_smul,hd,star_star]

private theorem dualHomeo (d : Std K V.rank ≃ₗ[ℝ] Std K V.dual.rank)
    (hd : ∀ (c : K) v, d (c • v) = star c • d v)
    (R : ∀ x, V.E x ≃+ V.dual.E x)
    (hc : ∀ x (c : K) v, R x (c • v) = star c • R x v)
    (ht : Continuous (fun z : V.Total => (⟨z.1,R z.1 z.2⟩ : V.dual.Total))) :
    ∃ h : V.Total ≃ₜ V.dual.Total, ∀ x v, h ⟨x,v⟩ = ⟨x,R x v⟩ := by
  let f : V.Total ≃ V.dual.Total := {
    toFun z := ⟨z.1,R z.1 z.2⟩
    invFun z := ⟨z.1,(R z.1).symm z.2⟩
    left_inv := by rintro ⟨x,u⟩; simp
    right_inv := by rintro ⟨x,u⟩; simp }
  refine ⟨⟨f,ht,?_⟩,fun _ _ => rfl⟩
  have hp : Continuous V.dual.proj := FiberBundle.continuous_proj _ _
  apply localCont
  intro z
  let e := trivializationAt V.F V.E z.1
  let U := V.dual.proj ⁻¹' e.baseSet
  let p (w : U) := w.val.1
  have h : Continuous p := hp.comp continuous_subtype_val
  let a (w : U) := coordinates V e (p w) w.property
  let b (w : U) := (dualChart d hd (p w) (R _) (hc _) (a w)).symm
  refine ⟨U,e.open_baseSet.preimage hp,FiberBundle.mem_baseSet_trivializationAt _ _ _,?_⟩
  have hs (v) : Continuous fun w => (⟨p w,b w v⟩ : V.dual.Total) :=
    ht.comp (from_std V e h (fun w => w.property) (continuous_const (y := d.symm v)))
  have hv := inverse_cont (V := V.dual) p h b hs (fun w => w.val.2) continuous_subtype_val
  apply (from_std V e h (fun w => w.property) (d.symm.toContinuousLinearEquiv.continuous.comp hv)).congr
  intro w
  change (⟨p w,(a w).symm (d.symm (d (a w ((R _).symm w.val.2))))⟩ : V.Total) = _
  rw [d.symm_apply_apply,LinearEquiv.symm_apply_apply]

theorem smoothDual (A : Lift S V) :
    ∃ D : Lift S V.dual, ∃ U : Lift S (V.dual.sum V), SumLift D A U ∧
      SmoothOnBase U.B.totalManifold (fun z =>
        let p := U.total z
        (show V.E p.1 →L[K] K from p.2.1) p.2.2) Set.univ := by
  obtain ⟨m,hm⟩ := metrics K A
  choose R hR hc using riesz m
  obtain ⟨d,hd⟩ := conjugateModel V
  obtain ⟨h,hh⟩ := dualHomeo d hd R hc (rieszContinuous m R hR)
  let D : Lift S V.dual := {
    dim := A.dim
    index := A.index
    E := A.E
    B := A.B
    e := fun x => (A.e x).trans (R x)
    total := A.total.trans h
    over := by
      intro x v
      rw [Homeomorph.trans_apply,A.over,hh]; rfl
    model := A.model.trans d
    adapted := by
      intro i x hx
      obtain ⟨a,ha⟩ := A.adapted i x hx
      refine ⟨dualChart d hd _ (R x) (hc x) a,fun v => ?_⟩
      change d (a ((R x).symm (R x (A.e x v)))) = d _
      rw [AddEquiv.symm_apply_apply,ha]; rfl }
  obtain ⟨U,hU⟩ := smoothSum D A
  refine ⟨D,U,hU,?_⟩
  let p := fun z => (U.total z).1
  let u := fun z => (R (p z)).symm (U.total z).2.1
  let v := fun z => (U.total z).2.2
  have hu : Plot A U.B.totalManifold (fun z => ⟨p z,u z⟩) := by
    unfold Plot
    have first := hU.1
    unfold Carries at first
    change IsSmooth U.B.totalManifold A.B.totalManifold
      (fun z => A.total.symm (h.symm ⟨p z,(U.total z).2.1⟩)) at first
    have he (z) : h.symm ⟨p z,(U.total z).2.1⟩ = ⟨p z,u z⟩ := by
      apply h.injective
      rw [h.apply_symm_apply,hh,show R (p z) (u z) = _ from (R _).apply_symm_apply _]
    simp_rw [he] at first
    exact first
  have hv : Plot A U.B.totalManifold (fun z => ⟨p z,v z⟩) := hU.2
  have H := innerPlot A hm p u v hu hv
  simp only [← hR, u, AddEquiv.apply_symm_apply] at H
  exact H
end Dual

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- Realize the orthogonal fibers using their smooth local frames. The sum
isomorphism is addition of the given injection and the complement inclusion. -/
theorem operations : operationsType := by
  intro K _ n X _ S V A
  refine ⟨smoothDual A, ?_⟩
  intro W D
  refine ⟨smoothSum A D, ?_⟩
  intro m hm i hi hs
  obtain ⟨k,N,split,orth,charts⟩ := FrameOrthogonalCharts.result A D m hm
    (fun T => innerPlot (T := T) D hm) i hi hs
  obtain ⟨R,F,j,hj⟩ := FrameSubbundleGluing.result frames D k N (by
    intro P _ C B R F l J hJ t Y _ T
    exact movingCoordinates (B := B) (T := T) hJ) charts
  obtain ⟨U,hU⟩ := smoothSum A F
  let f : ∀ x, V.E x →ₗ[K] W.E x := i.linear
  let g : ∀ x, R.E x →ₗ[K] W.E x := fun x => (N x).subtype.comp (j x).toLinearMap
  have hsum (x) : Function.Bijective (fun q : V.E x × R.E x => f x q.1 + g x q.2) := by
    let e := Equiv.prodCongr (Equiv.refl (V.E x)) (j x).toEquiv
    exact (split x).comp e.bijective
  obtain ⟨e,he,hinv,add⟩ := FrameSumIsomorphism.result A F D U hU f g hs hj hsum
  refine ⟨R,F,U,e,hU,he,hinv,?_,?_⟩
  · intro x v
    rw [add, map_zero, add_zero]
    rfl
  · intro x v w
    rw [add, map_zero, zero_add]
    exact orth x v (j x w)

end JointTopology.Bundles.SmoothFrames
