import Mathlib.Topology.Algebra.Module.Cardinality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.RelativePosition
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FramedArc
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Covering
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.AtlasComparison
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.InteriorHomotopyEquivalence
import Mathlib.Topology.Homotopy.Lifting

noncomputable section
namespace IndexGeometry.TOP08.FramedArc
open FramedSumSpec FramedArcSpec IndexGeometry.TOP08.Geometry GEO12 IntersectionSpec
open JointTopology.Homotopy.HCover.Spec P202Specs.Topology
open scoped Manifold ContDiff Classical Topology
open Set Filter
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {M : Space} [ConnectedSpace M] {b : M}

open GEO12.Support.AtlasComparison in
theorem interior_iff (M : Space) (x : M) :
    x ∈ M.model.interior M ↔ x ∈ SmoothManifolds.manifoldInterior M.presentation := by
  change extChartAt M.model x x ∈ interior (range M.model) ↔ _
  rw [modelRange, extValue, ← SmoothManifolds.compl_intrinsicBoundary, mem_compl_iff,
    SmoothManifolds.intrinsicBoundary_iff_chart M.presentation (GEO12.Atlas.chart M x)
      (M.compatible (chart_mem_atlas _ x)) x (mem_chart_source _ x),
    SmoothManifolds.mem_modelFace_iff_not_mem_interior, not_not]

private theorem cov (b : M) : IsCoveringMap (down (b:=b)) :=
  P202.Topology.covering_to_library (((Covering.manifold M.model M).2.2.2 b).2.1.1)

/-- Both chosen lifts can be connected without going through the boundary.
Lift the inward deformation, then add its endpoint tracks. -/
theorem joined (x y : interiorLift b) : Joined x y := by
  have : SimplyConnectedSpace (Total b) := ((Covering.manifold M.model M).2.2.2 b).1
  obtain ⟨e⟩ := SmoothManifolds.InteriorHomotopies.interior_inclusion_homotopy_equivalence M.presentation
  let H : C(unitInterval × Total b,M) := ⟨fun z => e.homotopy (z.1,down z.2),
    e.smooth_homotopy.1.comp (continuous_fst.prodMk ((cov b).continuous.comp continuous_snd))⟩
  have h0 : ∀ z, H (0,z) = down (ContinuousMap.id _ z) := fun z => e.homotopy_zero _
  let L := (cov b).liftHomotopy H (ContinuousMap.id _) h0
  have hl (t : unitInterval) (z : Total b) : down (L (t,z)) = e.homotopy (t,down z) :=
    congrFun ((cov b).liftHomotopy_lifts H _ h0) (t,z)
  have last (z : Total b) : L (1,z) ∈ interiorLift b := by
    change down (L (1,z)) ∈ M.model.interior M
    rw [hl, interior_iff, show e.homotopy (1,down z) = (e.inverse (down z)).val from e.homotopy_one _]
    exact (e.inverse _).property
  let r : Total b → interiorLift b := fun z => ⟨L (1,z), last z⟩
  have hr : Continuous r :=
    (L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  have edge (z : interiorLift b) : Joined z (r z.val) := by
    have mem (t : unitInterval) : L (t,z.val) ∈ interiorLift b := by
      change down (L (t,z.val)) ∈ M.model.interior M
      rw [hl, interior_iff]
      exact e.preserves_interior t ⟨down z.val,(interior_iff M _).mp z.property⟩
    exact ⟨⟨⟨fun t => ⟨L (t,z.val),mem t⟩,
      (L.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩,
      Subtype.ext ((cov b).liftHomotopy_zero H _ h0 z.val), rfl⟩⟩
  exact (edge x).trans (((PathConnectedSpace.joined x.val y.val).map hr).trans (edge y).symm)

/-- A stationary base homotopy fixes the lifts pointwise on the fixed set. -/
theorem deform {D : Type} [TopologicalSpace D] (f : C(D, Total b))
    (H : C(unitInterval × D,M)) (h0 : ∀ z, H (0,z) = down (f z))
    (hi : ∀ z, H (1,z) ∈ M.model.interior M) :
    ∃ g : C(D, Total b), range g ⊆ interiorLift b ∧
      (∀ z, down (g z) = H (1,z)) ∧ ∀ z, (∀ t, H (t,z) = down (f z)) → g z = f z := by
  let L := (cov b).liftHomotopy H f h0
  have hl (t : unitInterval) (z : D) : down (L (t,z)) = H (t,z) :=
    congrFun ((cov b).liftHomotopy_lifts H f h0) (t,z)
  refine ⟨⟨fun z => L (1,z),L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ?_,hl 1,?_⟩
  · rintro _ ⟨z,rfl⟩
    change down (L (1,z)) ∈ M.model.interior M
    rw [hl]; apply hi
  · intro z hz
    exact ((cov b).const_of_comp (g:=fun t => L (t,z))
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (fun s t => by rw [hl,hl,hz,hz]) 1 0).trans ((cov b).liftHomotopy_zero H f h0 z)

theorem liftGerm (x : interiorLift b) (t : ℝ) (g : ℝ → M)
    (hg : g t = down x.val) (hc : ∀ᶠ s in 𝓝 t, ContinuousAt g s) :
    ∃ l : C(ℝ, interiorLift b), l t = x ∧ (fun s => down (l s).val) =ᶠ[𝓝 t] g := by
  obtain ⟨e,hx,he⟩ := (cov b).isLocalHomeomorph x.val
  have ht : g t ∈ e.target := by rw [hg,he]; exact e.map_source hx
  have hi : g t ∈ M.model.interior M := hg.symm ▸ (show down x.val ∈ M.model.interior M from x.property)
  have h := hc.and (hc.self_of_nhds.eventually
    ((e.open_target.inter (M.model.isOpen_interior (n:=∞) (by simp))).eventually_mem ⟨ht,hi⟩))
  obtain ⟨a,c,hac,hn,hs⟩ := exists_Icc_mem_subset_of_mem_nhds h
  let u := projIcc a c (hac.1.trans hac.2)
  have hu : Continuous (fun s => (u s).val) := continuous_subtype_val.comp continuous_projIcc
  let L := fun s => e.symm (g (u s).val)
  have eq (s : ℝ) : down (L s) = g (u s).val := by
    rw [he]; exact e.right_inv (hs (u s).property).2.1
  have inside (s : ℝ) : L s ∈ interiorLift b := by
    change down (L s) ∈ M.model.interior M
    rw [eq]; exact (hs (u s).property).2.2
  have cont : Continuous L := by
    refine continuous_iff_continuousAt.mpr fun s => ?_
    exact (e.symm.continuousAt (hs (u s).property).2.1).comp (f:=fun z => g (u z).val)
      ((hs (u s).property).1.comp (f:=fun z => (u z).val) hu.continuousAt)
  refine ⟨⟨fun s => ⟨L s,inside s⟩,cont.subtype_mk _⟩,Subtype.ext ?_,?_⟩
  · change e.symm (g (u t).val) = x.val
    rw [show u t = ⟨t,hac⟩ from projIcc_of_mem _ hac]
    exact (congrArg e.symm (hg.trans (congrFun he _))).trans (e.left_inv hx)
  · filter_upwards [hn] with s hs'
    exact (eq s).trans (congrArg g (congrArg Subtype.val (projIcc_of_mem _ hs')))

theorem splice (l r : C(ℝ, interiorLift b)) :
    ∃ f : C(ℝ, interiorLift b), (⇑f =ᶠ[𝓝 0] l) ∧ (⇑f =ᶠ[𝓝 1] r) := by
  obtain ⟨p⟩ := joined (l (1/3)) (r (2/3))
  let m := fun t : ℝ => p.extend (3*t-1)
  have cm : Continuous m := p.continuous_extend.comp (by fun_prop)
  have hm : m (1/3) = l (1/3) := by
    unfold m; rw [show (3:ℝ)*(1/3)-1 = 0 by norm_num,p.extend_zero]
  have hm' : m (2/3) = r (2/3) := by
    unfold m; rw [show (3:ℝ)*(2/3)-1 = 1 by norm_num,p.extend_one]
  let n := fun t : ℝ => if t ≤ 2/3 then m t else r t
  have cn : Continuous n := cm.if_le r.continuous continuous_id continuous_const
    (fun t ht => by change t = 2/3 at ht; rw [ht]; exact hm')
  have glue : l (1/3) = n (1/3) := by unfold n; rw [ite_eq_left (by norm_num),hm]
  refine ⟨⟨fun t => if t ≤ 1/3 then l t else n t,
    l.continuous.if_le cn continuous_id continuous_const
      (fun t ht => by change t = 1/3 at ht; rw [ht]; exact glue)⟩,?_,?_⟩
  · filter_upwards [gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num)] with t ht
    exact ite_eq_left (le_of_lt ht)
  · filter_upwards [lt_mem_nhds (show (2:ℝ)/3 < 1 by norm_num)] with t ht
    change 2/3 < t at ht
    exact (ite_eq_right (show ¬ t ≤ 1/3 by linarith)).trans (ite_eq_right (not_le.mpr ht))

omit [ConnectedSpace M] in
theorem chartVelocity {t : ℝ} {g : ℝ → M} (hg : ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ g t) :
    (mfderiv 𝓘(ℝ,ℝ) M.model g t : ℝ →L[ℝ] E M.dim) =
    fderiv ℝ (extChartAt M.model (g t) ∘ g) t := by
  have md := (hg.mdifferentiableAt (by simp)).mfderiv_abuse
  simp only [writtenInExtChartAt,extChartAt_model_space_eq_id,modelWithCornersSelf_coe,
    range_id,fderivWithin_univ,PartialEquiv.refl_symm,PartialEquiv.refl_coe,Function.comp_id] at md
  exact md

omit [ConnectedSpace M] in
theorem realizeVelocity (y : M) (hy : M.model.IsInteriorPoint y) (t : ℝ) (v : E M.dim) :
    ∃ g : ℝ → M, g t = y ∧ (∀ᶠ s in 𝓝 t, ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ g s) ∧
      @id (E M.dim) (mfderiv 𝓘(ℝ,ℝ) M.model g t (1 : ℝ)) = v := by
  let e := extChartAt M.model y
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let u := fun s : ℝ => e y + L (s-t)
  have ut : u t = e y := by simp [u]
  have cu : ContDiff ℝ ∞ u := by unfold u; fun_prop
  have hu : ∀ᶠ s in 𝓝 t, u s ∈ interior e.target :=
    cu.continuous.continuousAt.eventually (isOpen_interior.eventually_mem
      (ut.symm ▸ M.model.isInteriorPoint_iff.mp hy : u t ∈ interior e.target))
  let g := e.symm ∘ u
  have gt : g t = y := by
    change e.symm (u t) = y
    rw [ut]; exact e.left_inv (mem_extChartAt_source _)
  have cg : ∀ᶠ s in 𝓝 t, ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ g s := by
    filter_upwards [hu] with s hs
    exact ((contMDiffOn_extChartAt_symm (I:=M.model) (n:=∞) y _ (interior_subset hs)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp hs)).comp s (cu.contMDiff s)
  refine ⟨g,gt,cg,?_⟩
  have eq : extChartAt M.model (g t) ∘ g =ᶠ[𝓝 t] u := by
    rw [gt]
    filter_upwards [hu] with s hs
    exact e.right_inv (interior_subset hs)
  have du : HasFDerivAt u L t := by
    simpa only [u,Function.comp_def,id_eq,ContinuousLinearMap.comp_id] using (L.hasFDerivAt.comp t ((hasFDerivAt_id (𝕜:=ℝ) t).sub_const t)).const_add (e y)
  exact congrArg (fun D : ℝ →L[ℝ] E M.dim => D 1)
    ((chartVelocity cg.self_of_nhds).trans (eq.fderiv_eq.trans du.fderiv)) |>.trans
      (show L 1 = v by simp [L])

variable {P : Space} {X : TopCat.{0}} {A : NormalSpec.Oriented X} {m : ℕ}
  {R : NormalMapSpec.Representative m A} {S : FramedSumSpec.Sphere P}
  {a : R.M} {h : P.dim + P.dim = R.M.dim}

theorem chooseGerm (p : Sheet S R a h) (x : P) (t : ℝ) (o : Option (ℝ → R.M))
    (ho : ∀ g ∈ o, Germ p x t g) :
    ∃ g, Germ p x t g ∧ ∀ f ∈ o, g = f := by
  cases o with
  | some f => exact ⟨f,ho f rfl,fun g hg => by simpa using hg⟩
  | none =>
    have dim := S.pos
    have ns : ¬ Function.Surjective (derivative p.lift x).toLinearMap := by
      intro hs
      have d := LinearMap.finrank_le_finrank_of_surjective hs
      simp [E] at d
      omega
    obtain ⟨v,hv⟩ := not_forall.mp ns
    obtain ⟨g,hg,cg,dg⟩ := realizeVelocity (baseMap p.lift x) (p.inside ⟨x,rfl⟩) t v
    exact ⟨g,⟨hg,cg,by rw [dg]; exact hv⟩,by simp⟩

variable [ConnectedSpace R.M]

theorem initial (p q : Sheet S R a h) (x y : P)
    (l r : Option (ℝ → R.M)) (hl : ∀ g ∈ l, Germ p x 0 g) (hr : ∀ g ∈ r, Germ q y 1 g) :
    ∃ γ : C(ℝ,Total a), range γ ⊆ interiorLift a ∧ γ 0 = p.lift x ∧ γ 1 = q.lift y ∧
      ∃ u v, Germ p x 0 u ∧ Germ q y 1 v ∧
      (down ∘ γ =ᶠ[𝓝 0] u) ∧ (down ∘ γ =ᶠ[𝓝 1] v) ∧
      (∀ g ∈ l, u = g) ∧ ∀ g ∈ r, v = g := by
  obtain ⟨u,hu,eu⟩ := chooseGerm p x 0 l hl
  obtain ⟨v,hv,ev⟩ := chooseGerm q y 1 r hr
  obtain ⟨L,hL,eL⟩ := liftGerm ⟨p.lift x,p.inside ⟨x,rfl⟩⟩ 0 u hu.1
    (hu.2.1.mono fun _ hs => hs.continuousAt)
  obtain ⟨K,hK,eK⟩ := liftGerm ⟨q.lift y,q.inside ⟨y,rfl⟩⟩ 1 v hv.1
    (hv.2.1.mono fun _ hs => hs.continuousAt)
  obtain ⟨f,hf,hf'⟩ := splice L K
  refine ⟨⟨fun s => (f s).val, continuous_subtype_val.comp f.continuous⟩,
    range_subset_iff.mpr (fun s => (f s).property),
    congrArg Subtype.val (hf.eq_of_nhds.trans hL),congrArg Subtype.val (hf'.eq_of_nhds.trans hK),
    u,v,hu,hv,?_,?_,eu,ev⟩
  · exact (hf.fun_comp (fun z => down z.val)).trans eL
  · exact (hf'.fun_comp (fun z => down z.val)).trans eK

section
open scoped NNReal
private theorem localInj {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : U → V} {D : U →L[ℝ] V} {x : U} (hd : HasStrictFDerivAt F D x)
    (hi : Function.Injective D) : ∃ s ∈ 𝓝 x, InjOn F s := by
  obtain ⟨K,hK,h⟩ := D.toLinearMap.injective_iff_antilipschitz.mp hi
  have h' : AntilipschitzWith K D := h
  obtain ⟨c,hc,hl⟩ := exists_between (inv_pos.mpr hK)
  obtain ⟨s,hs,ha⟩ := hd.approximates_deriv_on_nhds (Or.inr hc)
  refine ⟨s,hs,injOn_iff_injective.mpr ?_⟩
  have hh := (h'.domRestrict s).add_lipschitzWith ha.lipschitzWith_sub hl
  simpa [domRestrict] using! hh.injective

private theorem pairInj {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (B : ℝ →L[ℝ] V) (D : U →L[ℝ] V)
    (hi : Function.Injective D) (hv : B 1 ∉ range D) :
    Function.Injective (B.comp (ContinuousLinearMap.fst ℝ ℝ U) -
      D.comp (ContinuousLinearMap.snd ℝ ℝ U)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨s,u⟩ hsu
  change B s - D u = 0 at hsu
  have he := sub_eq_zero.mp hsu
  have hz : s = 0 := by
    by_contra hn
    apply hv
    refine ⟨s⁻¹ • u,?_⟩
    rw [map_smul,← he,← map_smul,smul_eq_mul,inv_mul_cancel₀ hn]
  subst s
  rw [map_zero] at he
  exact Prod.ext rfl (hi (he.symm.trans (map_zero D).symm))
end

omit [ConnectedSpace R.M] in
theorem germSeparation (p : Sheet S R a h) (x : P) (t : ℝ) (g : ℝ → R.M)
    (hg : Germ p x t g) :
    ∃ W ∈ 𝓝 t, InjOn g W ∧ ∃ U ∈ 𝓝 x,
      ∀ s ∈ W, ∀ z ∈ U, g s = baseMap p.lift z → s = t := by
  let e := extChartAt P.model x
  let d := extChartAt R.M.model (baseMap p.lift x)
  let F := d ∘ g
  let G := writtenInExtChartAt P.model R.M.model x (baseMap p.lift)
  have hx : P.model.IsInteriorPoint x := by
    apply (P.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    change x ∉ P.model.boundary P
    rw [S.closed.2]; simp
  have hr := range_mem_nhds_isInteriorPoint hx
  have cp : ContMDiffAt P.model R.M.model 1 (baseMap p.lift) x :=
    (p.immersed.1 x).of_le (by simp)
  have cG : ContDiffAt ℝ 1 G (e x) := (contMDiffAt_iff.mp cp).2.contDiffAt hr
  have dG : fderiv ℝ G (e x) = derivative p.lift x := by
    have hd := (cp.mdifferentiableAt one_ne_zero).mfderiv_abuse
    rw [fderivWithin_of_mem_nhds hr] at hd
    exact hd.symm
  have cg := hg.2.1.self_of_nhds
  have cF : ContDiffAt ℝ 1 F t := by
    have hc := (contMDiffAt_iff.mp (cg.of_le (m:=1) (by simp))).2
    simp only [extChartAt_model_space_eq_id,modelWithCornersSelf_coe,
      range_id,contDiffWithinAt_univ,PartialEquiv.refl_symm,PartialEquiv.refl_coe,
      Function.comp_id,hg.1] at hc
    exact hc
  have hv : fderiv ℝ F t 1 ∉ range (fderiv ℝ G (e x)) := by
    have he := chartVelocity cg
    rw [hg.1] at he
    rw [dG,show fderiv ℝ F t = _ from he.symm]
    exact hg.2.2
  have hi : Function.Injective (fderiv ℝ G (e x)) := dG.symm ▸
    (show Function.Injective (derivative p.lift x) from p.immersed.2 x)
  have hd := ((cF.hasStrictFDerivAt one_ne_zero).comp (t,e x)
    (ContinuousLinearMap.fst ℝ ℝ (E P.dim)).hasStrictFDerivAt).sub
    ((cG.hasStrictFDerivAt one_ne_zero).comp (t,e x)
    (ContinuousLinearMap.snd ℝ ℝ (E P.dim)).hasStrictFDerivAt)
  obtain ⟨A,hA,hI⟩ := localInj hd (pairInj _ _ hi hv)
  rw [nhds_prod_eq] at hA
  obtain ⟨W,hW,U,hU,sub⟩ := mem_prod_iff.mp hA
  have ex := mem_of_mem_nhds hU
  have test (s : ℝ) (hs : s ∈ W) (u : E P.dim) (hu : u ∈ U)
      (r : ℝ) (hr : r ∈ W) (v : E P.dim) (hv : v ∈ U)
      (eq : F s - G u = F r - G v) : s = r :=
    congrArg Prod.fst (hI (sub (mk_mem_prod hs hu)) (sub (mk_mem_prod hr hv)) eq)
  refine ⟨W,hW,fun s hs r hr he => test s hs _ ex r hr _ ex (by simp [F,he]),
    e.source ∩ e ⁻¹' U,inter_mem ((isOpen_extChartAt_source x).mem_nhds
      (mem_extChartAt_source _)) (continuousAt_extChartAt x hU),?_⟩
  intro s hs z hz eq
  apply test s hs (e z) hz.2 t (mem_of_mem_nhds hW) (e x) ex
  have eval (w : P) (hw : w ∈ e.source) : G (e w) = d (baseMap p.lift w) :=
    congrArg (d ∘ baseMap p.lift) (e.left_inv hw)
  rw [eval z hz.1,eval x (mem_extChartAt_source _)]
  simp [F,eq,hg.1]

omit [ConnectedSpace R.M] in
theorem germAvoidance {ι : Type} [Finite ι] (p : ι → Sheet S R a h) (i : ι)
    (x : P) (t : ℝ) (g : ℝ → R.M) (hg : Germ (p i) x t g)
    (alone : ∀ k z, baseMap (p k).lift z = baseMap (p i).lift x → (k,z) = (i,x)) :
    ∃ W ∈ 𝓝 t, InjOn g W ∧ ∀ s ∈ W, s ≠ t → ∀ k z, g s ≠ baseMap (p k).lift z := by
  have : CompactSpace P := S.closed.1
  obtain ⟨W,hW,inj,U,hU,sep⟩ := germSeparation (p i) x t g hg
  obtain ⟨V,sub,op,hx⟩ := mem_nhds_iff.mp hU
  have avoid : ∀ᶠ s in 𝓝 t, ∀ k, ∀ z, g s = baseMap (p k).lift z → k = i ∧ z ∈ V := by
    apply eventually_all.mpr
    intro k
    let B := {z : P | ¬ (k = i ∧ z ∈ V)}
    have hb : IsClosed B :=
      (isOpen_const.inter op : IsOpen ({_z : P | k = i} ∩ V)).isClosed_compl
    have hc := (hb.isCompact.image (ContMDiff.continuous (p k).immersed.1)).isClosed
    have miss : g t ∉ baseMap (p k).lift '' B := by
      rintro ⟨z,hz,eq⟩
      obtain ⟨hk,hz'⟩ := Prod.mk.inj (alone k z (eq.trans hg.1))
      exact hz ⟨hk,hz'.symm ▸ hx⟩
    filter_upwards [hg.2.1.self_of_nhds.continuousAt (hc.isOpen_compl.mem_nhds miss)]
      with s hs z eq
    exact by_contra fun hn => hs ⟨z,hn,eq.symm⟩
  refine ⟨W ∩ {s | ∀ k z, g s = baseMap (p k).lift z → k = i ∧ z ∈ V},
    inter_mem hW avoid,inj.mono inter_subset_left,?_⟩
  intro s hs hn k z eq
  obtain ⟨hk,hz⟩ := hs.2 k z eq
  subst k
  exact hn (sep s hs.1 z (sub hz) eq)

omit [ConnectedSpace R.M] in
theorem germRegular (p : Sheet S R a h) (x : P) (t : ℝ) (g : ℝ → R.M)
    (hg : Germ p x t g) :
    ∀ᶠ s in 𝓝 t, mfderiv 𝓘(ℝ,ℝ) R.M.model g s (1 : ℝ) ≠ 0 := by
  let e := extChartAt R.M.model (g t)
  have cg := hg.2.1.self_of_nhds
  have cF : ContDiffAt ℝ ∞ (e ∘ g) t := by
    have hc := (contMDiffAt_iff.mp cg).2
    simp only [extChartAt_model_space_eq_id,modelWithCornersSelf_coe,
      range_id,contDiffWithinAt_univ,PartialEquiv.refl_symm,PartialEquiv.refl_coe,
      Function.comp_id] at hc
    exact hc
  have nz : fderiv ℝ (e ∘ g) t 1 ≠ 0 := by
    intro hn
    apply hg.2.2
    exact ⟨0, (map_zero _).trans (hn.symm.trans
      (congrArg (fun D : ℝ →L[ℝ] E R.M.dim => D 1) (chartVelocity cg).symm))⟩
  have cc : ContinuousAt (fun s => fderiv ℝ (e ∘ g) s 1) t :=
    (cF.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  filter_upwards [hg.2.1,cc.eventually_ne nz,
    cg.continuousAt ((isOpen_extChartAt_source (I:=R.M.model) (g t)).mem_nhds
      (mem_extChartAt_source _))] with s hs hn he hzero
  have ce : ContMDiffAt R.M.model 𝓘(ℝ,E R.M.dim) ∞ e (g s) :=
    contMDiffAt_extChartAt' (by simpa only [extChartAt_source,mem_preimage] using he)
  apply hn
  have hd := mfderiv_comp s (ce.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  have hz : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E R.M.dim) (e ∘ g) s (1 : ℝ) = 0 := by
    rw [hd]
    exact (congrArg (mfderiv R.M.model 𝓘(ℝ,E R.M.dim) e (g s)) hzero).trans (map_zero _)
  rw [mfderiv_eq_fderiv] at hz
  exact hz

section Middle
omit [ConnectedSpace M]
/-- At complementary dimensions transverse pairs form a discrete subset,
even when the locus being tested is open and hence need not be compact. -/
theorem countPairs (hp : ClosedSpace P) (dim : P.dim + P.dim = M.dim)
    {f g : P → M} (hf : Smooth P M f) (hg : Smooth P M g)
    (B : Set (P × P)) (hit : ∀ z ∈ B, f z.1 = g z.2)
    (reg : ∀ z ∈ B, ∀ w : E M.dim, ∃ u v,
      @id (E M.dim) (mfderiv P.model M.model f z.1 u) -
      @id (E M.dim) (mfderiv P.model M.model g z.2 v) = w) : B.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof B).countable_of_isDiscrete
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro ⟨x,y⟩ hxy
  have int (z : P) : P.model.IsInteriorPoint z := by
    apply (P.model.isInteriorPoint_iff_not_isBoundaryPoint z).mpr
    change z ∉ P.model.boundary P
    simp [hp.2]
  let e := extChartAt P.model x
  let d := extChartAt P.model y
  let F := writtenInExtChartAt P.model M.model x f
  let G := writtenInExtChartAt P.model M.model y g
  have deriv (k : P → M) (hk : Smooth P M k) (z : P) :
      HasStrictFDerivAt (writtenInExtChartAt P.model M.model z k)
        (mfderiv P.model M.model k z : E P.dim →L[ℝ] E M.dim) (extChartAt P.model z z) := by
    have c : ContMDiffAt P.model M.model 1 k z := (hk z).of_le (by simp)
    have r := range_mem_nhds_isInteriorPoint (int z)
    have he := (c.mdifferentiableAt one_ne_zero).mfderiv_abuse
    rw [fderivWithin_of_mem_nhds r] at he
    rw [he]
    exact ((contMDiffAt_iff.mp c).2.contDiffAt r).hasStrictFDerivAt one_ne_zero
  let L : E P.dim × E P.dim →L[ℝ] E M.dim :=
    (mfderiv P.model M.model f x : E P.dim →L[ℝ] E M.dim).comp (ContinuousLinearMap.fst ℝ _ _) -
    (mfderiv P.model M.model g y : E P.dim →L[ℝ] E M.dim).comp (ContinuousLinearMap.snd ℝ _ _)
  have sur : Function.Surjective L.toLinearMap := by
    intro w
    obtain ⟨u,v,eq⟩ := reg (x,y) hxy w
    exact ⟨(u,v),eq⟩
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=L.toLinearMap)
      (by simp [E,Module.finrank_prod,dim])).mpr sur
  have hd : HasStrictFDerivAt (fun z : E P.dim × E P.dim => F z.1 - G z.2) L (e x,d y) :=
    ((deriv f hf x).comp (e x,d y) (ContinuousLinearMap.fst ℝ (E P.dim) (E P.dim)).hasStrictFDerivAt).sub
      ((deriv g hg y).comp (e x,d y) (ContinuousLinearMap.snd ℝ (E P.dim) (E P.dim)).hasStrictFDerivAt)
  obtain ⟨U,hU,hI⟩ := localInj hd hi
  let l := fun z : P × P => (e z.1,d z.2)
  have cl : ContinuousAt l (x,y) :=
    ((continuousAt_extChartAt (I:=P.model) x).comp (f:=Prod.fst) continuousAt_fst).prodMk
      ((continuousAt_extChartAt (I:=P.model) y).comp (f:=Prod.snd) continuousAt_snd)
  have src : e.source ×ˢ d.source ∈ 𝓝 (x,y) :=
    ((isOpen_extChartAt_source x).prod (isOpen_extChartAt_source y)).mem_nhds
      ⟨mem_extChartAt_source _,mem_extChartAt_source _⟩
  obtain ⟨V,sub,op,mem⟩ := mem_nhds_iff.mp (inter_mem src (cl.preimage_mem_nhds hU))
  have zero (z : P × P) (hz : z ∈ V ∩ B) : F (e z.1) - G (d z.2) = 0 := by
    have he := (sub hz.1).1
    have eq : f x = g y := hit _ hxy
    simp only [F,G,e,d,writtenInExtChartAt,Function.comp_apply,
      (extChartAt P.model x).left_inv he.1,(extChartAt P.model y).left_inv he.2,eq,
      hit z hz.2,sub_self]
  refine ⟨V,op,Set.eq_singleton_iff_unique_mem.mpr ⟨⟨mem,hxy⟩,?_⟩⟩
  intro z hz
  have eq : l z = l (x,y) := hI (sub hz.1).2 (sub mem).2
    ((zero z hz).trans (zero _ ⟨mem,hxy⟩).symm)
  exact Prod.ext (e.injOn (sub hz.1).1.1 (mem_extChartAt_source _) (congrArg Prod.fst eq))
    (d.injOn (sub hz.1).1.2 (mem_extChartAt_source _) (congrArg Prod.snd eq))
end Middle

section Static
open JetSpec
open private zero_mem static_velocity from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet
omit [ConnectedSpace M]
variable {n : ℕ} {G : JetSpec.MapsAt (fun _ : Fin n => P) M false}
    {C : JetSpec.Fixed (fun _ : Fin n => P) false}

theorem rankFree (dim : P.dim + P.dim = M.dim) (hg : General C 2 G)
    (i : Fin n) (x : P) (hx : (0,x) ∉ C i) :
    Function.Injective (spatial G 0 i x) := by
  have reg := hg 0 zero_mem 1 (by decide) (fun _ => i) (fun _ => x)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ => rfl) univ
    (fun _ _ => ⟨0,0,0,fun _ hj => False.elim (hx hj)⟩)
  let D := spatial G 0 i x
  let L := (rankD G 0 i x).comp (LinearMap.inr ℝ (JetSpec.Time false) (JetSpec.E P))
  have sur : Function.Surjective L := by
    intro w
    obtain ⟨u,_,v,hv⟩ := reg 0 (fun _ => w)
    have hu : u = 0 := funext fun j => Fin.elim0 j
    subst u
    exact ⟨v 0,(hv 0 trivial).2 trivial⟩
  have bnd := LinearMap.finrank_le_finrank_of_surjective sur
  rw [MultiJet.normalDimension (X:=P) (M:=M) D,
    show Module.finrank ℝ (JetSpec.E P) = P.dim by simp [JetSpec.E]] at bnd
  have eq := D.finrank_range_add_finrank_ker
  rw [show Module.finrank ℝ (JetSpec.E P) = P.dim by simp [JetSpec.E]] at eq
  by_contra hn
  have pos := Submodule.one_le_finrank_iff.mpr
    (mt (LinearMap.ker_eq_bot (f:=D)).mp hn)
  have hp : 1 ≤ P.dim - Module.finrank ℝ (LinearMap.range D) := by omega
  have lt : P.dim < M.dim - Module.finrank ℝ (LinearMap.range D) := by omega
  exact (not_le.mpr lt) ((Nat.le_mul_of_pos_left _ hp).trans bnd)

theorem pairFree (hg : General C 2 G) (i j : Fin n) (x y : P)
    (hx : (0,x) ∉ C i) (hne : (i,x) ≠ (j,y)) (hit : G i (0,x) = G j (0,y))
    (w : JetSpec.E M) : ∃ u v, spatial G 0 i x u - spatial G 0 j y v = w := by
  let k : Fin 2 → Fin n := fun a => if a = 0 then i else j
  let z : Fin 2 → P := fun a => if a = 0 then x else y
  have inj : Function.Injective (fun a => (⟨k a,z a⟩ : Σ _ : Fin n, P)) := by
    have aux : (⟨i,x⟩ : Σ _ : Fin n, P) ≠ ⟨j,y⟩ :=
      fun he => hne (congrArg (fun p : Σ _ : Fin n, P => (p.1,p.2)) he)
    intro a b he
    fin_cases a <;> fin_cases b <;> simp_all only [k,z,Fin.zero_eta,Fin.reduceFinMk,
      ite_true,one_ne_zero,ite_false,Ne.symm aux]
  have eq : ∀ a b, G (k a) (0,z a) = G (k b) (0,z b) := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [k,z,hit]
  have reg := hg 0 zero_mem 2 le_rfl k z inj eq ∅ (MultiJet.one_fixed (g:=G) k z {j | (0,z j) ∈ C (k j)} 1 (by
    intro a ha
    fin_cases a
    · exact False.elim (hx ha)
    · rfl))
  obtain ⟨u,b,v,hv⟩ := reg (fun a => if a = 0 then w else 0) 0
  have h₀ := (hv 0 trivial).1
  have h₁ := (hv 1 trivial).1
  simp only [static_velocity,ite_true,one_ne_zero,ite_false,zero_add] at h₀ h₁
  exact ⟨v 0,v 1,(congrArg₂ (· - ·) h₀ h₁).trans (add_sub_cancel_right w b)⟩

end Static

section Deformations
variable (hp : ClosedSpace P)
include hp

theorem smoothLift (f : C(P, Total b)) (hi : range f ⊆ interiorLift b)
    (D : Set P) (hd : IsClosed D)
    (hs : ∃ O : Set P, IsOpen O ∧ D ⊆ O ∧ ContMDiffOn P.model M.model ∞ (down ∘ f) O) :
    ∃ g : C(P,Total b), range g ⊆ interiorLift b ∧ EqOn g f D ∧ Smooth P M (down ∘ g) := by
  have : CompactSpace P := hp.1
  obtain ⟨H,⟨hc,zero,fix,htrack⟩,sm⟩ := Position.smoothing P M (down ∘ f) D
    (Prod.snd ⁻¹' M.model.interior M) ((cov b).continuous.comp f.continuous) hd hs
    ((M.model.isOpen_interior (n:=∞) (by simp)).preimage continuous_snd)
    (fun x => hi ⟨x,rfl⟩)
  have inside : ∀ z, H (1,z) ∈ M.model.interior M := by

    exact fun z => htrack 1 z
  obtain ⟨g,hg,eq,sta⟩ := deform f ⟨H,hc⟩ zero inside
  exact ⟨g,hg,fun z hz => sta z (fun t => fix t z hz), (funext eq : down ∘ g = _).symm ▸ sm⟩

open private zero_mem from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MultiJet

theorem perturbLift (dim : P.dim + P.dim = M.dim) (f : C(P, Total b))
    (hi : range f ⊆ interiorLift b) (hs : Smooth P M (down ∘ f)) (D : Set P) (hd : IsClosed D)
    {n : ℕ} (q : Fin n → P → M) (hq : ∀ i, Smooth P M (q i))
    (qi : ∀ i y, q i y ∈ M.model.interior M) :
    ∃ (g : C(P,Total b)) (B : Set P), range g ⊆ interiorLift b ∧ EqOn g f D ∧
      Smooth P M (down ∘ g) ∧ B.Countable ∧
      (∀ x ∈ D, derivative g x = derivative f x) ∧
      (∀ x ∉ D, Function.Injective (derivative g x)) ∧
      ∀ x ∉ D, x ∉ B → (∀ y, down (g x) = down (g y) → x = y) ∧
        ∀ i y, down (g x) ≠ q i y := by
  have : CompactSpace P := hp.1
  let F : Fin (n+1) → P → M := Fin.cases (down ∘ f) q
  let K : Fin (n+1) → Set P := Fin.cases D (fun _ => univ)
  let A : JetSpec.MapsAt (fun _ : Fin (n+1) => P) M false := fun i z => F i z.2
  let C : JetSpec.Fixed (fun _ : Fin (n+1) => P) false := fun i => Prod.snd ⁻¹' K i
  have adm : JetSpec.Admissible A := by
    intro i
    have hf : Smooth P M (F i) ∧ ∀ z, F i z ∈ M.model.interior M := by
      cases i using Fin.cases with
      | zero => exact ⟨hs,fun z => hi ⟨z,rfl⟩⟩
      | succ i => exact ⟨hq i,qi i⟩
    exact ⟨(ContMDiff.comp hf.1 contMDiff_snd).contMDiffOn,fun _ _ => hf⟩
  have rel : JetSpec.Relative C := by
    intro i
    have hk : IsClosed (K i) := by
      cases i using Fin.cases with
      | zero => exact hd
      | succ => exact isClosed_univ
    refine ⟨hk.preimage continuous_snd,?_⟩
    intro t ht z hz
    have he : JetSpec.cube false = univ := by
      ext u
      exact iff_of_true ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩ trivial
    simp [he,hp.2] at hz
  obtain ⟨H,h0,hc,hst,fre⟩ := MultiJet.perturbation _ _ M false A C adm rel 2 0 Fin.elim0
  obtain ⟨a,ha,_⟩ := fre.exists
  let G := H a
  have sm (i : Fin (n+1)) : Smooth P M (fun x => G i (0,x)) :=
    (((hst a).1 i).2 0 zero_mem).1
  have eq (t : ℝ) (i : Fin (n+1)) (x : P) (hx : x ∈ K i) : H t i (0,x) = F i x :=
    ((hst t).2 i).1 (show (0,x) ∈ C i from hx)
  let L := fun z : unitInterval × P => H (z.1.val*a) 0 (0,z.2)
  have cl : Continuous L :=
    (hc 0).continuousOn.comp_continuous
      (f:=fun z : unitInterval × P => (z.1.val*a,(0,z.2)))
      (by fun_prop) (fun _ => ⟨trivial,zero_mem,trivial⟩)
  have l0 (z : P) : L (0,z) = down (f z) := by
    change H ((0:ℝ)*a) 0 (0,z) = _
    rw [zero_mul,h0]; rfl
  have l1 (z : P) : L (1,z) = G 0 (0,z) := by
    change H ((1:ℝ)*a) 0 (0,z) = _
    rw [one_mul]
  obtain ⟨g,hg,eg,fix⟩ := deform f ⟨L,cl⟩ l0 (fun z => by
    change L (1,z) ∈ _
    rw [l1]; exact (((hst a).1 0).2 0 zero_mem).2 z)
  have eg' : baseMap g = fun z => G 0 (0,z) := funext fun z => (eg z).trans (l1 z)
  let T := fun i : Fin (n+1) => {z : P × P | z.1 ∉ D ∧ ((0:Fin (n+1)),z.1) ≠ (i,z.2) ∧
      G 0 (0,z.1) = G i (0,z.2)}
  have ct (i : Fin (n+1)) : (T i).Countable :=
    countPairs hp dim (sm 0) (sm i) _ (fun _ hz => hz.2.2)
      (fun z hz => pairFree ha 0 i z.1 z.2 hz.1 hz.2.1 hz.2.2)
  refine ⟨g,⋃ i, Prod.fst '' T i,hg,fun z hz => fix z (fun t => eq _ 0 z hz),
    show Smooth P M (baseMap g) by rw [eg']; exact sm 0,
    countable_iUnion (fun i => (ct i).image _),?_,?_,?_⟩
  · intro x hx
    unfold derivative
    rw [eg']
    exact ContinuousLinearMap.ext (fun v => DFunLike.congr_fun ((((hst a).2 0).2 0 zero_mem x hx).1) v)
  · intro x hx
    unfold derivative
    rw [eg']
    exact rankFree dim ha 0 x hx
  intro x hx hB
  constructor
  · intro y he
    by_contra ne
    apply hB
    exact mem_iUnion.mpr ⟨0,(x,y),⟨hx,fun e => ne (Prod.mk.inj e).2,
      (congrFun eg' x).symm.trans (he.trans (congrFun eg' y))⟩,rfl⟩
  · intro i y he
    apply hB
    exact mem_iUnion.mpr ⟨i.succ,(x,y),⟨hx,fun e => Fin.succ_ne_zero i (Prod.mk.inj e).1.symm,
      (congrFun eg' x).symm.trans (he.trans (eq a i.succ y (mem_univ _)).symm)⟩,rfl⟩
end Deformations

/-- A single clock on P admits a parallel family of sections. The second
coordinate of the strip is chosen only after the exceptional set is known. -/
theorem strip (S : FramedSumSpec.Sphere P) (x : P) :
    ∃ T : P → ℝ, ContMDiff P.model 𝓘(ℝ,ℝ) ∞ T ∧
      ∀ B : Set P, B.Countable → ∃ l : ℝ → P,
      ∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), ContMDiffAt 𝓘(ℝ,ℝ) P.model ∞ l t ∧
        T (l t) = t ∧ l t ∉ B := by
  have : CompactSpace P := S.closed.1
  let e := extChartAt P.model x
  have hx : P.model.IsInteriorPoint x := by
    apply (P.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    change x ∉ P.model.boundary P
    simp [S.closed.2]
  have ht : e x ∈ interior e.target := P.model.isInteriorPoint_iff.mp hx
  obtain ⟨K,hK,ck,sk⟩ := exists_mem_nhds_isClosed_subset
    ((isOpen_extChartAt_source (I:=P.model) x).mem_nhds (mem_extChartAt_source _))
  let Z := fun y : P => if y ∈ K then {e y} else (univ : Set (E P.dim))
  have cv : ∀ y, Convex ℝ (Z y) := by
    intro y
    unfold Z
    split
    · apply convex_singleton
    · apply convex_univ
  obtain ⟨A,hA⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n:=⊤) P.model cv (by
    intro y
    by_cases hy : y ∈ K
    · refine ⟨e.source,(isOpen_extChartAt_source x).mem_nhds (sk hy),e,?_,?_⟩
      · intro z hz
        exact (contMDiffAt_extChartAt' (by simpa only [e,extChartAt_source] using hz)).contMDiffWithinAt
      · intro z _
        simp [Z]
    · refine ⟨Kᶜ,ck.isOpen_compl.mem_nhds hy,fun _ => 0,contMDiffOn_const,?_⟩
      intro z hz
      simp [Z,show z ∉ K from hz])
  have dim := S.pos
  let i : Fin P.dim := ⟨0,by omega⟩
  let j : Fin P.dim := ⟨1,by omega⟩
  have ne : j ≠ i := by simp [i,j]
  let u := fun p : ℝ × ℝ => (fun k : Fin P.dim =>
    e x k + if k = i then p.1 else if k = j then p.2 else 0)
  have cu : ContDiff ℝ ∞ u := by
    apply contDiff_pi.mpr
    intro k
    by_cases h : k = i
    · simp only [u,h,ite_true]; fun_prop
    by_cases h' : k = j
    · simp only [u,h',ne,ite_true,ite_false]; fun_prop
    · simp only [u,h,h',ite_false]; fun_prop
  have uz : u (0,0) = e x := by ext k; simp [u]
  have he : ContinuousAt e.symm (e x) :=
    ((contMDiffOn_extChartAt_symm (I:=P.model) (n:=∞) x _ (interior_subset ht)).contMDiffAt
      (mem_interior_iff_mem_nhds.mp ht)).continuousAt
  have openU : interior e.target ∩ e.symm ⁻¹' interior K ∈ 𝓝 (u (0,0)) := by
    rw [uz]
    refine inter_mem (isOpen_interior.mem_nhds ht) (he.preimage_mem_nhds ?_)
    rw [e.left_inv (mem_extChartAt_source _)]
    exact isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hK)
  have near := cu.continuous.continuousAt.preimage_mem_nhds openU
  rw [nhds_prod_eq] at near
  obtain ⟨U,hU,V,hV,sub⟩ := mem_prod_iff.mp near
  obtain ⟨a,c,⟨ha,hc⟩,sub'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  obtain ⟨d,hd,dc⟩ := exists_between hc
  let T := fun y => (A y i - e x i)/d
  have ct : ContMDiff P.model 𝓘(ℝ,ℝ) ∞ T := by
    have hs : ContDiff ℝ ∞ (fun v : E P.dim => (v i - e x i)/d) := by fun_prop
    exact hs.contMDiff.comp A.contMDiff
  refine ⟨T,ct,?_⟩
  intro B hb
  obtain ⟨b,hb',bv⟩ := ((hb.image (fun z => e z j - e x j)).dense_compl ℝ).inter_nhds_nonempty hV
  let v := fun t : ℝ => u (t*d,b)
  have cv' : ContDiff ℝ ∞ v := cu.comp (by fun_prop)
  refine ⟨e.symm ∘ v,eventually_nhdsSet_iff_forall.mpr ?_⟩
  intro t ht'
  have win : t*d ∈ Ioo a c :=
    ⟨ha.trans_le (mul_nonneg ht'.1 hd.le),lt_of_le_of_lt
      (mul_le_of_le_one_left hd.le ht'.2) dc⟩
  filter_upwards [(show Continuous (fun t : ℝ => t*d) by fun_prop).continuousAt
    (isOpen_Ioo.mem_nhds win)] with s hs
  have good : v s ∈ interior e.target ∩ e.symm ⁻¹' interior K := sub (mk_mem_prod (sub' hs) bv)
  have eq : e (e.symm (v s)) = v s := e.right_inv (interior_subset good.1)
  have ea : A (e.symm (v s)) = e (e.symm (v s)) := by
    simpa only [Z,ite_eq_left (show e.symm (v s) ∈ K from interior_subset good.2),
      mem_singleton_iff] using hA (e.symm (v s))
  refine ⟨((contMDiffOn_extChartAt_symm (I:=P.model) (n:=∞) x _ (interior_subset good.1)).contMDiffAt
    (mem_interior_iff_mem_nhds.mp good.1)).comp s (cv'.contMDiff s),?_,?_⟩
  · simp [T,ea,eq,v,u,hd.ne']
  · intro hm
    apply hb'
    exact ⟨e.symm (v s),hm,by simp [eq,v,u,ne]⟩

section Ends
omit [ConnectedSpace R.M] [ConnectedSpace M]

def Regular (g : ℝ → M) (t : ℝ) : Prop :=
  ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ g t ∧
    mfderiv 𝓘(ℝ,ℝ) M.model g t (1 : ℝ) ≠ 0

theorem Regular.congr {g f : ℝ → M} {t : ℝ} (hg : Regular g t)
    (eq : f =ᶠ[𝓝 t] g) : Regular f t := by
  refine ⟨hg.1.congr_of_eventuallyEq eq,?_⟩
  have hd : (mfderiv 𝓘(ℝ,ℝ) M.model f t : ℝ →L[ℝ] E M.dim) =
      mfderiv 𝓘(ℝ,ℝ) M.model g t := eq.mfderiv_eq
  exact fun hn => hg.2 ((congrArg (fun D : ℝ →L[ℝ] E M.dim => D 1) hd).symm.trans hn)

variable {ι : Type} [Finite ι] (p : ι → Sheet S R a h)

theorem oneEnd (i : ι) (x : P) (t : ℝ) (ht : t ∉ Ioo (0:ℝ) 1)
    (g f : ℝ → R.M) (hg : Germ (p i) x t g) (eq : f =ᶠ[𝓝 t] g)
    (alone : ∀ k z, baseMap (p k).lift z = baseMap (p i).lift x → (k,z) = (i,x))
    (V : Set R.M) (hv : V ∈ 𝓝 (g t)) :
    ∃ U ∈ 𝓝 t, IsOpen U ∧ InjOn f U ∧ MapsTo f U V ∧
      ∀ s ∈ U, Regular f s ∧ (s ∈ Ioo 0 1 → ∀ k z, f s ≠ baseMap (p k).lift z) := by
  obtain ⟨W,hW,inj,sep⟩ := germAvoidance p i x t g hg alone
  have near : ∀ᶠ s in 𝓝 t, s ∈ W ∧ g s ∈ V ∧ Regular g s ∧ f =ᶠ[𝓝 s] g :=
    (show ∀ᶠ s in 𝓝 t, s ∈ W from hW).and
      ((hg.2.1.self_of_nhds.continuousAt.eventually (show ∀ᶠ y in 𝓝 (g t), y ∈ V from hv)).and
      ((hg.2.1.and (germRegular _ _ _ _ hg)).and eq.eventually_nhds))
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp near
  have eq' : EqOn f g U := fun _ hs => (sub hs).2.2.2.eq_of_nhds
  refine ⟨U,op.mem_nhds mem,op,(inj.mono fun _ hs => (sub hs).1).congr eq'.symm,
    fun _ hs => (eq' hs).symm ▸ (sub hs).2.1,?_⟩
  intro s hs
  refine ⟨Regular.congr (sub hs).2.2.1 (sub hs).2.2.2,fun h => ?_⟩
  rw [eq' hs]
  exact sep s (sub hs).1 (fun e => ht (e ▸ h))

theorem ends (i j : ι) (x y : P) (ne : (i,x) ≠ (j,y))
    (ax : ∀ k z, baseMap (p k).lift z = baseMap (p i).lift x → (k,z) = (i,x))
    (ay : ∀ k z, baseMap (p k).lift z = baseMap (p j).lift y → (k,z) = (j,y))
    (u v f : ℝ → R.M) (hu : Germ (p i) x 0 u) (hv : Germ (p j) y 1 v)
    (eu : f =ᶠ[𝓝 0] u) (ev : f =ᶠ[𝓝 1] v) :
    ∃ U : Set ℝ, IsOpen U ∧ 0 ∈ U ∧ 1 ∈ U ∧ InjOn f U ∧
      ∀ s ∈ U, Regular f s ∧ (s ∈ Ioo 0 1 → ∀ k z, f s ≠ baseMap (p k).lift z) := by
  have neq : u 0 ≠ v 1 := fun e => ne (ay i x (hu.1.symm.trans (e.trans hv.1)))
  obtain ⟨V,W,ov,ow,mem,mem',dis⟩ := t2_separation neq
  obtain ⟨A,ha,oa,ia,ma,ra⟩ := oneEnd p i x 0 (by simp) u f hu eu ax V (ov.mem_nhds mem)
  obtain ⟨B,hb,ob,ib,mb,rb⟩ := oneEnd p j y 1 (by simp) v f hv ev ay W (ow.mem_nhds mem')
  have ab : Disjoint A B := disjoint_left.mpr fun _ h k => disjoint_left.mp dis (ma h) (mb k)
  refine ⟨A ∪ B,oa.union ob,Or.inl (mem_of_mem_nhds ha),Or.inr (mem_of_mem_nhds hb),
    (injOn_union ab).mpr ⟨ia,ib,?_⟩,fun s h => h.elim (ra s) (rb s)⟩
  intro s hs r hr e
  exact disjoint_left.mp dis (ma hs) (e.symm ▸ mb hr)

end Ends

section Restrict
omit [ConnectedSpace M]

theorem regularSection {l : ℝ → P} {T : P → ℝ} {s : ℝ}
    (cl : ContMDiffAt 𝓘(ℝ,ℝ) P.model ∞ l s) (ct : ContMDiff P.model 𝓘(ℝ,ℝ) ∞ T)
    (he : T ∘ l =ᶠ[𝓝 s] id) :
    mfderiv 𝓘(ℝ,ℝ) P.model l s (1 : ℝ) ≠ 0 := by
  intro hz
  have eq : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (T ∘ l) s : ℝ →L[ℝ] ℝ) =
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) id s := he.mfderiv_eq
  rw [mfderiv_comp s ((ct _).mdifferentiableAt (by simp))
    (cl.mdifferentiableAt (by simp)),mfderiv_id] at eq
  have hh := congrArg (fun D : ℝ →L[ℝ] ℝ => D 1) eq
  exact one_ne_zero (α:=ℝ) (hh.symm.trans
    ((congrArg (mfderiv P.model 𝓘(ℝ,ℝ) T (l s)) hz).trans (map_zero _)))

theorem regularRestriction (g f : C(P,Total b)) (l : ℝ → P) (s : ℝ)
    (cg : Smooth P M (baseMap g)) (cf : Smooth P M (baseMap f))
    (cl : ContMDiffAt 𝓘(ℝ,ℝ) P.model ∞ l s)
    (vel : mfderiv 𝓘(ℝ,ℝ) P.model l s (1 : ℝ) ≠ 0)
    (h : Function.Injective (derivative g (l s)) ∨
      (derivative g (l s) = derivative f (l s) ∧ Regular (baseMap f ∘ l) s)) :
    Regular (baseMap g ∘ l) s := by
  refine ⟨(cg _).comp s cl,?_⟩
  let v : E P.dim := mfderiv 𝓘(ℝ,ℝ) P.model l s (1 : ℝ)
  have chain (p : C(P,Total b)) (cp : Smooth P M (baseMap p)) :
      @id (E M.dim) (mfderiv 𝓘(ℝ,ℝ) M.model (baseMap p ∘ l) s (1 : ℝ)) =
        derivative p (l s) v :=
    congrArg (fun D : ℝ →L[ℝ] E M.dim => D 1) (mfderiv_comp s
      ((cp _).mdifferentiableAt (by simp)) (cl.mdifferentiableAt (by simp)))
  intro hn
  have hz : derivative g (l s) v = 0 := (chain g cg).symm.trans hn
  rcases h with inj | ⟨eq,reg⟩
  · exact vel (inj (hz.trans (map_zero _).symm))
  · rw [eq] at hz
    exact reg.2 ((chain f cf).trans hz)

/-- Extend off the interval by clamping only beyond a slightly larger interval. -/
theorem extendCurve {Y : Type} [TopologicalSpace Y] (u : ℝ → Y)
    (hu : ∀ᶠ s in 𝓝ˢ (Icc (0:ℝ) 1), ContinuousAt u s) :
    ∃ γ : ℝ → Y, Continuous γ ∧ range γ ⊆ range u ∧
      γ =ᶠ[𝓝ˢ (Icc (0:ℝ) 1)] u := by
  have h := eventually_nhdsSet_iff_forall.mp hu
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := (h 0 (by simp)).exists_Ioo_subset
  obtain ⟨c,d,⟨hc,hd⟩,ht⟩ := (h 1 (by simp)).exists_Ioo_subset
  obtain ⟨x,hx,x0⟩ := exists_between ha
  obtain ⟨y,y1,hy⟩ := exists_between hd
  have xy : x ≤ y := by linarith
  have cont (s : ℝ) (hm : s ∈ Icc x y) : ContinuousAt u s := by
    rcases lt_or_ge s 0 with hl | hl
    · exact hs ⟨hx.trans_le hm.1,hl.trans hb⟩
    rcases le_or_gt s 1 with hr | hr
    · exact (h s ⟨hl,hr⟩).self_of_nhds
    exact ht ⟨hc.trans hr,hm.2.trans_lt hy⟩
  let r := fun s => (projIcc x y xy s).val
  have cr : Continuous r := continuous_subtype_val.comp continuous_projIcc
  refine ⟨u ∘ r,continuous_iff_continuousAt.mpr (fun s =>
    (cont (r s) (projIcc x y xy s).property).comp (f:=r) cr.continuousAt),
    range_comp_subset_range _ _,?_⟩
  apply eventually_nhdsSet_iff_forall.mpr
  intro s hs
  filter_upwards [Icc_mem_nhds (x0.trans_le hs.1) (hs.2.trans_lt y1)] with t ht
  exact congrArg u (congrArg Subtype.val (projIcc_of_mem xy ht))
end Restrict

set_option maxHeartbeats 3000000 in
theorem improve (S : FramedSumSpec.Sphere P) (x : P) (dim : P.dim + P.dim = M.dim)
    (w : C(ℝ,Total b)) (inside : range w ⊆ interiorLift b)
    {n : ℕ} (q : Fin n → P → M) (hq : ∀ i, Smooth P M (q i))
    (qi : ∀ i y, q i y ∈ M.model.interior M)
    (U : Set ℝ) (op : IsOpen U) (u0 : 0 ∈ U) (u1 : 1 ∈ U) (inj : InjOn (down ∘ w) U)
    (good : ∀ s ∈ U, Regular (down ∘ w) s ∧ (s ∈ Ioo 0 1 → ∀ i y, down (w s) ≠ q i y)) :
    ∃ γ : ℝ → Total b, Continuous γ ∧ range γ ⊆ interiorLift b ∧
      γ =ᶠ[𝓝 0] w ∧ γ =ᶠ[𝓝 1] w ∧ InjOn (down ∘ γ) (Icc 0 1) ∧
      (∀ᶠ t in 𝓝ˢ (Icc (0:ℝ) 1), Regular (down ∘ γ) t) ∧
      ∀ t ∈ Ioo 0 1, ∀ i y, down (γ t) ≠ q i y := by
  obtain ⟨T,ct,chooseSection⟩ := strip S x
  have near : U ∈ 𝓝ˢ ({0,1} : Set ℝ) := op.mem_nhdsSet.mpr (insert_subset u0 (singleton_subset_iff.mpr u1))
  obtain ⟨D,nd,cd,du⟩ := exists_mem_nhdsSet_isClosed_subset near ((finite_singleton (1:ℝ)).insert 0).isClosed
  obtain ⟨K,nk,ck,ku⟩ := exists_mem_nhdsSet_isClosed_subset (op.mem_nhdsSet.mpr du) cd
  have dk := subset_interior_iff_mem_nhdsSet.mpr nk
  let W : C(P,Total b) := ⟨w ∘ T,w.continuous.comp ct.continuous⟩
  have sm : ContMDiffOn P.model M.model ∞ (down ∘ W) (T ⁻¹' U) :=
    fun z hz => (((good (T z) hz).1.1).comp z (ct z)).contMDiffWithinAt
  obtain ⟨f,fi,fe,cf⟩ := smoothLift S.closed W
    ((range_comp_subset_range T w).trans inside) (T ⁻¹' K) (ck.preimage ct.continuous)
      ⟨T ⁻¹' U,op.preimage ct.continuous,preimage_mono ku,sm⟩
  obtain ⟨g,B,gi,ge,cg,hB,sta,rank,free⟩ := perturbLift S.closed dim f fi cf
    (T ⁻¹' D) (cd.preimage ct.continuous) q hq qi
  obtain ⟨l,hl⟩ := chooseSection B hB
  let u := fun t => g (l t)
  have cu : ∀ᶠ s in 𝓝ˢ (Icc (0:ℝ) 1), ContinuousAt u s :=
    hl.mono fun s hs => (g.continuous.continuousAt.comp (f:=l) hs.1.continuousAt)
  obtain ⟨γ,cγ,rγ,eγ⟩ := extendCurve u cu
  have atI (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      γ s = g (l s) ∧ T (l s) = s ∧ l s ∉ B :=
    ⟨(eventually_nhdsSet_iff_forall.mp eγ s hs).self_of_nhds,
      (eventually_nhdsSet_iff_forall.mp hl s hs).self_of_nhds.2⟩
  have fixed (s : ℝ) (he : T (l s) = s) (hs : s ∈ D) : g (l s) = w s := by
    have hm : T (l s) ∈ D := he.symm ▸ hs
    exact (ge (show l s ∈ T ⁻¹' D from hm)).trans
      ((fe (show l s ∈ T ⁻¹' K from interior_subset (s:=K) (dk hm))).trans (congrArg w he))
  have endsEq (s : ℝ) (hs : s ∈ ({0,1} : Set ℝ)) : γ =ᶠ[𝓝 s] w := by
    have h : s ∈ Icc (0:ℝ) 1 := by
      simp only [mem_insert_iff,mem_singleton_iff] at hs
      rcases hs with rfl|rfl <;> simp
    filter_upwards [eventually_nhdsSet_iff_forall.mp eγ s h,
      eventually_nhdsSet_iff_forall.mp hl s h,mem_nhdsSet_iff_forall.mp nd s hs] with r er hr dr
    exact er.trans (fixed r hr.2.1 dr)
  refine ⟨γ,cγ,rγ.trans ((range_comp_subset_range l g).trans gi),
    endsEq 0 (by simp),endsEq 1 (by simp),?_,?_,?_⟩
  · have unique (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
        (hs' : s ∉ D) (eq : down (γ s) = down (γ t)) : s = t := by
      obtain ⟨es,ts,bs⟩ := atI s hs
      obtain ⟨et,tt,_⟩ := atI t ht
      rw [es,et] at eq
      have hfree : l s ∉ T ⁻¹' D := fun e => hs' (ts ▸ (show T (l s) ∈ D from e))
      exact ts.symm.trans ((congrArg T ((free _ hfree bs).1 _ eq)).trans tt)
    intro s hs t ht eq
    by_cases ds : s ∈ D
    · by_cases dt : t ∈ D
      · have es := atI s hs
        have et := atI t ht
        apply inj (du ds) (du dt)
        change down (γ s) = down (γ t) at eq
        rwa [es.1,et.1,fixed s es.2.1 ds,fixed t et.2.1 dt] at eq
      exact (unique t s ht hs dt eq.symm).symm
    exact unique s t hs ht ds eq
  · filter_upwards [hl,hl.eventually_nhdsSet,eγ.eventually_nhdsSet] with s hs nh ne
    have he : T ∘ l =ᶠ[𝓝 s] id := nh.mono fun _ e => e.2.1
    apply Regular.congr (f:=down ∘ γ) (g:=baseMap g ∘ l) _ ((show γ =ᶠ[𝓝 s] u from ne).fun_comp down)
    apply regularRestriction g f l s cg cf hs.1 (regularSection hs.1 ct he)
    by_cases d : l s ∈ T ⁻¹' D
    · have ds : s ∈ D := hs.2.1 ▸ (show T (l s) ∈ D from d)
      refine Or.inr ⟨sta _ d,Regular.congr (good s (du ds)).1 ?_⟩
      filter_upwards [he,mem_nhdsSet_iff_forall.mp nk s ds] with t ht kt
      have e : T (l t) = t := ht
      have m : l t ∈ T ⁻¹' K := show T (l t) ∈ K from e.symm ▸ kt
      exact congrArg down ((fe m).trans (congrArg w e))
    exact Or.inl (rank _ d)
  · intro t ht
    obtain ⟨et,tt,bt⟩ := atI t (Ioo_subset_Icc_self ht)
    rw [et]
    by_cases d : t ∈ D
    · rw [fixed t tt d]
      exact (good t (du d)).2 ht
    exact (free _ (fun e => d (tt ▸ (show T (l t) ∈ D from e))) bt).2

theorem connect : FramedArcSpec.connectType := by
  intro X A m R inst b P S h ι fin p i j x y ne ax ay l r hl hr
  obtain ⟨w,wi,wx,wy,u,v,hu,hv,eu,ev,ul,vr⟩ := initial (p i) (p j) x y l r hl hr
  obtain ⟨U,op,u0,u1,inj,good⟩ := ends p i j x y ne ax ay u v (down ∘ w) hu hv eu ev
  let := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  obtain ⟨γ,cγ,rγ,e0,e1,ig,reg,avoid⟩ := improve S x h w wi
    (fun k => baseMap (p (e k)).lift) (fun k => (p (e k)).immersed.1)
    (fun k z => (p (e k)).inside ⟨z,rfl⟩) U op u0 u1 inj
    (fun s hs => ⟨(good s hs).1,fun h k => (good s hs).2 h (e k)⟩)
  refine ⟨γ,cγ,rγ,e0.eq_of_nhds.trans wx,e1.eq_of_nhds.trans wy,ig,reg,?_,?_,?_⟩
  · intro t ht k z
    obtain ⟨a,rfl⟩ := e.surjective k
    exact avoid t ht a z
  · intro g hg
    rw [← ul g hg]
    exact (e0.fun_comp down).trans eu
  · intro g hg
    rw [← vr g hg]
    exact (e1.fun_comp down).trans ev

end IndexGeometry.TOP08.FramedArc
