import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MarkedCylinderGeometry
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.TOP05.BordismSpec Set Filter Topology
open scoped ContDiff Classical Manifold
namespace IndexGeometry.TOP08.MarkedCylinderGeometry
open NormalSpec NormalMapSpec NormalBundles
set_option maxHeartbeats 500000
variable {M : Manifold} {d n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma graph_emb [CompactSpace M] (F : ℝ → M → V n)
    (hc : Continuous (Function.uncurry F)) (hi : ∀ t, Embedded M (F t)) :
    IsEmbedding (fun p : ℝ × M => (p.1,F p.1 p.2)) := by
  have h := continuous_fst.prodMk hc
  have hp := isProperMap_of_comp_of_t2 h continuous_fst isProperMap_fst_of_compactSpace
  refine (IsClosedEmbedding.of_continuous_injective_isClosedMap h ?_ hp.isClosedMap).isEmbedding
  rintro ⟨s,x⟩ ⟨t,y⟩ he
  obtain rfl : s = t := congrArg Prod.fst he
  exact Prod.ext rfl ((hi s).2.1.injective (congrArg Prod.snd he))

private def chart (x : M) : OpenPartialHomeomorph M (V M.dim) :=
  let c := extChartAt M.model x
  { toFun := c
    invFun := c.symm
    source := c.source ∩ c ⁻¹' interior c.target
    target := interior c.target
    map_source' := fun _ h => h.2
    map_target' := fun _ h => ⟨c.map_target (interior_subset h),
      by change c (c.symm _) ∈ interior c.target; rw [c.right_inv (interior_subset h)]; exact h⟩
    left_inv' := fun _ h => c.left_inv h.1
    right_inv' := fun _ h => c.right_inv (interior_subset h)
    open_source := (continuousOn_extChartAt (I := M.model) x).isOpen_inter_preimage
      (isOpen_extChartAt_source x) isOpen_interior
    open_target := isOpen_interior
    continuousOn_toFun := (continuousOn_extChartAt (I := M.model) x).mono inter_subset_left
    continuousOn_invFun := (continuousOn_extChartAt_symm (I := M.model) x).mono interior_subset }

private lemma inChart (x : M) (b : M → E) (hb : ContMDiff M.model 𝓘(ℝ,E) ∞ b) :
    ContDiffOn ℝ ∞ (b ∘ (chart x).symm) (chart x).target := by
  have h := (contMDiff_iff.mp hb).2 x 0
  rw [extChartAt_model_space_eq_id] at h
  exact h.mono (fun _ hy => ⟨interior_subset hy,trivial⟩)

private lemma chart_diff (x : M) (hx : M.model.IsInteriorPoint x)
    (f : M → V n) (hf : Embedded M f) (a : V M.dim) :
    fderiv ℝ (f ∘ (chart x).symm) (chart x x) a = derivative M f x a := by
  have hh : range M.model ∈ 𝓝 (extChartAt M.model x x) := mem_interior_iff_mem_nhds.mp hx
  unfold derivative mfderiv
  rw [ite_eq_left (hf.1.mdifferentiable (by simp) x), fderivWithin_of_mem_nhds hh]
  unfold writtenInExtChartAt
  rw [extChartAt_model_space_eq_id]
  rfl


private def direction (t : ℝ) : ℝ ≃L[ℝ] ℝ :=
  if t = 1 then ContinuousLinearEquiv.neg ℝ else ContinuousLinearEquiv.refl ℝ ℝ

private def axes (m : ℕ) (t : ℝ) : V (m+1) ≃L[ℝ] (ℝ × V m) :=
  (Fin.consLinearEquiv ℝ (fun _ : Fin (m+1) => ℝ)).symm.toContinuousLinearEquiv.trans
    ((direction t).prodCongr (ContinuousLinearEquiv.refl ℝ (V m)))

private lemma cut (m : ℕ) (t : Time) :
    ∃ U : Set (V (m+1)), IsOpen U ∧ 0 ∈ U ∧ ∀ y ∈ U,
      (t.val + (axes m t.val y).1 ∈ Icc (0 : ℝ) 1 ↔
        ∀ i : Fin (m+1), i.val < (if t.val = 0 ∨ t.val = 1 then 1 else 0) → 0 ≤ y i) := by
  have c : Continuous (fun y : V (m+1) => y 0) := continuous_apply _
  by_cases h : t.val = 1
  · refine ⟨_, isOpen_lt c (continuous_const (y := (1 : ℝ))), by simp, ?_⟩
    intro y hy
    change y 0 < 1 at hy
    change t.val + direction t.val (y 0) ∈ Icc (0 : ℝ) 1 ↔ _
    simp only [h,direction,ite_true,or_true,mem_Icc]
    change 0 ≤ 1 + -(y 0) ∧ 1 + -(y 0) ≤ 1 ↔ _
    constructor
    · intro a i hi
      have : i = 0 := Fin.ext (by change i.val = 0; omega)
      subst i
      linarith
    · intro a
      have := a 0 (by simp)
      constructor <;> linarith
  by_cases h0 : t.val = 0
  · refine ⟨_, isOpen_lt c (continuous_const (y := (1 : ℝ))), by simp, ?_⟩
    intro y hy
    change y 0 < 1 at hy
    change t.val + direction t.val (y 0) ∈ Icc (0 : ℝ) 1 ↔ _
    simp only [direction,zero_ne_one,ite_false,h0, true_or,ite_true,mem_Icc,zero_add]
    constructor
    · intro a i hi
      have : i = 0 := Fin.ext (by change i.val = 0; omega)
      subst i
      exact a.1
    · exact fun a => ⟨a 0 (by simp),hy.le⟩
  refine ⟨_,(isOpen_Ioo (a := (0:ℝ)) (b := 1)).preimage (show Continuous (fun y : V (m+1) => t.val + y 0) from
    continuous_const.add c),?_,?_⟩
  · simpa using And.intro (lt_of_le_of_ne t.property.1 (Ne.symm h0))
      (lt_of_le_of_ne t.property.2 h)
  intro y hy
  change t.val + direction t.val (y 0) ∈ Icc (0 : ℝ) 1 ↔ _
  simp only [direction,h,h0,or_self,ite_false,Nat.not_lt_zero,false_implies,implies_true,iff_true]
  exact ⟨hy.1.le,hy.2.le⟩


private lemma plane_eq {x : M} {L : Tangent M x →ₗ[ℝ] V n} (hL : Function.Injective L)
    (w : V n) (A : V (M.dim+1) ≃L[ℝ] ℝ × V M.dim)
    (D : V (M.dim+1) →L[ℝ] Ambient n)
    (eq : ∀ y, D y = ((A y).1, L (A y).2 + (A y).1 • w)) :
    Function.Injective D ∧ plane (M := M) (x := x) L w = LinearMap.range D.toLinearMap := by
  constructor
  · intro y z h
    rw [eq,eq,Prod.mk.injEq] at h
    apply A.injective
    refine Prod.ext h.1 (hL (add_right_cancel (b := (A z).1 • w) ?_))
    rw [← h.1]; exact h.2.trans (by rw [h.1])
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro a (rfl|⟨b,rfl⟩)
    · refine ⟨A.symm (1,0),?_⟩
      change D _ = _
      simp [eq]
      exact L.map_zero
    · refine ⟨A.symm (0,b),?_⟩
      change D _ = _
      simp [eq]
  · rintro _ ⟨y,rfl⟩
    change D y ∈ _
    rw [eq]
    have h : (1,w) ∈ plane (M := M) (x := x) L w :=
      Submodule.subset_span (mem_insert _ _)
    have k : ((0 : ℝ),L (A y).2) ∈ plane (M := M) (x := x) L w :=
      Submodule.subset_span (Or.inr ⟨_,rfl⟩)
    simpa [Prod.mk_add_mk,Prod.smul_mk] using
      (plane (M := M) (x := x) L w).add_mem k
        ((plane (M := M) (x := x) L w).smul_mem (A y).1 h)



private lemma patch_aux [CompactSpace M] (x : M) (hx : M.model.IsInteriorPoint x)
    (b : M → E) (hb : ContMDiff M.model 𝓘(ℝ,E) ∞ b)
    (P : ℝ → E →L[ℝ] V n) (hP : ContDiff ℝ ∞ P)
    (hi : ∀ t, Embedded M (P t ∘ b)) (t : Time) :
    Patch (range (graph (M := M) (fun r => P r.val ∘ b))) (t.val,P t.val (b x))
      (M.dim+1) (if t.val = 0 ∨ t.val = 1 then 1 else 0)
      (plane (M := M) (x := x) (derivative M (P t.val ∘ b) x) (deriv P t.val (b x))) := by
  let F := fun p : ℝ × M => (p.1,P p.1 (b p.2))
  have he : IsEmbedding F := graph_emb (M := M) (fun s => P s ∘ b)
    ((hP.continuous.comp continuous_fst).clm_apply (hb.continuous.comp continuous_snd)) hi
  let c := chart x
  have hcx : x ∈ c.source := ⟨mem_extChartAt_source x,M.model.isInteriorPoint_iff.mp hx⟩
  let A := axes M.dim t.val
  let B := A.toHomeomorph.trans (Homeomorph.addLeft (t.val,c x))
  let C := B.toOpenPartialHomeomorph.trans ((OpenPartialHomeomorph.refl ℝ).prod c.symm)
  have hB (y) : B y = (t.val + (A y).1,c x + (A y).2) := rfl
  have h0 : B 0 = (t.val,c x) := by simp [hB]
  have hc0 : 0 ∈ C.source := by
    refine ⟨trivial,?_⟩
    change B 0 ∈ univ ×ˢ c.target
    rw [h0]
    exact ⟨trivial,c.map_source hcx⟩
  obtain ⟨T,hT,zT,hcut⟩ := cut M.dim t
  let U := C.source ∩ T
  have ho : IsOpen U := C.open_source.inter hT
  have hz : 0 ∈ U := ⟨hc0,zT⟩
  obtain ⟨O,oO,hO⟩ := he.isInducing.isOpen_iff.mp
    (C.isOpen_image_of_subset_source ho inter_subset_left)
  have hc : C 0 = (t.val,x) := by
    change ((B 0).1,c.symm (B 0).2) = _
    rw [h0]
    exact Prod.ext rfl (c.left_inv hcx)
  have memO (y) (hy : y ∈ U) : F (C y) ∈ O := by
    change C y ∈ F ⁻¹' O
    exact hO.symm ▸ mem_image_of_mem C hy
  let g := F ∘ C
  have eq0 : g 0 = (t.val,P t.val (b x)) := congrArg F hc
  have sm : ContDiff ℝ ∞ B := contDiff_const.add A.contDiff
  have smg : ContDiffOn ℝ ∞ g U :=
    sm.fst.contDiffOn.prodMk ((hP.comp sm.fst).contDiffOn.clm_apply
      ((inChart x b hb).comp sm.snd.contDiffOn (fun y hy => hy.1.2.2)))
  have dh : HasFDerivAt B A.toContinuousLinearMap 0 :=
    A.hasFDerivAt.const_add (t.val,c x)
  have dp := ((hP.differentiable (by simp) t.val).hasDerivAt.hasFDerivAt)
  have db := ((inChart x b hb).contDiffAt (c.open_target.mem_nhds (c.map_source hcx))).differentiableAt
    (by simp)
  have dp' : HasFDerivAt P (ContinuousLinearMap.toSpanSingleton ℝ (deriv P t.val)) (B 0).1 := by rw [h0]; exact dp
  have db' : HasFDerivAt (b ∘ c.symm) (fderiv ℝ (b ∘ c.symm) (c x)) (B 0).2 := by rw [h0]; exact db.hasFDerivAt
  have dg := dh.fst.prodMk ((dp'.comp 0 dh.fst).clm_apply (db'.comp 0 dh.snd))
  have deq (y) : fderiv ℝ g 0 y = ((A y).1,
      derivative M (P t.val ∘ b) x (A y).2 + (A y).1 • deriv P t.val (b x)) := by
    rw [← chart_diff x hx _ (hi t.val)]
    have du := (P t.val).hasFDerivAt.comp (c x) db.hasFDerivAt
    change fderiv ℝ _ 0 y = (_, fderiv ℝ (P t.val ∘ (b ∘ c.symm)) (c x) _ + _)
    rw [du.fderiv]
    rw [show fderiv ℝ g 0 = _ from dg.fderiv]
    change ((A y).1,P (B 0).1 (fderiv ℝ (b ∘ c.symm) (c x) (A y).2) + ((A y).1 • deriv P t.val) (b (c.symm (B 0).2))) = _
    rw [h0]
    simp only [c.left_inv hcx]; rfl
  obtain ⟨inj,ran⟩ := plane_eq (M := M) (x := x)
    (L := derivative M (P t.val ∘ b) x) ((hi t.val).2.2 x) _ A _ deq
  refine ⟨by split <;> omega,g,U,O,ho,hz,oO,by rw [← eq0]; exact memO 0 hz,eq0,smg,
    he.comp (C.isOpenEmbedding_restrict.isEmbedding.comp
      (IsEmbedding.inclusion (show U ⊆ C.source from inter_subset_left))),inj,ran,?_⟩
  ext z
  constructor
  · rintro ⟨⟨⟨s,a⟩,rfl⟩,hs⟩
    have ht : (s.val,a) ∈ F ⁻¹' O := hs
    rw [hO] at ht
    obtain ⟨y,hy,ey⟩ := ht
    refine ⟨y,⟨hy,(hcut y hy.2).mp ?_⟩,congrArg F ey⟩
    change (C y).1 ∈ Icc (0 : ℝ) 1
    rw [ey]
    exact s.property
  · rintro ⟨y,⟨hy,h⟩,rfl⟩
    exact ⟨⟨(⟨(C y).1,(hcut y hy.2).mpr h⟩,(C y).2),rfl⟩,memO y hy⟩



private lemma assemble [CompactSpace M] (bdry : M.model.boundary M = ∅)
    (o : Orientation M) (u v : M → V d) (j : ℕ)
    (b : M → E) (hb : ContMDiff M.model 𝓘(ℝ,E) ∞ b)
    (P : ℝ → E →L[ℝ] V (d+j)) (hP : ContDiff ℝ ∞ P)
    (hi : ∀ t, Embedded M (P t ∘ b))
    (hl : ∀ t : ℝ, t < 1/8 → ∀ x, P t (b x) = Fin.append (u x) (0 : V j))
    (hr : ∀ t : ℝ, 1-1/8 < t → ∀ x, P t (b x) = Fin.append (v x) (0 : V j)) :
    Nonempty (CylinderFamily M o u v j) := by
  let := ModelWithCorners.Boundaryless.of_boundary_eq_empty bdry
  let e := fun t : Time => P t.val ∘ b
  let w := fun p : Time × M => deriv P p.1.val (b p.2)
  have ct : Continuous (fun p : Time × M => p.1.val) := continuous_subtype_val.comp continuous_fst
  have ce : Continuous (Function.uncurry e) :=
    (hP.continuous.comp ct).clm_apply (hb.continuous.comp continuous_snd)
  have cg : Continuous (graph (M := M) e) := ct.prodMk ce
  have eg : IsEmbedding (graph (M := M) e) := by
    apply Continuous.isClosedEmbedding cg _ |>.isEmbedding
    rintro ⟨s,x⟩ ⟨t,y⟩ h
    obtain rfl : s = t := Subtype.ext (congrArg Prod.fst h)
    exact Prod.ext rfl ((hi s.val).2.1.injective (congrArg Prod.snd h))
  have dw (t : ℝ) (x : M) : HasDerivAt (fun r => P r (b x)) (deriv P t (b x)) t := by
    simpa using ((hP.differentiable (by simp) t).hasDerivAt.clm_apply
      (hasDerivAt_const t (b x)))
  have cont (U : Set (Time × M)) (s : ∀ p : Time × M, Tangent M p.2)
      (hs : ContinuousOn (fun p => (⟨p.2,s p⟩ : TangentBundle M.model M)) U) :
      ContinuousOn (fun p => derivative M (e p.1) p.2 (s p)) U := by
    have cb : ContinuousOn (fun p => (mfderiv M.model 𝓘(ℝ,E) b p.2 (s p) : E)) U :=
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E)).continuous.snd.comp
        (hb.continuous_tangentMap (by simp))).comp_continuousOn hs
    exact ((hP.continuous.comp ct).continuousOn.clm_apply cb).congr
      (fun p _ => post hb (P p.1.val) p.2 (s p))
  refine ⟨⟨e,ce,fun t => hi t.val,?_,?_,w,
    ((hP.continuous_deriv (by simp)).comp ct).clm_apply (hb.continuous.comp continuous_snd),
    ?_,1/8,by norm_num,?_,?_,eg.toHomeomorph,fun _ => rfl,?_⟩⟩
  · exact tangentFamily (M := M) Prod.snd continuous_snd (fun p : Time × M => derivative M (e p.1) p.2)
      (fun p => (hi p.1.val).2.2 p.2) cont
  · refine NormalBundles.family o Prod.snd continuous_snd (fun p : Time × M => derivative M (e p.1) p.2) ?_ ?_
    · intro p
      exact ((NormalBundles.ambient M).2 (d+j) (e p.1) (hi p.1.val)).2 p.2
    intro U a ha i
    exact cont _ (fun p => a p.2 i) ((ha i).continuousOn.comp continuous_snd.continuousOn
      (fun _ h => h))
  · intro p
    apply (dw p.1.val p.2).hasDerivWithinAt.congr
    · intro t ht
      rw [projIcc_of_mem _ ht]
      rfl
    · rw [projIcc_of_mem _ p.1.property]
      rfl
  · intro t ht x
    refine ⟨hl _ ht x,(dw t.val x).unique ?_⟩
    apply (hasDerivAt_const t.val (Fin.append (u x) (0 : V j))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with r h using hl r h x
  · intro t ht x
    refine ⟨hr _ ht x,(dw t.val x).unique ?_⟩
    apply (hasDerivAt_const t.val (Fin.append (v x) (0 : V j))).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with r h using hr r h x
  · exact fun p => patch_aux p.2 BoundarylessManifold.isInteriorPoint b hb P hP hi p.1



private def step (t : ℝ) : Time :=
  ⟨Real.smoothTransition (4*t-1/2),Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

private lemma early {t : ℝ} (h : t < 1/8) : (step t).val = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma late {t : ℝ} (h : 1/2 ≤ t) : (step t).val = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private def angle (t : ℝ) := Real.pi * (step t).val / 2

private lemma smoothAngle : ContDiff ℝ ∞ angle := by
  have h : ContDiff ℝ ∞ (fun t => (step t).val) :=
    Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => 4*t-1/2))
  exact (contDiff_const.mul h).div_const _

theorem exists_family : existsFamilyType := by
  intro M _ bdry o d u v hu hv lower
  obtain ⟨k,hk,he⟩ := even.1 d lower
  let j := d+k
  let w := fun x => Fin.append (v x) (0 : V k)
  have hw : Embedded M w := (padding M d v hv k).1
  let X := (V d × V d) × V j
  let b : M → X := fun x => ((u x,v x),w x)
  have hb : ContMDiff M.model 𝓘(ℝ,X) ∞ b := (hu.1.prodMk_space hv.1).prodMk_space hw.1
  let A : X →L[ℝ] V d := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let B : X →L[ℝ] V d := (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)
  let C : X →L[ℝ] V j := ContinuousLinearMap.snd ℝ _ _
  let J : V d × V j →L[ℝ] V (d+j) := NormalBundles.join.toContinuousLinearMap
  let P := fun t : ℝ => J.comp
    (Real.cos (angle t) • (A.prod (0 : X →L[ℝ] V j)) +
     Real.cos (angle (1-t)) • (B.prod (0 : X →L[ℝ] V j)) +
     (Real.sin (angle t) * Real.sin (angle (1-t))) • ((0 : X →L[ℝ] V d).prod C))
  have hp : ContDiff ℝ ∞ P := by
    have hr : ContDiff ℝ ∞ (fun t => angle (1-t)) :=
      smoothAngle.comp (contDiff_const.sub contDiff_id)
    exact contDiff_const.clm_comp (((smoothAngle.cos.smul contDiff_const).add
      (hr.cos.smul contDiff_const)).add ((smoothAngle.sin.mul hr.sin).smul contDiff_const))
  have eq (t : ℝ) (x : M) : P t (b x) = Fin.append
      (Real.cos (angle t) • u x + Real.cos (angle (1-t)) • v x)
      ((Real.sin (angle t) * Real.sin (angle (1-t))) • w x) := by
    change J _ = J (_, _)
    apply congrArg J
    simp [A,B,C,b,Prod.smul_mk,Prod.mk_add_mk]
    exact ⟨rfl,rfl⟩
  refine ⟨j,by unfold j; omega,he,assemble bdry o u v j b hb P hp ?_ ?_ ?_⟩
  · intro t
    rcases le_total t (1/2) with h|h
    · have e : P t ∘ b = rotateEmbedding u w (step t) := by
        funext x
        simp [Function.comp_apply,eq,rotateEmbedding,angle,late (show 1/2 ≤ 1-t by linarith)]
      rw [e]
      exact (rotate_derivative hu hw _).1
    · have e : P t ∘ b = rotateEmbedding v w (step (1-t)) := by
        funext x
        simp [Function.comp_apply,eq,rotateEmbedding,angle,late h]
      rw [e]
      exact (rotate_derivative hv hw _).1
  · intro t h x
    simp [eq,angle,early h,late (show 1/2 ≤ 1-t by linarith)]
  · intro t h x
    simp [eq,angle,early (show 1-t < 1/8 by linarith),late (show 1/2 ≤ t by linarith)]

end IndexGeometry.TOP08.MarkedCylinderGeometry
