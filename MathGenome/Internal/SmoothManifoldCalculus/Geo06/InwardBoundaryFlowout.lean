import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.InwardBoundaryFlowout
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.Collar

namespace Geo06.InwardBoundaryFlowout

open SmoothManifolds (ModelKind subset_maximalExtension openSubsetAtlas_isContDiffAtlas)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.TangentBundleData SmoothManifolds.VectorFieldData
  SmoothManifolds.Collars SmoothManifolds.ProductData SmoothManifolds.RegularDomainData
open Specs.Geo06.InwardBoundaryFlowout Set Filter
open scoped Topology ContDiff

universe u

private theorem firstIntegral_const {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} {B : TangentBundleStructure S}
    {X : SmoothField B} {f : M → ℝ} (hf : IsFirstIntegral X f)
    {b : ℝ} {γ : ℝ → M} (hγ : IsIntegralOn X (Ico 0 b) γ)
    {t : ℝ} (ht : t ∈ Ico 0 b) : f (γ t) = f (γ 0) := by
  have hzero (s : ℝ) (hs : s ∈ Ico 0 b) :
      HasDerivWithinAt (f ∘ γ) 0 (Ico 0 b) s := by
    obtain ⟨e, he, hp, g, D, hg, hgf, hD⟩ := hf (γ s)
    have hder := hg.comp_hasDerivWithinAt s (hγ.2 s hs e he hp)
    rw [hD] at hder
    exact hder.congr_of_eventuallyEq_of_mem (hgf.comp_tendsto (hγ.1 s hs)).symm hs
  by_cases hz : t = 0
  · rw [hz]
  have hpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
  have hsub : Icc (0 : ℝ) t ⊆ Ico 0 b := fun _ hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hder (s : ℝ) (hs : s ∈ Icc 0 t) :
      HasDerivWithinAt (f ∘ γ) 0 (Icc 0 t) s :=
    (hzero s (hsub hs)).mono hsub
  exact constant_of_derivWithin_zero (fun s hs => (hder s hs).differentiableWithinAt)
    (fun s hs => (hder s (Ico_subset_Icc_self hs)).derivWithin
      (uniqueDiffOn_Icc hpos s (Ico_subset_Icc_self hs))) t ⟨ht.1, le_rfl⟩

private theorem agreement_on_closed_interval {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (X : SmoothField B) {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    {η γ : ℝ → M} (hη : IsOneSidedIntegralCurveOn B X c η)
    (hγ : IsIntegralOn X (Icc 0 b) γ) (hinit : η 0 = γ 0)
    {t : ℝ} (htc : t ∈ Ico 0 c) (htb : t ∈ Icc 0 b) : η t = γ t := by
  let := S.topologicalManifold.hausdorff
  have hγ' : IsOneSidedIntegralCurveOn B X b γ :=
    ⟨hγ.1.mono Ico_subset_Icc_self, fun s hs e he hp =>
      (hγ.2 s (Ico_subset_Icc_self hs) e he hp).mono Ico_subset_Icc_self⟩
  have huniq := oneSided_overlap_unique S B X hc hb η γ hη hγ' hinit
  by_cases ht : b < c
  · rw [min_eq_right ht.le] at huniq
    have hsub : Icc (0 : ℝ) b ⊆ Ico 0 c := fun _ hs => ⟨hs.1, hs.2.trans_lt ht⟩
    exact huniq.of_subset_closure (hη.1.mono hsub) hγ.1 Ico_subset_Icc_self
      (by rw [closure_Ico hb.ne]) htb
  · rw [min_eq_left (le_of_not_gt ht)] at huniq
    exact huniq htc

private theorem resolve_flowout_local_inverses {n : ℕ} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold (n + 1) .halfSpace M)
    (B : TangentBundleStructure S) (X : SmoothField B) (hin : IsStrictlyInward X)
    (W : Set (intrinsicBoundary S × ℝ)) (F : W → M)
    (ho : IsRelativelyOpen W) (hz : ∀ q : intrinsicBoundary S, (q, 0) ∈ W)
    (hsegments : ∀ x ∈ W, ∃ c : ℝ, 0 < c ∧ x.2 < c ∧
      ∀ t ∈ Ico 0 c, (x.1,t) ∈ W)
    (hcurves : ∀ q c, 0 < c → (∀ t ∈ Ico 0 c, (q,t) ∈ W) →
      IsOneSidedIntegralCurveOn B X c (boundaryFlowoutCurve W F q) ∧
        boundaryFlowoutCurve W F q 0 = q.val) :
    ∀ q : intrinsicBoundary S, ∃ p : OpenPartialHomeomorph W M,
      (⟨(q, 0), hz q⟩ : W) ∈ p.source ∧ EqOn p F p.source ∧
      ∀ (d e : ModelChart (n + 1) .halfSpace M),
        d ∈ S.smoothStructure.val → e ∈ S.smoothStructure.val →
        ∀ y ∈ p.target, y ∈ d.source → (p.symm y).val.1.val ∈ e.source →
          LocalCoordinateExtension (⊤ : ℕ∞) (fun z : M => (d z).val)
            (fun z => coordinates e (p.symm z).val) y := by
  intro q
  obtain ⟨e, he, hqe⟩ := S.smoothStructure.property.1.1 q.val
  obtain ⟨b, O, γ, p, hb, _, _, _, hγ, hpzero, hpsource, hpformula,
    hptarget, hpinitsource, hpinv⟩ :=
    exists_local_boundary_flow_chart S B X q e he hqe (hin q e he hqe)
  let x₀ : W := ⟨(q, 0), hz q⟩
  have hp₀ : nonnegativeDomainMap W ho.1 x₀ ∈ p.source := hpzero
  obtain ⟨pW, hpWzero, hpWsource, hpWformula, hpWtarget, hpWsymm⟩ :=
    pullback_boundary_time_chart W ho.1 ho.2 x₀ p hp₀
  have hpF := boundary_flowout_chart_agreement S B X W ho.1 F hsegments hcurves
    O b hb γ (fun r hr => (hγ r hr).2) (fun r hr => (hγ r hr).1)
    p (fun _ hx => hpsource hx) hpformula
  refine ⟨pW, hpWzero, fun x hx => (hpWformula x).trans (hpF x ((hpWsource x).mp hx)), ?_⟩
  intro d f hd hf y hy hyd hyf
  have hylocal := pullback_boundary_time_chart_inverse_smooth e W ho.1 p pW hpWsymm
    (fun z => (e z).val) y hy (hpinv y (hpWtarget hy))
  have hyinit : (pW.symm y).val.1.val ∈ e.source := by
    change (nonnegativeDomainMap W ho.1 (pW.symm y)).1.val ∈ e.source
    rw [hpWsymm y hy]
    exact hpinitsource y (hpWtarget hy)
  exact boundaryFlowout_inverse_changeCharts S pW Subtype.val y hy
    continuousAt_subtype_val e e f d he he hf hd hyinit hyf
    (hptarget (hpWtarget hy)) hyd hylocal

private theorem shrink_flowout {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold n a M)
    (W : Set (intrinsicBoundary S × ℝ)) (F : W → M)
    (hz : ∀ q : intrinsicBoundary S, (q, 0) ∈ W) (hF : Continuous F)
    (hzero : ∀ q, F ⟨(q, 0), hz q⟩ = q.val)
    (hlocal : ∀ q : intrinsicBoundary S, ∃ p : OpenPartialHomeomorph W M,
      (⟨(q, 0), hz q⟩ : W) ∈ p.source ∧ EqOn p F p.source ∧
      ∀ (d e : ModelChart n a M),
        d ∈ S.smoothStructure.val → e ∈ S.smoothStructure.val →
        ∀ y ∈ p.target, y ∈ d.source → (p.symm y).val.1.val ∈ e.source →
          LocalCoordinateExtension (⊤ : ℕ∞) (fun z : M => (d z).val)
            (fun z => coordinates e (p.symm z).val) y) :
    HasDiffeomorphicRestriction W F := by
  classical
  choose p hp hpF hpSmooth using hlocal
  have hlocalInj : ∀ z ∈ zeroTimeSection W, ∃ V : Set W, IsOpen V ∧ z ∈ V ∧ InjOn F V := by
    intro z hzTime
    let q := z.val.1
    have hq : z = ⟨(q, 0), hz q⟩ := Subtype.ext (Prod.ext rfl hzTime)
    refine ⟨(p q).source, (p q).open_source, hq ▸ hp q, ?_⟩
    intro x hx y hy hxy
    exact (p q).injOn hx hy ((hpF q hx).trans (hxy.trans (hpF q hy).symm))
  obtain ⟨J, hJ, hJzero, hJinj⟩ := exists_injective_boundary_flowout S W hz F hF hzero hlocalInj
  let A : Set W := (⋃ q, (p q).source) ∩ J
  have hA : IsOpen A := (isOpen_iUnion fun q => (p q).open_source).inter hJ
  have hA0 (q : intrinsicBoundary S) : (⟨(q, 0), hz q⟩ : W) ∈ A :=
    ⟨mem_iUnion.mpr ⟨q, hp q⟩, hJzero rfl⟩
  let G : A → M := F ∘ Subtype.val
  have hG : Continuous G := hF.comp continuous_subtype_val
  have hGopen : IsOpenMap G :=
    isOpenMap_of_open_realization_locally_partialHomeomorph F Subtype.val
      hA.isOpenEmbedding_subtypeVal.isOpenMap fun x => by
        obtain ⟨q, hq⟩ := mem_iUnion.mp x.property.1
        exact ⟨p q, hq, hpF q⟩
  have hGinj : Function.Injective G := fun x y hxy =>
    Subtype.ext (hJinj x.property.2 y.property.2 hxy)
  let V := range G
  let H : A ≃ₜ V := (Equiv.ofInjective G hGinj).toHomeomorphOfContinuousOpen
    (hG.subtype_mk _) (hGopen.subtype_mk _)
  refine ⟨A, V, hA, hGopen.isOpen_range, fun q _ => hA0 q, ?_, H, fun _ => rfl, ?_⟩
  · intro y hy
    let q : intrinsicBoundary S := ⟨y, hy⟩
    exact ⟨⟨⟨(q, 0), hz q⟩, hA0 q⟩, hzero q⟩
  · intro d e hd he y hyd hye
    let x := H.symm y
    obtain ⟨q, hx⟩ := mem_iUnion.mp x.property.1
    have hpy : p q x.val = y.val :=
      (hpF q hx).trans (congrArg Subtype.val (H.apply_symm_apply y))
    have hyt : y.val ∈ (p q).target := hpy ▸ (p q).map_source hx
    have hsymm : (p q).symm y.val = x.val := by rw [← hpy, (p q).left_inv hx]
    exact homeomorph_inverse_localCoordinateExtension_of_local_realization H Subtype.val
      continuous_subtype_val (p q) (fun _ hz => (hpF q hz).symm) y hx
      (fun z => (d z).val) (fun z : W => coordinates e z.val)
      (hpSmooth q d e hd he y.val hyt hyd (by rwa [hsymm]))

private theorem empty_boundary_flowout {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold n a M) (B : TangentBundleStructure S)
    (X : SmoothField B) (h : intrinsicBoundary S = ∅) :
    ∃ (W : Set (intrinsicBoundary S × ℝ)) (F : W → M),
      IsFlowout X W F ∧ HasDiffeomorphicRestriction W F := by
  have : IsEmpty (intrinsicBoundary S) := ⟨fun q => by simpa [h] using q.property⟩
  let W : Set (intrinsicBoundary S × ℝ) := ∅
  have : IsEmpty W := ⟨fun x => x.property⟩
  let F : W → M := isEmptyElim
  refine ⟨W, F, ?_, ?_⟩
  · exact ⟨⟨empty_subset _, by simp [W]⟩, isEmptyElim, isEmptyElim, continuous_of_discreteTopology,
      fun _ _ _ _ x => isEmptyElim x, isEmptyElim, isEmptyElim, isEmptyElim,
      fun _ _ x => isEmptyElim x⟩
  · refine ⟨∅, ∅, isOpen_empty, isOpen_empty, isEmptyElim, by rw [h], ?_⟩
    have : IsEmpty (↥(∅ : Set W)) := ⟨fun x => x.property⟩
    have : IsEmpty (↥(∅ : Set M)) := ⟨fun y => y.property⟩
    let H : (↥(∅ : Set W)) ≃ₜ (↥(∅ : Set M)) :=
      { toEquiv := Equiv.equivOfIsEmpty _ _
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    exact ⟨H, isEmptyElim, fun _ _ _ _ y => isEmptyElim y⟩

private theorem positive_halfSpace_flowout {n : ℕ} {M : Type u}
    [TopologicalSpace M] (S : SmoothManifold (n + 1) .halfSpace M)
    (B : TangentBundleStructure S) (X : SmoothField B) (hin : IsStrictlyInward X) :
    ∃ (W : Set (intrinsicBoundary S × ℝ)) (F : W → M),
      IsFlowout X W F ∧ HasDiffeomorphicRestriction W F := by
  classical
  obtain ⟨W, F, hnonneg, hopen, hz, _, hF, hzero, hsmooth, hcurves, hsegments⟩ :=
    exists_boundary_flowout S B X hin
  have ho : IsRelativelyOpen W := ⟨hnonneg, hopen⟩
  refine ⟨W, F, ?_, shrink_flowout S W F hz hF (fun q => hzero q (hz q))
    (resolve_flowout_local_inverses S B X hin W F ho hz hsegments hcurves)⟩
  have heval (x : W) : boundaryFlowoutCurve W F x.val.1 x.val.2 = F x := by
    simp only [boundaryFlowoutCurve, dite_eq_left x.property]
  refine ⟨ho, hz, hzero, hF, hsmooth, fun x => hsegments x.val x.property, ?_, ?_, ?_⟩
  · intro q b hb hseg
    obtain ⟨hγ, hγ0⟩ := hcurves q b hb hseg
    exact ⟨boundaryFlowoutCurve W F q, hγ, hγ0, fun t _ h => heval ⟨(q, t), h⟩⟩
  · intro x b γ hb ht hγ hγ0
    obtain ⟨c, hc, htc, hseg⟩ := hsegments x.val x.property
    obtain ⟨hη, hη0⟩ := hcurves x.val.1 c hc hseg
    rw [← heval x]
    exact agreement_on_closed_interval S B X hc hb hη hγ (hη0.trans hγ0.symm) ⟨ht.1, htc⟩ ht
  · intro f hf x
    obtain ⟨b, hb, ht, hseg⟩ := hsegments x.val x.property
    obtain ⟨hγ, hγ0⟩ := hcurves x.val.1 b hb hseg
    rw [← heval x, ← hγ0]
    exact firstIntegral_const hf hγ ⟨(hnonneg x.property).2, ht⟩

theorem inward_flowout : inward_flowoutType.{u} := by
  intro n a M _ S B X hin
  cases n with
  | zero => exact empty_boundary_flowout S B X (Geo06.IntrinsicBoundary.intrinsicBoundary_zero S)
  | succ n =>
    cases a with
    | euclidean =>
      exact empty_boundary_flowout S B X (Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean S)
    | halfSpace => exact positive_halfSpace_flowout S B X hin

theorem inward_flowout_on_open : inward_flowout_on_openType.{u} := by
  intro n a M _ S U hU R hR hboundary B X hin
  have hmem (p : U) : p ∈ intrinsicBoundary R ↔ p.val ∈ intrinsicBoundary S := by
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p.val
    let d := e.subtypeRestr (s := ⟨U, hU⟩) ⟨p⟩
    have hd : d ∈ R.smoothStructure.val := by
      rw [hR]
      exact subset_maximalExtension
        (openSubsetAtlas_isContDiffAtlas _ _ S.smoothStructure.property.1 U hU)
        ⟨⟨p⟩, e, he, rfl⟩
    have hp' : p ∈ d.source := by simpa [d] using hp
    exact (SmoothManifolds.intrinsicBoundary_iff_chart R d hd p hp').trans
      (SmoothManifolds.intrinsicBoundary_iff_chart S e he p.val hp).symm
  let E : intrinsicBoundary R ≃ₜ intrinsicBoundary S :=
    { toFun := fun q => ⟨q.val.val, (hmem q.val).mp q.property⟩
      invFun := fun q => ⟨⟨q.val, hboundary q.property⟩, (hmem _).mpr q.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact ⟨E, fun _ => rfl, hU.isOpenEmbedding_subtypeVal.isOpenMap, inward_flowout R B X hin⟩

theorem parameter_flowout_on_open : parameter_flowout_on_openType.{u} := by
  intro n a M _ S C P hP U hU R hR hboundary B X hin hparameter
  obtain ⟨E, hE, hOpen, W, F, hF, hDiffeo⟩ := inward_flowout_on_open
    P U hU R hR hboundary B X hin
  refine ⟨E, hE, hOpen, W, F, hF, hDiffeo, ?_⟩
  let f : U → ℝ := fun p => p.val.2
  have hfirst : IsFirstIntegral X f := by
    have hline : IsContDiffAtlas (⊤ : ℕ∞) ({realChart} : Set (ModelChart 1 .euclidean ℝ)) := by
      refine ⟨fun p => ⟨realChart, mem_singleton _, mem_univ p⟩, ?_⟩
      intro c hc d hd
      rcases mem_singleton_iff.mp hc with rfl
      rcases mem_singleton_iff.mp hd with rfl
      apply SmoothManifolds.contDiffCompatible_of_germs <;>
        exact fun p _ _ => SmoothManifolds.LocalCoordinateExtension.self _ (fun y => (realChart y).val) p
    have hproduct := SmoothManifolds.productAtlas_isContDiffAtlas C (⊤ : ℕ∞)
      _ _ S.smoothStructure.property.1 hline
    intro p
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p.val.1
    let c := productChart C e realChart
    let d := c.subtypeRestr (s := ⟨U, hU⟩) ⟨p⟩
    have hc : c ∈ P.smoothStructure.val := by
      rw [hP]
      exact subset_maximalExtension hproduct ⟨e, he, realChart, mem_singleton _, rfl⟩
    have hd : d ∈ R.smoothStructure.val := by
      rw [hR]
      exact subset_maximalExtension
        (openSubsetAtlas_isContDiffAtlas _ _ P.smoothStructure.property.1 U hU)
        ⟨⟨p⟩, c, hc, rfl⟩
    have hpd : p ∈ d.source := by
      have hpc : p.val ∈ c.source := by
        change p.val ∈ (productChart C e realChart).source
        rw [SmoothManifolds.productChart_source]
        exact ⟨hp, mem_univ _⟩
      simpa [d] using hpc
    let D : Euclidean (n + 1) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
        ((ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean 1)).comp
          C.linearEquiv.symm.toContinuousLinearMap)
    refine ⟨d, hd, hpd, D, D, D.hasFDerivAt, Eventually.of_forall ?_, ?_⟩
    · intro y
      change (C.linearEquiv.symm (C.linearEquiv ((e y.val.1).val, (realChart y.val.2).val))).2 0 =
        y.val.2
      rw [C.linearEquiv.symm_apply_apply]
      rfl
    · change (C.linearEquiv.symm (B.fiberCoordinates.equiv d hd p hpd (X.val p))).2 0 = 0
      rw [hparameter p e he hd hpd]
      rfl
  intro x
  rw [hE]
  exact hF.preserves f hfirst x

end Geo06.InwardBoundaryFlowout
