import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D01_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.CapPairing
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SideReduction
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C01_05
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.CapPairing
noncomputable section
open P102.U4 Filter MeasureTheory Set
open scoped ContDiff Topology RealInnerProductSpace
namespace FourVolumes.EQ01.D01_07
open Spatial.Spec hiding Space MultiIndex multiPartial
open Symbols.Spec SideReduction.Spec
open private chartBound from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SobolevPatch
open private shearAnalytic shearZero from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SideReduction
open private unitScale from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C01_05

variable {n N m : ℕ} {U : Domain (n+1)} {p : Space (n+1)}
  {A : System (n+1) N m}

private theorem capZero (pair : CapPairing.Spec.statement) (hm : 0 < m)
    (hp : p ∈ U) (hU : IsCompact (closure (U : Set (Space (n+1)))))
    (hA : analyticSystem A U) (R : Space (n+1) ≃ₗᵢ[ℝ] Space (n+1))
    (hn : Noncharacteristic A p (PhaseChart.Spec.pull R 0 (coordinateVector _ 0)))
    (C : ℝ) (v : SectionW U N m) (hs : solves A v)
    (hz : ∀ i, ∀ᵐ x ∂domainMeasure U, R (x-p) 0 < -C * radiusSq (R (x-p)) →
      sobolevUnderlying (v i) x = 0) :
    ∃ D : Domain (n+1), p ∈ D ∧ D ≤ U ∧
      ∀ᵐ x ∂domainMeasure D, ∀ i, sobolevUnderlying (v i) x = 0 := by
  let κ := fun x => shear (C+1) (R (x-p))
  let g := fun y => p + R.symm (shear (-(C+1)) y)
  obtain ⟨V,B,w,h0,hV,h,h',hB,hN,_,hw,he⟩ :=
    SideReduction.cap p hp R C A v hU hA hn hs hz
  obtain ⟨S,hS,_,hZ⟩ := pair hm 0 B V h0 (fun a j k => hB a j k _ h0) hN w hw (by
    filter_upwards [ae_all_iff.mpr fun i => (he i).2] with y hy
    intro ht i
    apply hy i
    simpa [radiusSq] using ht)
  obtain ⟨T,hTS,hT,ht⟩ := mem_nhds_iff.mp hS
  have z : ∀ᵐ y ∂domainMeasure V, y ∈ T → ∀ i, sobolevUnderlying (v i) (g y) = 0 := by
    have z' := (ae_restrict_iff' hT.measurableSet).mp
      (hZ.filter_mono (ae_mono (Measure.restrict_mono hTS le_rfl)))
    filter_upwards [z',ae_all_iff.mpr fun i => (he i).1] with y hy ey
    exact fun hyt i => (ey i).symm.trans (hy hyt i)
  have hk (x) : AnalyticAt ℝ κ x :=
    (shearAnalytic _ _).comp ((R.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp
      (analyticAt_id.fun_sub analyticAt_const))
  have hg (y) : AnalyticAt ℝ g y :=
    analyticAt_const.fun_add ((R.symm.toContinuousLinearEquiv.toContinuousLinearMap.analyticAt _).comp
      (shearAnalytic _ _))
  have ck : Continuous κ := continuous_iff_continuousAt.mpr fun x => (hk x).continuousAt
  have gv : MapsTo g V U := by rw [hV]; exact fun _ hy => hy
  have ku : MapsTo κ U V := by
    rw [hV]
    exact fun x hx => show g (κ x) ∈ U from by rw [show g (κ x) = x from h x]; exact hx
  have hv : IsCompact (closure (V : Set (Space (n+1)))) := by
    apply (hU.image ck).closure_of_subset
    exact fun y hy => ⟨g y, subset_closure (gv hy), h' y⟩
  obtain ⟨L,hL⟩ := chartBound hU (fun x _ => (hk x).contDiffAt)
  obtain ⟨K,hK⟩ := chartBound hv (fun y _ => (hg y).contDiffAt)
  let G : BiLipschitzChart V U L K := ⟨κ,g,ku,gv,fun x _ => h x,fun y _ => h' y,hL,hK⟩
  let D : Domain (n+1) := U ⊓ ⟨κ ⁻¹' T,hT.preimage ck⟩
  have sub : D ≤ U := inf_le_left
  refine ⟨D,⟨hp,show κ p ∈ T by simpa [κ,shearZero] using ht⟩,sub,?_⟩
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet,
    (G.ae_comp z).filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))] with x hx ex
  have eq : g (κ x) = x := h x
  exact eq ▸ (show ∀ i, sobolevUnderlying (v i) (g (κ x)) = 0 from ex hx.2)

private theorem rigid (f : Space (n+1) → ℝ) (hf : ContDiffAt ℝ 2 f p)
    (h0 : f p = 0) (hne : gradient f p ≠ 0)
    (hn : Noncharacteristic A p (gradient f p)) :
    ∃ (R : Space (n+1) ≃ₗᵢ[ℝ] Space (n+1)) (C : ℝ),
      Noncharacteristic A p (PhaseChart.Spec.pull R 0 (coordinateVector _ 0)) ∧
      ∀ᶠ x in 𝓝 p, R (x-p) 0 < -C * radiusSq (R (x-p)) → f x < 0 := by
  let a := gradient f p
  let c := ‖a‖
  have hc : 0 < c := norm_pos_iff.mpr hne
  let e := coordinateVector (n+1) 0
  have he : ‖a‖ = ‖c • e‖ := by simp [norm_smul,e,coordinateVector,c]
  obtain ⟨R,hR⟩ : ∃ R : Space (n+1) ≃ₗᵢ[ℝ] Space (n+1), R a = c • e :=
    ⟨_,Submodule.reflection_sub he⟩
  have hd (v : Space (n+1)) : fderiv ℝ f p v = c * R v 0 := by
    have hv : ∑ j, v j • coordinateVector (n+1) j = v := by
      simpa only [EuclideanSpace.basisFun_repr,coordinateVector] using
        (EuclideanSpace.basisFun (Fin (n+1)) ℝ).sum_repr v
    calc
      _ = ⟪a,v⟫ := by
        conv => lhs; rw [← hv,map_sum]
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,Real.inner_apply,mul_comm]
      _ = _ := by
        rw [← R.inner_map_map a v,hR,real_inner_smul_left]
        simp [e,coordinateVector,EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]
  obtain ⟨C,hC⟩ := SideReduction.sideBound p f R c hc hf h0 hd
  refine ⟨R,C,?_,hC⟩
  have eq : gradient f p = c • PhaseChart.Spec.pull R 0 (coordinateVector _ 0) := by
    apply PiLp.ext
    intro j
    change fderiv ℝ f p (coordinateVector _ j) = _
    rw [hd]
    simp [PhaseChart.Spec.pull,R.hasFDerivAt.fderiv,coordinateVector]
  rw [eq,Noncharacteristic,C01_05.homogeneousSymbol,unitScale _ (by simp [hc.ne'])] at hn
  exact hn

open P102.Sobolev.Extension in
private theorem oneSide (pair : CapPairing.Spec.statement) (hm : 0 < m)
    (hp : p ∈ U) (hU : IsCompact (closure (U : Set (Space (n+1)))))
    (hA : analyticSystem A U) (f : Space (n+1) → ℝ) (hf : ContDiffAt ℝ 2 f p)
    (h0 : f p = 0) (hne : gradient f p ≠ 0)
    (hn : Noncharacteristic A p (gradient f p))
    (u v : SectionW U N m) (hs : solves A v) (s : Set (Space (n+1)))
    (hside : ∀ x ∈ s, 0 ≤ f x)
    (he : ∀ i, sobolevUnderlying (v i) =ᵐ[domainMeasure U] s.indicator (sobolevUnderlying (u i))) :
    ∃ D : Domain (n+1), p ∈ D ∧ D ≤ U ∧
      ∀ᵐ x ∂domainMeasure D, x ∈ s → ∀ i, sobolevUnderlying (u i) x = 0 := by
  obtain ⟨R,C,hN,hC⟩ := rigid f hf h0 hne hn
  obtain ⟨T,hT,ho,ht⟩ := mem_nhds_iff.mp hC
  let B : Domain (n+1) := U ⊓ ⟨T,ho⟩
  have sub : B ≤ U := inf_le_left
  have hb : p ∈ B := ⟨hp,ht⟩
  have hc := hU.closure_of_subset (show (B : Set (Space (n+1))) ⊆ closure (U : Set _) from
    fun _ hx => subset_closure (sub hx))
  let w : SectionW B N m := fun i => P102.Sobolev.Extension.sobolevRestrict sub m 2 (v i)
  have jet (i) (α) : sobolevDerivative (w i) α =ᵐ[domainMeasure B] sobolevDerivative (v i) α :=
    sobolevRestrict_derivative_ae sub m 2 (v i) α
  have hw : solves A w := by
    unfold solves at *
    filter_upwards [hs.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl)),
      ae_all_iff.mpr fun i => ae_all_iff.mpr (jet i)] with x hx ex
    simpa only [ex] using hx
  have e (i) : sobolevUnderlying (w i) =ᵐ[domainMeasure B] s.indicator (sobolevUnderlying (u i)) :=
    (jet i (zeroSobolevIndex _ m)).trans ((he i).filter_mono
      (ae_mono (Measure.restrict_mono sub le_rfl)))
  obtain ⟨D,hpD,hD,hz⟩ := capZero pair hm hb hc (fun a j k x hx => hA a j k x (sub hx))
    R hN C w hw (by
      intro i
      filter_upwards [e i,ae_restrict_mem B.isOpen.measurableSet] with x hx hxB
      intro hlt
      have hneg : f x < 0 := hT hxB.2 hlt
      exact hx.trans (indicator_of_notMem (fun h => hneg.not_ge (hside x h)) _))
  refine ⟨D,hpD,hD.trans sub,?_⟩
  filter_upwards [hz,(ae_all_iff.mpr e).filter_mono
    (ae_mono (Measure.restrict_mono hD le_rfl))] with x hx ex
  intro h i
  exact (indicator_of_mem h _).symm.trans ((ex i).symm.trans (hx i))

theorem solve_conditional (pair : CapPairing.Spec.statement) : Spec.statement := by
  intro n N m hm U L O p hp φ Y ht hL hU hside T hT A hA hn u hu htrace
  have hf : ContDiffAt ℝ 2 φ.val p :=
    (φ.property.contDiffAt (U.isOpen.mem_nhds hp)).of_le (by simp)
  obtain ⟨_,extend⟩ := SideReduction.ordinaryExtension φ Y ht hL hU hside T hT A u hu htrace
  obtain ⟨v,hv,ev⟩ := extend {x | 0 < φ.val x} (by simp)
  obtain ⟨w,hw,ew⟩ := extend {x | φ.val x ≤ 0} (by simp)
  obtain ⟨D,hpD,hD,hz⟩ := oneSide pair hm hp hU.1 hA φ.val hf hn.1.1 hn.1.2.2 hn.2 u v hv
    {x | 0 < φ.val x} (fun _ hx => le_of_lt hx) (fun i => ev i (zeroSobolevIndex _ m))
  have neg : gradient (-φ.val) p = (-1 : ℝ) • gradient φ.val p := by
    apply PiLp.ext
    intro j
    change fderiv ℝ (-φ.val) p (coordinateVector _ j) = -1 * fderiv ℝ φ.val p (coordinateVector _ j)
    simp [fderiv_neg]
  have ne : gradient (-φ.val) p ≠ 0 := by rw [neg]; simp [hn.1.2.2]
  have nn : Noncharacteristic A p (gradient (-φ.val) p) := by
    rw [neg,Noncharacteristic,C01_05.homogeneousSymbol,unitScale _ (by simp)]
    exact hn.2
  obtain ⟨E,hpE,hE,htz⟩ := oneSide pair hm hp hU.1 hA (-φ.val) hf.neg
    (by simp [hn.1.1]) ne nn u w hw {x | φ.val x ≤ 0}
    (fun x hx => neg_nonneg.mpr hx) (fun i => ew i (zeroSobolevIndex _ m))
  refine ⟨↑(D ⊓ E), (D ⊓ E).isOpen, ⟨hpD,hpE⟩, fun _ hx => hD hx.1, ?_⟩
  filter_upwards [hz.filter_mono (ae_mono (Measure.restrict_mono
      (show D ⊓ E ≤ D from inf_le_left) le_rfl)),
    htz.filter_mono (ae_mono (Measure.restrict_mono
      (show D ⊓ E ≤ E from inf_le_right) le_rfl))] with x hx hy
  exact (lt_or_ge 0 (φ.val x)).elim hx hy

end FourVolumes.EQ01.D01_07

theorem _root_.«FourVolumes».«EQ01».«D01_07».«solve» : _root_.«FourVolumes».«EQ01».«D01_07».«Spec».«statement» :=
  @_root_.«FourVolumes».«EQ01».«D01_07».«solve_conditional» (@_root_.«FourVolumes».«EQ01».«CapPairing».«solve»)
