import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ActionChartComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.RCLike
noncomputable section
open scoped Manifold Topology ContDiff
open MeasureTheory Filter Set
namespace IndexGeometry.GEO12.ChartComparison
open Geometry RicciFlow ReducedLength
variable {M : Manifold}
set_option maxHeartbeats 1000000

private theorem joinReal {u v w : ℝ} {f : ℝ → ℝ}
    (hu : u ≤ v) (hv : v ≤ w)
    (h : AbsolutelyContinuousOnInterval f u v) (k : AbsolutelyContinuousOnInterval f v w) :
    AbsolutelyContinuousOnInterval f u w := by
  have hi := h.intervalIntegrable_deriv.trans k.intervalIntegrable_deriv
  have hc : AbsolutelyContinuousOnInterval (fun _ => f v) u w :=
    contDiffOn_const.absolutelyContinuousOnInterval
  apply ((hi.absolutelyContinuousOnInterval_intervalIntegral
    (show v ∈ uIcc u w by rw [uIcc_of_le (hu.trans hv)]; exact ⟨hu,hv⟩)).add hc).congr
  intro s hs
  rw [uIcc_of_le (hu.trans hv)] at hs
  change (∫ t in v..s, deriv f t) + f v = f s
  apply eq_sub_iff_add_eq.mp
  rcases le_total s v with e|e
  · exact (h.mono (by rw [uIcc_of_le e, uIcc_of_le hu]
                      exact Icc_subset_Icc hs.1 le_rfl)).symm.integral_deriv_eq_sub
  · exact (k.mono (by rw [uIcc_of_le e, uIcc_of_le hv]
                      exact Icc_subset_Icc le_rfl hs.2)).integral_deriv_eq_sub

private theorem joinModel {u v w : ℝ} {z : ℝ → Model M}
    (hu : u ≤ v) (hv : v ≤ w)
    (h₁ : AbsolutelyContinuousOnInterval z u v) (h₂ : AbsolutelyContinuousOnInterval z v w) :
    AbsolutelyContinuousOnInterval z u w := by
  have h (i : Fin M.dim) : AbsolutelyContinuousOnInterval (fun s => z s i) u w := by
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin M.dim => ℝ) i).lipschitzWith
    exact joinReal hu hv (hp.comp_absolutelyContinuousOnInterval h₁)
      (hp.comp_absolutelyContinuousOnInterval h₂)
  let f := fun i => (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin M.dim => ℝ) i)
    ∘ (fun s => z s i)
  have hf (i) : AbsolutelyContinuousOnInterval (f i) u w :=
    (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin M.dim => ℝ) i).lipschitzWith.comp_absolutelyContinuousOnInterval (h i)
  have H (S : Finset (Fin M.dim)) : AbsolutelyContinuousOnInterval (∑ i ∈ S, f i) u w := by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact contDiffOn_const.absolutelyContinuousOnInterval
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact (hf i).add ih
  apply (H Finset.univ).congr
  intro s _
  funext j
  simp [Finset.sum_apply,f,Pi.single_apply]

private theorem joinCurve {u v w : ℝ} {f : ℝ → M}
    (hu : u ≤ v) (hv : v ≤ w)
    (h : CurveAC f (Icc u v)) (k : CurveAC f (Icc v w)) :
    CurveAC f (Icc u w) := by
  constructor
  · rw [← Icc_union_Icc_eq_Icc hu hv]
    exact h.1.union_of_isClosed k.1 isClosed_Icc isClosed_Icc
  intro a i j
  wlog hij : i ≤ j generalizing i j
  · rw [uIcc_comm]
    exact fun hs hm => (this j i (le_of_not_ge hij) hs hm).symm
  rw [uIcc_of_le hij]
  intro hs hm
  have hi := (hs (left_mem_Icc.mpr hij)).1
  have hj := (hs (right_mem_Icc.mpr hij)).2
  rcases le_total j v with e|e
  · exact h.2 a i j (by rw [uIcc_of_le hij]; exact Icc_subset_Icc hi e) (by rwa [uIcc_of_le hij])
  rcases le_total v i with d|d
  · exact k.2 a i j (by rw [uIcc_of_le hij]; exact Icc_subset_Icc d hj) (by rwa [uIcc_of_le hij])
  apply joinModel (M := M) d e
  · apply h.2
    · rw [uIcc_of_le d]; exact Icc_subset_Icc hi le_rfl
    · rw [uIcc_of_le d]; exact hm.mono_left (Icc_subset_Icc le_rfl e)
  · apply k.2
    · rw [uIcc_of_le e]; exact Icc_subset_Icc le_rfl hj
    · rw [uIcc_of_le e]; exact hm.mono_left (Icc_subset_Icc d le_rfl)

private theorem transfer {I J : Set ℝ} {c f : ℝ → M}
    (hc : CurveAC c I) (hs : J ⊆ I) (he : EqOn f c J) : CurveAC f J := by
  refine ⟨(hc.1.mono hs).congr he, ?_⟩
  intro a u v h hm
  apply (hc.2 a u v (h.trans hs) ?_).congr
  · exact fun s e => congrArg _ (he (h e)).symm
  · intro s e
    rw [← he (h e)]
    exact hm e

private theorem liftAC {l r : ℝ} (hl : l ≤ r) (a : M) {O : Set (Model M)}
    (ho : IsOpen O) (ht : O ⊆ (extChartAt M.model a).target)
    {d : ℝ → Model M} (hd : AbsolutelyContinuousOnInterval d l r)
    (hm : MapsTo d (Icc l r) O) :
    CurveAC ((extChartAt M.model a).symm ∘ d) (Icc l r) := by
  let e := extChartAt M.model a
  refine ⟨(continuousOn_extChartAt_symm a).comp
    (by simpa [uIcc_of_le hl] using hd.continuousOn) (hm.mono_right ht), ?_⟩
  intro b u v hs hb
  let E := extChartAt M.model b
  let A := O ∩ e.symm ⁻¹' E.source
  have ha : IsOpen A :=
    ((continuousOn_extChartAt_symm a).mono ht).isOpen_inter_preimage ho (isOpen_extChartAt_source b)
  have hf : ContDiffOn ℝ 1 (E ∘ e.symm) A := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact contMDiffOn_extChartAt.comp ((contMDiffOn_extChartAt_symm a).mono
      (inter_subset_left.trans ht)) (fun y h => by simpa [E] using h.2)
  have hd' := hd.mono (show uIcc u v ⊆ uIcc l r by rwa [uIcc_of_le hl])
  have hk : LocallyLipschitzOn (d '' uIcc u v) (E ∘ e.symm) := by
    rintro _ ⟨s,h,rfl⟩
    obtain ⟨K,V,hV,hK⟩ := (hf.contDiffAt (ha.mem_nhds
      (show d s ∈ A from ⟨hm (hs h), hb h⟩))).exists_lipschitzOnWith
    exact ⟨K,V,mem_nhdsWithin_of_mem_nhds hV,hK⟩
  obtain ⟨K,hK⟩ := hk.exists_lipschitzOnWith_of_compact (isCompact_uIcc.image_of_continuousOn hd'.continuousOn)
  exact hK.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hd'

private theorem sameSpeed {I : Set ℝ} {f c : ℝ → M} {s : ℝ}
    (h : f =ᶠ[𝓝 s] c) (k : RiemannianMetric M) : speedSq k f I s = speedSq k c I s := by
  unfold speedSq velocity
  rw [(h.filter_mono (nhdsWithin_le_nhds (s := I))).mfderivWithin_eq h.eq_of_nhds]
  have aux (x y : M) (e : x = y) (v : Tangent M y) :
      k.g x (tangentSpaceCast M.model y x v) (tangentSpaceCast M.model y x v) = k.g y v v := by
    subst x
    rfl
  exact aux _ _ h.eq_of_nhds _

private theorem speedFormula (hv : VelocityLaw M) (hq : QuadLaw M)
    {I : Set ℝ} {l r : ℝ} (hs : Icc l r ⊆ I) {f : ℝ → M} (hc : ContinuousOn f I)
    {a : M} (hm : MapsTo f (Icc l r) (extChartAt M.model a).source)
    {d : ℝ → Model M} (hd : EqOn (extChartAt M.model a ∘ f) d (Icc l r))
    (k : ℝ → RiemannianMetric M) :
    (fun s => speedSq (k s) f I s) =ᵐ[volume.restrict (Icc l r)]
      fun s => ∑ i, ∑ j, (k s).g (f s) (coordField a i (f s)) (coordField a j (f s)) *
        deriv d s i * deriv d s j := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s h
  have hn := Icc_mem_nhds h.1 h.2
  have ha := hm (Ioo_subset_Icc_self h)
  have he : (extChartAt M.model a ∘ f) =ᶠ[𝓝 s] d := Filter.eventuallyEq_of_mem hn hd
  have eq := hq (k s) ha (velocity f I s)
  dsimp only at eq
  rw [hv (mem_of_superset hn hs) hc ha, he.deriv_eq] at eq
  unfold speedSq
  rw [← eq]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [(k s).symm (f s) (coordField a j (f s))]
  ac_rfl

private theorem intQuad {l r : ℝ} {d : ℝ → Model M}
    (hd : MemLp (deriv d) 2 (volume.restrict (Icc l r)))
    {A : ℝ → Fin M.dim → Fin M.dim → ℝ}
    (ha : ∀ i j, ContinuousOn (fun s => A s i j) (Icc l r)) :
    IntegrableOn (fun s => ∑ i, ∑ j, A s i j * deriv d s i * deriv d s j) (Icc l r) := by
  have H := memLp_pi_iff.mp hd
  simp only [mul_assoc]
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  exact IntegrableOn.continuousOn_mul (ha i j) ((H i).integrable_mul (H j)) isCompact_Icc

private theorem patchInt {I J : Set ℝ} (hm : MeasurableSet (I \ J))
    {c f : ℝ → ℝ} (hc : IntegrableOn c I) (hf : IntegrableOn f J)
    (he : EqOn f c (I \ J)) : IntegrableOn f I := by
  have H := (hc.mono_set (sdiff_subset (t := J))).congr_fun he.symm hm
  exact (integrableOn_union.mpr ⟨hf,H⟩).mono_set (by grind)

theorem comparison : comparisonType := by
  classical
  intro M hv hq g T t₀ p t x _ _ _ b I c cp cx hc ce ci hmin l r hlr J hs a O e q
    ho ht ha hqO _ G U hG hU hGe hUe d hd hO dl dr hD
  have jl : l ∈ J := left_mem_Icc.mpr hlr.le
  have jr : r ∈ J := right_mem_Icc.mpr hlr.le
  have hl : 0 ≤ l := (hs jl).1
  have hr : r ≤ b := (hs jr).2
  let f : ℝ → M := fun s => if s ∈ J then e.symm (d s) else c s
  have fj : EqOn f (e.symm ∘ d) J := fun s h => ite_eq_left h
  have fl : EqOn f c (Icc 0 l) := by
    intro s h
    by_cases h' : s ∈ J
    · have : s = l := le_antisymm h.2 h'.1
      subst s
      rw [fj jl, Function.comp_apply, dl]
      exact e.left_inv (ha jl)
    · exact ite_eq_right h'
  have fr : EqOn f c (Icc r b) := by
    intro s h
    by_cases h' : s ∈ J
    · have : s = r := le_antisymm h'.2 h.1
      subst s
      rw [fj jr, Function.comp_apply, dr]
      exact e.left_inv (ha jr)
    · exact ite_eq_right h'
  have hf : CurveAC f I :=
    joinCurve (hl.trans hlr.le) hr
      (joinCurve hl hlr.le (transfer hc (Icc_subset_Icc le_rfl (hlr.le.trans hr)) fl)
        (transfer (liftAC hlr.le a ho ht hd hO) Subset.rfl fj))
      (transfer hc (Icc_subset_Icc (hl.trans hlr.le) le_rfl) fr)
  have fm : MapsTo f J e.source := by
    intro s h
    rw [fj h]
    exact e.map_target (ht (hO h))
  have fd : EqOn (e ∘ f) d J := by
    intro s h
    rw [Function.comp_apply, fj h]
    exact e.right_inv (ht (hO h))
  have he (s : ℝ) (h : s ∈ I \ J) : f =ᶠ[𝓝 s] c := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds (show s ∈ Jᶜ from h.2)] with y hy
    exact ite_eq_right hy
  have hm : MeasurableSet (I \ J) := measurableSet_Icc.diff measurableSet_Icc
  have fe : IntegrableOn (speedSq (g t₀) f I) I := by
    apply patchInt hm ce _ (fun s h => sameSpeed (he s h) _)
    apply Integrable.congr _ (speedFormula hv hq hs hf.1 fm fd (fun _ => g t₀)).symm
    apply intQuad (M := M) hD
    intro i j
    have HX (i) : VectorFieldOn M e.source (coordField a i) := Transport.Native.extend_smooth a _
    exact ((g t₀).smooth _ (isOpen_extChartAt_source a) _ _ (HX i) (HX j)).continuousOn.comp
      (hf.1.mono hs) fm
  have H := hmin f ((fl (left_mem_Icc.mpr hl)).trans cp)
    ((fr (right_mem_Icc.mpr hr)).trans cx) hf fe
  have eq (z : ℝ → M) (w : ℝ → Model M) (hz : ContinuousOn z I)
      (hz' : MapsTo z J e.source) (hw : MapsTo w J O) (hw' : EqOn (e ∘ z) w J) :
      density g t₀ I z =ᵐ[volume.restrict J] localDensity (M := M) G U w := by
    filter_upwards [speedFormula hv hq hs hz hz' hw' (fun s => g (t₀-s^2)),
      ae_restrict_mem (show MeasurableSet J from measurableSet_Icc)] with s h h'
    have ez : e.symm (w s) = z s := by
      rw [← hw' h']
      exact e.left_inv (hz' h')
    unfold density localDensity
    simp only [h, hGe s h' _ (hw h'), hUe s h' _ (hw h'), ez]
    rw [ez]
  have ec := eq c q hc.1 ha hqO (fun _ _ => rfl)
  have ef := eq f d hf.1 fm hO fd
  have eo : EqOn (density g t₀ I f) (density g t₀ I c) (I \ J) := by
    intro s h
    unfold density
    rw [sameSpeed (he s h), (he s h).eq_of_nhds]
  have fi : IntegrableOn (density g t₀ I f) I := by
    apply patchInt hm ci _ eo
    apply Integrable.congr _ ef.symm
    have dc : ContinuousOn d J := by simpa [J,uIcc_of_le hlr.le] using hd.continuousOn
    have C : ContinuousOn (fun s => (s,d s)) J := continuousOn_id.prodMk dc
    have D : MapsTo (fun s => (s,d s)) J (J ×ˢ O) := fun _ h => ⟨h,hO h⟩
    have K := intQuad (M := M) (A := fun s i j => G (s,d s) i j) hD
      (fun i j => (hG i j).comp C D)
    exact (Integrable.div_const K 2).add ((hU.comp C D).integrableOn_compact isCompact_Icc)
  have mj : MeasurableSet J := measurableSet_Icc
  rw [← integral_inter_add_sdiff mj ci, ← integral_inter_add_sdiff mj fi,
    inter_eq_self_of_subset_right hs, setIntegral_congr_fun hm eo] at H
  rw [← integral_congr_ae ec, ← integral_congr_ae ef]
  exact le_of_add_le_add_right H

end IndexGeometry.GEO12.ChartComparison
