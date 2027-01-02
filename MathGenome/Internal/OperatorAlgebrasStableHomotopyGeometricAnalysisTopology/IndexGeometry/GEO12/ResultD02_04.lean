import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0107
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleMetrics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD02_04
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.PunctureLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD02_03

noncomputable section
open MeasureTheory Filter Set P201Specs P201Specs.Elliptic.LocalW2p
open scoped ENNReal ContDiff Matrix.Norms.Operator Topology
namespace IndexGeometry.GEO12
open GaugeSpaces Gauge WeakGaugeGain InteriorLp InteriorSmooth
open YM YM.Puncture YM.Puncture.Limit YM.CurvatureRegularityD0202
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
namespace Removal
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
local instance : Fact (1 ≤ finalP) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
variable {V U : Domain 4} {n : ℕ} {G : StructureGroup n}
open P102.U4 (sobolevUnderlying sobolevDerivative)
open P102.Sobolev (firstIndex)
open private domainLoc from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.InteriorLp

lemma projected (L : ℂ →L[ℝ] ℝ) (w : P102.U4.Sobolev ℂ U 1 4) (i : I) :
    distributionDerivative {i} (regularDistribution U (fun x => L (sobolevUnderlying w x))) =
      regularDistribution U (fun x => L (sobolevDerivative w (firstIndex i) x)) := by
  have hf := L.comp_memLp (sobolevUnderlying w)
  have hg := L.comp_memLp (sobolevDerivative w (firstIndex i))
  apply P102.U4.acl_converse 4 (by decide) ℝ U i _ _ (domainLoc hf) (domainLoc hg)
  obtain ⟨v,he,hv⟩ := (P102.U4.acl_characterization 4 (by decide) ℂ U i _ _
    (P102.U4.domainLp_locallyIntegrable U 4 (sobolevUnderlying w))
    (P102.U4.domainLp_locallyIntegrable U 4 (sobolevDerivative w (firstIndex i)))).mp
      (P102.U4.sobolev_derivative_distribution U 1 4 w (firstIndex i))
  refine ⟨L ∘ v, he.fun_comp L, ?_⟩
  filter_upwards [hv] with z hz
  refine ⟨fun a b hab => L.lipschitzWith.comp_absolutelyContinuousOnInterval (hz.1 a b hab), ?_⟩
  filter_upwards [hz.2] with t ht
  exact L.hasFDerivAt.comp_hasDerivAt t ht

lemma projectedLocal (L : ℂ →L[ℝ] ℝ) (w : P102.U4.Sobolev ℂ U 1 4)
    (h : V ≤ U) (i : I) {f g : X → ℝ}
    (hf : LocallyIntegrableOn f V volume) (hg : LocallyIntegrableOn g V volume)
    (ef : ∀ᵐ x ∂domainMeasure V, f x = L (sobolevUnderlying w x))
    (eg : ∀ᵐ x ∂domainMeasure V, g x = L (sobolevDerivative w (firstIndex i) x)) :
    distributionDerivative {i} (regularDistribution V f) = regularDistribution V g := by
  have a := domainLoc (L.comp_memLp (sobolevUnderlying w))
  have b := domainLoc (L.comp_memLp (sobolevDerivative w (firstIndex i)))
  have ea : regularDistribution V f = regularDistribution V (L ∘ sobolevUnderlying w) :=
    (P102.U4.regular_injectivity 4 ℝ V _ _ hf (a.mono_set h)).mpr ef
  have eb : regularDistribution V g = regularDistribution V (L ∘ sobolevDerivative w (firstIndex i)) :=
    (P102.U4.regular_injectivity 4 ℝ V _ _ hg (b.mono_set h)).mpr eg
  rw [ea,eb]
  exact restrictWeakDerivative h a b (projected L w i)

lemma scalarRep (h : RelativelyCompactIn V U) (hv : Ball V)
    (w : P102.U4.Sobolev ℂ U 1 4)
    (hb : ∃ C : ℝ, ∀ᵐ x ∂domainMeasure V, ‖sobolevUnderlying w x‖ ≤ C)
    (hd : ∀ i, ∃ C : ℝ, ∀ᵐ x ∂domainMeasure V,
      ‖sobolevDerivative w (firstIndex i) x‖ ≤ C) :
    ∃ f : X → ℂ, ContinuousOn f V ∧ f =ᵐ[domainMeasure V] ⇑(sobolevUnderlying w) := by
  have := InteriorSmooth.finite h
  have le : domainMeasure V ≤ domainMeasure U := Measure.restrict_mono (sub h) le_rfl
  have mem (L : ℂ →L[ℝ] ℝ) (z : P102.U4.DomainLp ℂ U 4)
      (hz : ∃ C : ℝ, ∀ᵐ x ∂domainMeasure V, ‖z x‖ ≤ C) :
      MemLp (fun x => L (z x)) finalP (domainMeasure V) := by
    obtain ⟨C,hC⟩ := hz
    apply MemLp.of_bound ((L.comp_memLp z).mono_measure le).aestronglyMeasurable (‖L‖ * C)
    filter_upwards [hC] with x hx
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have rep (L : ℂ →L[ℝ] ℝ) := morrey hv (mem L _ hb)
    (fun i => mem L _ (hd i)) (fun i => projectedLocal L w (sub h) i
      (domainLoc (mem L _ hb)) (domainLoc (mem L _ (hd i))) EventuallyEq.rfl EventuallyEq.rfl)
  obtain ⟨r,hr,er,_⟩ := rep Complex.reCLM
  obtain ⟨s,hs,es,_⟩ := rep Complex.imCLM
  refine ⟨fun x => (r x : ℂ) + s x * Complex.I,
    (Complex.ofRealCLM.continuous.comp_continuousOn hr).add ((Complex.ofRealCLM.continuous.comp_continuousOn hs).mul continuousOn_const),?_⟩
  filter_upwards [er,es] with x hx hy
  rw [hx,hy]
  exact Complex.re_add_im _

lemma scalarC1 {f : X → ℂ} {d : I → X → ℂ}
    (w : P102.U4.Sobolev ℂ U 1 4) (h : V ≤ U)
    (hf : ContinuousOn f V) (hd : ∀ i, ContinuousOn (d i) V)
    (ef : f =ᵐ[domainMeasure V] ⇑(sobolevUnderlying w))
    (ed : ∀ i, d i =ᵐ[domainMeasure V] ⇑(sobolevDerivative w (firstIndex i))) :
    ContDiffOn ℝ 1 f V ∧ ∀ x ∈ V, ∀ i : I,
      fderiv ℝ f x (EuclideanSpace.single i 1) = d i x := by
  have reg (L : ℂ →L[ℝ] ℝ) := classical_first
    (L.continuous.comp_continuousOn hf) (fun i => L.continuous.comp_continuousOn (hd i))
    (fun i => projectedLocal L w h i
      ((L.continuous.comp_continuousOn hf).locallyIntegrableOn V.isOpen.measurableSet)
      ((L.continuous.comp_continuousOn (hd i)).locallyIntegrableOn V.isOpen.measurableSet)
      (ef.fun_comp L) ((ed i).fun_comp L))
  have hc : ContDiffOn ℝ 1 f V := by
    apply ((Complex.ofRealCLM.contDiff.comp_contDiffOn (reg Complex.reCLM).1).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (reg Complex.imCLM).1).mul
        (contDiffOn_const (c := Complex.I)))).congr
    intro x _
    exact (Complex.re_add_im _).symm
  refine ⟨hc,?_⟩
  intro x hx i
  have H (L : ℂ →L[ℝ] ℝ) : L (fderiv ℝ f x (EuclideanSpace.single i 1)) = L (d i x) := by
    have e := (reg L).2 i hx
    unfold P201Specs.Elliptic.firstPartial at e
    rw [fderiv_comp x (L.differentiable _) ((hc.contDiffAt
      (V.isOpen.mem_nhds hx)).differentiableAt one_ne_zero),L.fderiv] at e
    simpa only [coordinate,P102.U4.coordinateVector,EuclideanSpace.basisFun_apply,
      ContinuousLinearMap.comp_apply,Function.comp_apply] using e
  exact Complex.ext (H Complex.reCLM) (H Complex.imCLM)

def rhs (A b : I → X → Mat n) (i : I) (x : X) (g : Mat n) :=
  g * b i x - A i x * g

lemma entries {f : X → Mat n} {k : WithTop ℕ∞} (h : ContDiffOn ℝ k f V) (u v : Fin n) :
    ContDiffOn ℝ k (fun x => f x u v) V := by
  let e : (Fin n → Fin n → ℂ) ≃L[ℝ] Mat n :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  exact contDiffOn_pi.mp (contDiffOn_pi.mp (e.symm.contDiff.comp_contDiffOn h) u) v

lemma assemble {f : X → Mat n} {k : WithTop ℕ∞}
    (h : ∀ u v, ContDiffOn ℝ k (fun x => f x u v) V) : ContDiffOn ℝ k f V := by
  let e : (Fin n → Fin n → ℂ) ≃L[ℝ] Mat n :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  exact e.contDiff.comp_contDiffOn (f := fun x u v => f x u v)
    (contDiffOn_pi.mpr fun u => contDiffOn_pi.mpr (h u))

variable {A b : I → X → Mat n}

lemma improve {f : X → Mat n}
    (ha : ∀ i, ContDiffOn ℝ ∞ (A i) V) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) V)
    (hc : ∀ u v, ContDiffOn ℝ 1 (fun x => f x u v) V)
    (he : ∀ x ∈ V, ∀ i, dTest f i x = rhs A b i x (f x)) :
    ∀ u v, ContDiffOn ℝ ∞ (fun x => f x u v) V := by
  suffices H : ∀ k : ℕ, ContDiffOn ℝ k f V from
    fun u v => entries (contDiffOn_infty.mpr H) u v
  intro k
  induction k with
  | zero => exact (assemble hc).of_le (by simp)
  | succ k ih =>
    apply assemble
    intro u v
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen V.isOpen]
    refine ⟨(hc u v).differentiableOn one_ne_zero,by simp,?_⟩
    let e (i : I) := EuclideanSpace.proj (𝕜 := ℝ) (ι := I) i
    have H : ContDiffOn ℝ k (fun x => ∑ i : I,
        (e i).smulRight (rhs A b i x (f x) u v)) V :=
      ContDiffOn.sum fun i _ => contDiffOn_const.smulRight
        (entries ((ih.mul (contDiffOn_infty.mp (hb i) k)).sub
          ((contDiffOn_infty.mp (ha i) k).mul ih)) u v)
    apply H.congr
    intro x hx
    ext1 y
    conv_lhs => rw [← (EuclideanSpace.basisFun I ℝ).sum_repr y]
    simp only [map_sum,map_smul,sum_apply,ContinuousLinearMap.smulRight_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [← he x hx i,EuclideanSpace.basisFun_apply]
    rfl

lemma localFrame (h : RelativelyCompactIn V U) (hv : Ball V)
    (ha : ∀ i, ContDiffOn ℝ ∞ (A i) U) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U)
    (w : Coeff U 4 n 1)
    (hg : ∀ᵐ x ∂domainMeasure U, value w x ∈ G.carrier)
    (he : ∀ᵐ x ∂domainMeasure U, ∀ i, partialAt w i x = rhs A b i x (value w x)) :
    ∃ f : X → Mat n, f =ᵐ[domainMeasure V] value w ∧
      (∀ u v, ContDiffOn ℝ ∞ (fun x => f x u v) V) ∧
      (∀ x ∈ V, f x ∈ G.carrier) ∧ ∀ x ∈ V, ∀ i, dTest f i x = rhs A b i x (f x) := by
  have le : domainMeasure V ≤ domainMeasure U := Measure.restrict_mono (sub h) le_rfl
  have hm := ae_mono le hg
  have hd := ae_mono le he
  have bound (u v : Fin n) (F : X × Mat n → Mat n)
      (hc : ContinuousOn F (closure (V : Set X) ×ˢ G.carrier)) :
      ∃ C : ℝ, ∀ᵐ x ∂domainMeasure V, ‖F (x,value w x) u v‖ ≤ C := by
    let e : (Fin n → Fin n → ℂ) ≃L[ℝ] Mat n :=
      (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
    obtain ⟨C,hC⟩ := (h.1.prod G.compact).exists_bound_of_continuousOn
      (f := fun z => F z u v) (continuousOn_pi.mp (continuousOn_pi.mp
        (e.symm.continuous.comp_continuousOn hc) u) v)
    refine ⟨C,?_⟩
    filter_upwards [hm,ae_restrict_mem V.isOpen.measurableSet] with x hx hx'
    exact hC _ ⟨subset_closure hx',hx⟩
  have rep (u v : Fin n) := scalarRep h hv (w u v)
    (bound u v Prod.snd continuous_snd.continuousOn) (by
      intro i
      obtain ⟨C,hC⟩ := bound u v (fun z => rhs A b i z.1 z.2)
        ((continuous_snd.continuousOn.mul ((hb i).continuousOn.comp continuous_fst.continuousOn
          (fun _ hz => h.2 hz.1))).sub (((ha i).continuousOn.comp continuous_fst.continuousOn
            (fun _ hz => h.2 hz.1)).mul continuous_snd.continuousOn))
      refine ⟨C,?_⟩
      filter_upwards [hd,hC] with x hx hy
      change ‖partialAt w i x u v‖ ≤ C
      rw [hx i]
      exact hy)
  choose r cr er using rep
  let f : X → Mat n := fun x => Matrix.of fun u v => r u v x
  have ef : f =ᵐ[domainMeasure V] value w := by
    filter_upwards [ae_all_iff.mpr (fun u => ae_all_iff.mpr (er u))] with x hx
    exact Matrix.ext fun u v => hx u v
  have cf : ContinuousOn f V := contDiffOn_zero.mp
    (assemble (fun u v => contDiffOn_zero.mpr (cr u v)))
  have reg (u v : Fin n) := scalarC1 (f := fun x => f x u v)
    (d := fun i x => rhs A b i x (f x) u v) (w u v) (sub h) (cr u v)
    (fun i => (entries (contDiffOn_zero.mpr
      ((cf.mul ((hb i).continuousOn.mono (sub h))).sub
        (((ha i).continuousOn.mono (sub h)).mul cf))) u v).continuousOn)
    (er u v) (by
      intro i
      filter_upwards [ef,hd] with x hx hy
      rw [hx,← hy i]
      rfl)
  have eq (x) (hx : x ∈ V) (i) : dTest f i x = rhs A b i x (f x) :=
    Matrix.ext fun u v => (reg u v).2 x hx i
  refine ⟨f,ef,improve (fun i => (ha i).mono (sub h)) (fun i => (hb i).mono (sub h))
    (fun u v => (reg u v).1) eq,?_,eq⟩
  intro x hx
  have ho := cf.isOpen_inter_preimage V.isOpen G.compact.isClosed.isOpen_compl
  by_contra hn
  have hz : volume ((V : Set X) ∩ f ⁻¹' G.carrierᶜ) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_imp_of_ae_restrict ef,ae_imp_of_ae_restrict hm] with y ey my
    intro hy
    exact hy.2 ((ey hy.1).symm ▸ my hy.1)
  exact (ho.eq_empty_of_measure_zero hz).le (show x ∈ _ from ⟨hx,hn⟩)

lemma glue {D : Domain 4} {g : X → Mat n}
    (loc : ∀ z : D, ∃ W : Domain 4, z.val ∈ W ∧ W ≤ D ∧
      ∃ f : X → Mat n, f =ᵐ[domainMeasure W] g ∧
      (∀ u v, ContDiffOn ℝ ∞ (fun x => f x u v) W) ∧
      (∀ x ∈ W, f x ∈ G.carrier) ∧ ∀ x ∈ W, ∀ i, dTest f i x = rhs A b i x (f x)) :
    ∃ f : X → Mat n, (∀ u v, ContDiffOn ℝ ∞ (fun x => f x u v) D) ∧
      (∀ x ∈ D, f x ∈ G.carrier) ∧ ∀ x ∈ D, ∀ i, dTest f i x = rhs A b i x (f x) := by
  classical
  choose W hw subW r er sr mr dr using loc
  let f : X → Mat n := fun x => if hx : x ∈ D then r ⟨x,hx⟩ x else 0
  have agree (z : D) : EqOn f (r z) (W z) := by
    intro x hx
    have h : x ∈ D := subW z hx
    let t : D := ⟨x,h⟩
    have eq : EqOn (r t) (r z) ((W t : Set X) ∩ (W z : Set X)) :=
      Measure.eqOn_open_of_ae_eq
        (Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left (er t))
          (ae_restrict_of_ae_restrict_of_subset inter_subset_right (er z).symm))
        ((W t).isOpen.inter (W z).isOpen)
        ((assemble (sr t)).continuousOn.mono inter_subset_left)
        ((assemble (sr z)).continuousOn.mono inter_subset_right)
    simpa only [f,dite_eq_left h] using eq (show x ∈ _ from ⟨hw t,hx⟩)
  have near (z : D) (u v : Fin n) :
      (fun x => f x u v) =ᶠ[𝓝 z.val] (fun x => r z x u v) := by
    filter_upwards [(W z).isOpen.mem_nhds (hw z)] with y hy
    rw [agree z hy]
  refine ⟨f,?_,?_,?_⟩
  · intro u v x hx
    let z : D := ⟨x,hx⟩
    exact (((sr z u v).contDiffAt ((W z).isOpen.mem_nhds (hw z))).congr_of_eventuallyEq
      (near z u v)).contDiffWithinAt
  · intro x hx
    let z : D := ⟨x,hx⟩
    rw [agree z (hw z)]
    exact mr z _ (hw z)
  · intro x hx i
    let z : D := ⟨x,hx⟩
    have e : dTest f i x = dTest (r z) i x :=
      Matrix.ext fun u v => congrArg (fun L : X →L[ℝ] ℂ => L (EuclideanSpace.single i 1))
        (near z u v).fderiv_eq
    rw [e,agree z (hw z)]
    exact dr z _ (hw z) i

open scoped _root_.Manifold
open PunctureExteriorYM (chart_vector)
variable {p : Patch} {R : ℝ}

lemma scaledMetric (hr : 0 < R) (hp : R < p.R) :
    MetricOn BoundaryHodge.ball (metricField p R) := by
  have inc : MapsTo (fun x => R • x) (BoundaryHodge.ball : Set X) p.e.source := by
    intro x hx
    rw [p.src,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_lt_of_lt_one_right hr (mem_ball_zero_iff.mp hx)).trans hp
  constructor
  · intro x hx
    have e : metricField p R x = NormalGauge.Coordinates.pullGram p.g 1 p.e (R • x) := by
      apply Matrix.ext
      intro i j
      simp [metricField,Patch.metric,Patch.push,unitVec,NormalGauge.Coordinates.pullGram,
        NormalGauge.Coordinates.pullPair]
      rfl
    rw [e]
    exact NormalGauge.Coordinates.gram_positive p.g 1 one_pos p.e p.smooth p.invSmooth (inc hx)
  intro i j
  obtain ⟨Y,hy,ey⟩ := chart_vector p (unitVec i)
  obtain ⟨Z,hz,ez⟩ := chart_vector p (unitVec j)
  have q := (p.g.smooth _ p.e.open_target _ _ hy hz).comp p.smooth p.e.mapsTo
  have s : ContDiffOn ℝ ∞ (fun y => p.metric y (unitVec i) (unitVec j)) p.e.source := by
    apply (contMDiffOn_iff_contDiffOn.mp q).congr
    intro x hx
    simp [Patch.metric,ey _ hx,ez _ hx]
  exact s.comp (f := fun x => R • x) (by fun_prop) inc

lemma scaledOriginal (hr : 0 < R) (hp : R < p.R) {B : Form p.M n 1}
    (hs : SmoothOnForm (p.e '' (Metric.ball 0 R \ {0})) B) (i : I) :
    ContDiffOn ℝ ∞ (pullA p R B i) (shell 0 1) := by
  let W := Metric.ball (0 : X) R \ {0}
  have hw : W ⊆ p.e.source := by
    rw [p.src]
    exact sdiff_subset.trans (Metric.ball_subset_ball hp.le)
  have ho := p.e.isOpen_image_of_subset_source (Metric.isOpen_ball.sdiff isClosed_singleton) hw
  have ht : p.e '' W ⊆ p.e.target := (image_mono hw).trans p.e.image_source_eq_target.subset
  have inc : MapsTo (fun x : X => R • x) (shell 0 1) W := by
    intro x hx
    have nx : ‖R • x‖ = R * ‖x‖ := by rw [norm_smul,Real.norm_of_nonneg hr.le]
    refine ⟨mem_ball_zero_iff.mpr (nx.trans_lt (mul_lt_of_lt_one_right hr hx.2)),?_⟩
    exact norm_pos_iff.mp (nx.symm ▸ mul_pos hr hx.1)
  obtain ⟨Y,hy,ey⟩ := chart_vector p (R • unitVec i)
  have sm := hs _ ho Subset.rfl (fun _ => Y) (fun _ => hy.mono ht)
  apply assemble
  intro u v
  have H := contMDiffOn_iff_contDiffOn.mp ((sm u v).comp (p.smooth.mono hw) (mapsTo_image _ _))
  apply (H.comp (f := fun x => R • x) (by fun_prop) inc).congr
  intro x hx
  simp only [Function.comp_apply,ey _ (hw (inc hx))]
  rfl

end Removal
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
open Removal

/-- Removability in the bundle atlas, using a new trivializing chart at the puncture. -/
theorem removablePuncture : Specs.IndexGeometry.GEO12.removablePunctureType := by
  intro n G p d hi
  obtain ⟨R,hr,hp,A,F,ho,_,_,a,h,g,_,_,_,_,hc,hy,ann⟩ := limit_of_finite_energy d hi
  obtain ⟨b,hb,lie,eb⟩ := weakCoulombSmooth G _ a (scaledMetric hr hp) hc hy
  suffices H : ∃ f : X → Mat n,
      (∀ u v, ContDiffOn ℝ ∞ (fun x => f x u v) (shell 0 1)) ∧
      (∀ x ∈ shell 0 1, f x ∈ G.carrier) ∧
      ∀ x ∈ shell 0 1, ∀ i, dTest f i x = rhs (pullA p R A) (fun i x => b x i) i x (f x) by
    obtain ⟨f,hf,mf,df⟩ := H
    exact ⟨R,hr,hp,A,F,ho,b,f,hb,lie,hf,mf,df⟩
  apply glue (g := g)
  intro z
  obtain ⟨l,hl,hlz⟩ := exists_between (show 0 < ‖z.val‖ from z.property.1)
  obtain ⟨s,hzs,hs⟩ := exists_between (show ‖z.val‖ < 1 from z.property.2)
  obtain ⟨W,hz,hw,hball⟩ := shrink (Ω := shell l s)
    (show z.val ∈ shell l s from ⟨hlz,hzs⟩)
  have inc := shell_le hl.le hs.le
  have inside := shell_ball (l := l) hs.le
  obtain ⟨mg,_,_,w,_,ew,_,_,eq⟩ := ann l s hl (hlz.trans hzs) hs
  have mem : ∀ᵐ x ∂domainMeasure (shell l s), value w x ∈ G.carrier := by
    filter_upwards [ew,mg] with x ex mx
    rw [ex]
    exact mx.1
  have e : ∀ᵐ x ∂domainMeasure (shell l s), ∀ i,
      partialAt w i x = rhs (pullA p R A) (fun i y => b y i) i x (value w x) := by
    filter_upwards [ew,eq,ae_restrict_of_ae_restrict_of_subset inside eb] with x ex dx bx
    intro i
    change partialAt w i x = value w x * b x i - pullA p R A i x * value w x
    rw [ex,bx i]
    exact (dx i).1
  obtain ⟨f,ef,sf,mf,df⟩ := localFrame hw hball
    (fun i => (scaledOriginal hr hp ho.2.1 i).mono inc)
    (b := fun i x => b x i) (fun i => (contDiffOn_pi.mp hb i).mono inside) w mem e
  exact ⟨W,hz,le_trans (InteriorSmooth.sub hw) inc,f,
    ef.trans (ae_restrict_of_ae_restrict_of_subset (InteriorSmooth.sub hw) ew),sf,mf,df⟩

namespace Removal
open Specs.IndexGeometry.GEO12 (BallChart BallAtlas)
open scoped _root_.Manifold
open Metric
variable {p : BallChart} {n : ℕ} {G : StructureGroup n}

structure NormalDisk (p : BallChart) where
  r : ℝ
  pos : 0 < r
  e : OpenPartialHomeomorph X p.M
  src : e.source = ball 0 r
  smooth : ContMDiffOn 𝓘(ℝ,X) p.M.model ∞ e e.source
  invSmooth : ContMDiffOn p.M.model 𝓘(ℝ,X) ∞ e.symm e.target
  sub : e.target ⊆ p.e.target
  center : e 0 = p.e 0
  radial : ∀ z ∈ e.source, Geometry.distance p.g (e 0) (e z) = ENNReal.ofReal ‖z‖
  covers : ∀ x, Geometry.distance p.g (e 0) x < ENNReal.ofReal r → x ∈ e.target

namespace NormalDisk

/-- Radial isometry gives the upper distance bound with the native C¹ path length. -/
lemma radial_upper (e : OpenPartialHomeomorph X p.M)
    (hs : ContMDiffOn 𝓘(ℝ,X) p.M.model ∞ e e.source)
    (z : X) (seg : ∀ t ∈ Geometry.unitInterval, t • z ∈ e.source)
    (isom : ∀ t ∈ Ioo (0 : ℝ) 1,
      let v := mfderiv 𝓘(ℝ,X) p.M.model e (t • z) z
      p.g.g (e (t • z)) v v = ‖z‖ ^ 2) :
    Geometry.distance p.g (e 0) (e z) ≤ ENNReal.ofReal ‖z‖ := by
  let L : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight z
  let c := e ∘ L
  have h : ContMDiffOn 𝓘(ℝ,ℝ) p.M.model 1 c Geometry.unitInterval :=
    (hs.comp L.contDiff.contMDiff.contMDiffOn (fun t ht => seg t ht)).of_le (by simp)
  refine iInf_le_of_le c (iInf_le_of_le h (iInf_le_of_le
    (show c 0 = e 0 by simp [c]) (iInf_le_of_le (show c 1 = e z by simp [c,L]) ?_)))
  unfold Geometry.length Geometry.unitInterval
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  calc
    _ = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖z‖ := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro t ht
      have et := seg t (Ioo_subset_Icc_self ht)
      have d : Geometry.velocity c (Icc 0 1) t =
          mfderiv 𝓘(ℝ,X) p.M.model e (t • z) z := by
        have chain := mfderiv_comp t
          ((hs.contMDiffAt (e.open_source.mem_nhds et)).mdifferentiableAt (by simp))
          (L.differentiableAt.mdifferentiableAt)
        rw [mfderiv_eq_fderiv,ContinuousLinearMap.fderiv] at chain
        unfold Geometry.velocity c
        rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),chain]
        change mfderiv 𝓘(ℝ,X) p.M.model e (t • z) ((1 : ℝ) • z) = _
        rw [one_smul]
      dsimp only
      rw [d]
      exact congrArg ENNReal.ofReal ((congrArg Real.sqrt (isom t ht)).trans
        (Real.sqrt_sq (norm_nonneg _)))
    _ ≤ ENNReal.ofReal ‖z‖ := by simp [Real.volume_Ioo]


/-- Shrink any distance-normal neighborhood into the given chart.
No relation between their coordinate radii is needed. -/
lemma shrinkToBall (e : OpenPartialHomeomorph X p.M)
    (ho : (0 : X) ∈ e.source) (hc : e 0 = p.e 0)
    (hs : ContMDiffOn 𝓘(ℝ,X) p.M.model ∞ e e.source)
    (hi : ContMDiffOn p.M.model 𝓘(ℝ,X) ∞ e.symm e.target)
    (hd : ∀ z ∈ e.source, Geometry.distance p.g (e 0) (e z) = ENNReal.ofReal ‖z‖)
    (hball : ∃ a : ℝ, 0 < a ∧ ∀ x, Geometry.distance p.g (e 0) x < ENNReal.ofReal a →
      x ∈ e.target) : Nonempty (NormalDisk p) := by
  obtain ⟨a,ha,cover⟩ := hball
  have h : e 0 ∈ p.e.target := by
    rw [hc]
    exact p.e.map_source (by rw [p.src]; exact mem_ball_self p.pos)
  obtain ⟨b,hb,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_source.mem_nhds ho)
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds ho)).preimage_mem_nhds
        (p.e.open_target.mem_nhds h)))
  let r := min a b
  have hr : 0 < r := lt_min ha hb
  have inc : ball 0 r ⊆ e.source ∩ e ⁻¹' p.e.target :=
    (ball_subset_ball (min_le_right a b)).trans hsub
  let f := e.restrOpen (ball 0 r) isOpen_ball
  have src : f.source = ball 0 r :=
    inter_eq_self_of_subset_right (inc.trans inter_subset_left)
  have sub : f.target ⊆ p.e.target := by
    rw [← f.image_source_eq_target,src]
    exact image_subset_iff.mpr (inc.trans inter_subset_right)
  refine ⟨⟨r,hr,f,src,hs.mono inter_subset_left,hi.mono inter_subset_left,sub,hc,
    fun z hz => hd z hz.1,?_⟩⟩
  intro x hx
  have ht := cover x (lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal (min_le_left a b)))
  have eq := hd _ (e.map_target ht)
  rw [e.right_inv ht] at eq
  refine ⟨ht,mem_ball_zero_iff.mpr ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff hr).mp (eq ▸ hx)

variable (q : NormalDisk p) (d : BallAtlas p G)
/-- It suffices to bound lengths only up to first exit from a small chart.
The truncated radius is constant outside it. -/
lemma of_length_bound (e : OpenPartialHomeomorph X p.M) (a : ℝ) (ha : 0 < a)
    (src : e.source = ball 0 a) (hc : e 0 = p.e 0)
    (hs : ContMDiffOn 𝓘(ℝ,X) p.M.model ∞ e e.source)
    (hi : ContMDiffOn p.M.model 𝓘(ℝ,X) ∞ e.symm e.target)
    (isom : ∀ z ∈ e.source, ∀ t ∈ Ioo (0 : ℝ) 1,
      let v := mfderiv 𝓘(ℝ,X) p.M.model e (t • z) z
      p.g.g (e (t • z)) v v = ‖z‖ ^ 2)
    (ρ : p.M → ℝ) (inside : ∀ z ∈ e.source, ρ (e z) = ‖z‖)
    (outside : ∀ x ∉ e.target, ρ x = a)
    (lower : ∀ c : ℝ → p.M, ContMDiffOn 𝓘(ℝ,ℝ) p.M.model 1 c Geometry.unitInterval →
      c 0 = e 0 → ENNReal.ofReal (ρ (c 1)) ≤ Geometry.length p.g c Geometry.unitInterval) :
    Nonempty (NormalDisk p) := by
  have bound (x : p.M) : ENNReal.ofReal (ρ x) ≤ Geometry.distance p.g (e 0) x := by
    refine le_iInf fun c => le_iInf fun h => le_iInf fun h0 => le_iInf fun h1 => ?_
    rw [← h1]
    exact lower c h h0
  have h0 : (0 : X) ∈ e.source := src.symm ▸ mem_ball_self ha
  apply shrinkToBall e h0 hc hs hi
  · intro z hz
    refine le_antisymm (radial_upper e hs z ?_ (isom z hz)) ?_
    · intro t ht
      rw [src,mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
        (mem_ball_zero_iff.mp (src ▸ hz))
    · rw [← inside z hz]
      exact bound _
  · refine ⟨a,ha,fun x hx => ?_⟩
    by_contra hn
    exact (not_lt_of_ge (bound x)) (by rwa [outside x hn])



/-- Between the last visit to a small positive level and the first visit
to a larger one the radius is smooth, even for paths returning to the
center or leaving the coordinate neighborhood. -/
lemma radius_bound (f : ℝ → ℝ) (s : ℝ → ℝ≥0∞) (a : ℝ)
    (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 = 0) (h1 : f 1 ≤ a)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < f t → f t < a →
      ContDiffAt ℝ 1 f t ∧ ‖deriv f t‖ₑ ≤ s t) :
    ENNReal.ofReal (f 1) ≤ ∫⁻ t in Icc (0 : ℝ) 1, s t := by
  let L := ∫⁻ t in Icc (0 : ℝ) 1, s t
  by_contra! bad
  have fin : L ≠ ⊤ := (lt_of_lt_of_le bad le_top).ne
  obtain ⟨b,bl,br⟩ := exists_between ((ENNReal.lt_ofReal_iff_toReal_lt fin).mp bad)
  obtain ⟨d,dp,ds⟩ := exists_between (sub_pos.mpr bl)
  have db : d < b := ds.trans_le (sub_le_self _ ENNReal.toReal_nonneg)
  have compact (t u : ℝ) (ht : t ≤ 1) :
      IsCompact (Icc 0 t ∩ f ⁻¹' {u}) :=
    isCompact_Icc.of_isClosed_subset
      ((hf.mono (Icc_subset_Icc_right ht)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨y,hy,ey⟩ := intermediate_value_Icc zero_le_one hf
    (show b ∈ Icc (f 0) (f 1) from ⟨by rw [h0]; exact (dp.trans db).le,br.le⟩)
  obtain ⟨v,⟨hv,ev⟩,least⟩ := (compact 1 b le_rfl).exists_isLeast ⟨y,hy,ey⟩
  change f v = b at ev
  have hv1 : v < 1 := lt_of_le_of_ne hv.2 (by intro e; subst v; exact br.ne ev.symm)
  obtain ⟨x,hx,ex⟩ := intermediate_value_Icc hv.1 (hf.mono (Icc_subset_Icc_right hv.2))
    (show d ∈ Icc (f 0) (f v) by rw [ev,h0]; exact ⟨dp.le,db.le⟩)
  obtain ⟨u,⟨hu,eu⟩,last⟩ := (compact v d hv.2).exists_isGreatest ⟨x,hx,ex⟩
  change f u = d at eu
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 (by intro e; subst u; exact dp.ne (h0.symm.trans eu))
  have mid (t : ℝ) (ht : t ∈ Icc u v) : ContDiffAt ℝ 1 f t ∧ ‖deriv f t‖ₑ ≤ s t := by
    have ht0 := hu0.trans_le ht.1
    have ht1 := ht.2.trans_lt hv1
    apply h t ⟨ht0,ht1⟩
    · by_contra! hn
      obtain ⟨w,hw,ew⟩ := intermediate_value_Icc ht.2
        (hf.mono (Icc_subset_Icc ht0.le hv.2))
        (show d ∈ Icc (f t) (f v) by rw [ev]; exact ⟨hn.trans dp.le,db.le⟩)
      have e := last (show w ∈ Icc 0 v ∩ f ⁻¹' {d} from ⟨⟨ht0.le.trans hw.1,hw.2⟩,ew⟩)
      rw [le_antisymm (hw.1.trans e) ht.1,eu] at hn
      exact dp.not_ge hn
    · by_contra! hn
      obtain ⟨w,hw,ew⟩ := intermediate_value_Icc ht0.le
        (hf.mono (Icc_subset_Icc_right ht1.le))
        (show b ∈ Icc (f 0) (f t) by rw [h0]; exact ⟨(dp.trans db).le,br.le.trans (h1.trans hn)⟩)
      have e := least (show w ∈ Icc 0 1 ∩ f ⁻¹' {b} from ⟨⟨hw.1,hw.2.trans ht1.le⟩,ew⟩)
      rw [le_antisymm ht.2 (e.trans hw.2),ev] at hn
      exact (br.trans_le h1).not_ge hn
  have dc : ContinuousOn (deriv f) (uIcc u v) := by
    rw [uIcc_of_le hu.2]
    intro t ht
    exact (((mid t ht).1.continuousAt_fderiv one_ne_zero).clm_apply
      (continuousAt_const (y := (1 : ℝ)))).continuousWithinAt
  have eq := intervalIntegral.integral_deriv_eq_sub (f := f)
    (fun t ht => (mid t (by rwa [uIcc_of_le hu.2] at ht)).1.differentiableAt one_ne_zero)
    dc.intervalIntegrable
  rw [intervalIntegral.integral_of_le hu.2,ev,eu] at eq
  have bound : ENNReal.ofReal (b-d) ≤ L := by
    rw [← eq]
    refine le_trans (b := ‖∫ t in Ioc u v, deriv f t‖ₑ) ?_ ?_
    · rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    exact (enorm_integral_le_lintegral_enorm _).trans
      ((setLIntegral_mono' measurableSet_Ioc (fun t ht => (mid t (Ioc_subset_Icc_self ht)).2)).trans
        (lintegral_mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hu.1 hv.2))))
  exact bound.not_gt ((ENNReal.lt_ofReal_iff_toReal_lt fin).mpr (by linarith))

open scoped InnerProductSpace

/-- Gauss's identity in the coordinates of the given metric. -/
def Gauss (e : OpenPartialHomeomorph X p.M) : Prop :=
  ∀ z ∈ e.source, ∀ w : X,
    let D := mfderiv 𝓘(ℝ,X) p.M.model e z
    p.g.g (e z) (D z) (D w) = ⟪z,w⟫_ℝ

lemma speed_sq (e : OpenPartialHomeomorph X p.M) (hg : Gauss (p := p) e)
    (z w : X) (hz : z ∈ e.source) (hn : 0 < ‖z‖)
    (r : ℝ) (hr : ‖z‖ * r = ⟪z,w⟫_ℝ) :
    let D := mfderiv 𝓘(ℝ,X) p.M.model e z
    r^2 ≤ p.g.g (e z) (D w) (D w) := by
  let D := mfderiv 𝓘(ℝ,X) p.M.model e z
  let u : Tangent p.M (e z) := ‖z‖ • D w - r • D z
  have hu : 0 ≤ p.g.g (e z) u u := by
    by_cases h : u = 0
    · simp [h]
    exact (p.g.positive _ _ h).le
  have h1 : p.g.g (e z) (D z) (D z) = ‖z‖^2 :=
    (hg z hz z).trans (real_inner_self_eq_norm_sq z)
  have h2 : p.g.g (e z) (D z) (D w) = ‖z‖ * r := (hg z hz w).trans hr.symm
  simp only [u,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    p.g.symm (e z) (D w) (D z),h1,h2] at hu
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn)
  change ‖z‖^2 * r^2 ≤ ‖z‖^2 * p.g.g (e z) (D w) (D w)
  linarith

lemma speed (e : OpenPartialHomeomorph X p.M) (hg : Gauss (p := p) e)
    (hs : ContMDiffOn 𝓘(ℝ,X) p.M.model ∞ e e.source)
    (hi : ContMDiffOn p.M.model 𝓘(ℝ,X) ∞ e.symm e.target)
    (c : ℝ → p.M) (hc : ContMDiffOn 𝓘(ℝ,ℝ) p.M.model 1 c Geometry.unitInterval)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (he : c t ∈ e.target)
    (f : ℝ → ℝ) (hf : f =ᶠ[𝓝 t] fun s => ‖e.symm (c s)‖) (hp : 0 < f t) :
    ContDiffAt ℝ 1 f t ∧
    ‖deriv f t‖ₑ ≤ ENNReal.ofReal (Real.sqrt
      (p.g.g (c t) (Geometry.velocity c Geometry.unitInterval t)
        (Geometry.velocity c Geometry.unitInterval t))) := by
  let z := e.symm ∘ c
  have ht' : Geometry.unitInterval ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have ct := hc.contMDiffAt ht'
  have hz : z t ∈ e.source := e.map_target he
  have sz : ContDiffAt ℝ 1 z t := contMDiffAt_iff_contDiffAt.mp
    (((hi.contMDiffAt (e.open_target.mem_nhds he)).of_le (by simp)).comp t ct)
  have hn : 0 < ‖z t‖ := hp.trans_eq hf.self_of_nhds
  have sf := (sz.norm ℝ (norm_pos_iff.mp hn)).congr_of_eventuallyEq (f₁ := f) hf
  refine ⟨sf,?_⟩
  have hder := (sz.differentiableAt one_ne_zero).hasDerivAt.norm_sq
  have d2 := ((sf.differentiableAt one_ne_zero).hasDerivAt.pow 2).congr_of_eventuallyEq
    (f₁ := fun s => ‖z s‖^2) (hf.mono fun s h => (congrArg (· ^ 2) h).symm)
  have eq := d2.unique hder
  norm_num [show f t = ‖z t‖ from hf.self_of_nhds] at eq
  have bound := speed_sq e hg (z t) (deriv z t) hz hn (deriv f t) (by linarith)
  have germ : c =ᶠ[𝓝 t] e ∘ z := by
    filter_upwards [ct.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds he)] with s h
    exact (e.right_inv h).symm
  have chain := mfderiv_comp t
    ((hs.contMDiffAt (e.open_source.mem_nhds hz)).mdifferentiableAt (by simp))
    (sz.differentiableAt one_ne_zero).mdifferentiableAt
  rw [mfderiv_eq_fderiv] at chain
  have cast {a b : p.M} (h : a = b) (v : Tangent p.M a) :
      p.g.g b (tangentSpaceCast p.M.model a b v) (tangentSpaceCast p.M.model a b v) =
        p.g.g a v v := by subst b; rfl
  rw [Real.enorm_eq_ofReal_abs]
  apply ENNReal.ofReal_le_ofReal
  apply Real.abs_le_sqrt
  unfold Geometry.velocity
  rw [mfderivWithin_of_mem_nhds ht',germ.mfderiv_eq,chain]
  exact le_trans bound (cast germ.self_of_nhds.symm _).symm.le

/-- A Gauss chart suffices even if a competing curve leaves it. The
truncated radius is constant off the image of a compact subdisk. -/
lemma of_gauss (e : OpenPartialHomeomorph X p.M)
    (h0 : (0 : X) ∈ e.source) (hc : e 0 = p.e 0)
    (hs : ContMDiffOn 𝓘(ℝ,X) p.M.model ∞ e e.source)
    (hi : ContMDiffOn p.M.model 𝓘(ℝ,X) ∞ e.symm e.target)
    (hg : Gauss (p := p) e) : Nonempty (NormalDisk p) := by
  classical
  obtain ⟨a,ha,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (e.open_source.mem_nhds h0)
  let E := e.restrOpen (ball 0 a) isOpen_ball
  have src : E.source = ball 0 a :=
    inter_eq_self_of_subset_right (ball_subset_closedBall.trans sub)
  let ρ := fun x : p.M => if x ∈ e.target then min ‖e.symm x‖ a else a
  have ins (z : X) (hz : z ∈ E.source) : ρ (E z) = ‖z‖ := by
    change ρ (e z) = _
    simp only [ρ,ite_eq_left (e.map_source hz.1),e.left_inv hz.1,
      min_eq_left (mem_ball_zero_iff.mp hz.2).le]
  have out (x : p.M) (hx : x ∉ E.target) : ρ x = a := by
    by_cases h : x ∈ e.target
    · have ha' : a ≤ ‖e.symm x‖ := le_of_not_gt fun l => hx ⟨h,mem_ball_zero_iff.mpr l⟩
      simp [ρ,h,ha']
    simp [ρ,h]
  have cr : Continuous ρ := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ e.target
    · apply ContinuousAt.congr_of_eventuallyEq (f := fun y => min ‖e.symm y‖ a) (((e.symm.continuousOn.continuousAt (e.open_target.mem_nhds hx)).norm).min
        (continuousAt_const (y := a)))
      filter_upwards [e.open_target.mem_nhds hx] with y hy
      exact ite_eq_left hy
    have hK := ((isCompact_closedBall (0 : X) a).image_of_continuousOn
      (e.continuousOn.mono sub)).isClosed
    have m : x ∈ (e '' closedBall 0 a)ᶜ := by
      rintro ⟨z,hz,rfl⟩
      exact hx (e.map_source (sub hz))
    apply (continuousAt_const (y := a)).congr_of_eventuallyEq
    filter_upwards [hK.isOpen_compl.mem_nhds m] with y hy
    apply out
    intro he
    rw [← E.image_source_eq_target,src] at he
    exact hy (image_mono ball_subset_closedBall he)
  refine of_length_bound E a ha src hc (hs.mono inter_subset_left)
    (hi.mono inter_subset_left) ?_ ρ ins out ?_
  · intro z hz t ht
    have hm : t • z ∈ e.source := by
      apply sub
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg ht.1.le]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans
        (mem_ball_zero_iff.mp hz.2).le
    have eq := hg _ hm z
    let D : X →L[ℝ] Tangent p.M (e (t • z)) := mfderiv 𝓘(ℝ,X) p.M.model e (t • z)
    change p.g.g (e (t • z)) (D (t • z)) (D z) = ⟪t • z,z⟫_ℝ at eq
    rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,real_inner_smul_left,
      real_inner_self_eq_norm_sq] at eq
    exact mul_left_cancel₀ ht.1.ne' eq
  intro c h c0
  have b : ρ (c 1) ≤ a := by unfold ρ; split; exact min_le_right _ _; exact le_rfl
  have z0 : ρ (c 0) = 0 := by
    rw [c0,ins 0 (by rw [src]; exact mem_ball_self ha),norm_zero]
  apply radius_bound (ρ ∘ c) _ a (cr.comp_continuousOn h.continuousOn) z0 b
  intro t ht hp lt
  have mem : c t ∈ E.target := by
    by_contra hn
    exact lt.ne (out _ hn)
  apply speed e hg hs hi c h t ht mem.1 _ _ hp
  have ct := h.continuousOn.continuousAt (Icc_mem_nhds ht.1 ht.2)
  filter_upwards [ct.preimage_mem_nhds (E.open_target.mem_nhds mem)] with u hu
  have m : c u ∈ E.target := hu
  exact (congrArg ρ (E.right_inv m)).symm.trans (ins _ (E.map_target m))

def patch : Patch :=
  ⟨p.M,p.dim,p.g,q.r,q.pos,q.e,q.src,q.smooth,q.invSmooth,
    p.inside.mono_left q.sub,q.radial,q.covers⟩

def coord : X → X := p.e.symm ∘ q.e

lemma maps : MapsTo q.coord q.e.source p.e.source :=
  fun _ hx => p.e.map_target (q.sub (q.e.map_source hx))

lemma right {z : X} (hz : z ∈ q.e.source) : p.e (q.coord z) = q.e z :=
  p.e.right_inv (q.sub (q.e.map_source hz))

lemma deleted_maps : MapsTo q.coord (ball 0 q.r \ {0}) (ball 0 p.R \ {0}) := by
  intro z hz
  have h : z ∈ q.e.source := q.src.symm ▸ hz.1
  refine ⟨p.src ▸ q.maps h,fun he => hz.2 ?_⟩
  apply q.e.injOn h (show 0 ∈ q.e.source by rw [q.src]; exact mem_ball_self q.pos)
  rw [← q.right h,show q.coord z = 0 from he,q.center]

def W := q.e '' (ball 0 q.r \ {0})

lemma opened : IsOpen q.W :=
  q.e.isOpen_image_of_subset_source (isOpen_ball.sdiff isClosed_singleton)
    (by rw [q.src]; exact sdiff_subset)

lemma subset : q.W ⊆ ⋃ i, d.U i := by
  rw [d.cover]
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨_,q.deleted_maps hz,q.right (by rw [q.src]; exact hz.1)⟩

def restrictAtlas : Data q.patch G where
  I := d.I
  U i := d.U i ∩ q.W
  opened i := (d.opened i).inter q.opened
  cover := by
    change (⋃ i, d.U i ∩ q.W) = q.W
    rw [← iUnion_inter]
    exact inter_eq_self_of_subset_right (q.subset d)
  t := d.t
  smooth i j a b := (d.smooth i j a b).mono (fun _ hx => ⟨hx.1.1,hx.2.1⟩)
  group i j x hx := d.group i j x ⟨hx.1.1,hx.2.1⟩
  diagonal i x hx := d.diagonal i x hx.1
  cocycle i j k x hx := d.cocycle i j k x ⟨⟨hx.1.1.1,hx.1.2.1⟩,hx.2.1⟩
  A := d.A
  potential i U ho hu := d.potential i U ho (hu.trans inter_subset_left)
  lie i x hx := d.lie i x hx.1
  change i j x hx := d.change i j x ⟨hx.1.1,hx.2.1⟩
  ym i := by
    obtain ⟨F,⟨s,c⟩,h⟩ := d.ym i
    exact ⟨F,⟨fun U ho hu => s U ho (hu.trans inter_subset_left),
      fun x hx => c x hx.1⟩,fun x hx => h x hx.1⟩
  F := d.F
  curv i := ⟨fun U ho hu => (d.curv i).1 U ho (hu.trans inter_subset_left),
    fun x hx => (d.curv i).2 x hx.1⟩

lemma mag {x : p.M} (hx : x ∈ q.W) :
    (q.restrictAtlas d).magnitude x = d.magnitude x := by
  classical
  have h := mem_iUnion.mp (q.subset d hx)
  unfold BallAtlas.magnitude
  rw [dite_eq_left h]
  exact (q.restrictAtlas d).magnitude_eq h.choose x ⟨h.choose_spec,hx⟩

lemma differentiable {z : X} (hz : z ∈ q.e.source) : DifferentiableAt ℝ q.coord z :=
  ((contMDiffOn_iff_contDiffOn.mp (p.invSmooth.comp q.smooth
    (fun _ hx => q.sub (q.e.map_source hx)))).contDiffAt
      (q.e.open_source.mem_nhds hz)).differentiableAt (by simp)

lemma density {z : X} (hz : z ∈ q.e.source) :
    q.patch.density z = |(fderiv ℝ q.coord z).det| * BallAtlas.density p (q.coord z) := by
  let L := (fderiv ℝ q.coord z).toLinearMap
  let D := (mfderiv 𝓘(ℝ,X) p.M.model p.e (q.coord z)).toLinearMap
  let B : LinearMap.BilinForm ℝ X := (p.g.g (p.e (q.coord z))).compl₁₂ D D
  have key (u v : X) : q.patch.metric z u v = B (L u) (L v) := by
    have germ : p.e ∘ q.coord =ᶠ[𝓝 z] q.e :=
      eventually_of_mem (q.e.open_source.mem_nhds hz) fun _ hy => q.right hy
    have chain := mfderiv_comp z
      ((p.smooth.contMDiffAt (p.e.open_source.mem_nhds (q.maps hz))).mdifferentiableAt (by simp))
      (q.differentiable hz).mdifferentiableAt
    rw [mfderiv_eq_fderiv] at chain
    change p.g.g (q.e z) (mfderiv 𝓘(ℝ,X) p.M.model q.e z u)
      (mfderiv 𝓘(ℝ,X) p.M.model q.e z v) = _
    have cast {a b : p.M} (e : a = b) (v w : Tangent p.M a) :
        p.g.g b (tangentSpaceCast p.M.model a b v) (tangentSpaceCast p.M.model a b w) =
          p.g.g a v w := by subst b; rfl
    rw [germ.symm.mfderiv_eq,chain]
    exact cast germ.self_of_nhds _ _
  have eq : q.patch.density z =
      Real.sqrt (LinearMap.BilinForm.toMatrix unitVec (B.comp L L)).det := by
    unfold Patch.density
    apply congrArg Real.sqrt
    apply congrArg Matrix.det
    ext i j
    rw [Matrix.of_apply,key,LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [eq,LinearMap.BilinForm.toMatrix_comp unitVec unitVec B L L,
    Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix]
  rw [show LinearMap.det L * (B.toMatrix unitVec).det * LinearMap.det L =
    (LinearMap.det L)^2 * (B.toMatrix unitVec).det by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  apply congrArg (|LinearMap.det L| * ·)
  apply congrArg Real.sqrt
  apply congrArg Matrix.det
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply]
  rfl

lemma finite (hi : IntegrableOn d.energy (ball 0 p.R \ {0})) :
    IntegrableOn (q.restrictAtlas d).energy (ball 0 q.patch.R) := by
  apply (q.restrictAtlas d).integrableOn_deleted_iff.mp
  have src : ball 0 q.r \ {0} ⊆ q.e.source := by rw [q.src]; exact sdiff_subset
  have inj : InjOn q.coord (ball 0 q.r \ {0}) := by
    intro x hx y hy e
    apply q.e.injOn (src hx) (src hy)
    rw [← q.right (src hx),← q.right (src hy),e]
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (measurableSet_ball.diff (measurableSet_singleton _))
    (fun z hz => (q.differentiable (src hz)).hasFDerivAt.hasFDerivWithinAt)
    inj d.energy).mp (hi.mono_set q.deleted_maps.image_subset)
  apply h.congr_fun _ (measurableSet_ball.diff (measurableSet_singleton _))
  intro z hz
  change |(fderiv ℝ q.coord z).det| • d.energy (q.coord z) =
    q.patch.density z * (q.restrictAtlas d).magnitude (q.e z) ^ 2
  rw [q.density (src hz),q.mag d (mem_image_of_mem q.e hz),BallAtlas.energy,
    q.right (src hz),smul_eq_mul,mul_assoc]

end NormalDisk

theorem of_normal_disks (existsDisk : ∀ p : BallChart, Nonempty (NormalDisk p)) :
    Specs.IndexGeometry.GEO12.removablePunctureOnBallType := by
  intro n G p d hi
  obtain ⟨q⟩ := existsDisk p
  obtain ⟨R,hr,hp,A,F,ho,b,g,hb,lie,hg,mg,dg⟩ :=
    removablePuncture (q.restrictAtlas d) (q.finite d hi)
  have sub : ball 0 R ⊆ ball (0 : X) q.r := ball_subset_ball hp.le
  let U := q.e '' (ball 0 R \ {0})
  have inc : U ⊆ q.W := image_mono (sdiff_subset_sdiff_left sub)
  have he : (q.e '' {z : X | 0 < ‖z‖ ∧ ‖z‖ < R}) = U := by
    unfold U
    congr 1
    ext
    simp [norm_pos_iff,and_comm]
  have extA := ho.1
  change ∃ u : d.I → p.M → Mat n,
    (∀ i, SmoothMatrix ((d.U i ∩ q.W) ∩ (q.e '' {z : X | 0 < ‖z‖ ∧ ‖z‖ < R})) (u i)) ∧
    (∀ i x, x ∈ (d.U i ∩ q.W) ∩ (q.e '' {z : X | 0 < ‖z‖ ∧ ‖z‖ < R}) →
      u i x ∈ G.carrier ∧ ∀ v, part A x v = transform (d.A i) (u i) x v) ∧
    (∀ i j x, x ∈ (d.U i ∩ q.W) ∩ (d.U j ∩ q.W) ∩
      (q.e '' {z : X | 0 < ‖z‖ ∧ ‖z‖ < R}) → d.t i j x * u j x = u i x) at extA
  rw [he] at extA
  obtain ⟨u,s,m,c⟩ := extA
  refine ⟨q.e,R,hr,by rw [q.src]; exact sub,q.sub,q.center,q.smooth,q.invSmooth,
    A,u,ho.2.1,?_,?_,?_,b,g,hb,lie,hg,mg,dg⟩
  · exact fun i a b => (s i a b).mono fun _ h => ⟨⟨h.1,inc h.2⟩,h.2⟩
  · exact fun i x h => m i x ⟨⟨h.1,inc h.2⟩,h.2⟩
  · exact fun i j x h => c i j x ⟨⟨⟨h.1.1,inc h.2⟩,⟨h.1.2,inc h.2⟩⟩,h.2⟩

namespace Plane
open scoped InnerProductSpace
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open SmoothManifolds.FrameData SmoothManifolds.BundleOperationsData
open SmoothManifolds.BundleMetrics
open P202.MetricData
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
abbrev E := Euclidean 4
open P202.ConnectionData (tangentBundle)
open SmoothManifolds (contDiffCompatible_of_germs LocalCoordinateExtension)
def L : X ≃L[ℝ] E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)
def H : X ≃ₜ ModelSpace 4 .euclidean := L.toHomeomorph.trans (Homeomorph.Set.univ E).symm

variable (p : BallChart)
def U : TopologicalSpace.Opens X := ⟨p.e.source,p.e.open_source⟩
def origin : U p := ⟨0,show (0 : X) ∈ p.e.source by rw [p.src]; exact Metric.mem_ball_self p.pos⟩
def k : ModelChart 4 .euclidean (U p) :=
  H.toOpenPartialHomeomorph.subtypeRestr (s := U p) ⟨origin p⟩
lemma allK (y : U p) : y ∈ (k p).source := by rw [k,OpenPartialHomeomorph.subtypeRestr_source]; exact mem_univ _
lemma atlasK : IsContDiffAtlas (⊤ : ℕ∞) {k p} := by
  refine ⟨fun y => ⟨_,rfl,allK p y⟩,?_⟩
  rintro a (rfl : a = k p) b (rfl : b = k p)
  apply contDiffCompatible_of_germs <;> intro x hx hy <;> exact LocalCoordinateExtension.self _ _ _
def S : SmoothManifold 4 .euclidean (U p) :=
  ⟨⟨inferInstance,inferInstance,_,(atlasK p).1⟩,⟨_,SmoothManifolds.maximalExtension_isMaximal (atlasK p)⟩⟩
lemma memK : k p ∈ (S p).smoothStructure.val :=
  SmoothManifolds.subset_maximalExtension (atlasK p) rfl

def idx : TangentIndex (S p) := ⟨k p,memK p⟩
lemma base (y : U p) : y ∈ (tangentBundle (S p)).baseSet (idx p) := by
  rw [(tangentRealization (S p)).baseSet]
  exact allK p y

def T (y : U p) := (tangentStructure (S p)).fiberCoordinates.equiv (k p) (memK p) y (allK p y)

lemma transSmooth (i : TangentIndex (S p)) (v : E) (y : U p)
    (hy : y ∈ (tangentBundle (S p)).baseSet i) :
    VectorSmoothAt (S p).smoothStructure.val
      (fun x => T p x (((tangentBundle (S p)).trivialization i).symm x v)) y := by
  apply (transitionVector_smoothAt (tangentBundle (S p)) i (idx p) v y hy (base p y)).congr
  filter_upwards with x
  rw [coordinateMap_of_mem _ _ _ (base p x),(tangentRealization (S p)).coordinates (idx p) x (allK p x)]
  rfl

lemma smoothVal (y : U p) : VectorSmoothAt (S p).smoothStructure.val (fun x => x.val) y := by
  suffices h : VectorSmoothAt (S p).smoothStructure.val (fun x => (k p x).val) y from
    h.postcomp L.symm.contDiff
  refine ⟨continuous_subtype_val.continuousAt.comp ?_,?_⟩
  · exact (k p).continuousOn.continuousAt ((k p).open_source.mem_nhds (allK p y))
  intro c hc hy
  exact (SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _ (S p).smoothStructure.property.1 y).2
    c hc (k p) (memK p) hy (allK p y)

def J (z : X) : X →L[ℝ] Tangent p.M (p.e z) := mfderiv 𝓘(ℝ,X) p.M.model p.e z
def B (z : X) : LinearMap.BilinForm ℝ X :=
  (p.g.g (p.e z)).compl₁₂ (J p z).toLinearMap (J p z).toLinearMap

lemma smoothB (u v : X) : ContDiffOn ℝ ∞ (fun z => B p z u v) p.e.source := by
  let V (w : X) (x : p.M) := tangentSpaceCast p.M.model (p.e (p.e.symm x)) x (J p (p.e.symm x) w)
  have eq (w : X) (z : X) (hz : z ∈ p.e.source) : V w (p.e z) = J p z w := by
    unfold V
    rw [p.e.left_inv hz]
    rfl
  have field (w : X) : VectorFieldOn p.M p.e.target (V w) := by
    let b : X → TangentBundle 𝓘(ℝ,X) X := fun z => ⟨z,w⟩
    have s := contMDiff_vectorSpace_iff_contDiff.mpr
      (show ContDiff ℝ ∞ (fun _ : X => w) from contDiff_const)
    intro x hx
    have dx := p.e.map_target hx
    have dt := (p.smooth.contMDiffAt (p.e.open_source.mem_nhds dx)).contMDiffAt_tangentMap
      (X := b (p.e.symm x)) (m := ∞) (by simp)
    apply ContMDiffAt.contMDiffWithinAt
    apply ((dt.comp _ s.contMDiffAt).comp x
      (p.invSmooth.contMDiffAt (p.e.open_target.mem_nhds hx))).congr_of_eventuallyEq
    filter_upwards [p.e.open_target.mem_nhds hx] with y hy
    obtain ⟨z,hz,rfl⟩ := p.e.image_source_eq_target.symm.subset hy
    rw [Function.comp_apply,p.e.left_inv hz,eq w z hz]
    rfl
  apply (contMDiffOn_iff_contDiffOn.mp ((p.g.smooth _ p.e.open_target _ _
    (field u) (field v)).comp p.smooth p.e.mapsTo)).congr
  intro z hz
  rw [Function.comp_apply,eq u z hz,eq v z hz]
  rfl

def frame (x : U p) := (T p x).trans L.symm.toLinearEquiv

def form (x : U p) := (B p x.val).comp (frame p x).toLinearMap (frame p x).toLinearMap

lemma frameGram (j l : Fin 4) (y : U p) :
    VectorSmoothAt (S p).smoothStructure.val
      (fun x => form p x ((T p x).symm (Pi.single j 1)) ((T p x).symm (Pi.single l 1))) y := by
  apply ((smoothVal p y).postcompOn p.e.open_source y.property
    (smoothB p (L.symm (Pi.single j 1)) (L.symm (Pi.single l 1)))).congr
  filter_upwards with x
  simp [form,frame,LinearMap.BilinForm.comp]

def metric : P202.MetricData.RiemannianMetric (S p) where
  form := form p
  symmetric _ _ _ := p.g.symm _ _ _
  positive x u hu := by
    apply p.g.positive
    have hd : p.e.MDifferentiable 𝓘(ℝ,X) p.M.model :=
      ⟨p.smooth.mdifferentiableOn (by simp),p.invSmooth.mdifferentiableOn (by simp)⟩
    have inj : Function.Injective (J p x.val) := hd.mfderiv_injective x.property
    exact (map_ne_zero_iff _ inj).mpr ((map_ne_zero_iff _ (frame p x).injective).mpr hu)
  smooth i j l y hy := by
    let u (j : Fin 4) (x : U p) := ((tangentBundle (S p)).trivialization i).symm x (Pi.single j 1)
    have eq (x : U p) := P202.Geometry.SmoothMetrics.bilinear_coordinates (V := SmoothManifolds.TangentData.TangentSpace (S p) x) (r := 4) (T p x) (form p x) (u j x) (u l x)
    change VectorSmoothAt (S p).smoothStructure.val (fun x => form p x (u j x) (u l x)) y
    rw [funext eq]
    apply VectorSmoothAt.sum
    intro a
    apply VectorSmoothAt.sum
    intro b
    have v := (transSmooth p i (Pi.single j 1) y hy).postcomp
      (ContinuousLinearMap.proj (R := ℝ) a).contDiff
    have w := (transSmooth p i (Pi.single l 1) y hy).postcomp
      (ContinuousLinearMap.proj (R := ℝ) b).contDiff
    exact (v.prod (w.prod (frameGram p a b y))).postcomp
      (contDiff_fst.mul (contDiff_snd.fst.mul contDiff_snd.snd))

open P202.ExponentialData P202.GeodesicData SmoothManifolds.MaximalFlowData
abbrev Fiber := SmoothManifolds.TangentData.TangentSpace (S p) (origin p)

lemma orthogonal (A : Fiber p ≃ₗ[ℝ] E)
    (ha : IsOrthonormalCoordinates (metric p) (origin p) A) (u v : X) :
    P202.MetricData.pairing (metric p) (origin p) (A.symm (L u)) (A.symm (L v)) = ⟪u,v⟫_ℝ := by
  rw [P202.Geometry.SmoothMetrics.bilinear_coordinates (V := Fiber p) A]
  unfold IsOrthonormalCoordinates at ha
  simp only [LinearEquiv.apply_symm_apply,ha,PiLp.inner_apply]
  simp [mul_ite,mul_comm,L]

def changeChart (c d : ModelChart 4 .euclidean (U p)) : OpenPartialHomeomorph X X :=
  (H.transOpenPartialHomeomorph (c.symm.trans d)).transHomeomorph H.symm

lemma changeSrc (c d : ModelChart 4 .euclidean (U p)) (z : X) :
    z ∈ (changeChart p c d).source ↔ H z ∈ c.target ∧ c.symm (H z) ∈ d.source := by
  simp [changeChart]

lemma changeSmooth (c d : ModelChart 4 .euclidean (U p))
    (hc : c ∈ (S p).smoothStructure.val) (hd : d ∈ (S p).smoothStructure.val) :
    ContDiffOn ℝ ∞ (changeChart p c d) (changeChart p c d).source := by
  intro z hz
  obtain ⟨hz',hw⟩ := (changeSrc p c d z).mp hz
  obtain ⟨W,ho,hm,F,hF,he⟩ :=
    (SmoothManifolds.manifoldContDiff_id (⊤ : ℕ∞) _ (S p).smoothStructure.property.1
      (c.symm (H z))).2 c hc d hd (c.map_target hz') hw
  dsimp only at hm
  rw [c.right_inv hz'] at hm
  have m : L z ∈ W := hm
  apply ContDiffAt.contDiffWithinAt
  apply (L.symm.contDiff.contDiffAt.comp z
    ((hF.contDiffAt (ho.mem_nhds m)).comp z L.contDiff.contDiffAt)).congr_of_eventuallyEq
  have ct := (c.symm.continuousOn.continuousAt (c.open_target.mem_nhds hz')).comp
    H.continuous.continuousAt
  filter_upwards [ct.eventually he,H.continuous.continuousAt.preimage_mem_nhds
    (c.open_target.mem_nhds hz')] with x h hx
  change F (c (c.symm (H x))).val = (d (c.symm (H x))).val at h
  rw [c.right_inv hx] at h
  exact congrArg L.symm h.symm

def coord (d : ModelChart 4 .euclidean (U p)) := changeChart p d (k p)

lemma coord_mem (d : ModelChart 4 .euclidean (U p)) (z : X) :
    coord p d z ∈ p.e.source := (d.symm (H z)).property

lemma invSmooth (d : ModelChart 4 .euclidean (U p)) (hd : d ∈ (S p).smoothStructure.val) :
    ContDiffOn ℝ ∞ (coord p d).symm (coord p d).target :=
  changeSmooth p (k p) d (memK p) hd

variable (F : CurveFamily (Phase (S p))) (A : Fiber p ≃ₗ[ℝ] E) {R : ℝ}
  (d : ModelChart 4 .euclidean (U p))

lemma reach (hd : IsNormalChart (metric p) F (origin p) A R d)
    {z : X} (hz : z ∈ (coord p d).source) :
    (⟨origin p,A.symm (L z)⟩ : Phase (S p)) ∈ exponentialDomain F ∧
    fiberExponential F (origin p) (A.symm (L z)) = d.symm (H z) := by
  have h := ((changeSrc p d (k p) z).mp hz).1
  rw [hd.2.2.2.2.1] at h
  exact hd.2.2.2.2.2 (H z) h

def raw (x : E) : E :=
  (k p (fiberExponential F (origin p) ((T p (origin p)).symm x))).val

def input : X ≃L[ℝ] E :=
  ((L.toLinearEquiv.trans A.symm).trans (T p (origin p))).toContinuousLinearEquiv

lemma raw_derivative (hd : IsNormalChart (metric p) F (origin p) A R d)
    {z : X} (hz : z ∈ (coord p d).source) (w : X) :
    fderiv ℝ (raw p F) (input p A z) (input p A w) = L (fderiv ℝ (coord p d) z w) := by
  let P := input p A
  have germ : raw p F =ᶠ[𝓝 (P z)] L ∘ (coord p d) ∘ P.symm := by
    have m : P.symm (P z) ∈ (coord p d).source := by rwa [P.symm_apply_apply]
    filter_upwards [P.symm.continuous.continuousAt.preimage_mem_nhds
      ((coord p d).open_source.mem_nhds m)] with x hx
    obtain ⟨y,rfl⟩ := P.surjective x
    change P.symm (P y) ∈ (coord p d).source at hx
    rw [P.symm_apply_apply] at hx
    simp only [Function.comp_apply,P.symm_apply_apply]
    change (k p (fiberExponential F (origin p)
      ((T p (origin p)).symm (T p (origin p) (A.symm (L y)))))).val = _
    rw [LinearEquiv.symm_apply_apply,(reach p F A d hd hx).2]
    rfl
  have dif : DifferentiableAt ℝ (coord p d) (P.symm (P z)) := by
    rw [P.symm_apply_apply]
    exact ((changeSmooth p d (k p) hd.2.1 (memK p)).contDiffAt
      ((coord p d).open_source.mem_nhds hz)).differentiableAt (by simp)
  change fderiv ℝ (raw p F) (P z) (P w) = _
  rw [germ.fderiv_eq,fderiv_comp _ L.differentiableAt (dif.comp _ P.symm.differentiableAt),
    fderiv_comp _ dif P.symm.differentiableAt]
  simp only [ContinuousLinearMap.comp_apply,L.hasFDerivAt.fderiv,P.symm.hasFDerivAt.fderiv,ContinuousLinearEquiv.coe_coe,P.symm_apply_apply]

def Dexp (z : X) :=
  P202.GaussData.fiberDifferential F (origin p) (A.symm (L z))
    (k p) (memK p) (allK p _) (k p) (memK p) (allK p _)

lemma converted (hd : IsNormalChart (metric p) F (origin p) A R d)
    {z : X} (hz : z ∈ (coord p d).source) (w : X) :
    frame p (fiberExponential F (origin p) (A.symm (L z)))
      (Dexp p F A z (A.symm (L w))) = fderiv ℝ (coord p d) z w := by
  let y := fiberExponential F (origin p) (A.symm (L z))
  change L.symm (T p y ((T p y).symm
    (fderiv ℝ (raw p F) (input p A z) (input p A w)))) = _
  rw [LinearEquiv.apply_symm_apply,raw_derivative p F A d hd hz,L.symm_apply_apply]

lemma gaussChart :
    ∃ e : OpenPartialHomeomorph X X, (0 : X) ∈ e.source ∧ e 0 = 0 ∧
      MapsTo e e.source p.e.source ∧ ContDiffOn ℝ ∞ e e.source ∧
      ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ z ∈ e.source, ∀ w : X,
        B p (e z) (fderiv ℝ e z z) (fderiv ℝ e z w) = ⟪z,w⟫_ℝ := by
  obtain ⟨C,G,_,_,gauss,charts,_⟩ := Geo0701.C0107.gauss_normal (S p) (metric p)
  obtain ⟨A',r,R',d',ha,_,_,hd,_⟩ := charts (origin p)
  have zero : d' (origin p) = H 0 := Subtype.ext (hd.2.2.2.1.trans (map_zero L).symm)
  refine ⟨coord p d',?_,?_,fun z _ => coord_mem p d' z,
    changeSmooth p d' (k p) hd.2.1 (memK p),invSmooth p d' hd.2.1,?_⟩
  · apply (changeSrc p d' (k p) 0).mpr
    exact ⟨zero ▸ d'.map_source hd.2.2.1,allK p _⟩
  · change (d'.symm (H 0)).val = 0
    rw [← zero,d'.left_inv hd.2.2.1]
    rfl
  intro z hz w
  let y := fiberExponential G (origin p) (A'.symm (L z))
  have h := gauss (origin p) _ (reach p G A' d' hd hz).1
    (k p) (memK p) (allK p _) (k p) (memK p) (allK p _) (A'.symm (L w))
  have eq := h.trans (orthogonal p A' ha z w)
  change B p y.val (frame p y (Dexp p G A' z (A'.symm (L z))))
    (frame p y (Dexp p G A' z (A'.symm (L w)))) = _ at eq
  have ey : y.val = coord p d' z := congrArg Subtype.val (reach p G A' d' hd hz).2
  rw [converted p G A' d' hd hz,converted p G A' d' hd hz,ey] at eq
  exact eq

lemma disk : Nonempty (NormalDisk p) := by
  obtain ⟨e,h0,hc,m,hs,hi,hg⟩ := gaussChart p
  let q := e.trans p.e
  have hq : (0 : X) ∈ q.source := ⟨h0,m h0⟩
  have sq : ContMDiffOn 𝓘(ℝ,X) p.M.model ∞ q q.source :=
    p.smooth.comp ((contMDiffOn_iff_contDiffOn.mpr hs).mono inter_subset_left)
      (fun _ h => h.2)
  have iq : ContMDiffOn p.M.model 𝓘(ℝ,X) ∞ q.symm q.target :=
    (contMDiffOn_iff_contDiffOn.mpr hi).comp (p.invSmooth.mono inter_subset_left)
      (fun _ h => h.2)
  apply NormalDisk.of_gauss q hq (congrArg p.e hc) sq iq
  intro z hz w
  have chain := mfderiv_comp z
    ((p.smooth.contMDiffAt (p.e.open_source.mem_nhds (m hz.1))).mdifferentiableAt (by simp))
    ((hs.contDiffAt (e.open_source.mem_nhds hz.1)).differentiableAt (by simp)).mdifferentiableAt
  rw [mfderiv_eq_fderiv] at chain
  change p.g.g (p.e (e z)) (mfderiv 𝓘(ℝ,X) p.M.model (p.e ∘ e) z z)
    (mfderiv 𝓘(ℝ,X) p.M.model (p.e ∘ e) z w) = _
  rw [chain]
  exact hg z hz.1 w

end Plane
end Removal

/-- D02.04 in an arbitrary smooth ball chart with the original deleted atlas. -/
theorem removablePunctureOnBall : Specs.IndexGeometry.GEO12.removablePunctureOnBallType :=
  Removal.of_normal_disks Removal.Plane.disk

end IndexGeometry.GEO12
