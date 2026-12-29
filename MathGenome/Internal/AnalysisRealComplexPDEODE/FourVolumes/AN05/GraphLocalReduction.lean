import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Maximal
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GraphTrace
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.NormalSymbol
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GraphLocalReduction
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.BoundaryAdjoint
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GraphSmoothing
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open MeasureTheory TopologicalSpace Set
open scoped ContDiff Manifold Topology
namespace FourVolumes.AN05.D01_GRAPH
variable {n q : ℕ} {Ω : Opens (Cn n)} {φ r : Cn n → ℝ}

theorem reassemble (hb : Bornology.IsBounded (Ω : Set (Cn n)))
    (v : WeightedL2 Ω φ (q+1))
    (h : ∀ p ∈ closure (Ω : Set (Cn n)), LocalApprox Ω φ q v p) :
    v ∈ approximable Ω φ q := by
  classical
  let K := closure (Ω : Set (Cn n))
  choose U ho hp ha using fun p : K => h p p.property
  obtain ⟨s,hs⟩ := hb.isCompact_closure.elim_finite_subcover U ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hp ⟨x,hx⟩⟩)
  obtain ⟨f,hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Cn n)
    (show IsClosed K from isClosed_closure) (fun i : s => U i.val) (fun i => ho i.val)
    (by
      intro x hx
      obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp (hs hx)
      exact mem_iUnion.mpr ⟨⟨i,hi⟩,hx'⟩)
  choose u hu he using fun i : s =>
    ha i.val (f i) (contMDiff_iff_contDiff.mp (f i).contMDiff) (hf i)
  have eq : ∑ i, u i = v := by
    apply Lp.ext
    have hz : ∀ᵐ z ∂weightedMeasure Ω φ, z ∈ (Ω : Set (Cn n)) :=
      withDensity_absolutelyContinuous _ _ (ae_restrict_mem Ω.isOpen.measurableSet)
    filter_upwards [hz, ae_all_iff.mpr he, Lp.coeFn_finsetSum Finset.univ u] with z hΩ hz' hz''
    rw [hz'', Finset.sum_apply]
    simp_rw [hz']
    have one := f.sum_eq_one (subset_closure hΩ)
    rw [finsum_eq_sum_of_fintype] at one
    rw [← Finset.sum_smul, one, one_smul]
  rw [← eq]
  exact (approximable Ω φ q).sum_mem (fun i _ => hu i)

/-- The only use of the smooth adjoint criterion in the final extraction is
to recover the pointwise boundary equations from graph membership. -/
theorem density_of_local
    (loc : ∀ {n q : ℕ} (Ω : Opens (Cn n)) (r φ : Cn n → ℝ),
      q + 1 ≤ n → SmoothBoundedDomain (n := n) Ω → IsDefiningFunction ∞ Ω r →
      UpToClosure 2 Ω φ → ∀ x ∈ jointGraph Ω φ q,
      ∀ p ∈ closure (Ω : Set (Cn n)), LocalApprox Ω φ q x.1 p) :
    Expected.graphDensity := by
  intro n q Ω r φ hq hΩ hr hφ v a b ha hb ε hε
  obtain ⟨a',b',⟨ha',hb'⟩,hc⟩ := reassemble hΩ.2.1 v
    (loc Ω r φ hq hΩ hr hφ (v,a,b) ⟨ha,hb⟩)
  have ea := (hilbertDelBarAdjoint Ω φ q).mem_graph_snd_inj ha' ha rfl
  have eb := (maximalDelBar Ω φ (q+1)).mem_graph_snd_inj hb' hb rfl
  change a' = a at ea
  change b' = b at eb
  subst a'
  subst b'
  change (v,a,b) ∈ closure (smoothGraph Ω φ q : Set (Triple Ω φ q)) at hc
  obtain ⟨⟨w,c,d⟩,⟨⟨hw,hd⟩,u,hu,hm,he⟩,hlt⟩ := Metric.mem_closure_iff.mp hc ε hε
  change hm.toLp u = w at he
  subst w
  have hs : ∀ I, UpToClosure ∞ Ω (fun z => u z I) := fun I =>
    ⟨(hu I).continuous.continuousOn, (hu I).contDiffOn, fun j hj =>
      ⟨_, ((hu I).continuous_iteratedFDeriv hj).continuousOn, fun _ _ => rfl⟩⟩
  obtain ⟨hm',_,iffdom,_⟩ := BoundaryAdjoint.smoothAdjoint Ω r φ hq hΩ hr hφ u hs
  refine ⟨u,hs,iffdom.mp ?_,hm,c,d,hw,hd, (dist_comm _ _).trans_lt hlt⟩
  obtain ⟨y,hy,_⟩ := (LinearPMap.mem_graph_iff _).mp hw
  exact (show (y : WeightedL2 Ω φ (q+1)) = hm'.toLp u from hy) ▸ y.property

open Tangential GraphSmoothing
open scoped ENNReal

theorem exists_kernel (d : ℕ) : ∃ ρ : X d → ℝ, Kernel ρ := by
  obtain ⟨f,_,hc,hd,hr,h0⟩ := exists_contDiff_tsupport_subset
    (n := ⊤) (show (univ : Set (X d)) ∈ 𝓝 0 from Filter.univ_mem)
  have hn : 0 ≤ f := fun x => (hr (mem_range_self x)).1
  have hp : 0 < ∫ x, f x :=
    hd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hn (h0 ▸ one_ne_zero : f 0 ≠ 0)
  refine ⟨fun x => (∫ z, f z)⁻¹ • f x, hd.const_smul _, hc.smul_left (f := fun _ => (∫ z, f z)⁻¹),
    fun x => mul_nonneg (inv_nonneg.mpr hp.le) (hn x), ?_⟩
  rw [integral_smul, smul_eq_mul, inv_mul_cancel₀ hp.ne']

abbrev StripL2 (d m : ℕ) (a : ℝ) := Lp (Fiber m) 2 (μ d a)

variable {d m l : ℕ} {a b : ℝ}

private theorem lp_of_error {f g : Field d m} {δ : ℝ} (hg : MemLp g 2 (μ d a))
    (he : eLpNorm (f - g) 2 (μ d a) < ENNReal.ofReal δ) :
    MemLp f 2 (μ d a) := by
  have h : MemLp (f - g) 2 (μ d a) :=
    he.trans_le le_top
  simpa using h.add hg

/-- Reconstruction takes the field and the two split outputs as independent
L² inputs. Its continuity transfers simultaneous approximation. -/
theorem transfer_strip (sm : GraphSmoothing.Expected.smoothing)
    (hb : 0 < b) (hba : b < a) {K : Set (X d)} (hK : IsCompact K)
    {U : Set (Chart d)} (ho : IsOpen U) (hKU : K ×ˢ Icc (-b) 0 ⊆ U)
    (hU : U ⊆ {p | -a < p.2}) (N : Set (Fin m))
    (F : Fin d → Coeff d m m) (G : Fin d → Coeff d m l)
    (c : Coeff d m m) (e : Coeff d m l)
    (hF : ∀ i, SmoothNear a K (F i)) (hG : ∀ i, SmoothNear a K (G i))
    (hc : BoundedZero a c) (he : BoundedZero a e)
    {v w : Field d m} {y : Field d l}
    (hv : Supported a b K v) (ht : TraceFree a N v)
    (hw : Graph a (ContinuousLinearMap.id ℝ _) F c v w) (hy : Graph a 0 G e v y)
    (R : StripL2 d m a × StripL2 d m a × StripL2 d l a → Triple Ω φ q)
    (hR : Continuous R)
    (hs : ∀ u, SmoothApprox N U u →
      let f := applySystem (ContinuousLinearMap.id ℝ _) F c u
      let g := applySystem 0 G e u
      ∀ (h₁ : MemLp u 2 (μ d a)) (h₂ : MemLp f 2 (μ d a)) (h₃ : MemLp g 2 (μ d a)),
        R (h₁.toLp u,h₂.toLp f,h₃.toLp g) ∈ smoothGraph Ω φ q) :
    R (hw.1.toLp v,hw.2.1.toLp w,hy.2.1.toLp y) ∈
      (smoothGraph Ω φ q).topologicalClosure := by
  obtain ⟨ρ,hρ⟩ := exists_kernel d
  have H := (sm hb hba hK ho hKU hU hρ N F G c e hF hG hc he hv ht hw hy).2.2.2.2
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp
    (hR.continuousAt (x := (hw.1.toLp v,hw.2.1.toLp w,hy.2.1.toLp y))) ε hε
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := H (.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  have hmem := hs u hu (lp_of_error hw.1 h₁)
    (lp_of_error hw.2.1 h₂)
    (lp_of_error hy.2.1 h₃)
  refine ⟨_,hmem,?_⟩
  rw [dist_comm]
  apply hclose
  rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
  refine ⟨?_,?_,?_⟩
  all_goals
    apply (ENNReal.ofReal_lt_ofReal_iff hδ).mp
    rwa [← edist_dist, Lp.edist_toLp_toLp]


/-- The endpoint representative extends continuously by zero at the artificial
lower edge because the original pairing already vanishes on a lower strip. -/
theorem extend_endpoint (hb : 0 < b) (hba : b < a) {g D : ℝ → ℂ}
    (h : GraphTrace.Endpoint a g D 0)
    (hz : g =ᵐ[volume.restrict (Ioo (-a) (-b))] 0) :
    ∃ G : ℝ → ℂ, ContinuousOn G (Iic 0) ∧ G 0 = 0 ∧
      (fun t => if -a < t then g t else 0) =ᵐ[volume.restrict (Iio 0)] G := by
  have ha := hb.trans hba
  have hneg := neg_lt_zero.mpr ha
  have hcut := neg_lt_zero.mpr hb
  have hD : IntegrableOn D (Ioo (-a) 0) := by
    have hd : MemLp D 2 (volume.restrict (Ioo (-a) 0)) := h.2.1
    exact hd.integrable (by norm_num)
  let H := fun t => -(∫ x in t..(0 : ℝ), D x)
  have hcont : ContinuousOn H (Icc (-a) 0) := by
    have hi : IntegrableOn D (uIcc (-a) 0) := by
      rw [uIcc_of_le hneg.le, IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact hD
    have hc := (intervalIntegral.continuousOn_primitive_interval_left hi).neg
    rw [uIcc_of_le hneg.le] at hc
    exact hc
  have he : g =ᵐ[volume.restrict (Ioo (-a) 0)] H := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, h.2.2] with t ht ht'
    dsimp [H]
    rw [intervalIntegral.integral_of_le ht.2.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact eq_neg_of_add_eq_zero_left ht'.symm
  have hend : H (-a) = 0 := by
    have he' : H =ᵐ[volume.restrict (Ioo (-a) (-b))] 0 :=
      Filter.EventuallyEq.trans (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hcut.le) he.symm) hz
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at he'
    exact Measure.eqOn_Icc_of_ae_eq volume (neg_lt_neg hba).ne he'
      (hcont.mono (Icc_subset_Icc_right hcut.le)) continuousOn_const
      (left_mem_Icc.mpr (neg_lt_neg hba).le)
  refine ⟨fun t => H (max (-a) t), hcont.comp
    (continuous_const.max continuous_id).continuousOn
    (fun t ht => ⟨le_max_left _ _, max_le hneg.le ht⟩), ?_, ?_⟩
  · simp [max_eq_right hneg.le,H]
  · rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp he] with t ht ht'
    by_cases hlt : -a < t
    · simpa only [ite_eq_left hlt,max_eq_right hlt.le] using ht ⟨hlt,ht'⟩
    · simp only [ite_eq_right hlt,max_eq_left (not_lt.mp hlt),hend]

theorem traceFree_of_endpoints (hb : 0 < b) (hba : b < a) {K : Set (X d)}
    {v : Field d m} (hv : Supported a b K v) {N : Set (Fin m)}
    (h : ∀ i ∈ N, ∀ ψ : X d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∃ D, GraphTrace.Endpoint a (fun t => ∫ x, ψ x • v (x,t) i) D 0) :
    TraceFree a N v := by
  intro i hi ψ hψ hc
  obtain ⟨D,hD⟩ := h i hi ψ hψ hc
  have hstrip : ∀ᵐ p ∂(volume : Measure (X d)).prod (volume : Measure ℝ),
      p ∈ strip d a → p.2 < -b → v p = 0 :=
    (ae_restrict_iff' (measurable_snd measurableSet_Ioo)).mp hv.2
  have hs := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hstrip)
  have hz : (fun t => ∫ x, ψ x • v (x,t) i) =ᵐ[volume.restrict (Ioo (-a) (-b))] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hs] with t ht ht'
    have he : (fun x => ψ x • v (x,t) i) =ᵐ[volume] 0 := by
      filter_upwards [ht] with x hx
      have hx' : v (x,t) = 0 := hx ⟨ht'.1,ht'.2.trans (neg_lt_zero.mpr hb)⟩ ht'.2
      simp [hx']
    exact (integral_congr_ae he).trans (by simp)
  obtain ⟨G,hG,h0,he⟩ := extend_endpoint hb hba hD hz
  refine ⟨G,hG,h0,Filter.EventuallyEq.trans (Filter.Eventually.of_forall ?_) he⟩
  intro t
  by_cases ht : -a < t <;> simp [entry,ht]


theorem jointGraph_closed (hφ : ContinuousOn φ Ω) :
    IsClosed (jointGraph Ω φ q : Set (Triple Ω φ q)) := by
  have hT := LinearPMap.adjoint_isClosed (Maximal.maximalProperties Ω φ hφ q).2.1
  have hS := (Maximal.maximalProperties Ω φ hφ (q+1)).2.2.1
  exact (IsClosed.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd)) hT).inter
    (hS.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

theorem approximable_of_mem_closure (hφ : ContinuousOn φ Ω) (x : Triple Ω φ q)
    (hx : x ∈ (smoothGraph Ω φ q).topologicalClosure) : x.1 ∈ approximable Ω φ q :=
  ⟨x.2.1,x.2.2,closure_minimal (s := (smoothGraph Ω φ q : Set (Triple Ω φ q)))
    (fun _ h => h.1) (jointGraph_closed hφ) hx, hx⟩

section Smooth
open scoped ComplexConjugate
local notation "V" => lebesgueVolume n
local notation "W" => weightedMeasure Ω φ

private theorem locInt (f : C(Cn n, ℂ)) : LocallyIntegrableOn f Ω V :=
  (f.continuous.locallyIntegrable (μ := volume)).locallyIntegrableOn _

private theorem testInt (t : SmoothTest Ω ℂ) (f : C(Cn n, ℂ)) :
    Integrable (fun z => t z * f z) V :=
  t.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) (locInt f)

private def regC (Ω : Opens (Cn n)) : C(Cn n, ℂ) →ₗ[ℂ] ScalarDistribution Ω ℂ where
  toFun f := regularDistribution Ω f (locInt f)
  map_add' f g := by
    ext t
    simp only [regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral (locInt _),
      add_apply, ContinuousLinearMap.mul_apply', ContinuousMap.add_apply,
      mul_add, integral_add (testInt t f) (testInt t g)]
  map_smul' c f := by
    ext t
    simp only [regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral (locInt _),
      RingHom.id_apply, smul_apply, ContinuousMap.smul_apply, map_smul, integral_smul]

private theorem regC_apply (f : C(Cn n, ℂ)) (t : SmoothTest Ω ℂ) :
    regC Ω f t = ∫ z, t z * f z ∂V :=
  TestFunction.integralAgainstBilinCLM_eq_integral (locInt f)

private def df (f : C(Cn n, ℂ)) (hf : ContDiff ℝ ∞ f) (v : Cn n) : C(Cn n, ℂ) :=
  ⟨fun z => fderiv ℝ f z v, (hf.continuous_fderiv (by simp)).clm_apply continuous_const⟩

private theorem regC_deriv (f : C(Cn n, ℂ)) (hf : ContDiff ℝ ∞ f) (v : Cn n) :
    regC Ω (df f hf v) = distDeriv v (regC Ω f) := by
  ext t
  have he (z : Cn n) : (TestFunction.lineDerivCLM ℂ v t : SmoothTest Ω ℂ) z =
      fderiv ℝ t z v := by
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      (t.contDiff.differentiable (by simp) z).lineDeriv_eq_fderiv]
  simp only [distDeriv, neg_apply, ContinuousLinearMap.comp_apply, regC_apply, he, lebesgueVolume]
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := ⇑t) (g := ⇑f)
    (v := v) _ (testInt t (df f hf v)) (testInt t f)
    (fun x _ => t.contDiff.differentiable (by simp) x) (fun x _ => hf.differentiable (by simp) x)
  simpa only [he, lebesgueVolume] using testInt (TestFunction.lineDerivCLM ℂ v t) f

private def barC (j : Fin n) (f : C(Cn n, ℂ)) (hf : ContDiff ℝ ∞ f) : C(Cn n, ℂ) :=
  (2 : ℂ)⁻¹ • (df f hf (Pi.single j 1) + Complex.I • df f hf (Pi.single j Complex.I))

private theorem regC_bar (j : Fin n) (f : C(Cn n, ℂ)) (hf : ContDiff ℝ ∞ f) :
    regC Ω (barC j f hf) = distZBar j (regC Ω f) := by
  simp only [barC, map_smul, map_add, regC_deriv, distZBar, distX, distY]

private theorem barC_apply (j : Fin n) (f : C(Cn n, ℂ)) (hf : ContDiff ℝ ∞ f) (z : Cn n) :
    barC j f hf z = partialZBar j f z := by
  simp [barC, df, partialZBar, partialX, partialY,
    (hf.differentiable (by simp) z).lineDeriv_eq_fderiv, div_eq_mul_inv, mul_comm]

theorem continuous_memLp {E : Type} [NormedAddCommGroup E] [SecondCountableTopology E]
    (hb : Bornology.IsBounded (Ω : Set (Cn n))) (hφ : ContinuousOn φ (closure (Ω : Set (Cn n))))
    {f : Cn n → E} (hf : Continuous f) : MemLp f 2 W := by
  have hw : IsFiniteMeasure W := by
    apply isFiniteMeasure_withDensity
    have hi : IntegrableOn (fun z => Real.exp (-φ z)) Ω volume :=
      (hφ.neg.rexp.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
    exact (lintegral_ofReal_ne_top_iff_integrable hi.1
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).2 hi
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  exact withDensity_absolutelyContinuous _ _ ((ae_restrict_mem Ω.isOpen.measurableSet).mono
    fun z hz => hC z (subset_closure hz))

def coeffs (u : Cn n → AntiFiber n q) : FunctionForm n :=
  fun I J z => antiCoord q I J (u z)

def exterior (u : Cn n → AntiFiber n q) (z : Cn n) : AntiFiber n (q+1) :=
  WithLp.toLp 2 fun J => formDelBar (coeffs u) ∅ J.val z

private theorem coeffs_smooth {u : Cn n → AntiFiber n q}
    (hu : ∀ I, ContDiff ℝ ∞ (fun z => u z I)) (I J : Finset (Fin n)) :
    ContDiff ℝ ∞ (coeffs u I J) := by
  unfold coeffs antiCoord
  split
  · exact hu _
  · exact contDiff_const

private theorem coeffs_exterior (u : Cn n → AntiFiber n q) :
    coeffs (exterior u) = formDelBar (coeffs u) := by
  funext I J
  unfold coeffs antiCoord
  split
  · next h => obtain ⟨rfl,_⟩ := h; rfl
  · next h =>
      symm
      change _ = (0 : Cn n → ℂ)
      simp only [formDelBar, formDerivative, Finset.sum_apply, FormCalculus.createBar]
      apply Finset.sum_eq_zero
      intro j _
      split
      · next hj =>
          have he : ¬(I = ∅ ∧ (J.erase j).card = q) := by
            rw [Finset.card_erase_of_mem hj]
            have := Finset.card_pos.mpr ⟨j,hj⟩
            exact fun e => h ⟨e.1, by omega⟩
          simp [he]
          right
          funext z
          simp [partialZBar,partialX,partialY,lineDeriv]
      · rfl

private def exteriorC {u : Cn n → AntiFiber n q}
    (hu : ∀ I, ContDiff ℝ ∞ (fun z => u z I)) (I J : Finset (Fin n)) : C(Cn n, ℂ) :=
  ∑ j : Fin n, if j ∈ J then
    ((-1 : ℂ)^I.card * FormCalculus.rankSign j J) •
      barC j ⟨coeffs u I (J.erase j), (coeffs_smooth hu I _).continuous⟩
        (coeffs_smooth hu I _) else 0

private theorem exteriorC_eq {u : Cn n → AntiFiber n q}
    (hu : ∀ I, ContDiff ℝ ∞ (fun z => u z I)) (I J : Finset (Fin n)) :
    ⇑(exteriorC hu I J) = coeffs (exterior u) I J := by
  rw [coeffs_exterior]
  funext z
  simp only [exteriorC, ContinuousMap.sum_apply, formDelBar, formDerivative,
    Finset.sum_apply, FormCalculus.createBar]
  apply Finset.sum_congr rfl
  intro j _
  split
  · rw [ContinuousMap.smul_apply, barC_apply]
    rfl
  · rfl

theorem exterior_continuous {u : Cn n → AntiFiber n q}
    (hu : ∀ I, ContDiff ℝ ∞ (fun z => u z I)) : Continuous (exterior u) := by
  apply (PiLp.continuous_toLp 2 (fun _ : AntiIndex n (q+1) => ℂ)).comp
  apply continuous_pi
  intro J
  have h := (exteriorC hu ∅ J.val).continuous
  rw [exteriorC_eq, coeffs_exterior] at h
  exact h

private theorem repC {u : Cn n → AntiFiber n q} (hm : MemLp u 2 W)
    (a : CoordForm n C(Cn n, ℂ)) (ha : ∀ I J, ⇑(a I J) = coeffs u I J) :
    RepresentsAnti Ω (hm.toLp u) (fun I J => regC Ω (a I J)) := by
  intro I J
  refine ⟨a I J, locInt _, ?_, rfl⟩
  rw [ha]
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [hx]
  rfl

theorem exterior_graph (hφ : ContinuousOn φ Ω) {u : Cn n → AntiFiber n q}
    (hu : ∀ I, ContDiff ℝ ∞ (fun z => u z I))
    (hm : MemLp u 2 W) (hd : MemLp (exterior u) 2 W) :
    (hm.toLp u,hd.toLp (exterior u)) ∈ (maximalDelBar Ω φ q).graph := by
  rw [Maximal.graphEq hφ]
  let a : CoordForm n C(Cn n, ℂ) :=
    fun I J => ⟨coeffs u I J, (coeffs_smooth hu I J).continuous⟩
  refine ⟨_, repC hm a (fun _ _ => rfl), ?_⟩
  have h := repC hd (exteriorC hu) (exteriorC_eq hu)
  convert h using 1
  funext I J
  simp only [distDelBar, formDerivative, Finset.sum_apply, FormCalculus.createBar,
    exteriorC, map_sum, apply_ite (regC Ω), map_smul, regC_bar, map_zero]
  rfl

/-- Pointwise verification on a smooth chart suffices for membership in the
smooth graph. No derivative conditions are needed on representatives outside Ω. -/
theorem smoothGraph_of_images (adj : BoundaryAdjoint.Expected.smoothAdjoint)
    (hq : q + 1 ≤ n) (hΩ : SmoothBoundedDomain (n := n) Ω)
    (hr : IsDefiningFunction ∞ Ω r) (hφ : UpToClosure 2 Ω φ)
    (x : Triple Ω φ q) (u : Cn n → AntiFiber n (q+1))
    (hu : ∀ I, ContDiff ℝ ∞ (fun z => u z I)) (hb : adjointBoundary Ω r u)
    (hv : ⇑x.1 =ᵐ[W] u) (ha : ⇑x.2.1 =ᵐ[W] formalAdjoint φ u)
    (hd : ⇑x.2.2 =ᵐ[W] exterior u) : x ∈ smoothGraph Ω φ q := by
  have hs : ∀ I, UpToClosure ∞ Ω (fun z => u z I) := fun I =>
    ⟨(hu I).continuous.continuousOn, (hu I).contDiffOn, fun j hj =>
      ⟨_, ((hu I).continuous_iteratedFDeriv hj).continuousOn, fun _ _ => rfl⟩⟩
  obtain ⟨hm,hf,hi,he⟩ := adj Ω r φ hq hΩ hr hφ u hs
  have hext := continuous_memLp hΩ.2.1 hφ.1 (exterior_continuous hu)
  have h₁ : hm.toLp u = x.1 := Lp.ext (hm.coeFn_toLp.trans hv.symm)
  have h₂ : hf.toLp (formalAdjoint φ u) = x.2.1 := Lp.ext (hf.coeFn_toLp.trans ha.symm)
  have h₃ : hext.toLp (exterior u) = x.2.2 := Lp.ext (hext.coeFn_toLp.trans hd.symm)
  refine ⟨⟨?_,?_⟩,u,hu,hm,h₁⟩
  · exact (LinearPMap.mem_graph_iff _).mpr
      ⟨⟨_,hi.mpr hb⟩,h₁,(he (hi.mpr hb)).trans h₂⟩
  · have h := exterior_graph (hφ.1.mono subset_closure) hu hm hext
    rw [h₁,h₃] at h
    exact h

end Smooth

section Reconstruction
variable {X Y E H : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ν : Measure X} {σ : Measure Y} {S : Set X}

/-- Change coordinates on S, apply the matrix field, and extend by zero.
The bound on the pushed measure and the uniform matrix bound are independent. -/
theorem continuous_lift (hs : MeasurableSet S)
    {h : X → Y} (hh : AEMeasurable h (ν.restrict S))
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (hm : (ν.restrict S).map h ≤ c • σ)
    (A : X → E →L[ℝ] H) (ha : AEStronglyMeasurable A (ν.restrict S))
    {M : ℝ} (hb : ∀ᵐ x ∂ν.restrict S, ‖A x‖ ≤ M) :
    ∃ R : Lp E 2 σ → Lp H 2 ν, Continuous R ∧
      ∀ f : Y → E, ∀ hf : MemLp f 2 σ,
        ⇑(R (hf.toLp f)) =ᵐ[ν] S.indicator (fun x => A x (f (h x))) := by
  let B := fun (f : Y → E) (x : X) => A x (f (h x))
  have bound (f : Y → E) (hf : MemLp f 2 σ) :
      MemLp (S.indicator (B f)) 2 ν ∧
      eLpNorm (S.indicator (B f)) 2 ν ≤
        (ENNReal.ofReal M * c ^ (1 / (2 : ℝ≥0∞)).toReal) * eLpNorm f 2 σ := by
    have hp := hf.of_measure_le_smul hc hm
    have hg := hp.comp_of_map hh
    have hB : AEStronglyMeasurable (B f) (ν.restrict S) :=
      (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (ha.prodMk hg.aestronglyMeasurable)
    have hn : ∀ᵐ x ∂ν.restrict S, ‖B f x‖ ≤ M * ‖(f ∘ h) x‖ := by
      filter_upwards [hb] with x hx
      exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    refine ⟨(memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (hg.of_le_mul hB hn),?_⟩
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, mul_assoc]
    apply (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hB hn _).trans
    rw [← eLpNorm_map_measure hp.aestronglyMeasurable hh]
    exact mul_le_mul_right (eLpNorm_le_of_measure_le_smul hm) _
  let R := fun f : Lp E 2 σ => (bound f (Lp.memLp f)).1.toLp _
  refine ⟨R,?_,?_⟩
  · let K := ENNReal.ofReal M * c ^ (1 / (2 : ℝ≥0∞)).toReal
    have hk : K ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hc)
    suffices LipschitzWith K.toNNReal R from this.continuous
    intro f g
    dsimp [R]
    rw [Lp.edist_toLp_toLp, ENNReal.coe_toNNReal hk,Lp.edist_def]
    have he : S.indicator (B (⇑f - ⇑g)) = S.indicator (B f) - S.indicator (B g) := by
      funext x
      by_cases hx : x ∈ S <;> simp [B,hx]
    rw [← he]
    exact (bound _ ((Lp.memLp f).sub (Lp.memLp g))).2
  · intro f hf
    apply (bound _ (Lp.memLp (hf.toLp f))).1.coeFn_toLp.trans
    apply (ae_eq_restrict_iff_indicator_ae_eq hs).mp
    have he : ⇑(hf.toLp f) =ᵐ[(ν.restrict S).map h] f :=
      Measure.absolutelyContinuous_of_le_smul hm hf.coeFn_toLp
    filter_upwards [ae_of_ae_map hh he] with x hx
    exact congrArg (A x) hx

end Reconstruction

open scoped NNReal
open Module

/-- A Lipschitz inverse on a patch controls the pushforward between the
two (possibly differently normalized) coordinate volumes. -/
theorem map_bound_of_inverse {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure X) (σ : Measure Y) [ν.IsAddHaarMeasure] [σ.IsAddHaarMeasure]
    (hd : finrank ℝ X = finrank ℝ Y)
    {τ : Measure X} {C : ℝ≥0∞} (hC : C ≠ ⊤) (hτ : τ ≤ C • ν)
    {S : Set X} (hs : MeasurableSet S) {T : Set Y} {h : X → Y}
    (hh : AEMeasurable h (τ.restrict S)) (hst : MapsTo h S T)
    {g : Y → X} (hg : LeftInvOn g h S) {L : ℝ≥0} (hl : LipschitzOnWith L g (h '' S)) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ (τ.restrict S).map h ≤ c • σ.restrict T := by
  let u : Measure X := Measure.hausdorffMeasure (finrank ℝ X)
  let v : Measure Y := Measure.hausdorffMeasure (finrank ℝ Y)
  let a := Measure.addHaarScalarFactor ν u
  let b := Measure.addHaarScalarFactor v σ
  have hu (s : Set X) : ν s = (a : ℝ≥0∞) * u s :=
    congrArg (fun μ : Measure X => μ s) (Measure.isAddLeftInvariant_eq_smul ν u)
  have hv (s : Set Y) : v s = (b : ℝ≥0∞) * σ s :=
    congrArg (fun μ : Measure Y => μ s) (Measure.isAddLeftInvariant_eq_smul v σ)
  refine ⟨C * a * (L : ℝ≥0∞) ^ (finrank ℝ Y) * b, by finiteness, ?_⟩
  apply Measure.le_iff.mpr
  intro s hm
  let t := (s ∩ T) ∩ (h '' S)
  have hi : h ⁻¹' s ∩ S ⊆ g '' t := by
    intro x hx
    exact ⟨h x,⟨⟨hx.1,hst hx.2⟩,mem_image_of_mem h hx.2⟩,hg hx.2⟩
  have hL : u (g '' t) ≤ (L : ℝ≥0∞) ^ (finrank ℝ Y) * v t := by
    unfold u v
    rw [hd, ← ENNReal.rpow_natCast]
    exact (hl.mono (show t ⊆ h '' S from inter_subset_right)).hausdorffMeasure_image_le
      (by positivity)
  rw [Measure.map_apply_of_aemeasurable hh hm, Measure.restrict_apply' hs,
    Measure.smul_apply, Measure.restrict_apply hm]
  apply (measure_mono hi).trans
  apply (hτ (g '' t)).trans
  rw [Measure.smul_apply, hu, smul_eq_mul, smul_eq_mul]
  rw [hv] at hL
  simp only [mul_assoc]
  gcongr
  exact hL.trans (by gcongr; exact inter_subset_left)

theorem weighted_bound (hb : Bornology.IsBounded (Ω : Set (Cn n)))
    (hφ : ContinuousOn φ (closure (Ω : Set (Cn n)))) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ weightedMeasure Ω φ ≤ C • (volume : Measure (Cn n)) := by
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hφ.neg.rexp
  refine ⟨ENNReal.ofReal M, ENNReal.ofReal_ne_top, ?_⟩
  have h : weightedMeasure Ω φ ≤ ENNReal.ofReal M • (volume.restrict (Ω : Set (Cn n))) := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM z (subset_closure hz)))
  refine h.trans (Measure.le_iff.mpr fun s _ => ?_)
  exact mul_le_mul_right (Measure.restrict_le_self s) _


/-- A patch uses only a one-sided volume estimate. The inverse chart
need only be Lipschitz where reconstruction is performed. -/
structure Patch (Ω : Opens (Cn n)) (d : ℕ) (a : ℝ) where
  S : Set (Cn n)
  measurable : MeasurableSet S
  chart : Cn n → Chart d
  chart_cont : ContinuousOn chart S
  inverse : Chart d → Cn n
  inv : LeftInvOn inverse chart S
  lip : ∃ L, LipschitzOnWith L inverse (chart '' S)
  inside : MapsTo chart S (strip d a)
  dim : finrank ℝ (Cn n) = finrank ℝ (Chart d)

namespace Patch

variable (P : Patch Ω d a)

def MatrixBound (A : Cn n → Fiber m →L[ℝ] AntiFiber n q) : Prop :=
  ContinuousOn A P.S ∧ ∃ M : ℝ, ∀ z ∈ P.S, ‖A z‖ ≤ M

def lift (A : Cn n → Fiber m →L[ℝ] AntiFiber n q) (f : Field d m) :=
  P.S.indicator (fun z => A z (f (P.chart z)))

theorem exists_lift (hb : Bornology.IsBounded (Ω : Set (Cn n)))
    (hφ : ContinuousOn φ (closure (Ω : Set (Cn n))))
    {A : Cn n → Fiber m →L[ℝ] AntiFiber n q} (hA : P.MatrixBound A) :
    ∃ R : StripL2 d m a → WeightedL2 Ω φ q, Continuous R ∧
      ∀ f : Field d m, ∀ hf : MemLp f 2 (μ d a),
      ⇑(R (hf.toLp f)) =ᵐ[weightedMeasure Ω φ] P.lift A f := by
  have : (volume : Measure (Chart d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  obtain ⟨C,hC,hW⟩ := weighted_bound hb hφ
  obtain ⟨L,hL⟩ := P.lip
  have hh : AEMeasurable P.chart ((weightedMeasure Ω φ).restrict P.S) :=
    P.chart_cont.aemeasurable P.measurable
  obtain ⟨c,hc,hm⟩ := map_bound_of_inverse volume volume P.dim hC hW P.measurable
    hh P.inside P.inv hL
  obtain ⟨hcont,M,hM⟩ := hA
  exact continuous_lift P.measurable hh hc hm A (hcont.aestronglyMeasurable P.measurable)
    (M := M) (by filter_upwards [ae_restrict_mem P.measurable] with z hz using hM z hz)

theorem exists_lift_pair (hb : Bornology.IsBounded (Ω : Set (Cn n)))
    (hφ : ContinuousOn φ (closure (Ω : Set (Cn n))))
    {A : Cn n → Fiber m →L[ℝ] AntiFiber n q} (hA : P.MatrixBound A)
    {B : Cn n → Fiber l →L[ℝ] AntiFiber n q} (hB : P.MatrixBound B) :
    ∃ R : StripL2 d m a × StripL2 d l a → WeightedL2 Ω φ q, Continuous R ∧
      ∀ (f : Field d m) (g : Field d l) (hf : MemLp f 2 (μ d a)) (hg : MemLp g 2 (μ d a)),
      ⇑(R (hf.toLp f,hg.toLp g)) =ᵐ[weightedMeasure Ω φ] P.lift A f + P.lift B g := by
  obtain ⟨R,hR,eR⟩ := P.exists_lift hb hφ hA
  obtain ⟨T,hT,eT⟩ := P.exists_lift hb hφ hB
  refine ⟨fun p => R p.1 + T p.2,(hR.comp continuous_fst).add (hT.comp continuous_snd),?_⟩
  intro f g hf hg
  exact (Lp.coeFn_add _ _).trans ((eR f hf).add (eT g hg))


/-- Reconstruct the three components simultaneously. Only classical, pointwise
identities are required of the change of frame on smooth inputs. Closedness
identifies the two limiting images without differentiating the rough lift. -/
theorem approximate (adj : BoundaryAdjoint.Expected.smoothAdjoint)
    (sm : GraphSmoothing.Expected.smoothing)
    (hq : q + 1 ≤ n) (hΩ : SmoothBoundedDomain (n := n) Ω)
    (hr : IsDefiningFunction ∞ Ω r) (hφ : UpToClosure 2 Ω φ)
    (hb : 0 < b) (hba : b < a) {K : Set (X d)} (hK : IsCompact K)
    {U : Set (Chart d)} (ho : IsOpen U) (hKU : K ×ˢ Icc (-b) 0 ⊆ U)
    (hU : U ⊆ {p | -a < p.2}) (N : Set (Fin m))
    (F : Fin d → Coeff d m m) (G : Fin d → Coeff d m l)
    (c : Coeff d m m) (e : Coeff d m l)
    (hF : ∀ i, SmoothNear a K (F i)) (hG : ∀ i, SmoothNear a K (G i))
    (hc : BoundedZero a c) (he : BoundedZero a e)
    {v w : Field d m} {y : Field d l}
    (hv : Supported a b K v) (ht : TraceFree a N v)
    (hw : Graph a (ContinuousLinearMap.id ℝ _) F c v w) (hy : Graph a 0 G e v y)
    {B : Cn n → Fiber m →L[ℝ] AntiFiber n (q+1)}
    {A₁ : Cn n → Fiber m →L[ℝ] AntiFiber n q}
    {D₁ : Cn n → Fiber l →L[ℝ] AntiFiber n q}
    {A₂ : Cn n → Fiber m →L[ℝ] AntiFiber n (q+2)}
    {D₂ : Cn n → Fiber l →L[ℝ] AntiFiber n (q+2)}
    (hB : P.MatrixBound B) (hA₁ : P.MatrixBound A₁) (hD₁ : P.MatrixBound D₁)
    (hA₂ : P.MatrixBound A₂) (hD₂ : P.MatrixBound D₂)
    (hs : ∀ u, SmoothApprox N U u →
      let f := applySystem (ContinuousLinearMap.id ℝ _) F c u
      let g := applySystem 0 G e u
      ∃ t : Cn n → AntiFiber n (q+1), (∀ I, ContDiff ℝ ∞ (fun z => t z I)) ∧
        adjointBoundary Ω r t ∧ EqOn (P.lift B u) t Ω ∧
        EqOn (P.lift A₁ f + P.lift D₁ g) (formalAdjoint φ t) Ω ∧
        EqOn (P.lift A₂ f + P.lift D₂ g) (exterior t) Ω) :
    ∃ x ∈ approximable Ω φ q, ⇑x =ᵐ[weightedMeasure Ω φ] P.lift B v := by
  obtain ⟨R,hR,eR⟩ := P.exists_lift hΩ.2.1 hφ.1 hB
  obtain ⟨T,hT,eT⟩ := P.exists_lift_pair hΩ.2.1 hφ.1 hA₁ hD₁
  obtain ⟨S,hS,eS⟩ := P.exists_lift_pair hΩ.2.1 hφ.1 hA₂ hD₂
  let L := fun p : StripL2 d m a × StripL2 d m a × StripL2 d l a =>
    (R p.1,T p.2,S p.2)
  have hL : Continuous L := (hR.comp continuous_fst).prodMk
    ((hT.comp continuous_snd).prodMk (hS.comp continuous_snd))
  refine ⟨R (hw.1.toLp v),?_,eR v hw.1⟩
  apply approximable_of_mem_closure (hφ.1.mono subset_closure)
    (L (hw.1.toLp v,hw.2.1.toLp w,hy.2.1.toLp y))
  apply transfer_strip sm hb hba hK ho hKU hU N F G c e hF hG hc he hv ht hw hy L hL
  intro u hu f g h₁ h₂ h₃
  obtain ⟨t,hsm,hbd,hv',ha',hd'⟩ := hs u hu
  have hz : ∀ᵐ z ∂weightedMeasure Ω φ, z ∈ (Ω : Set (Cn n)) :=
    withDensity_absolutelyContinuous _ _ (ae_restrict_mem Ω.isOpen.measurableSet)
  exact smoothGraph_of_images adj hq hΩ hr hφ _ t hsm hbd
    ((eR u h₁).trans (hz.mono fun _ h => hv' h))
    ((eT f g h₂ h₃).trans (hz.mono fun _ h => ha' h))
    ((eS f g h₂ h₃).trans (hz.mono fun _ h => hd' h))

theorem forget_weight (hb : Bornology.IsBounded (Ω : Set (Cn n)))
    (hφ : ContinuousOn φ (closure (Ω : Set (Cn n))))
    (v : WeightedL2 Ω φ q) : MemLp (⇑v) 2 (volume.restrict (Ω : Set (Cn n))) := by
  obtain ⟨M,hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hφ.rexp
  apply (Lp.memLp v).of_measure_le_smul (ENNReal.ofReal_ne_top (r := M))
  unfold weightedMeasure lebesgueVolume
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = (volume.restrict (Ω : Set (Cn n))).withDensity (fun _ => 1) := by
      rw [withDensity_const, one_smul]
    _ ≤ _ := by
      apply withDensity_mono
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
      change (1 : ℝ≥0∞) ≤ ENNReal.ofReal M * ENNReal.ofReal (Real.exp (-φ z))
      have hle : Real.exp (φ z) ≤ M := (le_abs_self _).trans (hM z (subset_closure hz))
      apply le_trans _ (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, ENNReal.ofReal_one]

/-- Localized coefficients in the inverse frame, extended by zero in the strip. -/
def localized (χ : Cn n → ℝ) (D : Cn n → AntiFiber n q →L[ℝ] Fiber m)
    (v : Cn n → AntiFiber n q) : Field d m :=
  (P.chart '' P.S).indicator (fun p =>
    χ (P.inverse p) • D (P.inverse p) (v (P.inverse p)))

theorem localized_memLp (hb : Bornology.IsBounded (Ω : Set (Cn n)))
    (hφ : ContinuousOn φ (closure (Ω : Set (Cn n))))
    (hS : P.S ⊆ Ω) (hT : MeasurableSet (P.chart '' P.S))
    (hinv : ContinuousOn P.inverse (P.chart '' P.S))
    {L : ℝ≥0} (hL : LipschitzOnWith L P.chart P.S)
    {χ : Cn n → ℝ} (hχ : Continuous χ)
    {D : Cn n → AntiFiber n q →L[ℝ] Fiber m}
    (hd : ContinuousOn D P.S) {M : ℝ} (hM : ∀ z ∈ P.S, ‖D z‖ ≤ M)
    (v : WeightedL2 Ω φ q) : MemLp (P.localized χ D v) 2 (μ d a) := by
  have : (volume : Measure (Chart d)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hi : MapsTo P.inverse (P.chart '' P.S) P.S := by
    rintro _ ⟨z,hz,rfl⟩
    rwa [P.inv hz]
  have hi' : LeftInvOn P.chart P.inverse (P.chart '' P.S) := by
    rintro _ ⟨z,hz,rfl⟩
    rw [P.inv hz]
  have hmeas : AEMeasurable P.inverse ((μ d a).restrict (P.chart '' P.S)) :=
    hinv.aemeasurable hT
  obtain ⟨c,hc,hm⟩ := map_bound_of_inverse volume volume P.dim.symm
    (τ := μ d a) (S := P.chart '' P.S) (C := 1) (by simp) (by rw [one_smul]; exact Measure.restrict_le_self)
    hT hmeas (hi.mono_right hS) hi' (hL.mono hi.image_subset)
  let A : Chart d → AntiFiber n q →L[ℝ] Fiber m := fun p => χ (P.inverse p) • D (P.inverse p)
  have ha : ContinuousOn A (P.chart '' P.S) :=
    (hχ.comp_continuousOn hinv).smul (hd.comp hinv hi)
  obtain ⟨N,hN⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hχ.continuousOn
  have hbd : ∀ᵐ p ∂(μ d a).restrict (P.chart '' P.S), ‖A p‖ ≤ N * M := by
    filter_upwards [ae_restrict_mem hT] with p hp
    have hx := hN _ (subset_closure (hS (hi hp)))
    exact (norm_smul_le (χ (P.inverse p)) (D (P.inverse p))).trans
      (mul_le_mul hx (hM _ (hi hp)) (norm_nonneg _) ((norm_nonneg _).trans hx))
  obtain ⟨R,_,eR⟩ := continuous_lift hT hmeas hc hm A (ha.aestronglyMeasurable hT) hbd
  have hv := forget_weight hb hφ v
  exact (Lp.memLp (R (hv.toLp _))).ae_eq (eR _ hv)
theorem localized_supported {χ : Cn n → ℝ}
    {D : Cn n → AntiFiber n q →L[ℝ] Fiber m} {v : Cn n → AntiFiber n q}
    {K : Set (X d)}
    (hm : MemLp (P.localized χ D v) 2 (μ d a))
    (hk : ∀ z ∈ P.S, χ z ≠ 0 → P.chart z ∈ K ×ˢ Icc (-b) 0) :
    Supported a b K (P.localized χ D v) := by
  have h (p : Chart d) (hp : P.localized χ D v p ≠ 0) : p ∈ K ×ˢ Icc (-b) 0 := by
    by_cases he : p ∈ P.chart '' P.S
    · obtain ⟨z,hz,rfl⟩ := he
      apply hk z hz
      intro hχ
      exact hp (by simp [localized,indicator_of_mem (mem_image_of_mem P.chart hz),P.inv hz,hχ])
    · exact (hp (indicator_of_notMem he _)).elim
  exact ⟨⟨hm,ae_of_all _ fun p hp => not_ne_iff.mp fun hn => hp (h p hn).1⟩,
    ae_of_all _ fun p hp => not_ne_iff.mp fun hn => hp.not_ge (h p hn).2.1⟩

theorem lift_localized {χ : Cn n → ℝ}
    {D : Cn n → AntiFiber n q →L[ℝ] Fiber m}
    {B : Cn n → Fiber m →L[ℝ] AntiFiber n q}
    (hχ : ∀ z ∈ (Ω : Set (Cn n)), χ z ≠ 0 → z ∈ P.S)
    (hinv : ∀ z ∈ P.S, Function.LeftInverse (B z) (D z))
    (v : Cn n → AntiFiber n q) :
    P.lift B (P.localized χ D v) =ᵐ[weightedMeasure Ω φ] (fun z => χ z • v z) := by
  have hz : ∀ᵐ z ∂weightedMeasure Ω φ, z ∈ (Ω : Set (Cn n)) :=
    withDensity_absolutelyContinuous _ _ (ae_restrict_mem Ω.isOpen.measurableSet)
  filter_upwards [hz] with z hz
  by_cases h : z ∈ P.S
  · simp only [lift, indicator_of_mem h, localized, indicator_of_mem (mem_image_of_mem P.chart h),
      P.inv h, map_smul, hinv z h (v z)]
  · simp [lift,h,not_ne_iff.mp (mt (hχ z hz) h)]


private theorem lip_on_compact {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {U K : Set E}
    (hu : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ L, LipschitzOnWith L f K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  intro x hx
  have hc : ContDiffAt ℝ 1 f x := ((hf x (hs hx)).contDiffAt
    (hu.mem_nhds (hs hx))).of_le (by simp)
  obtain ⟨L,V,hV,hL⟩ := hc.exists_lipschitzOnWith
  exact ⟨L,V,mem_nhdsWithin_of_mem_nhds hV,hL⟩

theorem of_coordinates (Ω : Opens (Cn n)) (e : OpenPartialHomeomorph (Cn n) (Chart d))
    (hd : finrank ℝ (Cn n) = finrank ℝ (Chart d))
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {Q : Set (Chart d)} (ho : IsOpen Q) (hc : IsCompact (closure Q))
    (ht : closure Q ⊆ e.target) (hq : Q ⊆ strip d a) :
    ∃ P : Patch Ω d a, P.S = e.symm '' Q ∧ P.chart = ⇑e ∧ P.inverse = ⇑e.symm ∧
      P.chart '' P.S = Q ∧ ContinuousOn P.inverse Q ∧
      ∃ L, LipschitzOnWith L P.chart P.S := by
  have ht' := subset_trans subset_closure ht
  have hs : e.symm '' Q ⊆ e.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_target (ht' hy)
  have heq : e '' (e.symm '' Q) = Q := by
    rw [image_image]
    exact image_congr (show EqOn (e ∘ e.symm) id Q from fun _ h => e.right_inv (ht' h))
      |>.trans (image_id _)
  have hl : ∃ L, LipschitzOnWith L e.symm (e '' (e.symm '' Q)) := by
    rw [heq]
    obtain ⟨L,hL⟩ := lip_on_compact e.open_target hi hc ht
    exact ⟨L,hL.mono subset_closure⟩
  have hsub : e.symm '' closure Q ⊆ e.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact e.map_target (ht hy)
  obtain ⟨L,hL⟩ := lip_on_compact e.open_source he
    (hc.image_of_continuousOn (e.symm.continuousOn.mono ht)) hsub
  refine ⟨⟨e.symm '' Q,(e.isOpen_image_symm_of_subset_target ho ht').measurableSet,
    e,e.continuousOn.mono hs,e.symm,fun _ h => e.left_inv (hs h),hl,?_,hd⟩,
    rfl,rfl,rfl,heq,e.symm.continuousOn.mono ht',L,hL.mono (image_mono subset_closure)⟩
  exact mapsTo_iff_image_subset.mpr (heq.subset.trans hq)


/-- Local reduction for a fixed form. The two weak equations and the endpoint
identities are tested on the localized coefficients themselves. No localization
statement for either unbounded operator is needed as a separate premise. -/
theorem localApprox (adj : BoundaryAdjoint.Expected.smoothAdjoint)
    (sm : GraphSmoothing.Expected.smoothing)
    (hq : q + 1 ≤ n) (hΩ : SmoothBoundedDomain (n := n) Ω)
    (hr : IsDefiningFunction ∞ Ω r) (hφ : UpToClosure 2 Ω φ)
    (hb : 0 < b) (hba : b < a) {K : Set (X d)} (hK : IsCompact K)
    {U : Set (Chart d)} (ho : IsOpen U) (hKU : K ×ˢ Icc (-b) 0 ⊆ U)
    (hU : U ⊆ {p | -a < p.2}) (N : Set (Fin m))
    (F : Fin d → Coeff d m m) (G : Fin d → Coeff d m l)
    (c : Coeff d m m) (e : Coeff d m l)
    (hF : ∀ i, SmoothNear a K (F i)) (hG : ∀ i, SmoothNear a K (G i))
    (hc : BoundedZero a c) (he : BoundedZero a e)
    {B : Cn n → Fiber m →L[ℝ] AntiFiber n (q+1)}
    {A₁ : Cn n → Fiber m →L[ℝ] AntiFiber n q}
    {D₁ : Cn n → Fiber l →L[ℝ] AntiFiber n q}
    {A₂ : Cn n → Fiber m →L[ℝ] AntiFiber n (q+2)}
    {D₂ : Cn n → Fiber l →L[ℝ] AntiFiber n (q+2)}
    (hB : P.MatrixBound B) (hA₁ : P.MatrixBound A₁) (hD₁ : P.MatrixBound D₁)
    (hA₂ : P.MatrixBound A₂) (hD₂ : P.MatrixBound D₂)
    (hs : ∀ u, SmoothApprox N U u →
      let f := applySystem (ContinuousLinearMap.id ℝ _) F c u
      let g := applySystem 0 G e u
      ∃ t : Cn n → AntiFiber n (q+1), (∀ I, ContDiff ℝ ∞ (fun z => t z I)) ∧
        adjointBoundary Ω r t ∧ EqOn (P.lift B u) t Ω ∧
        EqOn (P.lift A₁ f + P.lift D₁ g) (formalAdjoint φ t) Ω ∧
        EqOn (P.lift A₂ f + P.lift D₂ g) (exterior t) Ω)
    (hS : P.S ⊆ Ω) (hT : MeasurableSet (P.chart '' P.S))
    (hinv : ContinuousOn P.inverse (P.chart '' P.S))
    {L : ℝ≥0} (hL : LipschitzOnWith L P.chart P.S)
    {D : Cn n → AntiFiber n (q+1) →L[ℝ] Fiber m}
    (hd : ContinuousOn D P.S) {M : ℝ} (hM : ∀ z ∈ P.S, ‖D z‖ ≤ M)
    (hBD : ∀ z ∈ P.S, Function.LeftInverse (B z) (D z))
    {p : Cn n} {V : Set (Cn n)} (hV : IsOpen V) (hp : p ∈ V)
    (hsub : ∀ z ∈ (Ω : Set (Cn n)), z ∈ V → z ∈ P.S ∧ P.chart z ∈ K ×ˢ Icc (-b) 0)
    (v : WeightedL2 Ω φ (q+1))
    (hweak : ∀ χ : Cn n → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ V →
      let u := P.localized χ D v
      Supported a b K u →
      (∃ w, Graph a (ContinuousLinearMap.id ℝ _) F c u w) ∧
      (∃ y, Graph a 0 G e u y) ∧
      ∀ i ∈ N, ∀ ψ : X d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        ∃ H, GraphTrace.Endpoint a (fun t => ∫ x, ψ x • u (x,t) i) H 0) :
    LocalApprox Ω φ q v p := by
  refine ⟨V,hV,hp,?_⟩
  intro χ hχ hχV
  have hm := P.localized_memLp hΩ.2.1 hφ.1 hS hT hinv hL hχ.continuous hd hM v
  have hloc := P.localized_supported (K := K) (b := b) hm
    (fun z hz hn => (hsub z (hS hz) (hχV (subset_tsupport _ hn))).2)
  obtain ⟨⟨w,hw⟩,⟨y,hy⟩,ht⟩ := hweak χ hχ hχV hloc
  have htrace := traceFree_of_endpoints hb hba hloc ht
  obtain ⟨x,hx,hex⟩ := P.approximate adj sm hq hΩ hr hφ hb hba hK ho hKU hU N
    F G c e hF hG hc he hloc htrace hw hy hB hA₁ hD₁ hA₂ hD₂ hs
  refine ⟨x,hx,hex.trans (P.lift_localized ?_ hBD v)⟩
  exact fun z hz hn => (hsub z hz (hχV (subset_tsupport _ hn))).1

end Patch

/-- Complete a nonzero real covector to linear coordinates. -/
theorem split_covector (L : Cn n →L[ℝ] ℝ) (hL : L ≠ 0) :
    ∃ d : ℕ, ∃ A : Cn n ≃L[ℝ] Chart d, ∀ z, (A z).2 = L z := by
  obtain ⟨w,hw⟩ : ∃ w, L w ≠ 0 := by
    by_contra! he
    exact hL (ContinuousLinearMap.ext he)
  let v := (L w)⁻¹ • w
  have hv : L v = 1 := by simp [v,hw]
  let P : Cn n →ₗ[ℝ] L.ker :=
    { toFun := fun z => ⟨z - L z • v,by
        change L (z - L z • v) = 0
        rw [map_sub,map_smul,hv,smul_eq_mul,mul_one,sub_self]⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change x + y - L (x+y) • v = x - L x • v + (y - L y • v)
        rw [map_add,add_smul]
        abel
      map_smul' := by
        intro t x
        apply Subtype.ext
        change t • x - L (t • x) • v = t • (x - L x • v)
        rw [map_smul,smul_sub,smul_assoc] }
  let A : Cn n ≃ₗ[ℝ] L.ker × ℝ :=
    { P.prod L.toLinearMap with
      invFun := fun y => y.1.val + y.2 • v
      left_inv := by
        intro z
        exact sub_add_cancel z (L z • v)
      right_inv := by
        rintro ⟨x,t⟩
        have hx : L x.val = 0 := x.property
        have he : L (x.val + t • v) = t := by simp [hx,hv]
        apply Prod.ext
        · apply Subtype.ext
          change x.val + t • v - L (x.val + t • v) • v = x.val
          rw [he,add_sub_cancel_right]
        · exact he }
  let d := finrank ℝ L.ker
  let B : L.ker ≃L[ℝ] X d := ContinuousLinearEquiv.ofFinrankEq (by simp [X,d])
  exact ⟨d,A.toContinuousLinearEquiv.trans (B.prodCongr (.refl ℝ ℝ)),fun _ => rfl⟩

theorem flatten {p : Cn n} (hr : DefinesBoundaryAt ∞ Ω r p) :
    ∃ d : ℕ, ∃ e : OpenPartialHomeomorph (Cn n) (Chart d),
      finrank ℝ (Cn n) = finrank ℝ (Chart d) ∧ p ∈ e.source ∧ e p = 0 ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ z, (e z).2 = r z) ∧ ∀ z ∈ e.source, z ∈ Ω ↔ (e z).2 < 0 := by
  obtain ⟨h0,hn,U,ho,hp,hs,he⟩ := hr
  obtain ⟨d,A,hA⟩ := split_covector _ hn
  let B := (ContinuousLinearMap.fst ℝ (X d) ℝ).comp A.toContinuousLinearMap
  let f := fun z => (B z - B p, r z)
  have hf : ContDiffOn ℝ ∞ f U :=
    (B.contDiff.contDiffOn.sub contDiffOn_const).prodMk hs
  have hfp := (hf p hp).contDiffAt (ho.mem_nhds hp)
  have hder : HasFDerivAt f (A : Cn n →L[ℝ] Chart d) p := by
    have h := ((B.hasFDerivAt (x := p)).sub_const (B p)).prodMk
      (((hs p hp).contDiffAt (ho.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hlin : B.prod (fderiv ℝ r p) = A.toContinuousLinearMap := by
      ext z
      · rfl
      · exact (hA z).symm
    rwa [← hlin]
  let e := hfp.toOpenPartialHomeomorph f hder (by simp)
  have hmem : p ∈ e.source := hfp.mem_toOpenPartialHomeomorph_source hder (by simp)
  have hnear : ∀ᶠ z in 𝓝 p, (fderiv ℝ f z).IsInvertible := by
    apply (hfp.continuousAt_fderiv (by simp)).eventually
    rw [hder.fderiv]
    exact A.nhds
  obtain ⟨V,hV,hopen,hpV⟩ := mem_nhds_iff.mp hnear
  let g := e.restrOpen (U ∩ V) (ho.inter hopen)
  refine ⟨d,g,A.toLinearEquiv.finrank_eq,⟨hmem,hp,hpV⟩,?_,?_,?_,fun _ => rfl,?_⟩
  · change f p = 0
    simp [f,h0]
  · exact hf.mono (fun _ h => h.2.1)
  · intro y hy
    have hx := g.map_target hy
    have hreg : ContDiffAt ℝ ∞ g (g.symm y) :=
      (hf _ hx.2.1).contDiffAt (ho.mem_nhds hx.2.1)
    have hinv : (fderiv ℝ g (g.symm y)).IsInvertible := hV hx.2.2
    obtain ⟨C,hC⟩ := hinv
    apply ContDiffAt.contDiffWithinAt
    apply g.contDiffAt_symm (f₀' := C) hy _ hreg
    rw [hC]
    exact (hreg.differentiableAt (by simp)).hasFDerivAt
  · exact fun z hz => he z hz.2.1

theorem formalAdjoint_congr {u v : Cn n → AntiFiber n (q+1)} {z : Cn n}
    (h : u =ᶠ[𝓝 z] v) : formalAdjoint φ u z = formalAdjoint φ v z := by
  ext J
  change -(∑ j, weightedD φ j (fun x => signedCoeff j J (u x)) z) =
    -(∑ j, weightedD φ j (fun x => signedCoeff j J (v x)) z)
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have he : (fun x => signedCoeff j J (u x)) =ᶠ[𝓝 z] (fun x => signedCoeff j J (v x)) :=
    h.mono fun _ hx => congrArg _ hx
  unfold weightedD partialZ partialX partialY
  rw [he.lineDeriv_eq,he.lineDeriv_eq]
  simp only [h.eq_of_nhds]

theorem exterior_congr {u v : Cn n → AntiFiber n q} {z : Cn n}
    (h : u =ᶠ[𝓝 z] v) : exterior u z = exterior v z := by
  ext J
  change formDelBar (coeffs u) ∅ J.val z = formDelBar (coeffs v) ∅ J.val z
  simp only [formDelBar,formDerivative,Finset.sum_apply,FormCalculus.createBar]
  apply Finset.sum_congr rfl
  intro j _
  split
  · have he : coeffs u ∅ (J.val.erase j) =ᶠ[𝓝 z] coeffs v ∅ (J.val.erase j) :=
      h.mono fun _ hx => congrArg (antiCoord q ∅ (J.val.erase j)) hx
    simp only [Pi.smul_apply,partialZBar,partialX,partialY,he.lineDeriv_eq]
  · rfl

theorem formalAdjoint_zero (φ : Cn n → ℝ) (z : Cn n) :
    formalAdjoint (q := q) φ 0 z = 0 := by
  ext J
  simp [formalAdjoint, weightedD, partialZ, partialX, partialY, lineDeriv]

theorem exterior_zero (z : Cn n) : exterior (q := q) 0 z = 0 := by
  ext J
  simp [exterior, formDelBar, formDerivative, Finset.sum_apply, FormCalculus.createBar,
    coeffs, partialZBar, partialX, partialY, lineDeriv, apply_ite (fun f : Cn n → ℂ => f z)]

namespace Patch
variable (P : Patch Ω d a)

/-- Smooth extension in ambient coordinates. The compact set K contains
the closed support on the physical side, including the seam. -/
theorem extend_smooth {O K : Set (Cn n)} (ho : IsOpen O) (hk : IsCompact K)
    (hko : K ⊆ O) (hS : P.S ⊆ O) (hks : ∀ z ∈ K, z ∈ Ω → z ∈ P.S)
    (hchart : ContDiffOn ℝ ∞ P.chart O)
    {B : Cn n → Fiber m →L[ℝ] AntiFiber n (q+1)} (hB : ContDiffOn ℝ ∞ B O)
    {U : Set (Chart d)} {N : Set (Fin m)} {u : Field d m} (hu : SmoothApprox N U u)
    (hside : ∀ z ∈ O, z ∈ (Ω : Set (Cn n)) → (P.chart z).2 ≤ 0)
    (hsupp : ∀ z ∈ O, P.chart z ∈ U → z ∈ K)
    (hflat : ∀ z ∈ O, z ∈ frontier (Ω : Set (Cn n)) → (P.chart z).2 = 0)
    (hframe : ∀ z ∈ O, z ∈ frontier (Ω : Set (Cn n)) →
      ∀ w : Fiber m, (∀ i ∈ N, w i = 0) → ∀ J : AntiIndex n q,
        ∑ j, partialZ j (fun x => (r x : ℂ)) z * signedCoeff j J (B z w) = 0) :
    ∃ t : Cn n → AntiFiber n (q+1), (∀ I, ContDiff ℝ ∞ (fun z => t z I)) ∧
      adjointBoundary Ω r t ∧ EqOn (P.lift B u) t Ω ∧
      (∀ z ∈ (Ω : Set (Cn n)), z ∈ P.S →
        t =ᶠ[𝓝 z] fun x => B x (u (P.chart x))) ∧
      ∀ z ∈ (Ω : Set (Cn n)), z ∉ P.S → t =ᶠ[𝓝 z] 0 := by
  obtain ⟨V,hV,hKV,hVO⟩ := hk.exists_isOpen_closure_subset (ho.mem_nhdsSet.mpr hko)
  obtain ⟨χ,hχ,_,hs,h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hk.isClosed hKV
  let t := fun x => χ x • B x (u (P.chart x))
  have hz (x) (hx : x ∉ O) : t =ᶠ[𝓝 x] 0 := by
    have hn : x ∉ tsupport χ := by rw [tsupport,hs]; exact mt (@hVO x) hx
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
    simp [t,show χ y = 0 from hy]
  have he (x) (hx : x ∈ O) (hx' : x ∈ Ω) : t x = B x (u (P.chart x)) := by
    by_cases h : x ∈ K
    · simp [t,(h1 x).mp h]
    · have hv := hu.2.2 (P.chart x) (hside x hx hx') (mt (hsupp x hx) h)
      simp [t,hv]
  have hzero (x) (hx : x ∈ Ω) (hx' : x ∉ K) : t x = 0 := by
    by_cases h : x ∈ O
    · simp [he x h hx,hu.2.2 _ (hside x h hx) (mt (hsupp x h) hx')]
    · exact (hz x h).eq_of_nhds
  refine ⟨t,?_,?_,?_,?_,?_⟩
  · intro I
    have ht : ContDiff ℝ ∞ t := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hx : x ∈ O
      · have he' := (hchart x hx).contDiffAt (ho.mem_nhds hx)
        exact hχ.contDiffAt.smul (((hB x hx).contDiffAt (ho.mem_nhds hx)).clm_apply
          (hu.1.contDiffAt.comp x he'))
      · exact (contDiffAt_const (c := (0 : AntiFiber n (q+1)))).congr_of_eventuallyEq (hz x hx)
    exact ((EuclideanSpace.proj I : AntiFiber n (q+1) →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp ht
  · intro z hz' J
    by_cases h : z ∈ O
    · have eq : t z = B z (χ z • u (P.chart z)) := (map_smul (B z) _ _).symm
      rw [eq]
      apply hframe z h hz' _ _ J
      intro i hi
      have hpair : P.chart z = ((P.chart z).1,0) := Prod.ext rfl (hflat z h hz')
      rw [hpair,Pi.smul_apply,hu.2.1 i hi,smul_zero]
    · simp [(hz z h).eq_of_nhds]
  · intro z hz'
    by_cases h : z ∈ P.S
    · exact (indicator_of_mem h _).trans (he z (hS h) hz').symm
    · exact (indicator_of_notMem h _).trans (hzero z hz' (fun hk' => h (hks z hk' hz'))).symm
  · intro z hz' h
    filter_upwards [ho.mem_nhds (hS h),Ω.isOpen.mem_nhds hz'] with x hx hx'
    exact he x hx hx'
  · intro z hz' h
    have hn : z ∉ K := fun h' => h (hks z h' hz')
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hn,Ω.isOpen.mem_nhds hz'] with x hx hx'
    exact hzero x hx' hx

/-- Identify the global images using calculus only on the active patch. -/
theorem extend_images
    {A₁ : Cn n → Fiber m →L[ℝ] AntiFiber n q}
    {D₁ : Cn n → Fiber l →L[ℝ] AntiFiber n q}
    {A₂ : Cn n → Fiber m →L[ℝ] AntiFiber n (q+2)}
    {D₂ : Cn n → Fiber l →L[ℝ] AntiFiber n (q+2)}
    {f : Field d m} {g : Field d l} {t t₀ : Cn n → AntiFiber n (q+1)}
    (he : ∀ z ∈ (Ω : Set (Cn n)), z ∈ P.S → t =ᶠ[𝓝 z] t₀)
    (hz : ∀ z ∈ (Ω : Set (Cn n)), z ∉ P.S → t =ᶠ[𝓝 z] 0)
    (hcalc : ∀ z ∈ P.S,
      A₁ z (f (P.chart z)) + D₁ z (g (P.chart z)) = formalAdjoint φ t₀ z ∧
      A₂ z (f (P.chart z)) + D₂ z (g (P.chart z)) = exterior t₀ z) :
    EqOn (P.lift A₁ f + P.lift D₁ g) (formalAdjoint φ t) Ω ∧
    EqOn (P.lift A₂ f + P.lift D₂ g) (exterior t) Ω := by
  constructor
  · intro z h
    by_cases hs : z ∈ P.S
    · simpa only [Pi.add_apply,lift,indicator_of_mem hs,formalAdjoint_congr (he z h hs)]
        using (hcalc z hs).1
    · simp [lift,hs,formalAdjoint_congr (hz z h hs),formalAdjoint_zero]
  · intro z h
    by_cases hs : z ∈ P.S
    · simpa only [Pi.add_apply,lift,indicator_of_mem hs,exterior_congr (he z h hs)]
        using (hcalc z hs).2
    · simp [lift,hs,exterior_congr (hz z h hs),exterior_zero]

end Patch

/-- Pointwise reconstruction for the split first-order system, with D the
normal left inverse and the second system taking values in the full output
space. The cancellation itself does not require the left inverse identity. -/
theorem recombine (A : Coeff d m l) (D : Coeff d l m)
    (B : Fin d → Coeff d m l) (C : Coeff d m l) (u : Field d m) (x : Chart d) :
    let F := fun i z => (D z).comp (B i z)
    let c := fun z => (D z).comp (C z)
    let G := fun i z => B i z - (A z).comp (F i z)
    let e := fun z => C z - (A z).comp (c z)
    A x (applySystem (ContinuousLinearMap.id ℝ _) F c u x) + applySystem 0 G e u x =
      applySystem (A x) B C u x := by
  simp only [applySystem, ContinuousLinearMap.id_apply, zero_apply,
    sub_apply, ContinuousLinearMap.comp_apply, map_add, map_sum,
    Finset.sum_sub_distrib]
  abel


section AdaptedTrace
open NormalSymbol
variable {h : OpenPartialHomeomorph (Cn n) (Flat n)}
    {e : Flat n → Fin n → Cn n} {k : Fin n}

/-- A null exceptional set for a weighted representative remains null on
every closed tangential window of the half-chart. -/
theorem ae_chart (hh : GraphTrace.Adapted Ω h e k) (hφ : UpToClosure 2 Ω φ)
    {L : Set (FaceSpace n)} (hL : IsCompact L) (ht : L ×ˢ Icc (-a) 0 ⊆ h.target)
    {p : Cn n → Prop} (hp : ∀ᵐ z ∂weightedMeasure Ω φ, p z) :
    ∀ᵐ t ∂GraphTrace.slabMeasure a, ∀ᵐ x ∂volume, x ∈ L → p (h.symm (x,t)) := by
  let U := L ×ˢ Ioo (-a) 0
  have hu : U ⊆ h.target := (prod_mono_right Ioo_subset_Icc_self).trans ht
  have hm : MeasurableSet U := hL.measurableSet.prod measurableSet_Ioo
  have hw : h.symm '' U ⊆ Ω := by
    rintro _ ⟨y,hy,rfl⟩
    apply (hh.2.2.1 _ (h.map_target (hu hy))).mpr
    rw [h.right_inv (hu hy)]
    exact hy.2.2
  have hx : ∀ᵐ z ∂volume.restrict (h.symm '' U), p z :=
    ae_restrict_of_ae_restrict_of_subset hw
      ((Maximal.aeW (hφ.1.mono subset_closure)).mp hp)
  have hy : ∀ᵐ y ∂volume.restrict U, p (h.symm y) := by
    apply ae_of_ae_map ((h.continuousOn_symm.mono hu).aemeasurable hm) (p := p)
    rw [GraphTrace.chart_measure hh hm hu]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    let := GraphTrace.cnHaar n
    rw [Measure.isAddLeftInvariant_eq_smul (GraphTrace.chartHaar k) volume,
      Measure.restrict_smul]
    exact Measure.ae_smul_measure hx _
  have hz : ∀ᵐ y ∂(volume : Measure (FaceSpace n)).prod (GraphTrace.slabMeasure a),
      y.1 ∈ L → p (h.symm y) := by
    apply (ae_restrict_iff' (show MeasurableSet {x : Flat n | x.1 ∈ L} from
      measurable_fst hL.measurableSet)).mp
    rw [GraphTrace.restrict_slab hL.measurableSet]
    exact hy
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hz)

/-- Transfer the endpoint from the actual localized graph element to a
strip representative. The second cutoff makes arbitrary tangential tests
admissible in the chart trace theorem. -/
theorem localized_endpoint (hq : q+1 ≤ n) (hΩ : SmoothBoundedDomain (n := n) Ω)
    (hφ : UpToClosure 2 Ω φ) (hh : GraphTrace.Adapted Ω h e k)
    (ha : 0 < a) {L : Set (FaceSpace n)} (hL : IsCompact L)
    (ht : L ×ˢ Icc (-a) 0 ⊆ h.target)
    (v : WeightedL2 Ω φ (q+1)) (hv : v ∈ (hilbertDelBarAdjoint Ω φ q).domain)
    (hs : v ∈ (maximalDelBar Ω φ (q+1)).domain)
    {χ : Cn n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {J : AntiIndex n (q+1)} (hn : k ∈ J.val)
    {θ : FaceSpace n → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθL : tsupport θ ⊆ L)
    (f : Flat n → ℂ)
    (hf : ∀ x : FaceSpace n, ∀ t ∈ Ioo (-a) 0,
      f (x,t) = θ x • GraphTrace.coeff (e (x,t))
        ((χ (h.symm (x,t)) : ℂ) • v (h.symm (x,t))) J)
    (ψ : FaceSpace n → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ∃ D, GraphTrace.Endpoint a (fun t => ∫ x, ψ x • f (x,t)) D 0 := by
  obtain ⟨u,hu,hsu,hvu⟩ := NormalSymbol.localization Ω φ hq hΩ hφ
    (fun z => (χ z : ℂ)) (Complex.ofRealCLM.contDiff.comp hχ).contDiffOn v
  obtain ⟨_,_,htr⟩ := GraphTrace.trace Ω φ hq hΩ hφ u (hvu hv) (hsu hs) h e k hh a ha L hL ht
  let η : FaceSpace n → ℝ := fun x => ψ x * θ x
  let ξ := fun x => (η x : ℂ)
  have hξ : ContDiff ℝ ∞ ξ := Complex.ofRealCLM.contDiff.comp (hψ.mul hθ)
  have hξL : tsupport ξ ⊆ L := by
    apply Subset.trans _ hθL
    apply closure_mono
    intro x hx
    exact fun hz => hx (by simp [ξ,η,show θ x = 0 from hz])
  obtain ⟨D,b,hD,_,_,hb⟩ := htr J ξ hξ hξL
  specialize hb hn
  subst b
  have he : (fun t => ∫ x, ψ x • f (x,t)) =ᵐ[GraphTrace.slabMeasure a]
      GraphTrace.pairing h e u J ξ := by
    filter_upwards [ae_chart hh hφ hL ht hu,
      show ∀ᵐ t ∂GraphTrace.slabMeasure a, t ∈ Ioo (-a) 0 from
        ae_restrict_mem measurableSet_Ioo] with t ht' ht''
    apply integral_congr_ae
    filter_upwards [ht'] with x hx
    rw [hf x t ht'']
    by_cases hl : x ∈ L
    · rw [hx hl]
      simp [ξ,η,Complex.real_smul,mul_assoc]
    · have hz : θ x = 0 := not_ne_iff.mp fun hn' => hl (hθL (subset_tsupport θ hn'))
      simp [ξ,η,hz]
  refine ⟨D,hD.1.ae_eq he.symm,hD.2.1,?_⟩
  filter_upwards [hD.2.2,he] with t ht' he'
  rw [he']
  exact ht'

end AdaptedTrace

section Frame
open NormalSymbol GraphTrace
open scoped ComplexConjugate
variable {E : Fin n → Cn n}

/-- Contraction at the first row reduces orthogonality of the minors to
orthogonality in degree one less. -/
theorem coeff_inFrame (ho : ∀ i j, ∑ a, conj (E i a) * E j a = delta i j)
    (v : AntiFiber n q) (J : AntiIndex n q) :
    coeff E (inFrame E v) J = v J := by
  induction q with
  | zero =>
    have he (K : AntiIndex n 0) : K = J := Subtype.ext
      ((Finset.card_eq_zero.mp K.property).trans (Finset.card_eq_zero.mp J.property).symm)
    unfold coeff
    rw [Finset.sum_eq_single J _ (by simp),frame_column]
    · simp only [inFrame,WithLp.ofLp_toLp]
      rw [Finset.sum_eq_single J _ (by simp)]
      · simp
      · exact fun K _ hn => (hn (he K)).elim
    · exact fun K _ hn => (hn (he K)).elim
  | succ q ih =>
    let k := ord J 0
    let I := omitAt J 0
    let w : AntiFiber n q := WithLp.toLp 2 (dropCoeff v k)
    have hc : contract (E k) (inFrame E v) = inFrame E w := by
      ext K
      rw [← dualInterior_apply _ _ _ (expand_apply _),dual_coord E k ho]
      rfl
    have hd : coeff E (inFrame E v) J =
        dot (create (E k) (inFrame E (antiBasis n q I))) (inFrame E v) := by
      unfold coeff dot
      apply Finset.sum_congr rfl
      intro K _
      rw [frame_row_expansion E J K 0]
      simp only [Fin.val_zero,pow_zero,one_mul]
      rfl
    rw [hd,dot_create,hc]
    change coeff E (inFrame E w) I = _
    rw [ih]
    have hk : k ∉ I.val := Finset.notMem_erase _ _
    have he : ins I k hk = J := Subtype.ext (Finset.insert_erase (ord_mem J 0))
    have hs := sign_ins I k hk 0 (by rw [he])
    change dropCoeff v k I = _
    rw [dropCoeff,dite_eq_right hk,hs,he]
    simp

theorem inFrame_coeff (ho : ∀ i j, ∑ a, conj (E i a) * E j a = delta i j)
    (v : AntiFiber n q) : inFrame E (WithLp.toLp 2 (coeff E v)) = v := by
  let T : AntiFiber n q →ₗ[ℂ] AntiFiber n q :=
    { toFun := inFrame E
      map_add' := by
        intro x y
        ext I
        simp [inFrame,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        ext I
        simp [inFrame,Finset.mul_sum,mul_left_comm] }
  have hi : Function.Injective T := by
    intro x y h
    ext J
    rw [← coeff_inFrame ho x J,← coeff_inFrame ho y J,show inFrame E x = inFrame E y from h]
  obtain ⟨w,hw⟩ := (LinearMap.injective_iff_surjective.mp hi) v
  change inFrame E w = v at hw
  rw [← hw]
  apply congrArg (inFrame E)
  ext J
  exact coeff_inFrame ho w J

variable {m : ℕ} (σ : Fin m ≃ AntiIndex n q)

def toFrame (E : Fin n → Cn n) : AntiFiber n q →L[ℝ] Tangential.Fiber m :=
  ∑ i, ∑ K : AntiIndex n q, conj (inFrame E (antiBasis n q (σ i)) K) •
    (((EuclideanSpace.proj K).smulRight (Pi.single i (1 : ℂ) : Tangential.Fiber m)).restrictScalars ℝ)

def fromFrame (E : Fin n → Cn n) : Tangential.Fiber m →L[ℝ] AntiFiber n q :=
  ∑ K : AntiIndex n q, ∑ I : AntiIndex n q, inFrame E (antiBasis n q I) K •
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) (σ.symm I)).smulRight
      (antiBasis n q K)).restrictScalars ℝ)

theorem toFrame_apply (v : AntiFiber n q) (i : Fin m) :
    toFrame σ E v i = coeff E v (σ i) := by
  simp [toFrame,Finset.sum_apply,Pi.single_apply,
    coeff,mul_ite]

theorem fromFrame_apply (v : Tangential.Fiber m) :
    fromFrame σ E v = inFrame E (WithLp.toLp 2 fun I => v (σ.symm I)) := by
  ext J
  change EuclideanSpace.proj J (fromFrame σ E v) = _
  simp only [fromFrame,sum_apply,map_sum,map_smul,
    smul_apply,ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply]
  rw [Finset.sum_eq_single J]
  · simp [antiBasis,EuclideanSpace.basisFun_apply,inFrame]
  · intro K _ hK
    simp [antiBasis,EuclideanSpace.basisFun_apply,hK.symm]
  · simp

theorem frame_leftInverse (ho : ∀ i j, ∑ a, conj (E i a) * E j a = delta i j) :
    Function.LeftInverse (fromFrame σ E) (toFrame σ E) := by
  intro v
  rw [fromFrame_apply]
  simp only [toFrame_apply, Equiv.apply_symm_apply]
  exact inFrame_coeff ho v

variable {h : OpenPartialHomeomorph (Cn n) (Flat n)}
    {e : Flat n → Fin n → Cn n} {k : Fin n}

theorem toFrame_smooth (hh : Adapted Ω h e k) :
    ContDiffOn ℝ ∞ (fun z => toFrame σ (e (h z))) h.source := by
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.sum
  intro K _
  exact (Complex.conjCLE.contDiff.comp_contDiffOn (column_smooth hh (σ i) K)).smul
    contDiffOn_const

theorem fromFrame_smooth (hh : Adapted Ω h e k) :
    ContDiffOn ℝ ∞ (fun z => fromFrame σ (e (h z))) h.source := by
  apply ContDiffOn.sum
  intro K _
  apply ContDiffOn.sum
  intro I _
  exact (column_smooth hh I K).smul contDiffOn_const


/-- Choose the normal row in advance and retain the prescribed defining
function as the time coordinate. -/
theorem adapted_defining {p : Cn n} (hr : DefinesBoundaryAt ∞ Ω r p) (i : Fin n) :
    ∃ (g : OpenPartialHomeomorph (Cn n) (Flat n)) (E : Flat n → Fin n → Cn n),
      p ∈ g.source ∧ g p = 0 ∧ (fun z => (g z).2) = r ∧ Adapted Ω g E i := by
  obtain ⟨g,h0,hp,hs,hi,hside,ht,hreg⟩ := NormalSymbol.flatten hr
  have ht' : (fun z => (g z).2) = r := funext ht
  have hs' : ContDiffOn ℝ ∞ r g.source := ht' ▸ hs.snd
  have hn : ∀ y ∈ g.target, (conormal r ∘ g.symm) y ≠ 0 :=
    fun _ hy => conormal_ne_zero (hreg _ (g.map_target hy))
  obtain ⟨V,E,ho,hv,_,he,hE⟩ := frameNear i g.open_target
    ((smoothConormal g.open_source hs').comp hi g.mapsTo_symm) hn (g.map_source hp)
  let H := (g.symm.restr V).symm
  have sub : H.source ⊆ g.source := fun _ hz => hz.1
  have sub' : H.target ⊆ V := fun _ hy => interior_subset hy.2
  refine ⟨H,E,⟨hp,ho.interior_eq.symm ▸ hv⟩,h0,ht',hs.mono sub,
    hi.mono (fun _ hy => hy.1),fun z hz => hside z (sub hz),he.mono sub',?_⟩
  intro y hy
  rw [show (fun z => (H z).2) = r from ht']
  exact ⟨hn y hy.1,hE y (sub' hy)⟩

theorem frame_boundary (τ : Fin m ≃ AntiIndex n (q+1)) (hh : Adapted Ω h e k)
    (ht : (fun z => (h z).2) = r) {z : Cn n} (hz : z ∈ h.source)
    (w : Tangential.Fiber m) (hw : ∀ i, k ∈ (τ i).val → w i = 0)
    (J : AntiIndex n q) :
    ∑ j, partialZ j (fun x => (r x : ℂ)) z *
      signedCoeff j J (fromFrame τ (e (h z)) w) = 0 := by
  have ha := hh.2.2.2.2 _ (h.map_source hz)
  rw [h.left_inv hz,ht] at ha
  have hd : DifferentiableAt ℝ r z := by
    rw [← ht]
    exact (hh.1.snd.differentiableOn (by simp)).differentiableAt (h.open_source.mem_nhds hz)
  have he (j : Fin n) : partialZ j (fun x => (r x : ℂ)) z = conj (conormal r z j) := by
    have hf := Complex.ofRealCLM.hasFDerivAt.comp z hd.hasFDerivAt
    unfold conormal partialZ partialZBar partialX partialY
    change (lineDeriv ℝ (Complex.ofRealCLM ∘ r) z _ - Complex.I *
      lineDeriv ℝ (Complex.ofRealCLM ∘ r) z _) / 2 =
      conj ((lineDeriv ℝ (Complex.ofRealCLM ∘ r) z _ + Complex.I *
      lineDeriv ℝ (Complex.ofRealCLM ∘ r) z _) / 2)
    rw [(hf.hasLineDerivAt _).lineDeriv,(hf.hasLineDerivAt _).lineDeriv]
    simp [sub_eq_add_neg, map_ofNat]
  let v : AntiFiber n (q+1) := WithLp.toLp 2 (fun I => w (τ.symm I))
  have hv : ∀ I : AntiIndex n (q+1), k ∈ I.val → v I = 0 := by
    intro I hI
    exact hw _ (by simpa using hI : k ∈ (τ (τ.symm I)).val)
  have hz' := (frameKernel (e (h z)) k (conormal r z) ha.1 ha.2.1 ha.2.2 v).mpr hv
  simp_rw [he,fromFrame_apply]
  change contract (conormal r z) (inFrame (e (h z)) v) J = 0
  rw [← dualInterior_apply _ _ _ (expand_apply _),hz']
  rfl

end Frame

open NormalSymbol in
theorem Patch.frame_endpoints (P : Patch Ω (n*2-1) a)
    (hq : q+1 ≤ n) (hΩ : SmoothBoundedDomain (n := n) Ω) (hφ : UpToClosure 2 Ω φ)
    {h : OpenPartialHomeomorph (Cn n) (Flat n)} {e : Flat n → Fin n → Cn n} {k : Fin n}
    (hh : GraphTrace.Adapted Ω h e k) (hi : P.inverse = ⇑h.symm)
    (ha : 0 < a) {K L : Set (FaceSpace n)} (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) (ht : L ×ˢ Icc (-a) 0 ⊆ h.target)
    (hQ : L ×ˢ Ioo (-a) 0 ⊆ P.chart '' P.S)
    (σ : Fin m ≃ AntiIndex n (q+1))
    (v : WeightedL2 Ω φ (q+1)) (hv : v ∈ (hilbertDelBarAdjoint Ω φ q).domain)
    (hs : v ∈ (maximalDelBar Ω φ (q+1)).domain)
    {χ : Cn n → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hloc : ∀ z ∈ P.S, χ z ≠ 0 → (P.chart z).1 ∈ K)
    (i : Fin m) (hn : k ∈ (σ i).val) (ψ : FaceSpace n → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) :
    ∃ D, GraphTrace.Endpoint a (fun t => ∫ x, ψ x •
      P.localized χ (fun z => toFrame σ (e (h z))) v (x,t) i) D 0 := by
  obtain ⟨θ,hθ,_,hsθ,h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hK.isClosed hKL
  have hθL : tsupport θ ⊆ L := by
    rw [tsupport,hsθ]
    exact closure_minimal interior_subset hL.isClosed
  refine localized_endpoint hq hΩ hφ hh ha hL ht v hv hs hχ hn hθ hθL
    (fun y => P.localized χ (fun z => toFrame σ (e (h z))) v y i) ?_ ψ hψ
  intro x t ht'
  by_cases hx : x ∈ K
  · have hy : (x,t) ∈ P.chart '' P.S := hQ ⟨interior_subset (hKL hx),ht'⟩
    have hy' := ht (show (x,t) ∈ L ×ˢ Icc (-a) 0 from
      ⟨interior_subset (hKL hx),Ioo_subset_Icc_self ht'⟩)
    rw [localized,indicator_of_mem hy,hi,h.right_inv hy',Pi.smul_apply,toFrame_apply,
      (h1 x).mp hx,one_smul]
    simp [GraphTrace.coeff,PiLp.smul_apply,Complex.real_smul,Finset.mul_sum,mul_left_comm]
  · have hz : P.localized χ (fun z => toFrame σ (e (h z))) v (x,t) = 0 := by
      by_cases hy : (x,t) ∈ P.chart '' P.S
      · have hzero : χ (P.inverse (x,t)) = 0 := by
          obtain ⟨z,hz,hzy⟩ := hy
          rw [← hzy,P.inv hz]
          exact not_ne_iff.mp fun hne => hx (by simpa only [hzy] using hloc z hz hne)
        rw [localized,indicator_of_mem hy,hzero,zero_smul]
      · exact indicator_of_notMem hy _
    rw [hz,Pi.zero_apply]
    by_cases hxl : x ∈ L
    · have hy := hQ (show (x,t) ∈ L ×ˢ Ioo (-a) 0 from ⟨hxl,ht'⟩)
      obtain ⟨z,hz,hzy⟩ := hy
      have hzero : χ (h.symm (x,t)) = 0 := by
        rw [← hi,← hzy,P.inv hz]
        exact not_ne_iff.mp fun hne => hx (by simpa only [hzy] using hloc z hz hne)
      simp [hzero,GraphTrace.coeff]
    · have hzero : θ x = 0 := not_ne_iff.mp fun hne => hxl (hθL (subset_tsupport θ hne))
      rw [hzero,zero_smul]

section InteriorPair
open NormalSymbol GraphTrace FormCalculus
open scoped ComplexConjugate

private theorem zero_forms {μ : Measure (Cn n)} {f : Cn n → Forms n}
    (h : ∀ I J, Integrable (fun z => f z I J) μ ∧ (∫ z, f z I J ∂μ) = 0) :
    Integrable f μ ∧ (∫ z, f z ∂μ) = 0 := by
  have hi : Integrable f μ := Integrable.of_eval fun I =>
    Integrable.of_eval fun J => (h I J).1
  refine ⟨hi, ?_⟩
  funext I J
  rw [eval_integral hi.eval, eval_integral (hi.eval I).eval]
  exact (h I J).2

private theorem weak_integrable (hΩ : SmoothBoundedDomain (n := n) Ω)
    {b t : Cn n → ℂ} {s : ℂ} {F : Fin n → Cn n → ℂ} {p : Prop}
    (h : WeakEquation Ω p s F b) (ht : ContDiff ℝ ∞ t) :
    IntegrableOn (integrand s F b t) Ω volume :=
  (integrable_finsetSum (f := fun j z => direction s j t z * F j z) Finset.univ
    (fun j _ => integrable_product hΩ (dir_continuous _ _ ht) (h.1 j))).add
      (integrable_product hΩ ht.continuous h.2.1)

private theorem weight_conj {z : Cn n} (hd : DifferentiableAt ℝ φ z) (j : Fin n) :
    partialZ j (fun x => (φ x : ℂ)) z = conj (dBarScalar (fun x => (φ x : ℂ)) z j) := by
  have hf := Complex.ofRealCLM.hasFDerivAt.comp z hd.hasFDerivAt
  unfold dBarScalar partialZ partialZBar partialX partialY
  change (lineDeriv ℝ (Complex.ofRealCLM ∘ φ) z _ - Complex.I *
    lineDeriv ℝ (Complex.ofRealCLM ∘ φ) z _) / 2 =
    conj ((lineDeriv ℝ (Complex.ofRealCLM ∘ φ) z _ + Complex.I *
    lineDeriv ℝ (Complex.ofRealCLM ∘ φ) z _) / 2)
  rw [(hf.hasLineDerivAt _).lineDeriv,(hf.hasLineDerivAt _).lineDeriv]
  simp [sub_eq_add_neg, map_ofNat]

private theorem signed_expand (u : AntiFiber n (q+1)) (j : Fin n) (I : AntiIndex n q) :
    signedZBar j (expand u) ∅ I.val = signedCoeff j I u := by
  rw [destroyBar, signedCoeff_eq]
  by_cases hj : j ∈ I.val
  · simp [hj]
  · rw [ite_eq_right hj, dite_eq_left hj, Finset.card_empty, pow_zero, one_mul, smul_eq_mul]
    exact congrArg (fun z => rankSign j I.val * z) (expand_apply u (raiseIndex j I hj))

theorem graphOutput_memLp {μ : Measure (Cn n)} (a : Lp (AntiFiber n q) 2 μ)
    (b : Lp (AntiFiber n (q+2)) 2 μ) : MemLp (graphOutput a b) 2 μ :=
  memLp_prod_iff.mpr ⟨MemLp.of_eval fun I => MemLp.of_eval fun J =>
    (antiCoord q I J).comp_memLp a, MemLp.of_eval fun I => MemLp.of_eval fun J =>
    (antiCoord (q+2) I J).comp_memLp b⟩

private theorem lower_balance (hΩ : SmoothBoundedDomain (n := n) Ω) (hφ : UpToClosure 2 Ω φ)
    (u : WeightedL2 Ω φ (q+1)) (hu : u ∈ (hilbertDelBarAdjoint Ω φ q).domain)
    {t : Cn n → ℂ} (ht : ContDiff ℝ ∞ t) (hc : HasCompactSupport t) :
    let a := hilbertDelBarAdjoint Ω φ q ⟨u,hu⟩
    let f := fun z => (interiorTerm t φ z (expand (u z))).1 - t z • expand (a z)
    IntegrableOn f Ω volume ∧ (∫ z in Ω, f z) = 0 := by
  intro a f
  obtain ⟨D,hd,he⟩ := weight_extension hφ
  apply zero_forms
  intro I J
  by_cases hj : I = ∅ ∧ J.card = q
  · obtain ⟨rfl,hJ⟩ := hj
    let K : AntiIndex n q := ⟨J,hJ⟩
    have hw := lower_equation hΩ hφ u hu hd he K
    have eq : (fun z => f z ∅ J) =ᵐ[volume.restrict (Ω : Set (Cn n))]
        integrand (-Complex.I) (lowerFlux u K) (lowerSource u a D K) t := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with z hz
      have hz' := (hφ.2.1.differentiableOn (by norm_num)).differentiableAt (Ω.isOpen.mem_nhds hz)
      change f z ∅ K.val = _
      simp only [f,interiorTerm,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        signed_expand,expand_apply,integrand,lowerFlux,lowerSource,contract,WithLp.ofLp_toLp,
        weight_conj hz',he hz]
      simp only [add_mul,Finset.sum_add_distrib,mul_sub,Finset.mul_sum]
      simp only [direction,partialZ,neg_mul,sub_eq_add_neg,← mul_assoc]
      abel
    exact ⟨(weak_integrable hΩ hw ht).congr eq.symm,
      (integral_congr_ae eq).trans (hw.2.2 t ht hc (by simp))⟩
  · have hz (z) : f z I J = 0 := by
      let ξ : Cn n := fun j => conj (partialZ j t z + t z * partialZ j (fun x => (φ x : ℂ)) z)
      have h := dual_support ξ (u z) I J hj
      simp only [dualInterior,ξ,starRingEnd_self_apply] at h
      change (∑ j, (partialZ j t z + t z * partialZ j (fun x => (φ x : ℂ)) z) •
        signedZBar j (expand (u z))) I J - t z • expand (a z) I J = 0
      rw [h]
      simp [expand,antiCoord,hj]
    simp only [hz,integral_zero]
    exact ⟨integrable_zero _ _ _,trivial⟩

private theorem upper_balance (hΩ : SmoothBoundedDomain (n := n) Ω) (hφ : UpToClosure 2 Ω φ)
    (u : WeightedL2 Ω φ q) (hu : u ∈ (maximalDelBar Ω φ q).domain)
    {t : Cn n → ℂ} (ht : ContDiff ℝ ∞ t) (hc : HasCompactSupport t) (hs : tsupport t ⊆ Ω) :
    let b := maximalDelBar Ω φ q ⟨u,hu⟩
    let f := fun z => (interiorTerm t φ z (expand (u z))).2 - t z • expand (b z)
    IntegrableOn f Ω volume ∧ (∫ z in Ω, f z) = 0 := by
  intro b f
  apply zero_forms
  intro I J
  by_cases hj : I = ∅ ∧ J.card = q+1
  · obtain ⟨rfl,hJ⟩ := hj
    let K : AntiIndex n (q+1) := ⟨J,hJ⟩
    have hw := upper_equation hΩ hφ u hu K
    have eq : (fun z => f z ∅ J) =
        fun z => -integrand Complex.I (upperFlux u K) (fun y => b y K) t z := by
      funext z
      change f z ∅ K.val = _
      simp only [f, interiorTerm,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,
        Finset.sum_apply,expand_apply,integrand,upperFlux,direction,partialZBar]
      simp only [neg_add,sub_eq_add_neg]
    rw [eq,integral_neg]
    exact ⟨(weak_integrable hΩ hw ht).neg, by rw [show (∫ z in Ω,
      integrand Complex.I (upperFlux u K) (fun y => b y K) t z) = 0 from
        hw.2.2 t ht hc (fun _ => hs), neg_zero]⟩
  · have hz (z) : f z I J = 0 := by
      have h := expand_create (dBarScalar t z) (u z) I J
      simp only [f,interiorTerm,Pi.sub_apply,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
      rw [← show antiCoord (q+1) I J (create (dBarScalar t z) (u z)) =
        ∑ j, partialZBar j t z * leftWedge (dzBar j) (expand (u z)) I J from h]
      simp [expand,antiCoord,hj]
    simp only [hz,integral_zero]
    exact ⟨integrable_zero _ _ _,trivial⟩

set_option maxHeartbeats 950000 in
theorem graph_interior (hΩ : SmoothBoundedDomain (n := n) Ω) (hφ : UpToClosure 2 Ω φ)
    (u : WeightedL2 Ω φ (q+1)) (hu : u ∈ (hilbertDelBarAdjoint Ω φ q).domain)
    (hs : u ∈ (maximalDelBar Ω φ (q+1)).domain) :
    Interior Ω φ u (graphOutput (hilbertDelBarAdjoint Ω φ q ⟨u,hu⟩)
      (maximalDelBar Ω φ (q+1) ⟨u,hs⟩)) := by
  let a := hilbertDelBarAdjoint Ω φ q ⟨u,hu⟩
  let b := maximalDelBar Ω φ (q+1) ⟨u,hs⟩
  intro t ht hc hsub
  let f := fun z => interiorTerm t φ z (expand (u z))
  let g := fun z => t z • graphOutput a b z
  have hg : IntegrableOn g Ω volume := by
    have hi (k : ℕ) (v : WeightedL2 Ω φ k) :
        IntegrableOn (fun z => t z • expand (v z)) Ω volume :=
      Integrable.of_eval fun I => Integrable.of_eval fun J =>
        integrable_product hΩ ht.continuous (memLp_unweighted hΩ hφ (u := fun z => antiCoord k I J (v z)) ((antiCoord k I J).comp_memLp v))
    exact (hi _ a).prodMk (hi _ b)
  obtain ⟨li,le⟩ := lower_balance hΩ hφ u hu ht hc
  obtain ⟨ri,re⟩ := upper_balance hΩ hφ u hs ht hc hsub
  have hd : IntegrableOn (f - g) Ω volume := li.prodMk ri
  have he : (∫ z in Ω, (f - g) z) = 0 :=
    (integral_pair li ri).trans (by rw [le,re]; rfl)
  change (∫ z in Ω, g z) = ∫ z in Ω, f z
  have h := integral_add hd hg
  rw [he,zero_add] at h
  simpa only [← Pi.add_apply,sub_add_cancel] using h.symm

theorem interior_restrict {u v : Cn n → AntiFiber n (q+1)} {w : Cn n → Output n}
    (h : Interior Ω φ u w) {W : Set (Cn n)} (hs : W ⊆ Ω) (he : EqOn u v W) :
    Interior W φ v w := by
  intro t ht hc hsub
  have hz {z} (hn : z ∉ W) : t =ᶠ[𝓝 z] 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (mt (@hsub z) hn)
  have zero (z) (hn : z ∉ W) (a : Forms n) : interiorTerm t φ z a = 0 := by
    have hd (v : Cn n) : lineDeriv ℝ t z v = 0 := by
      rw [(hz hn).lineDeriv_eq]
      simp [lineDeriv]
    simp [interiorTerm,partialZ,partialZBar,partialX,partialY,hd,(hz hn).eq_of_nhds]
  have hl (S : Set (Cn n)) (hw : W ⊆ S) :
      (∫ z in S, t z • w z) = ∫ z, t z • w z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hn => by
      simp [(hz (mt (@hw z) hn)).eq_of_nhds]
  have hr (S : Set (Cn n)) (hw : W ⊆ S) (a : Cn n → AntiFiber n (q+1)) :
      (∫ z in S, interiorTerm t φ z (expand (a z))) =
        ∫ z, interiorTerm t φ z (expand (a z)) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hn => zero z (mt (@hw z) hn) _
  change (∫ z in W, t z • w z) = ∫ z in W, interiorTerm t φ z (expand (v z))
  rw [hl W Subset.rfl,← hl Ω hs,h t ht hc (hsub.trans hs)]
  change (∫ z in Ω, interiorTerm t φ z (expand (u z))) = _
  rw [hr Ω hs,hr W Subset.rfl]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hn : z ∈ W
  · rw [he hn]
  · rw [zero z hn,zero z hn]

end InteriorPair
end FourVolumes.AN05.D01_GRAPH
