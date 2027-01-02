import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletKernels
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelCompact
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelUniqueness
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletSpectrum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletSmoothData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletLocalLimits
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletBoundaryLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DirichletAdjointLimit
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.DirichletKernels
open RicciFlow Geometry
local instance kernelMeasurableSpace (M : Manifold) : MeasurableSpace M := borel M
local instance kernelBorelSpace (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {D : Set M} {q : M}
set_option maxHeartbeats 800000

lemma test_integrable {G : RiemannianMetric M} (V : Volume G)
    {φ f : M → ℝ} (hφ : Test D φ) (hf : ContinuousOn f D) :
    Integrable (fun x => φ x * f x) (V.measure.μ.restrict D) := by
  let _ := SmoothData.locally_finite V
  apply Integrable.integrableOn
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
  · exact (((continuousOn_univ.mp hφ.1.continuousOn).continuousOn).mul
      (hf.mono hφ.2.2)).integrableOn_compact hφ.2.1
  · intro x hx
    exact subset_tsupport _ (left_ne_zero_of_mul (show φ x * f x ≠ 0 from hx))

/-- Localization converts inequalities for nonnegative terminal data to
pointwise inequalities on the open domain. -/
lemma le_of_tests (d : Domain D q) {g : RiemannianMetric M} (V : Volume g)
    {f k : M → ℝ} (hf : ContinuousOn f D) (hk : ContinuousOn k D)
    (h : ∀ φ, Test D φ → (∀ x, 0 ≤ φ x) →
      (∫ x in D, φ x * f x ∂V.measure.μ) ≤ ∫ x in D, φ x * k x ∂V.measure.μ)
    (x : M) (hx : x ∈ D) : f x ≤ k x := by
  by_contra! hlt
  have hn : D ∩ {y | k y < f y} ∈ 𝓝 x := inter_mem (d.opened.mem_nhds hx)
    (show ∀ᶠ y in 𝓝 x, k y < f y from (hk.continuousAt (d.opened.mem_nhds hx)).eventually_lt (hf.continuousAt (d.opened.mem_nhds hx)) hlt)
  obtain ⟨β,_,hs⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) x).mem_iff.mp hn
  have ht : Test D β := ⟨β.contMDiff.contMDiffOn, β.hasCompactSupport,
    fun _ hy => (hs hy).1⟩
  have he := h β ht (fun _ => β.nonneg)
  let μ := V.measure.μ.restrict D
  have if' := test_integrable V ht hf
  have ik' := test_integrable V ht hk
  have hp : 0 < ∫ y, β y * f y - β y * k y ∂μ := by
    have hp' : ∀ y ∈ Function.support β, 0 < β y * f y - β y * k y := by
      intro y hy
      rw [← mul_sub]
      exact mul_pos (lt_of_le_of_ne β.nonneg (Ne.symm hy))
        (sub_pos.mpr (hs (subset_tsupport _ hy)).2)
    apply (integral_pos_iff_support_of_nonneg _ (if'.sub ik')).mpr
    · have hpos : 0 < μ (Function.support β) := by
        unfold μ
        rw [Measure.restrict_apply β.isOpen_support.measurableSet,
          inter_eq_left.mpr (show Function.support β ⊆ D from
            fun _ hy => (hs (subset_tsupport _ hy)).1)]
        let _ := Dirichlet.volume_positive V.measure
        exact β.isOpen_support.measure_pos _ β.nonempty_support
      exact hpos.trans_le (measure_mono fun y hy => (hp' y hy).ne')
    · intro y
      by_cases hy : β y = 0
      · simp [hy]
      exact (hp' y hy).le
  rw [integral_sub if' ik'] at hp
  exact (not_lt.mpr he) (sub_pos.mp hp)

theorem unique : uniqueness := by
  intro M g a b V q D hd u v hu hv t ht
  have cont (w : ℝ → M → ℝ) (hw : Kernel V D a b q w) : ContinuousOn (w t) D :=
    hw.boundary.1.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨ht,subset_closure hx⟩)
  have he (φ) (hφ : Test D φ) :
      (∫ x in D, φ x * u t x ∂(V t).measure.μ) = ∫ x in D, φ x * v t x ∂(V t).measure.μ := by
    obtain ⟨h,hh⟩ := hu.adjoint t ht φ hφ
    exact (hu.pairing t ht φ hφ h hh).trans (hv.pairing t ht φ hφ h hh).symm
  intro x hx
  exact le_antisymm
    (le_of_tests hd (V t) (cont u hu) (cont v hv)
      (fun φ hφ _ => (he φ hφ).le) x hx)
    (le_of_tests hd (V t) (cont v hv) (cont u hu)
      (fun φ hφ _ => (he φ hφ).ge) x hx)

theorem approximatePole (d : Domain D q) {g : RiemannianMetric M} (V : Volume g) :
    ∃ f : ℕ → M → ℝ,
      (∀ n, Test D (f n) ∧ (∀ x, 0 ≤ f n x) ∧ (∫ x in D, f n x ∂V.measure.μ) = 1) ∧
      (∀ U ∈ 𝓝 q, ∀ᶠ n in atTop, tsupport (f n) ⊆ U) ∧
      ∀ φ : M → ℝ, Integrable φ (V.measure.μ.restrict D) → ContinuousAt φ q →
        Tendsto (fun n => ∫ x in D, φ x * f n x ∂V.measure.μ) atTop (𝓝 (φ q)) := by
  let _ := SmoothData.locally_finite V
  let _ := Dirichlet.volume_positive V.measure
  let μ := V.measure.μ.restrict D
  let _ : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt d.compact.measure_lt_top⟩
  obtain ⟨b,hbD,hb⟩ := ((SmoothBumpFunction.nhds_basis_tsupport (I := M.model) q).restrict_subset
    (d.opened.mem_nhds d.pole)).exists_antitone_subbasis
  have hD (n) : tsupport (b n) ⊆ D := (hbD n).2
  let c (n : ℕ) := ∫ x, b n x ∂μ
  have hc (n) : 0 < c n := by
    apply (integral_pos_iff_support_of_nonneg (fun _ => (b n).nonneg)
      ((b n).continuous.integrable_of_hasCompactSupport (b n).hasCompactSupport)).mpr
    unfold μ
    rw [Measure.restrict_apply (b n).isOpen_support.measurableSet,
      inter_eq_left.mpr (show Function.support (b n) ⊆ D from
        fun _ hy => hD n (subset_tsupport _ hy))]
    exact (b n).isOpen_support.measure_pos _ (b n).nonempty_support
  let f (n : ℕ) (x : M) := (c n)⁻¹ * b n x
  have hs (n) : tsupport (f n) ⊆ tsupport (b n) := by
    apply closure_mono
    intro x hx
    exact fun h => hx (by simp [f,show b n x = 0 from h])
  have hn (n x) : 0 ≤ f n x := mul_nonneg (inv_nonneg.mpr (hc n).le) (b n).nonneg
  have hi (n) : (∫ x, f n x ∂μ) = 1 :=
    (integral_const_mul _ _).trans (inv_mul_cancel₀ (hc n).ne')
  have ht (n) : Test D (f n) :=
    ⟨(contMDiff_const.mul (b n).contMDiff).contMDiffOn,
      (b n).hasCompactSupport.of_isClosed_subset isClosed_closure (hs n),(hs n).trans (hD n)⟩
  refine ⟨f, fun n => ⟨ht n,hn n,hi n⟩, fun U hU => ?_, fun φ hφ hq => ?_⟩
  · exact (hb.eventually_subset hU).mono fun n h => (hs n).trans h
  have hlim : ∀ U : Set M, IsOpen U → q ∈ U → TendstoUniformlyOn f 0 atTop Uᶜ := by
    intro U ho hq'
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε he
    filter_upwards [hb.eventually_subset (ho.mem_nhds hq')] with n h x hx
    have hz : f n x = 0 := not_ne_iff.mp fun hn' => hx (h (hs n (subset_tsupport _ hn')))
    simpa [hz] using he
  have h := tendsto_integral_peak_smul_of_integrable_of_tendsto
    (μ := μ) MeasurableSet.univ (univ_mem : univ ∈ 𝓝 q) (measure_ne_top _ _)
    (Eventually.of_forall hn) hlim (by simp [hi])
    (Eventually.of_forall fun n =>
      (continuousOn_univ.mp (ht n).1.continuousOn).aestronglyMeasurable) hφ hq
  simpa only [smul_eq_mul,mul_comm] using h

/-- Fatou on a single time slice does not require convergence near the
lateral boundary. -/
lemma mass_of_limit (d : Domain D q) {g : RiemannianMetric M} (V : Volume g)
    {u : ℕ → M → ℝ} {v : M → ℝ}
    (hi : ∀ n, Integrable (u n) (V.measure.μ.restrict D))
    (hn : ∀ n, ∀ x ∈ D, 0 ≤ u n x)
    (hm : ∀ n, (∫ x in D, u n x ∂V.measure.μ) ≤ 1)
    (hc : ∀ x ∈ D, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    (∀ x ∈ D, 0 ≤ v x) ∧ Integrable v (V.measure.μ.restrict D) ∧
      (∫ x in D, v x ∂V.measure.μ) ≤ 1 := by
  let μ := V.measure.μ.restrict D
  have ha : ∀ᵐ x ∂μ, x ∈ D := ae_restrict_mem d.opened.measurableSet
  have hv (x) (hx : x ∈ D) : 0 ≤ v x :=
    ge_of_tendsto (hc x hx) (Eventually.of_forall fun n => hn n x hx)
  have hb : (∫⁻ x, ENNReal.ofReal (v x) ∂μ) ≤ ENNReal.ofReal 1 := by
    have hfat := lintegral_liminf_le' (μ := μ) (u := atTop)
      (f := fun n x => ENNReal.ofReal (u n x)) fun n => (hi n).aemeasurable.ennreal_ofReal
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) (hfat.trans ?_)
    · exact ha.mono fun x hx => (ENNReal.tendsto_ofReal (hc x hx)).liminf_eq.symm
    · apply liminf_le_of_frequently_le'
      apply Eventually.frequently
      apply Eventually.of_forall
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ha.mono fun x hx => hn n x hx)]
      exact ENNReal.ofReal_le_ofReal (hm n)
  have hvi : Integrable v μ := by
    refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).1)
      (ha.mono fun x hx => hc x hx), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ha.mono fun x hx => hv x hx)]
    exact hb.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hv,hvi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hvi (ha.mono fun x hx => hv x hx)] at hb
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hb

/-- Pass smooth-data duality to the pole. Only local bounds on the support of
the spatial test are needed, even if the approximations peak elsewhere. -/
lemma pairing_of_limit (d : Domain D q) {g : ℝ → RiemannianMetric M}
    (V : ∀ t, Volume (g t)) {s b : ℝ} (hs : s < b)
    {φ : M → ℝ} (hφ : Test D φ) {h : ℝ → M → ℝ} (hh : Adjoint g D s b φ h)
    {f u : ℕ → M → ℝ} {v : M → ℝ}
    (hp : ∀ ψ : M → ℝ, Integrable ψ ((V b).measure.μ.restrict D) → ContinuousAt ψ q →
      Tendsto (fun n => ∫ x in D, ψ x * f n x ∂(V b).measure.μ) atTop (𝓝 (ψ q)))
    (hi : ∀ n, Integrable (u n) ((V s).measure.μ.restrict D))
    (hc : ∀ x ∈ D, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hb : ∃ C : ℝ, ∀ n, ∀ x ∈ tsupport φ, ‖u n x‖ ≤ C)
    (he : ∀ n, (∫ x in D, φ x * u n x ∂(V s).measure.μ) =
      ∫ x in D, h b x * f n x ∂(V b).measure.μ) :
    (∫ x in D, φ x * v x ∂(V s).measure.μ) = h b q := by
  let _ := SmoothData.locally_finite (V s)
  let _ := SmoothData.locally_finite (V b)
  have hcont : ContinuousOn (h b) (closure D) :=
    hh.1.1.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨right_mem_Icc.mpr hs.le,hx⟩)
  have hright := hp (h b) ((hcont.integrableOn_compact d.compact).mono_set subset_closure)
    (hcont.continuousAt (mem_of_superset (d.opened.mem_nhds d.pole) subset_closure))
  simp_rw [← he] at hright
  obtain ⟨C,hC⟩ := hb
  have hφc := continuousOn_univ.mp hφ.1.continuousOn
  refine tendsto_nhds_unique ?_ hright
  apply tendsto_integral_of_dominated_convergence (fun x => ‖φ x‖ * C)
  · exact fun n => hφc.aestronglyMeasurable.mul (hi n).1
  · exact (hφc.integrable_of_hasCompactSupport hφ.2.1).norm.mul_const C
  · intro n
    apply Eventually.of_forall
    intro x
    rw [norm_mul]
    by_cases hx : φ x = 0
    · simp [hx]
    exact mul_le_mul_of_nonneg_left (hC n x (subset_tsupport _ hx)) (norm_nonneg _)
  · exact (ae_restrict_mem d.opened.measurableSet).mono fun x hx =>
      tendsto_const_nhds.mul (hc x hx)


lemma unrestricted_fundamental {g : ℝ → RiemannianMetric M} {V : ∀ t, Volume (g t)}
    {a b : ℝ} {u : ℝ → M → ℝ} (hu : KernelCompact.Kernel V a b q u) :
    Fundamental V univ a b q u := by
  refine ⟨hu.1.1, fun t ht x _ => hu.1.2 t ht x,
    fun t ht x _ => (hu.2.1 t ht).1 x, fun φ hφ => ?_⟩
  simp only [Measure.restrict_univ]
  exact hu.2.2 φ hφ.1


open KernelComparison Parabolic Sobolev
variable {g : ℝ → RiemannianMetric M} {a b : ℝ}

open Boundary (lap_congr spatial_slice operator_convex)

/-- One chart and uniform bounds for the entire strip, usable for every
smooth spatial function on D. -/
lemma local_operator (hamb : M.model.boundary M = ∅) (hopen : IsOpen D)
    (hg : IsFlow g (Icc a b)) (hab : a < b)
    {o : M} (ho : o ∈ D) :
    ∃ (e : OpenPartialHomeomorph M (Coord M.dim)) (l B : ℝ),
      o ∈ e.source ∧ e.source ⊆ D ∧ 0 < l ∧
      ∀ z ∈ e.source, ∀ t ∈ Icc a b, |scalar (g t) z| ≤ B ∧
      ∃ (A : Principal M.dim) (v : Coord M.dim), A.PosSemidef ∧
        (∀ w : Coord M.dim, l * ‖w‖^2 ≤ ∑ i, ∑ j, A i j * (w i * w j)) ∧
        (∑ i, A i i) ≤ B ∧ ‖v‖ ≤ B ∧
        ∀ f : M → ℝ, ScalarOn M D f →
          ContDiffAt ℝ ∞ (f ∘ e.symm) (e z) ∧
          operator A v (f ∘ e.symm) (e z) = laplacian (g t) f z := by
  obtain ⟨e,l,B,he,hD,hl,_,A,v,_,_,hop⟩ :=
    Boundary.local_operator hamb hopen hg hab ho
  refine ⟨e,l,B,he,hD,hl,?_⟩
  intro z hz t ht
  exact ⟨(hop z hz t ht).1,A (z,t),v (z,t),(hop z hz t ht).2⟩

variable {V : ∀ t, Volume (g t)} {u : ℝ → M → ℝ}

/-- The terminal point mass rules out the zero alternative of the strong
maximum principle, without assuming conservation of the Dirichlet mass. -/
theorem strict_positive_open (hamb : M.model.boundary M = ∅) (hopen : IsOpen D)
    (hq : q ∈ D) (hg : IsFlow g (Icc a b))
    (hu : Fundamental V D a b q u) (hconn : IsPreconnected D)
    {t : ℝ} (ht : t ∈ Ico a b) {x : M} (hx : x ∈ D) : 0 < u t x := by
  obtain ⟨β,_,hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) q).mem_iff.mp
    (hopen.mem_nhds hq)
  have hp := hu.2.2.2 β ⟨β.contMDiff.contMDiffOn,β.hasCompactSupport,hβ⟩
  rw [β.eq_one] at hp
  obtain ⟨r,hr,hpos⟩ := ((show ∀ᶠ r in 𝓝[<] b, r ∈ Ioo t b from Ioo_mem_nhdsLT ht.2).and
    (hp.eventually (lt_mem_nhds zero_lt_one))).exists
  have hs : Icc a r ⊆ Ico a b := fun _ hy => ⟨hy.1,hy.2.trans_lt hr.2⟩
  let w : ℝ → M → ℝ := fun s => u (-s)
  let c : ℝ → M → ℝ := fun s z => -scalar (g (-s)) z
  have hw : UniformSuper D (-r) (-a) c w := by
    intro o ho
    obtain ⟨e,l,B,he,hD,hl,h⟩ := local_operator hamb hopen hg (ht.1.trans_lt ht.2) ho
    refine ⟨M.dim,e,l,B,he,hD,hl,?_⟩
    intro z hz s hst
    have hm : MapsTo (fun y => -y) (Icc (-r) (-a)) (Ico a b) :=
      fun _ hy => rev_mem hs hy
    have hst' := hm (Ioc_subset_Icc_self hst)
    obtain ⟨hB,A,v,hA,h₁,h₂,h₃,hf⟩ := h z hz _ (Ico_subset_Icc_self hst')
    obtain ⟨hd,heq⟩ := hf _ (spatial_slice hu.1 hst')
    have hrate := (hu.2.1 _ hst' z (hD hz)).comp s
      (hasDerivAt_id' s).neg.hasDerivWithinAt hm
    refine ⟨by simpa [c] using hB,A,v,hA,h₁,h₂,h₃,hd.of_le (by simp),_,
      hrate.mono_of_mem_nhdsWithin (Icc_mem_nhdsLT_of_mem hst),?_⟩
    unfold w c
    rw [heq]
    exact le_of_eq (by ring)
  have hc : ContinuousOn (Function.uncurry w) (Icc (-r) (-a) ×ˢ D) :=
    hu.1.continuousOn.comp (f := fun z : ℝ × M => (-z.1,z.2))
      (continuous_fst.neg.prodMk continuous_snd).continuousOn
      (fun _ hz => ⟨rev_mem hs hz.1,hz.2⟩)
  refine lt_of_le_of_ne (hu.2.2.1 t ht x hx) fun hz => ?_
  have htr : -t ∈ Ioc (-r) (-a) := ⟨neg_lt_neg hr.1,neg_le_neg ht.1⟩
  have hzero := matrixStrong D (-r) (-a) c w hconn hw hc
    (fun s hst => hu.2.2.1 _ (rev_mem hs hst)) (-t) htr x hx
    (by simpa [w] using hz.symm) (-r) (left_mem_Icc.mpr htr.1.le)
  have he : (∫ y in D, β y * u r y ∂(V r).measure.μ) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    exact mul_eq_zero_of_right _ (by simpa [w] using hzero y hy)
  exact (ne_of_gt hpos) he

theorem strict_positive (d : Domain D q) (hg : IsFlow g (Icc a b))
    (hu : Fundamental V D a b q u) (hconn : IsPreconnected D)
    {t : ℝ} (ht : t ∈ Ico a b) {x : M} (hx : x ∈ D) : 0 < u t x :=
  strict_positive_open d.ambient d.opened d.pole hg hu hconn ht hx

def Forward (g : ℝ → RiemannianMetric M) (D : Set M) (s b : ℝ) (h : ℝ → M → ℝ) :=
  ContinuousOn (Function.uncurry h) (Icc s b ×ˢ closure D) ∧
  SmoothOnCylinder (Ioc s b) D h ∧
  ∀ t ∈ Ioc s b, ∀ x ∈ D, HasDerivWithinAt (fun r => h r x)
    (laplacian (g t) (h t) x) (Ioc s b) t

lemma compare_forcing (d : Domain D q) (hg : IsFlow g (Icc a b))
    {s : ℝ} (hs : s ∈ Ico a b) {h k : ℝ → M → ℝ}
    (hh : ContinuousOn (Function.uncurry h) (Icc s b ×ˢ closure D))
    (hk : ContinuousOn (Function.uncurry k) (Icc s b ×ˢ closure D))
    (sh : SmoothOnCylinder (Ioc s b) D h) (sk : SmoothOnCylinder (Ioc s b) D k)
    (C : ℝ) (hC : 0 ≤ C)
    (hrate : ∀ t ∈ Ioc s b, ∀ x ∈ D, ∃ r : ℝ,
      HasDerivWithinAt (fun y => k y x - h y x) r (Ioc s b) t ∧
      laplacian (g t) (k t) x - laplacian (g t) (h t) x ≤ r + C)
    (hi : ∀ x ∈ D, h s x ≤ k s x)
    (hb : ∀ t ∈ Icc s b, ∀ x ∈ frontier D, h t x ≤ k t x) :
    ∀ t ∈ Icc s b, ∀ x ∈ closure D, h t x ≤ k t x + C * (t-s) := by
  have hel : AdjointLimit.Elliptic D s b (fun t => laplacian (g t)) :=
    fun t ht => AdjointLimit.fixed_elliptic d (hs.1.trans_lt hs.2) hg t
      ⟨hs.1.trans ht.1,ht.2⟩
  simpa only [add_zero] using AdjointLimit.compare d hs.2.le hel hh hk
    (fun _ ht => spatial_slice sh ht) (fun _ ht => spatial_slice sk ht) (η := 0) hC
    (fun x hx => by simpa only [add_zero] using hi x hx)
    (fun t ht x hx => by simpa only [add_zero] using hb t ht x hx)
    (fun t ht x hx _ => hrate t ht x hx)

lemma forward_compare (d : Domain D q) (hg : IsFlow g (Icc a b))
    {s : ℝ} (hs : s ∈ Ico a b) {h k : ℝ → M → ℝ}
    (hh : Forward g D s b h) (hk : Forward g D s b k)
    (hi : ∀ x ∈ D, h s x ≤ k s x)
    (hb : ∀ t ∈ Icc s b, ∀ x ∈ frontier D, h t x ≤ k t x) :
    ∀ t ∈ Icc s b, ∀ x ∈ closure D, h t x ≤ k t x := by
  have hcmp := compare_forcing d hg hs hh.1 hk.1 hh.2.1 hk.2.1 0 le_rfl
    (fun t ht x hx => ⟨_,(hk.2.2 t ht x hx).sub (hh.2.2 t ht x hx),by simp⟩) hi hb
  simpa using hcmp

lemma forward_const (d : Domain D q) (hg : IsFlow g (Icc a b))
    {s : ℝ} (hs : s ∈ Ico a b) (c : ℝ) : Forward g D s b (fun _ _ => c) := by
  refine ⟨continuousOn_const,contMDiffOn_const,?_⟩
  intro t ht x _
  rw [Boundary.lapConst d hg (hs.1.trans_lt hs.2) (t := t) ⟨hs.1.trans ht.1.le,ht.2⟩ x c]
  exact hasDerivWithinAt_const t (Ioc s b) c

lemma Adjoint.forward {s : ℝ} {φ : M → ℝ} {h : ℝ → M → ℝ}
    (hh : Adjoint g D s b φ h) {E : Set M} (hE : E ⊆ D) : Forward g E s b h :=
  ⟨hh.1.1.mono (Set.prod_mono (Subset.refl _) (closure_mono hE)),
    hh.2.2.1.mono (Set.prod_mono (Subset.refl _) hE),
    fun t ht x hx => hh.2.2.2 t ht x (hE hx)⟩

lemma adjoint_nonneg (d : Domain D q) (hg : IsFlow g (Icc a b))
    {s : ℝ} (hs : s ∈ Ico a b) {φ : M → ℝ} {h : ℝ → M → ℝ}
    (hh : Adjoint g D s b φ h) (hp : ∀ x, 0 ≤ φ x) :
    ∀ t ∈ Icc s b, ∀ x ∈ closure D, 0 ≤ h t x := by
  apply forward_compare d hg hs (forward_const d hg hs 0) (hh.forward (Subset.refl D))
  · intro x hx
    rw [hh.2.1 hx]
    exact hp x
  intro t ht x hx
  rw [hh.1.2 t ht x hx]

lemma test_integral {E : Set M} (hDE : D ⊆ E) {φ : M → ℝ} (hφ : Test D φ)
    (μ : Measure M) (v : M → ℝ) :
    (∫ x in D, φ x * v x ∂μ) = ∫ x in E, φ x * v x ∂μ := by
  have h (S : Set M) (hs : D ⊆ S) :
      (∫ x in S, φ x * v x ∂μ) = ∫ x, φ x * v x ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport φ from
      fun h => hx (hs (hφ.2.2 h))),zero_mul]
  exact (h D (Subset.refl _)).trans (h E hDE).symm

theorem nested (hg : IsFlow g (Icc a b)) {E : Set M} (d : Domain D q)
    (e : Domain E q) (hDE : D ⊆ E) {v : ℝ → M → ℝ}
    (hu : Kernel V D a b q u) (hv : Kernel V E a b q v)
    {s : ℝ} (hs : s ∈ Ico a b) : ∀ x ∈ D, u s x ≤ v s x := by
  apply le_of_tests d (V s) (spatial_slice hu.fundamental.1 hs).continuousOn
    ((spatial_slice hv.fundamental.1 hs).continuousOn.mono hDE)
  intro φ hφ hp
  have hφ' : Test E φ := ⟨hφ.1,hφ.2.1,hφ.2.2.trans hDE⟩
  obtain ⟨h,hh⟩ := hu.adjoint s hs φ hφ
  obtain ⟨k,hk⟩ := hv.adjoint s hs φ hφ'
  rw [hu.pairing s hs φ hφ h hh,test_integral hDE hφ,hv.pairing s hs φ hφ' k hk]
  refine forward_compare d hg hs (hh.forward (Subset.refl _)) (hk.forward hDE)
    (fun x hx => by rw [hh.2.1 hx,hk.2.1 (hDE hx)]) ?_ b (right_mem_Icc.mpr hs.2.le)
    q (subset_closure d.pole)
  intro t ht x hx
  rw [hh.1.2 t ht x hx]
  exact adjoint_nonneg e hg hs hk hp t ht x (closure_mono hDE hx.1)

lemma cutoff (d : Domain D q) {K : Set M} (hc : IsCompact K) (hs : K ⊆ D) :
    ∃ φ, Test D φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ K, φ x = 1 := by
  obtain ⟨φ,hφ,hb,h1,h0⟩ := spatial_cutoff d.opened hc hs
  have hsub : tsupport φ ⊆ D := by
    intro x hx
    by_contra h
    exact (notMem_tsupport_iff_eventuallyEq.mpr (show φ =ᶠ[𝓝 x] 0 from h0 x h)) hx
  exact ⟨φ,⟨hφ,d.compact.of_isClosed_subset isClosed_closure (hsub.trans subset_closure),hsub⟩,
    hb,fun x hx => (h1 x hx).self_of_nhds⟩

lemma test_mass_le (d : Domain D q) (hg : IsFlow g (Icc a b))
    (hu : Kernel V D a b q u) {s : ℝ} (hs : s ∈ Ico a b)
    {φ : M → ℝ} (hφ : Test D φ) (h1 : ∀ x, φ x ≤ 1) :
    (∫ x in D, φ x * u s x ∂(V s).measure.μ) ≤ 1 := by
  obtain ⟨h,hh⟩ := hu.adjoint s hs φ hφ
  rw [hu.pairing s hs φ hφ h hh]
  refine forward_compare d hg hs (hh.forward (Subset.refl _)) (forward_const d hg hs 1)
    (fun x hx => by rw [hh.2.1 hx]; exact h1 x) ?_ b (right_mem_Icc.mpr hs.2.le)
    q (subset_closure d.pole)
  intro t ht x hx
  rw [hh.1.2 t ht x hx]
  exact zero_le_one

/-- Cut off on compact positive superlevel sets. The zero trace ensures these
sets stay in D, even when the full ambient volume is infinite. -/
theorem mass_le_one (d : Domain D q) (hg : IsFlow g (Icc a b))
    (hu : Kernel V D a b q u) {s : ℝ} (hs : s ∈ Ico a b) :
    (∫ x in D, u s x ∂(V s).measure.μ) ≤ 1 := by
  have hc : ContinuousOn (u s) (closure D) :=
    hu.boundary.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hs,hx⟩)
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let K (n : ℕ) := closure D ∩ {x | ε n ≤ u s x}
  have hK (n) : IsCompact (K n) :=
    d.compact.of_isClosed_subset (isClosed_closure.isClosed_le continuousOn_const hc)
      inter_subset_left
  have hD (n) : K n ⊆ D := by
    intro x hx
    by_contra h
    have hz := hu.boundary.2 s hs x ⟨hx.1,fun hy => h (interior_subset hy)⟩
    have hp : 0 < ε n := by unfold ε; positivity
    exact hp.not_ge ((show ε n ≤ u s x from hx.2).trans_eq hz)
  choose φ ht hb he using fun n => cutoff d (hK n) (hD n)
  have hi := hu.integrable s hs
  have hlim : Tendsto (fun n => ∫ x in D, φ n x * u s x ∂(V s).measure.μ)
      atTop (𝓝 (∫ x in D, u s x ∂(V s).measure.μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖u s x‖)
    · exact fun n => (continuousOn_univ.mp (ht n).1.continuousOn).aestronglyMeasurable.mul hi.1
    · exact hi.norm
    · intro n
      apply Eventually.of_forall
      intro x
      rw [norm_mul,Real.norm_of_nonneg (hb n x).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb n x).2
    filter_upwards [ae_restrict_mem d.opened.measurableSet] with x hx
    rcases (hu.fundamental.2.2.1 s hs x hx).eq_or_lt with h|h
    · simp [← h]
    have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    apply tendsto_const_nhds.congr'
    filter_upwards [hε.eventually (gt_mem_nhds h)] with n hn
    rw [he n x ⟨subset_closure hx,le_of_lt hn⟩,one_mul]
  exact le_of_tendsto hlim (Eventually.of_forall fun n =>
    test_mass_le d hg hu hs (ht n) (fun x => (hb n x).2))

theorem kernel_bounds (d : Domain D q) (hg : IsFlow g (Icc a b))
    (hu : Kernel V D a b q u) : ∀ t ∈ Ico a b,
    (∫ x in D, u t x ∂(V t).measure.μ) ≤ 1 ∧
    (IsPreconnected D → ∀ x ∈ D, 0 < u t x) :=
  fun _ ht => ⟨mass_le_one d hg hu ht,fun h _ hx =>
    strict_positive d hg hu.fundamental h ht hx⟩

lemma adjoint_unique (d : Domain D q) (hg : IsFlow g (Icc a b))
    {s : ℝ} (hs : s ∈ Ico a b) {φ : M → ℝ} {h k : ℝ → M → ℝ}
    (hh : Adjoint g D s b φ h) (hk : Adjoint g D s b φ k) :
    ∀ t ∈ Icc s b, EqOn (h t) (k t) (closure D) := by
  have H {f j : ℝ → M → ℝ} (hf : Adjoint g D s b φ f) (hj : Adjoint g D s b φ j) :=
    forward_compare d hg hs (hf.forward (Subset.refl D)) (hj.forward (Subset.refl D))
      (fun x hx => by rw [hf.2.1 hx,hj.2.1 hx])
      (fun t ht x hx => by rw [hf.1.2 t ht x hx,hj.1.2 t ht x hx])
  exact fun t ht x hx => le_antisymm (H hh hk t ht x hx) (H hk hh t ht x hx)

lemma whole_domain (hc : Closed M) (q : M) : Domain univ q := by
  let _ := hc.1
  exact ⟨hc.2,isOpen_univ,by simpa using (isCompact_univ (X := M)),trivial,by simp⟩

open private KernelUniqueness.pairing restrict_kernel from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelUniqueness

/-- On a closed flow, Cauchy evolution supplies the homogeneous adjoint on
the whole manifold. Uniqueness extends its pairing to all admissible adjoints. -/
theorem whole_kernel (hc : Closed M) (hm : ConnectedSpace M) (hg : IsFlow g (Icc a b))
    (hu : KernelCompact.Kernel V a b q u) : Kernel V univ a b q u := by
  have d := whole_domain hc q
  have htest (s : ℝ) (hs : s ∈ Ico a b) (φ : M → ℝ) (hφ : Test univ φ) :
      ∃ h, Adjoint g univ s b φ h ∧ KernelCompact.test V u φ s = h b q := by
    have hsub : Icc s b ⊆ Icc a b := Icc_subset_Icc hs.1 le_rfl
    have hg' : IsFlow g (Icc s b) :=
      ⟨fun U hU X Y hX hY => (hg.1 U hU X Y hX hY).mono (prod_mono hsub (Subset.refl _)),
       fun t ht x v w => (hg.2 t (hsub ht) x v w).mono hsub⟩
    obtain ⟨h,hh,hi,hd⟩ := (KernelCauchy.result_theorem hc hm g s b hs.2 hg' V q φ hφ.1).2
    have hp := KernelUniqueness.pairing hc hm hs.2 hg'
      (restrict_kernel hu hs.1) hh hd
    rw [show h s = φ from funext hi] at hp
    refine ⟨h,⟨⟨?_,by simp⟩,fun x _ => hi x,?_,?_⟩,hp⟩
    · rw [closure_univ]
      exact hh.continuousOn
    · exact hh.mono (prod_mono Ioc_subset_Icc_self (Subset.refl _))
    · exact fun t ht x _ => (hd t (Ioc_subset_Icc_self ht) x).mono Ioc_subset_Icc_self
  refine ⟨unrestricted_fundamental hu,⟨?_,by simp⟩,?_,?_,?_⟩
  · rw [closure_univ]
    exact hu.1.1.continuousOn
  · intro t ht
    rw [Measure.restrict_univ]
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans (hu.2.1 t ht).2)
  · intro s hs φ hφ
    obtain ⟨h,hh,_⟩ := htest s hs φ hφ
    exact ⟨h,hh⟩
  · intro s hs φ hφ h hh
    obtain ⟨k,hk,hp⟩ := htest s hs φ hφ
    rw [Measure.restrict_univ]
    exact hp.trans (adjoint_unique d hg hs hk hh b (right_mem_Icc.mpr hs.2.le)
      (subset_closure d.pole))

theorem le_unrestricted (hc : Closed M) (hm : ConnectedSpace M) (hg : IsFlow g (Icc a b))
    (d : Domain D q) {v : ℝ → M → ℝ}
    (hu : Kernel V D a b q u) (hv : KernelCompact.Kernel V a b q v) :
    ∀ t ∈ Ico a b, ∀ x ∈ D, u t x ≤ v t x :=
  fun _ ht => nested hg d (whole_domain hc q) (subset_univ D) hu
    (whole_kernel hc hm hg hv) ht

theorem closed_construction (hc : Closed M) (hm : ConnectedSpace M)
    (hab : a < b) (hg : IsFlow g (Icc a b)) (W : ∀ t, Volume (g t)) (p : M) :
    ∃ v, Kernel W univ a b p v := by
  obtain ⟨v,hv,_⟩ := (KernelCompact.existsUnique hc hm g a b hab hg).2 W p
  exact ⟨v,whole_kernel hc hm hg hv⟩

lemma adjoint_estimate (d : Domain D q) (hg : IsFlow g (Icc a b))
    {φ : M → ℝ} (hφ : Test D φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Ico a b, ∀ h, Adjoint g D s b φ h →
      ∀ x ∈ closure D, |h b x - φ x| ≤ C * (b-s) := by
  have hl := (KernelDuality.lapJoint (convex_Icc a b) hg.1
    (KernelDuality.fixed hφ.1)).continuousOn
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod d.compact).exists_bound_of_continuousOn
    (hl.mono (prod_mono (Subset.refl _) (subset_univ _)))
  let C := |B|
  have hc : 0 ≤ C := abs_nonneg _
  refine ⟨C,hc,?_⟩
  intro s hs h hh x hx
  have hb (t) (ht : t ∈ Ioc s b) (y) (hy : y ∈ D) :
      |laplacian (g t) φ y| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (hB (t,y) ⟨⟨hs.1.trans ht.1.le,ht.2⟩,subset_closure hy⟩).trans (le_abs_self _)
  have he (t) (ht : t ∈ Icc s b) (y) (hy : y ∈ frontier D) : h t y = φ y := by
    rw [hh.1.2 t ht y hy,image_eq_zero_of_notMem_tsupport
      (show y ∉ tsupport φ from fun hy' =>
        hy.2 (d.opened.interior_eq.symm ▸ hφ.2.2 hy'))]
  have hcont : ContinuousOn (Function.uncurry fun _ : ℝ => φ) (Icc s b ×ˢ closure D) :=
    (continuousOn_univ.mp hφ.1.continuousOn).comp continuous_snd |>.continuousOn
  have hsm : SmoothOnCylinder (Ioc s b) D (fun _ => φ) :=
    (KernelDuality.fixed (J := Ioc s b) hφ.1).mono (prod_mono (Subset.refl _) (subset_univ _))
  rw [abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add'.mpr
    refine compare_forcing d hg hs hh.1.1 hcont hh.2.2.1 hsm C hc ?_
      (fun _ hy => (hh.2.1 hy).le) (fun _ ht _ hy => (he _ ht _ hy).le)
      b (right_mem_Icc.mpr hs.2.le) x hx
    intro t ht y hy
    refine ⟨_,(hh.2.2.2 t ht y hy).const_sub (φ y),?_⟩
    linarith [(abs_le.mp (hb t ht y hy)).2]
  · apply sub_le_iff_le_add'.mpr
    refine compare_forcing d hg hs hcont hh.1.1 hsm hh.2.2.1 C hc ?_
      (fun _ hy => (hh.2.1 hy).ge) (fun _ ht _ hy => (he _ ht _ hy).ge)
      b (right_mem_Icc.mpr hs.2.le) x hx
    intro t ht y hy
    refine ⟨_,(hh.2.2.2 t ht y hy).sub_const (φ y),?_⟩
    linarith [(abs_le.mp (hb t ht y hy)).1]

/-- A representation by forward heat evolution forces the correct initial
measure. The Lipschitz estimate is uniform in the starting time s. -/
lemma pole_of_pairing (d : Domain D q) (hg : IsFlow g (Icc a b)) (hab : a < b)
    {φ : M → ℝ} (hφ : Test D φ)
    (hp : ∀ s ∈ Ico a b, ∃ h, Adjoint g D s b φ h ∧
      (∫ x in D, φ x * u s x ∂(V s).measure.μ) = h b q) :
    Tendsto (fun s => ∫ x in D, φ x * u s x ∂(V s).measure.μ) (𝓝[<] b) (𝓝 (φ q)) := by
  obtain ⟨C,_,he⟩ := adjoint_estimate d hg hφ
  have hz : Tendsto (fun s => C * (b-s)) (𝓝[<] b) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C) (f := 𝓝[<] b)).mul
      ((tendsto_const_nhds (x := b)).sub (nhdsWithin_le_nhds (a := b) (s := Iio b) :
        Tendsto id (𝓝[<] b) (𝓝 b)))
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [Ico_mem_nhdsLT hab] with s hs
  obtain ⟨h,hh,hp'⟩ := hp s hs
  rw [Real.dist_eq,hp']
  exact he s hs h hh q (subset_closure d.pole)

/-- Reduce construction to an interior classical representative with zero
trace and the forward solution formula. No sign, integrability, terminal
measure, uniqueness or mass estimate for that representative is assumed. -/
theorem kernel_of_representation (d : Domain D q) (hg : IsFlow g (Icc a b)) (hab : a < b)
    (hu : SmoothOnCylinder (Ico a b) D u)
    (he : ∀ t ∈ Ico a b, ∀ x ∈ D, HasDerivWithinAt (fun r => u r x)
      (-laplacian (g t) (u t) x + scalar (g t) x * u t x) (Ico a b) t)
    (hz : ZeroBoundary (Ico a b) D u)
    (hp : ∀ s ∈ Ico a b, ∀ φ, Test D φ → ∃ h, Adjoint g D s b φ h ∧
      (∫ x in D, φ x * u s x ∂(V s).measure.μ) = h b q) :
    Kernel V D a b q u := by
  have hi (t) (ht : t ∈ Ico a b) : Integrable (u t) ((V t).measure.μ.restrict D) := by
    let _ := SmoothData.locally_finite (V t)
    have hc : ContinuousOn (u t) (closure D) :=
      hz.1.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨ht,hx⟩)
    exact (hc.integrableOn_compact d.compact).mono_set subset_closure
  refine ⟨⟨hu,he,?_,fun φ hφ => pole_of_pairing d hg hab hφ
    (fun s hs => hp s hs φ hφ)⟩,hz,hi,?_,?_⟩
  · intro t ht
    apply le_of_tests d (V t) (f := fun _ => 0) continuousOn_const
      (spatial_slice hu ht).continuousOn
    intro φ hφ hnon
    obtain ⟨h,hh,hp'⟩ := hp t ht φ hφ
    rw [hp']
    simpa using adjoint_nonneg d hg ht hh hnon b (right_mem_Icc.mpr ht.2.le)
      q (subset_closure d.pole)
  · intro s hs φ hφ
    obtain ⟨h,hh,_⟩ := hp s hs φ hφ
    exact ⟨h,hh⟩
  · intro s hs φ hφ h hh
    obtain ⟨k,hk,hp'⟩ := hp s hs φ hφ
    exact hp'.trans (adjoint_unique d hg hs hk hh b (right_mem_Icc.mpr hs.2.le)
      (subset_closure d.pole))

/-- Identify an interior subsequential limit by the terminal values of
homogeneous adjoints. The functions w include the change of volume density.
There is no integrability or boundary hypothesis on the limit. -/
lemma identify_slice (d : Domain D q) (hu : Kernel V D a b q u) {s : ℝ}
    (hs : s ∈ Ico a b) {w : ℕ → M → ℝ} {v : M → ℝ} (hv : ContinuousOn v D)
    (hw : ∀ᶠ n in atTop, ContinuousOn (w n) D)
    (hconv : ∀ K : Set M, IsCompact K → K ⊆ D → TendstoUniformlyOn w v atTop K)
    (hadj : ∀ φ, Test D φ → ∃ h, Adjoint g D s b φ h ∧
      Tendsto (fun n => ∫ x in D, φ x * w n x ∂(V s).measure.μ) atTop (𝓝 (h b q))) :
    EqOn v (u s) D := by
  let _ := SmoothData.locally_finite (V s)
  have he (φ) (hφ : Test D φ) :
      (∫ x in D, φ x * v x ∂(V s).measure.μ) =
      ∫ x in D, φ x * u s x ∂(V s).measure.μ := by
    obtain ⟨h,hh,hlim⟩ := hadj φ hφ
    rw [hu.pairing s hs φ hφ h hh]
    have ht := hconv _ hφ.2.1 hφ.2.2
    have hc : IsCompact (tsupport φ) := hφ.2.1
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (hv.mono hφ.2.2)
    apply tendsto_nhds_unique _ hlim
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖φ x‖ * (C+1))
    · exact hw.mono fun n hn => (test_integrable (V s) hφ hn).1
    · filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 one_pos] with n hn
      apply Eventually.of_forall
      intro x
      by_cases hx : φ x = 0
      · simp [hx]
      have hx' := subset_tsupport _ hx
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have h1 := hn x hx'
      rw [dist_comm,dist_eq_norm] at h1
      exact (norm_le_norm_sub_add (w n x) (v x)).trans (by linarith [hC x hx'])
    · exact ((continuousOn_univ.mp hφ.1.continuousOn).integrable_of_hasCompactSupport
        hφ.2.1).norm.mul_const _
    · apply Eventually.of_forall
      intro x
      by_cases hx : φ x = 0
      · simp [hx]
      exact tendsto_const_nhds.mul (ht.tendsto_at (subset_tsupport _ hx))
  have huc := (spatial_slice hu.fundamental.1 hs).continuousOn
  intro x hx
  exact le_antisymm
    (le_of_tests d (V s) hv huc (fun φ hφ _ => (he φ hφ).le) x hx)
    (le_of_tests d (V s) huc hv (fun φ hφ _ => (he φ hφ).ge) x hx)

private lemma eventually_subsequence {P : ℕ → Prop}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, ∀ᶠ i in atTop, P (σ (τ i))) :
    ∀ᶠ i in atTop, P i := by
  by_contra hn
  obtain ⟨σ,hσ,hbad⟩ := extraction_of_frequently_atTop
    (not_eventually.mp hn)
  obtain ⟨τ,hτ⟩ := h σ hσ
  obtain ⟨i,hi⟩ := hτ.exists
  exact hbad (τ i) hi

open Pointed

lemma smooth_of_subsequences {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {F : ℕ → E → ℝ} {f : E → ℝ}
    (h : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ (τ : ℕ → ℕ) (v : E → ℝ),
      smoothLimitOn S (fun i => F (σ (τ i))) v ∧ EqOn v f S) :
    smoothLimitOn S F f := by
  obtain ⟨_,_,hv,he⟩ := h id strictMono_id
  refine ⟨hv.1.congr he.symm,?_⟩
  intro K hc hs
  constructor
  · apply eventually_subsequence
    intro σ hσ
    obtain ⟨τ,_,hτ,_⟩ := h σ hσ
    exact ⟨τ,(hτ.2 K hc hs).1⟩
  intro k U hU
  apply eventually_subsequence
  intro σ hσ
  obtain ⟨τ,v,hτ,hvf⟩ := h σ hσ
  exact ⟨τ,((hτ.2 K hc hs).2 k).congr_right
    (fun _ hx => iteratedFDerivWithin_congr hvf (hs hx) k) U hU⟩

/-- Identify each converging subsequence by homogeneous adjoint tests.
Both the local uniform convergence and the test integrals for W are taken
on the limiting manifold, using the fixed limiting volume in the tests. -/
theorem smooth_of_adjoint_limits (d : Domain D q) (hu : Kernel V D a b q u)
    (F W : ℕ → ℝ → M → ℝ)
    (hW : ∀ s ∈ Ico a b, ∀ᶠ n in atTop, ContinuousOn (W n s) D)
    (hadj : ∀ s ∈ Ico a b, ∀ φ, Test D φ → ∃ h, Adjoint g D s b φ h ∧
      Tendsto (fun n => ∫ x in D, φ x * W n s x ∂(V s).measure.μ) atTop (𝓝 (h b q)))
    (hcompact : ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ (τ : ℕ → ℕ) (v : ℝ → M → ℝ), StrictMono τ ∧
        (∀ t ∈ Ico a b, ContinuousOn (v t) D ∧ ∀ K : Set M, IsCompact K → K ⊆ D →
          TendstoUniformlyOn (fun i => W (σ (τ i)) t) (v t) atTop K) ∧
        ∀ x : M, let e := extChartAt M.model x
          smoothLimitOn ((e.target ∩ e.symm ⁻¹' D) ×ˢ Ico a b)
            (fun i z => F (σ (τ i)) z.2 (e.symm z.1)) (fun z => v z.2 (e.symm z.1))) :
    ∀ x : M, let e := extChartAt M.model x
      smoothLimitOn ((e.target ∩ e.symm ⁻¹' D) ×ˢ Ico a b)
        (fun i z => F i z.2 (e.symm z.1)) (fun z => u z.2 (e.symm z.1)) := by
  intro x e
  apply smooth_of_subsequences
  intro σ hσ
  obtain ⟨τ,v,hτ,hv,hlim⟩ := hcompact σ hσ
  have ht := hσ.tendsto_atTop.comp hτ.tendsto_atTop
  have he (s : ℝ) (hs : s ∈ Ico a b) : EqOn (v s) (u s) D := by
    refine identify_slice d hu hs (w := fun i => W (σ (τ i)) s) (hv s hs).1
      (ht.eventually (hW s hs)) (hv s hs).2 ?_
    intro φ hφ
    obtain ⟨h,hh,hp⟩ := hadj s hs φ hφ
    exact ⟨h,hh,hp.comp ht⟩
  exact ⟨τ,_,hlim x,fun z hz => he z.2 hz.2 hz.1.2⟩


section CompactTests
open KernelDuality

/-- Change the volume in an integral by the pointwise metric density ratio. -/
lemma integral_ratio {G H : RiemannianMetric M} (W : Volume G) (Z : Volume H) (f : M → ℝ) :
    (∫ x, f x ∂W.measure.μ) = ∫ x, f x * ratio G H x ∂Z.measure.μ := by
  have hr := KernelDuality.cont (SmoothData.ratio_smooth W Z)
  rw [SmoothData.volume_change W Z hr,integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun x => ENNReal.ofReal (ratio G H x)) from
      (ENNReal.continuous_ofReal.comp hr).measurable)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (SmoothData.ratio_positive W Z x).le,smul_eq_mul,mul_comm]

variable {K : Set M} {s t : ℝ} {h ht : ℝ → M → ℝ}

lemma joint_of_support {J : Set ℝ} (ho : IsOpen D) (hc : IsCompact K) (hk : K ⊆ D)
    (hh : SmoothOnCylinder J D h) (hs : ∀ r ∈ J, Function.support (h r) ⊆ K) :
    Joint J h := by
  rintro ⟨r,x⟩ ⟨hr,hx⟩
  by_cases hy : x ∈ D
  · apply (hh (r,x) ⟨hr,hy⟩).mono_of_mem_nhdsWithin
    exact inter_mem (mem_of_superset self_mem_nhdsWithin fun _ hp => hp.1)
      (mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
        (ho.mem_nhds hy)))
  have hn : x ∈ Kᶜ := fun h => hy (hk h)
  refine (contMDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq_of_mem ?_ ⟨hr,hx⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt.preimage_mem_nhds (hc.isClosed.isOpen_compl.mem_nhds hn))]
    with p hp hp'
  exact Function.support_subset_iff'.mp (hs p.1 hp.1) p.2 hp'

lemma compact_diff {G : RiemannianMetric M} (Z : Volume G) (hc : IsCompact K)
    (hh : Joint (Ioo s b) h) (hs : ∀ r ∈ Ioo s b, Function.support (h r) ⊆ K)
    (hd : ∀ r ∈ Ioo s b, ∀ x, HasDerivAt (fun y => h y x) (ht r x) r)
    (htm : t ∈ Ioo s b) :
    HasDerivAt (fun r => ∫ x, h r x ∂Z.measure.μ) (∫ x, ht t x ∂Z.measure.μ) t := by
  let _ := SmoothData.locally_finite Z
  have hn : (Ioo s b).Nontrivial := by
    obtain ⟨r,hr,hrt⟩ := exists_between htm.1
    exact ⟨r,⟨hr,hrt.trans htm.2⟩,t,htm,hrt.ne⟩
  have hct := timeContinuous (convex_Ioo s b) hn hh
    (fun r hr x => (hd r hr x).hasDerivWithinAt)
  obtain ⟨L,hL,hsub,hcomp⟩ := local_compact_nhds (isOpen_Ioo.mem_nhds htm)
  obtain ⟨C,hC⟩ := (hcomp.prod hc).exists_bound_of_continuousOn
    (hct.mono (prod_mono hsub (subset_univ K)))
  have hzero (r) (hr : r ∈ Ioo s b) (x) (hx : x ∉ K) : ht r x = 0 := by
    apply (hd r hr x).unique
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with y hy
    exact Function.support_subset_iff'.mp (hs y hy) x hx
  have hf (r) (hr : r ∈ Ioo s b) := KernelDuality.cont (KernelDuality.slice hh hr)
  have htm' : Continuous (ht t) :=
    continuousOn_univ.mp (hct.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hx => ⟨htm,hx⟩))
  have hbound : Integrable (K.indicator (fun _ => C)) Z.measure.μ :=
    (integrable_indicator_iff hc.measurableSet).mpr (integrableOn_const hc.measure_lt_top.ne)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := h) (F' := ht)
    (bound := K.indicator (fun _ => C)) hL ?_ ?_ htm'.aestronglyMeasurable ?_
    hbound (Eventually.of_forall fun x r hr => hd r (hsub hr) x)).2
  · exact (isOpen_Ioo.eventually_mem htm).mono fun r hr => (hf r hr).aestronglyMeasurable
  · exact (hf t htm).integrable_of_hasCompactSupport
      (hc.of_isClosed_subset isClosed_closure (closure_minimal (hs t htm) hc.isClosed))
  · apply Eventually.of_forall
    intro x r hr
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact hC (r,x) ⟨hr,hx⟩
    simp [indicator_of_notMem hx,hzero r (hsub hr) x hx]

lemma evolve_compact (ho : IsOpen D) (hc : IsCompact K) (hk : K ⊆ D)
    (hg : IsFlow g (Icc a b)) (hu : Fundamental V D a b q u)
    (hs : a ≤ s) (hh : SmoothOnCylinder (Ioo s b) D h)
    (hsup : ∀ r ∈ Ioo s b, Function.support (h r) ⊆ K)
    (hd : ∀ r ∈ Ioo s b, ∀ x, HasDerivAt (fun y => h y x) (ht r x) r)
    (htm : t ∈ Ioo s b) :
    HasDerivAt (fun r => ∫ x, h r x * u r x ∂(V r).measure.μ)
      (∫ x, ht t x * u t x - h t x * laplacian (g t) (u t) x ∂(V t).measure.μ) t := by
  let J := Ioo s b
  have sub : J ⊆ Ico a b := fun _ hr => ⟨hs.trans hr.1.le,hr.2⟩
  have sub' := sub.trans Ico_subset_Icc_self
  have hj : IsOpen J := isOpen_Ioo
  let w := fun r x => h r x * u r x * ratio (g r) (g t) x
  let A := fun r x => ht r x * u r x - h r x * laplacian (g r) (u r) x
  let R := fun r x => A r x * ratio (g r) (g t) x
  have hp (r) (hr : r ∈ J) : Function.support (fun x => h r x * u r x) ⊆ K :=
    (Function.support_mul_subset_left _ _).trans (hsup r hr)
  have hw (r) (hr : r ∈ J) : Function.support (w r) ⊆ K :=
    (Function.support_mul_subset_left _ _).trans (hp r hr)
  have hf := joint_of_support ho hc hk
    (h := fun r x => h r x * u r x)
    (hh.mul (hu.1.mono (prod_mono sub (Subset.refl _)))) hp
  have hr : Joint J (fun r => ratio (g r) (g t)) :=
    (ratioJoint V hg.1 t).mono (prod_mono sub' (Subset.refl _))
  have hdw (r) (hjr : r ∈ J) (x : M) : HasDerivAt (fun y => w y x) (R r x) r := by
    have hd' := hd r hjr x
    by_cases hx : x ∈ D
    · have dr := ((MetricVariation.volumeFlow (x := x) hg (sub' hjr)
        (Pi.basisFun ℝ (Fin M.dim))).hasDerivAt (mem_of_superset (hj.mem_nhds hjr) sub')).div_const
        (volumeDensity (g t) x (Pi.basisFun ℝ (Fin M.dim)))
      have du := (hu.2.1 r (sub hjr) x hx).hasDerivAt (mem_of_superset (hj.mem_nhds hjr) sub)
      convert (hd'.mul du).mul dr using 1
      · rfl
      unfold R A ratio
      simp only [Pi.mul_apply]
      ring
    have hz : (fun y => h y x) =ᶠ[𝓝 r] fun _ => 0 :=
      (hj.eventually_mem hjr).mono fun y hy => Function.support_subset_iff'.mp
        ((hsup y hy).trans hk) x hx
    have hzt := hd'.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hz)
    have hR : R r x = 0 := by simp [R,A,hzt,hz.eq_of_nhds]
    rw [hR]
    apply (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    simp [w,hy]
  have H := compact_diff (V t) hc (hf.mul hr : Joint J w) hw hdw htm
  have he : R t = A t := by
    funext x
    have hpos := (V t).density.positive x (Pi.basisFun ℝ (Fin M.dim))
    rw [(V t).metric] at hpos
    simp [R,ratio,hpos.ne']
  rw [he] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [hj.mem_nhds htm] with r hjr
  exact integral_ratio (V r) (V t) (fun x => h r x * u r x)

open KernelInterior.Coordinates Transport.Native TensorCalculus
variable {G : RiemannianMetric M} {f k : M → ℝ}

open SmoothData (green_integrable greenTerm green_zero)

lemma green_inequality (hM : M.model.boundary M = ∅) (Z : Volume G)
    (hf : ScalarOn M univ f) (hk : ScalarOn M univ k)
    (hc : HasCompactSupport f) (hck : HasCompactSupport k)
    (hkn : ∀ x, 0 ≤ k x) {r : M → ℝ} (hr : ∀ x, r x ≤ laplacian G f x) :
    (∫ x, r x * k x - f x * laplacian G k x ∂Z.measure.μ) ≤ 0 := by
  have hi := (green_integrable Z hk hf hck).sub (green_integrable Z hf hk hc)
  have he : (∫ x, greenTerm G k f x - greenTerm G f k x ∂Z.measure.μ) = 0 := by
    rw [integral_sub (green_integrable Z hk hf hck) (green_integrable Z hf hk hc),
      green_zero hM Z hk hf hck, green_zero hM Z hf hk hc,sub_zero]
  by_cases h : Integrable (fun x => r x * k x - f x * laplacian G k x) Z.measure.μ
  · refine (integral_mono h hi ?_).trans_eq he
    intro x
    simp only [Pi.sub_apply,greenTerm]
    rw [← gradPair G k x,← gradPair G f x]
    rw [G.symm x (Geometry.gradient G k x) (Geometry.gradient G f x)]
    linarith [mul_le_mul_of_nonneg_right (hr x) (hkn x)]
  rw [integral_undef h]

lemma compact_extension (d : Domain D q) (hc : IsCompact K) (hk : K ⊆ D)
    (hf : ScalarOn M D f) (hn : ∀ x ∈ D, 0 ≤ f x) :
    ∃ k : M → ℝ, ScalarOn M univ k ∧ HasCompactSupport k ∧ (∀ x, 0 ≤ k x) ∧
      ∀ x ∈ K, f =ᶠ[𝓝 x] k := by
  obtain ⟨χ,hχ,hb,h1,h0⟩ := spatial_cutoff d.opened hc hk
  refine ⟨fun x => χ x * f x, cutoff_slice d.opened hf hχ h0, ?_, ?_, ?_⟩
  · refine d.compact.of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro x hx
    by_contra h
    exact hx (by simp [(h0 x h).self_of_nhds])
  · intro x
    by_cases hx : x ∈ D
    · exact mul_nonneg (hb x).1 (hn x hx)
    simp [(h0 x hx).self_of_nhds]
  intro x hx
  filter_upwards [h1 x hx] with y hy
  simp [hy]

lemma compact_subsolution (d : Domain D q) (hc : IsCompact K) (hk : K ⊆ D)
    (hg : IsFlow g (Icc a b)) (hu : Fundamental V D a b q u) (hs : a ≤ s)
    (hh : SmoothOnCylinder (Ioo s b) D h)
    (hsup : ∀ r ∈ Ioo s b, Function.support (h r) ⊆ K)
    (hd : ∀ r ∈ Ioo s b, ∀ x, HasDerivAt (fun y => h y x) (ht r x) r)
    (hle : ∀ r ∈ Ioo s b, ∀ x ∈ D, ht r x ≤ laplacian (g r) (h r) x) :
    AntitoneOn (fun r => ∫ x, h r x * u r x ∂(V r).measure.μ) (Ioo s b) := by
  have H := fun t (htm : t ∈ Ioo s b) =>
    evolve_compact d.opened hc hk hg hu hs hh hsup hd htm
  apply antitoneOn_of_deriv_nonpos (convex_Ioo s b)
    (fun t ht => (H t ht).continuousAt.continuousWithinAt)
    (fun t ht => (H t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t htm
  have ht' := interior_subset htm
  have hmem : t ∈ Ico a b := ⟨hs.trans ht'.1.le,ht'.2⟩
  obtain ⟨k,hk',hck,hn,he⟩ := compact_extension d hc hk (spatial_slice hu.1 hmem)
    (hu.2.2.1 t hmem)
  have hf := KernelDuality.slice (joint_of_support d.opened hc hk hh hsup) ht'
  have hcf : HasCompactSupport (h t) :=
    hc.of_isClosed_subset isClosed_closure (closure_minimal (hsup t ht') hc.isClosed)
  have hz (x : M) (hx : x ∉ K) : ht t x = 0 ∧ h t x = 0 ∧ laplacian (g t) (h t) x = 0 := by
    have heq (r) (hr : r ∈ Ioo s b) := Function.support_subset_iff'.mp (hsup r hr) x hx
    refine ⟨(hd t ht' x).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem ht').mono heq)),heq t ht',?_⟩
    rw [lap_congr (g t) (show h t =ᶠ[𝓝 x] fun _ => 0 from
      (hc.isClosed.isOpen_compl.eventually_mem hx).mono fun _ hy =>
        Function.support_subset_iff'.mp (hsup t ht') _ hy)]
    exact Boundary.lapConst d hg (hs.trans_lt (ht'.1.trans ht'.2))
      (Ico_subset_Icc_self hmem) x 0
  rw [(H t ht').deriv]
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (green_inequality d.ambient (V t) hf hk' hcf hck hn (r := ht t) ?_)
  · apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ K
    · dsimp only
      rw [(he x hx).eq_of_nhds,lap_congr (g t) (he x hx)]
    simp [(hz x hx).1,(hz x hx).2.1]
  intro x
  by_cases hx : x ∈ K
  · exact hle t ht' x (hk hx)
  simp [(hz x hx).1,(hz x hx).2.2]

lemma lap_convex (d : Domain D q) (hg : IsFlow g (Icc a b)) (hab : a < b)
    (htm : t ∈ Icc a b) {x : M} (hx : x ∈ D) (hf : ScalarOn M D f)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hm : Monotone (deriv η)) :
    deriv η (f x) * laplacian (g t) f x ≤ laplacian (g t) (η ∘ f) x := by
  obtain ⟨e,l,_,he,_,hl,hop⟩ := local_operator d.ambient d.opened hg hab hx
  obtain ⟨_,A,v,_,hA,_,_,H⟩ := hop x he t htm
  obtain ⟨hc,hf'⟩ := H _ hf
  have hcomp : ScalarOn M D (η ∘ f) :=
    (hη.contMDiff.contMDiffOn (s := univ)).comp hf (fun _ _ => mem_univ _)
  have h := operator_convex (A := A) v
    (fun w => (mul_nonneg hl.le (sq_nonneg _)).trans (hA w)) hc hη hm
  rw [hf',Function.comp_apply,e.left_inv he] at h
  rw [← (H _ hcomp).2]
  exact h

lemma compact_initial (hc : IsCompact K) (hk : K ⊆ D)
    (hg : IsFlow g (Icc a b)) (hu : Fundamental V D a b q u) (hs : s ∈ Ico a b)
    (hh : ContinuousOn (Function.uncurry h) (Icc s b ×ˢ D))
    (hsup : ∀ r ∈ Icc s b, Function.support (h r) ⊆ K) :
    Tendsto (fun r => ∫ x, h r x * u r x ∂(V r).measure.μ) (𝓝[>] s)
      (𝓝 (∫ x, h s x * u s x ∂(V s).measure.μ)) := by
  let _ := SmoothData.locally_finite (V s)
  let w := fun r x => h r x * u r x * ratio (g r) (g s) x
  have hr := ratioJoint V hg.1 s
  obtain ⟨m,hsm,hmb⟩ := exists_between hs.2
  have hsub : Icc s m ⊆ Ico a b := fun _ h => ⟨hs.1.trans h.1,h.2.trans_lt hmb⟩
  have hsub' : Icc s m ⊆ Icc s b := Icc_subset_Icc le_rfl hmb.le
  have hw : ContinuousOn (Function.uncurry w) (Icc s m ×ˢ K) :=
    ((hh.mono (prod_mono hsub' hk)).mul
      (hu.1.continuousOn.mono (prod_mono hsub hk))).mul
        (hr.continuousOn.mono (prod_mono (hsub.trans Ico_subset_Icc_self) (subset_univ _)))
  have he (r) (hjr : r ∈ Icc s m) :
      (∫ x, h r x * u r x ∂(V r).measure.μ) = ∫ x in K, w r x ∂(V s).measure.μ := by
    have hsupport := hsup r (hsub' hjr)
    refine (integral_ratio (V r) (V s) (fun x => h r x * u r x)).trans ?_
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      by simp [ Function.support_subset_iff'.mp hsupport x hx]).symm
  have hsmem := left_mem_Icc.mpr hsm.le
  have hnear : Icc s m ∈ 𝓝[>] s := Icc_mem_nhdsGT hsm
  rw [he s hsmem]
  suffices H : Tendsto (fun r => ∫ x in K, w r x ∂(V s).measure.μ) (𝓝[>] s)
      (𝓝 (∫ x in K, w s x ∂(V s).measure.μ)) from H.congr'
        ((show ∀ᶠ r in 𝓝[>] s, r ∈ Icc s m from hnear).mono fun r hjr => (he r hjr).symm)
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hc).exists_bound_of_continuousOn hw
  let _ : IsFiniteMeasure ((V s).measure.μ.restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
  apply tendsto_integral_filter_of_norm_le_const
  · filter_upwards [hnear] with r hjr
    have hcr : ContinuousOn (w r) K :=
      hw.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hjr,hx⟩)
    exact hcr.aestronglyMeasurable hc.measurableSet
  · refine ⟨C,?_⟩
    filter_upwards [hnear] with r hjr
    exact (ae_restrict_mem hc.measurableSet).mono fun x hx => hC (r,x) ⟨hjr,hx⟩
  filter_upwards [ae_restrict_mem hc.measurableSet] with x hx
  have hcx : ContinuousOn (fun r => w r x) (Icc s m) :=
    hw.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hy => ⟨hy,hx⟩)
  exact (hcx s hsmem).mono_of_mem_nhdsWithin hnear

lemma compact_test_bound (d : Domain D q) (hc : IsCompact K) (hk : K ⊆ D)
    (hg : IsFlow g (Icc a b)) (hu : Fundamental V D a b q u) (hs : s ∈ Ico a b)
    (hh : ContinuousOn (Function.uncurry h) (Icc s b ×ˢ D))
    (hn : ∀ r ∈ Icc s b, ∀ x ∈ D, 0 ≤ h r x)
    (hsup : ∀ r ∈ Icc s b, Function.support (h r) ⊆ K)
    (ha : AntitoneOn (fun r => ∫ x, h r x * u r x ∂(V r).measure.μ) (Ioo s b)) :
    h b q ≤ ∫ x in D, h s x * u s x ∂(V s).measure.μ := by
  let P (r : ℝ) := ∫ x, h r x * u r x ∂(V r).measure.μ
  have hi (r) (hr : r ∈ Ico s b) :
      Integrable (fun x => h r x * u r x) ((V r).measure.μ.restrict D) := by
    let _ := SmoothData.locally_finite (V r)
    apply Integrable.integrableOn
    refine (integrableOn_iff_integrable_of_support_subset
      ((Function.support_mul_subset_left _ _).trans (hsup r (Ico_subset_Icc_self hr)))).mp ?_
    have hh' : ContinuousOn (h r) D :=
      hh.comp (continuousOn_const.prodMk continuousOn_id)
        (fun _ hx => ⟨Ico_subset_Icc_self hr,hx⟩)
    exact ((hh'.mul (spatial_slice hu.1 ⟨hs.1.trans hr.1,hr.2⟩).continuousOn).mono
      hk).integrableOn_compact hc
  have hP (r) (hr : r ∈ Icc s b) :
      (∫ x in D, h r x * u r x ∂(V r).measure.μ) = P r :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [Function.support_subset_iff'.mp ((hsup r hr).trans hk) x hx,zero_mul]
  have hle (r) (hr : r ∈ Ioo s b) : P r ≤ P s := by
    apply ge_of_tendsto (compact_initial hc hk hg hu hs hh hsup)
    filter_upwards [Ioo_mem_nhdsGT hr.1] with y hy
    exact ha ⟨hy.1,hy.2.trans hr.2⟩ hr hy.2.le
  rw [hP s (left_mem_Icc.mpr hs.2.le)]
  by_contra! hbad
  obtain ⟨c,hc1,hc2⟩ := exists_between hbad
  have hp : {p : ℝ × M | c < h p.1 p.2} ∈ 𝓝[Icc s b ×ˢ D] (b,q) :=
    (hh (b,q) ⟨right_mem_Icc.mpr hs.2.le,d.pole⟩).eventually (lt_mem_nhds hc2)
  rw [nhdsWithin_prod_eq,nhdsWithin_eq_nhds.2 (d.opened.mem_nhds d.pole)] at hp
  obtain ⟨T,hT,U,hU,hTU⟩ := Filter.mem_prod_iff.mp hp
  obtain ⟨β,_,hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) q).mem_iff.mp
    (inter_mem hU (d.opened.mem_nhds d.pole))
  have htest : Test D β := ⟨β.contMDiff.contMDiffOn,β.hasCompactSupport,hβ.trans inter_subset_right⟩
  have hc0 : 0 ≤ c := le_trans (b := P s) (by
    rw [← hP s (left_mem_Icc.mpr hs.2.le)]
    exact setIntegral_nonneg d.opened.measurableSet (fun x hx =>
      mul_nonneg (hn _ (left_mem_Icc.mpr hs.2.le) x hx) (hu.2.2.1 s hs x hx))) hc1.le
  have hlim := (hu.2.2.2 β htest).const_mul c
  rw [β.eq_one,mul_one] at hlim
  apply hc1.not_ge
  apply le_of_tendsto hlim
  have hT' : T ∈ 𝓝[<] b := nhdsWithin_le_of_mem (Icc_mem_nhdsLT hs.2) hT
  filter_upwards [Ioo_mem_nhdsLT hs.2,hT'] with r hr hrt
  have hur : r ∈ Ico a b := ⟨hs.1.trans hr.1.le,hr.2⟩
  apply le_trans _ (hle r hr)
  rw [← hP r (Ioo_subset_Icc_self hr),← integral_const_mul]
  apply integral_mono_ae ((test_integrable _ htest
    (spatial_slice hu.1 hur).continuousOn).const_mul c) (hi r (Ioo_subset_Ico_self hr))
  filter_upwards [ae_restrict_mem d.opened.measurableSet] with y hy
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hu.2.2.1 r hur y hy)
  by_cases hby : β y = 0
  · rw [hby,mul_zero]
    exact hn r (Ioo_subset_Icc_self hr) y hy
  have hcy : c < h r y := hTU (show (r,y) ∈ T ×ˢ U from ⟨hrt,(hβ (subset_tsupport _ hby)).1⟩)
  exact (mul_le_of_le_one_right hc0 β.le_one).trans hcy.le

lemma truncate_adjoint (d : Domain D q) (hg : IsFlow g (Icc a b))
    (hu : Fundamental V D a b q u) (hs : s ∈ Ico a b)
    (hh : Adjoint g D s b f h) {ε : ℝ} (he : 0 < ε)
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hm : Monotone (deriv η))
    (hz : ∀ y ≤ ε, η y = 0) (hn : ∀ y, 0 ≤ η y) :
    η (h b q) ≤ ∫ x in D, η (f x) * u s x ∂(V s).measure.μ := by
  classical
  let L := (Icc s b ×ˢ closure D) ∩ {p | ε ≤ h p.1 p.2}
  let S := Prod.snd '' L
  have hc : IsCompact S := ((isCompact_Icc.prod d.compact).of_isClosed_subset
    ((isClosed_Icc.prod isClosed_closure).isClosed_le continuousOn_const hh.1.1)
    inter_subset_left).image continuous_snd
  have hk : S ⊆ D := by
    rintro x ⟨⟨r,y⟩,⟨⟨hr,hy⟩,hval⟩,rfl⟩
    by_contra hnot
    have hy0 := hh.1.2 r hr y ⟨hy,fun h => hnot (interior_subset h)⟩
    exact he.not_ge ((show ε ≤ h r y from hval).trans_eq hy0)
  let p (r : ℝ) := D.indicator (η ∘ h r)
  let R (r : ℝ) := D.indicator (fun x => deriv η (h r x) * laplacian (g r) (h r) x)
  have eq (r) (x) (hx : x ∈ D) : p r x = η (h r x) := indicator_of_mem hx _
  have hp (r) (hr : r ∈ Icc s b) : Function.support (p r) ⊆ S := by
    intro x hx
    have hxD : x ∈ D := by
      by_contra hnot
      exact hx (indicator_of_notMem hnot _)
    refine ⟨(r,x),⟨⟨hr,subset_closure hxD⟩,?_⟩,rfl⟩
    exact le_of_not_ge fun hy => hx ((eq r x hxD).trans (hz _ hy))
  have hpc : ContinuousOn (Function.uncurry p) (Icc s b ×ˢ D) :=
    (hη.continuous.comp_continuousOn
      (hh.1.1.mono (prod_mono (Subset.refl _) subset_closure))).congr
        fun z hz => eq z.1 z.2 hz.2
  have hps : SmoothOnCylinder (Ioo s b) D p :=
    (hη.contMDiff.comp_contMDiffOn
      (hh.2.2.1.mono (prod_mono Ioo_subset_Ioc_self (Subset.refl _)))).congr
        fun z hz => eq z.1 z.2 hz.2
  have hpd (r) (hr : r ∈ Ioo s b) (x) : HasDerivAt (fun y => p y x) (R r x) r := by
    by_cases hx : x ∈ D
    · have ht := (hh.2.2.2 r (Ioo_subset_Ioc_self hr) x hx).hasDerivAt
        (mem_of_superset (isOpen_Ioo.mem_nhds hr) Ioo_subset_Ioc_self)
      simp only [p,R,indicator_of_mem hx,Function.comp_apply]
      exact ((hη.differentiable (by simp) _).hasDerivAt.comp r ht)
    simp only [p,R,indicator_of_notMem hx]
    exact hasDerivAt_const _ _
  have hle (r) (hr : r ∈ Ioo s b) (x) (hx : x ∈ D) :
      R r x ≤ laplacian (g r) (p r) x := by
    have hp' : p r =ᶠ[𝓝 x] η ∘ h r :=
      (d.opened.eventually_mem hx).mono fun y hy => eq r y hy
    rw [lap_congr (g r) hp',show R r x = _ from indicator_of_mem hx _]
    exact lap_convex d hg (hs.1.trans_lt hs.2) ⟨hs.1.trans hr.1.le,hr.2.le⟩ hx
      (spatial_slice hh.2.2.1 (Ioo_subset_Ioc_self hr)) hη hm
  have ha := compact_subsolution d hc hk hg hu hs.1 hps
    (fun r hr => hp r (Ioo_subset_Icc_self hr)) hpd hle
  have H := compact_test_bound d hc hk hg hu hs hpc
    (fun r _ x hx => by rw [eq r x hx]; exact hn _) hp ha
  rw [eq b q d.pole] at H
  refine H.trans_eq (setIntegral_congr_fun d.opened.measurableSet ?_)
  intro x hx
  dsimp only
  rw [eq s x hx,hh.2.1 hx]

lemma adjoint_le_test (d : Domain D q) (hg : IsFlow g (Icc a b))
    (hu : Fundamental V D a b q u) (hs : s ∈ Ico a b)
    (hf : Test D f) (hn : ∀ x, 0 ≤ f x) (hh : Adjoint g D s b f h) :
    h b q ≤ ∫ x in D, f x * u s x ∂(V s).measure.μ := by
  let c := ∫ x in D, f x * u s x ∂(V s).measure.μ
  by_contra! hbad
  let ε := (h b q - c) / 4
  have he : 0 < ε := div_pos (sub_pos.mpr hbad) (by norm_num)
  obtain ⟨η,hη,hm,_,hz,hp,hup,hlo⟩ := Boundary.smooth_positive_part he
  have hηf : Test D (η ∘ f) := by
    have hsub : tsupport (η ∘ f) ⊆ tsupport f := by
      apply closure_mono
      intro x hx h
      exact hx (by simp [show f x = 0 from h,hz 0 he.le])
    exact ⟨hη.contMDiff.comp_contMDiffOn hf.1,
      hf.2.1.of_isClosed_subset isClosed_closure hsub,hsub.trans hf.2.2⟩
  have hle : h b q - 2*ε ≤ c := by
    refine (hlo _).trans ((truncate_adjoint d hg hu hs hh he hη hm hz hp).trans ?_)
    have hc := (spatial_slice hu.1 hs).continuousOn
    apply integral_mono_ae (test_integrable (V s) hηf hc) (test_integrable (V s) hf hc)
    filter_upwards [ae_restrict_mem d.opened.measurableSet] with x hx
    exact mul_le_mul_of_nonneg_right (hup _ (hn x)) (hu.2.2.1 s hs x hx)
  change c < h b q at hbad
  unfold ε at hle
  linarith

lemma fundamental_restrict {E : Set M} (hDE : D ⊆ E) (hu : Fundamental V E a b q u) :
    Fundamental V D a b q u := by
  refine ⟨hu.1.mono (prod_mono (Subset.refl _) hDE),fun t ht x hx =>
    hu.2.1 t ht x (hDE hx),fun t ht x hx => hu.2.2.1 t ht x (hDE hx),?_⟩
  intro φ hφ
  exact (hu.2.2.2 φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans hDE⟩).congr'
    (Eventually.of_forall fun t => (test_integral hDE hφ (V t).measure.μ (u t)).symm)

/-- In a disconnected open set strict positivity still holds throughout
the component containing the pole. The component itself need not be given
as a regular domain to apply the strong maximum principle. -/
theorem strict_positive_on_component (d : Domain D q) (hg : IsFlow g (Icc a b))
    (hu : Fundamental V D a b q u) {t : ℝ} (ht : t ∈ Ico a b)
    {x : M} (hx : x ∈ connectedComponentIn D q) : 0 < u t x := by
  have ho : IsOpen (connectedComponentIn D q) := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    rw [connectedComponentIn_eq hy]
    obtain ⟨e,_,_,he,hD,_⟩ := local_operator d.ambient d.opened hg
      (ht.1.trans_lt ht.2) (connectedComponentIn_subset D q hy)
    obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source he)
    have hc := (convex_ball (e y) r).isPreconnected.image e.symm
      (e.symm.continuousOn.mono hsub)
    have hn : e.symm '' Metric.ball (e y) r ∈ 𝓝 y := by
      filter_upwards [e.open_source.mem_nhds he,(e.continuousAt he).preimage_mem_nhds
        (Metric.ball_mem_nhds (e y) hr)] with z hz hz'
      exact ⟨e z,hz',e.left_inv hz⟩
    exact mem_of_superset hn (hc.subset_connectedComponentIn (mem_of_mem_nhds hn)
      (image_subset_iff.mpr fun _ hz => hD (e.map_target (hsub hz))))
  exact strict_positive_open d.ambient ho (mem_connectedComponentIn d.pole) hg
    (fundamental_restrict (connectedComponentIn_subset D q) hu)
    isPreconnected_connectedComponentIn ht hx

theorem le_fundamental : comparison := by
  intro M g a b _ hg V q D E d hDE _ u v hu hv t ht
  have hw := fundamental_restrict hDE hv
  apply le_of_tests d (V t) (spatial_slice hu.fundamental.1 ht).continuousOn
    (spatial_slice hw.1 ht).continuousOn
  intro φ hφ hp
  obtain ⟨h,hh⟩ := hu.adjoint t ht φ hφ
  rw [hu.pairing t ht φ hφ h hh]
  exact adjoint_le_test d hg hw ht hφ hp hh

end CompactTests
end IndexGeometry.GEO12.DirichletKernels

open Set Metric
open scoped NNReal
namespace IndexGeometry.GEO12.DirichletKernels.Galerkin
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma linear_evolution {a b : ℝ} (hab : a ≤ b) (A : ℝ → E →L[ℝ] E)
    (hc : ContinuousOn A (Icc a b)) (x : E) :
    ∃ u : ℝ → E, u a = x ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt u (A t (u t)) (Icc a b) t := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hk : 0 ≤ K := (norm_nonneg _).trans (hK a (left_mem_Icc.mpr hab))
  obtain ⟨n,hn⟩ := exists_nat_gt (2*K*(b-a))
  have h : 2*K*(b-a) ≤ (n : ℝ)+1 := by linarith
  clear hn
  induction n generalizing a b x with
  | zero =>
    let k : ℝ≥0 := ⟨K,hk⟩
    let r : ℝ≥0 := ‖x‖₊
    have hp : IsPicardLindelof (fun t y => A t y) (⟨a,left_mem_Icc.mpr hab⟩ : Icc a b)
        x r 0 (2*k*r) k := by
      refine ⟨fun t ht => ((A t).lipschitzWith.weaken (show ‖A t‖₊ ≤ k from hK t ht)).lipschitzOnWith,
        fun y _ => hc.clm_apply continuousOn_const,?_,?_⟩
      · intro t ht y hy
        have hy' : ‖y-x‖ ≤ ‖x‖ := by simpa [mem_closedBall,dist_eq_norm,r] using hy
        calc
          _ ≤ ‖A t‖ * ‖y‖ := (A t).le_opNorm _
          _ ≤ K * (‖x‖+‖x‖) := mul_le_mul (hK t ht)
            (by simpa using (norm_add_le (y-x) x).trans (add_le_add_left hy' ‖x‖))
            (norm_nonneg _) hk
          _ = _ := by rw [NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_ofNat]; change _ = 2*K*‖x‖; ring
      · simp only [NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_zero,sub_zero,sub_self,
          max_eq_left (sub_nonneg.mpr hab)]
        change 2*K*‖x‖*(b-a) ≤ ‖x‖
        norm_num at h
        nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg x)]
    exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  | succ n ih =>
    let c := (a+b)/2
    have hac : a ≤ c := by unfold c; linarith
    have hcb : c ≤ b := by unfold c; linarith
    have hl : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl hcb
    have hr : Icc c b ⊆ Icc a b := Icc_subset_Icc hac le_rfl
    push_cast at h
    obtain ⟨u,hu,du⟩ := ih hac (hc.mono hl) x (fun t ht => hK t (hl ht))
      (by unfold c; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨v,hv,dv⟩ := ih hcb (hc.mono hr) (u c) (fun t ht => hK t (hr ht))
      (by unfold c; nlinarith [Nat.cast_nonneg (α := ℝ) n])
    let w := fun t => if t ≤ c then u t else v t
    have el : EqOn w u (Icc a c) := fun t ht => ite_eq_left ht.2
    have er : EqOn w v (Icc c b) := by
      intro t ht
      rcases ht.1.eq_or_lt with e|e
      · subst t; simp [w,hv]
      exact ite_eq_right (not_le.mpr e)
    refine ⟨w,(el (left_mem_Icc.mpr hac)).trans hu,fun t ht => ?_⟩
    have dl (ht' : t ∈ Icc a c) : HasDerivWithinAt w (A t (w t)) (Icc a c) t := by
      rw [el ht']
      exact (du t ht').congr_of_mem el ht'
    have dr (ht' : t ∈ Icc c b) : HasDerivWithinAt w (A t (w t)) (Icc c b) t := by
      rw [er ht']
      exact (dv t ht').congr_of_mem er ht'
    rcases lt_trichotomy t c with htc|htc|htc
    · apply (dl ⟨ht.1,htc.le⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds htc)]
        with y hy hcy using ⟨hy.1,le_of_lt hcy⟩
    · subst t
      rw [← Icc_union_Icc_eq_Icc hac hcb]
      exact (dl ⟨hac,le_rfl⟩).union (dr ⟨le_rfl,hcb⟩)
    · apply (dr ⟨htc.le,ht.2⟩).mono_of_mem_nhdsWithin
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds htc)]
        with y hy hcy using ⟨le_of_lt hcy,hy.2⟩

variable {H L I : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [Fintype I]
  {J : H →L[ℝ] L} {e : I → H}
open ContinuousLinearMap

def synth (e : I → H) : (I → ℝ) →L[ℝ] H :=
  ∑ i, (proj i : (I → ℝ) →L[ℝ] ℝ).smulRight (e i)

lemma synth_apply (c : I → ℝ) : synth e c = ∑ i, c i • e i := by
  simp [synth]

def sample (e : I → H) : (H →L[ℝ] ℝ) →L[ℝ] (I → ℝ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.apply ℝ ℝ (e i)

lemma coeff (ho : Orthonormal ℝ (J ∘ e)) (c : I → ℝ) (i : I) :
    inner ℝ (J (e i)) (J (synth e c)) = c i := by
  simp only [synth_apply,map_sum,map_smul]
  exact ho.inner_right_fintype c i

lemma weak_eq (ho : Orthonormal ℝ (J ∘ e)) (f : H →L[ℝ] ℝ) (c : I → ℝ) :
    inner ℝ (J (synth e c)) (J (synth e (sample e f))) = f (synth e c) := by
  conv_lhs => rw [synth_apply,map_sum,sum_inner]
  conv_rhs => rw [synth_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,real_inner_smul_left,coeff ho,map_smul]
  rfl

lemma evolution {a b : ℝ} (hab : a ≤ b) (ho : Orthonormal ℝ (J ∘ e))
    (B : ℝ → H →L[ℝ] H →L[ℝ] ℝ) (hc : ContinuousOn B (Icc a b)) (x : L) :
    ∃ u v : ℝ → H, ContinuousOn v (Icc a b) ∧
      (∀ c, inner ℝ (J (synth e c)) (J (u a)) = inner ℝ (J (synth e c)) x) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (v t) (Icc a b) t ∧
        u t ∈ range (synth e) ∧ v t ∈ range (synth e) ∧
        ∀ c, inner ℝ (J (synth e c)) (J (v t)) = -B t (u t) (synth e c) := by
  let A := fun t => (-sample e).comp ((B t).comp (synth e))
  have ha : ContinuousOn A (Icc a b) :=
    continuousOn_const.clm_comp (hc.clm_comp continuousOn_const)
  obtain ⟨z,hz,dz⟩ := linear_evolution hab A ha (fun i => inner ℝ (J (e i)) x)
  have cz : ContinuousOn z (Icc a b) := fun t ht => (dz t ht).continuousWithinAt
  refine ⟨fun t => synth e (z t),fun t => synth e (A t (z t)),
    (synth e).continuous.comp_continuousOn (ha.clm_apply cz),?_,?_⟩
  · intro c
    dsimp only
    rw [hz]
    conv_lhs => rw [synth_apply,map_sum,sum_inner]
    conv_rhs => rw [synth_apply,map_sum,sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,real_inner_smul_left,real_inner_smul_left,coeff ho]
  · intro t ht
    refine ⟨(synth e).hasFDerivAt.comp_hasDerivWithinAt t (dz t ht),⟨_,rfl⟩,⟨_,rfl⟩,?_⟩
    intro c
    simpa [A] using weak_eq ho (-(B t (synth e (z t)))) c

lemma projection_bound {p x : L} (h : inner ℝ p p = inner ℝ p x) : ‖p‖ ≤ ‖x‖ := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_sub_sq_real p x, sq_nonneg ‖p-x‖, norm_nonneg x, norm_nonneg p]

lemma dual_bound (ho : Orthonormal ℝ (J ∘ e))
    (w : I → ℝ) (he : ∀ i y, inner ℝ (e i) y = w i * inner ℝ (J (e i)) (J y))
    {v : H} (hv : v ∈ range (synth e)) (f : H →L[ℝ] ℝ)
    (hf : ∀ c, inner ℝ (J (synth e c)) (J v) = -f (synth e c)) (y : H) :
    ‖inner ℝ (J y) (J v)‖ ≤ ‖f‖ * ‖y‖ := by
  let d := fun i => inner ℝ (J (e i)) (J y)
  let p := synth e d
  have hp : ∀ i, inner ℝ (e i) p = inner ℝ (e i) y := fun i => by
    rw [he,he,coeff ho]
  have hn : ‖p‖ ≤ ‖y‖ := by
    apply projection_bound
    conv_lhs => arg 2; rw [show p = _ from synth_apply (e := e) d]
    conv_rhs => arg 2; rw [show p = _ from synth_apply (e := e) d]
    simp only [sum_inner,real_inner_smul_left,hp]
  have eq : inner ℝ (J y) (J v) = inner ℝ (J p) (J v) := by
    obtain ⟨c,rfl⟩ := hv
    rw [real_inner_comm,real_inner_comm _ (J p),synth_apply,map_sum,sum_inner,sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,real_inner_smul_left,real_inner_smul_left,coeff ho]
  rw [eq,hf d,norm_neg]
  exact (f.le_opNorm p).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))

lemma energy {a b β γ : ℝ} (hab : a ≤ b) {u v : ℝ → H}
    (hv : ContinuousOn v (Icc a b))
    (du : ∀ t ∈ Icc a b, HasDerivWithinAt u (v t) (Icc a b) t)
    (h : ∀ t ∈ Icc a b, inner ℝ (J (u t)) (J (v t)) + β * ‖u t‖^2 ≤ γ * ‖J (u t)‖^2) :
    Real.exp (-2*γ*(b-a)) * ‖J (u b)‖^2 +
      (∫ t in a..b, Real.exp (-2*γ*(t-a)) * (2*β*‖u t‖^2)) ≤ ‖J (u a)‖^2 := by
  let W := fun t => Real.exp (-2*γ*(t-a))
  let F := fun t => W t * ‖J (u t)‖^2
  let G := fun t => W t * (-2*γ) * ‖J (u t)‖^2 + W t * (2*inner ℝ (J (u t)) (J (v t)))
  have cu : ContinuousOn u (Icc a b) := fun t ht => (du t ht).continuousWithinAt
  have cw : Continuous W := by unfold W; fun_prop
  have cf : ContinuousOn F (Icc a b) := by unfold F; fun_prop
  have cg : ContinuousOn G (Icc a b) := by unfold G; fun_prop
  have ig := cg.intervalIntegrable_of_Icc hab (μ := MeasureTheory.volume)
  have eq : (∫ t in a..b, G t) = F b - F a := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab cf _ ig
    intro t ht
    have dw : HasDerivAt W (W t * (-2*γ)) t := by
      simpa [W] using (((hasDerivAt_id' t).sub_const a).const_mul (-2*γ)).exp
    exact dw.mul ((J.hasFDerivAt.comp_hasDerivAt t
      ((du t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))).norm_sq)
  let D := fun t => W t * (2*β*‖u t‖^2)
  have cd : ContinuousOn D (Icc a b) := by unfold D; fun_prop
  have le : (∫ t in a..b, G t) ≤ ∫ t in a..b, -D t := by
    apply intervalIntegral.integral_mono_on hab ig (cd.neg.intervalIntegrable_of_Icc hab)
    intro t ht
    dsimp only [G,D,Pi.neg_apply]
    nlinarith [mul_le_mul_of_nonneg_left (h t ht) (show 0 ≤ W t from (Real.exp_pos _).le)]
  rw [eq,intervalIntegral.integral_neg] at le
  have fa : F a = ‖J (u a)‖^2 := by simp [F,W]
  rw [fa] at le
  change F b + (∫ t in a..b, D t) ≤ _
  linarith

/-- The estimates use the same constants for every finite family of eigenmodes. -/
lemma approximation {a b β γ : ℝ} (hab : a ≤ b) (ho : Orthonormal ℝ (J ∘ e))
    (w : I → ℝ) (he : ∀ i y, inner ℝ (e i) y = w i * inner ℝ (J (e i)) (J y))
    (B : ℝ → H →L[ℝ] H →L[ℝ] ℝ) (hc : ContinuousOn B (Icc a b))
    (hB : ∀ t ∈ Icc a b, ∀ y, β * ‖y‖^2 ≤ B t y y + γ * ‖J y‖^2) (x : L) :
    ∃ u v : ℝ → H, ContinuousOn v (Icc a b) ∧
      (∀ c, inner ℝ (J (synth e c)) (J (u a)) = inner ℝ (J (synth e c)) x) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt u (v t) (Icc a b) t ∧
        u t ∈ range (synth e) ∧ v t ∈ range (synth e) ∧
        (∀ c, inner ℝ (J (synth e c)) (J (v t)) = -B t (u t) (synth e c)) ∧
        (∀ y, ‖inner ℝ (J y) (J (v t))‖ ≤ ‖B t‖ * ‖u t‖ * ‖y‖) ∧
        Real.exp (-2*γ*(t-a)) * ‖J (u t)‖^2 +
          (∫ r in a..t, Real.exp (-2*γ*(r-a)) * (2*β*‖u r‖^2)) ≤ ‖x‖^2 := by
  obtain ⟨u,v,hv,hinit,hu⟩ := evolution hab ho B hc x
  refine ⟨u,v,hv,hinit,fun t ht => ?_⟩
  obtain ⟨hd,hm,hm',htest⟩ := hu t ht
  refine ⟨hd,hm,hm',htest,fun y => ?_,?_⟩
  · exact (dual_bound ho w he hm' (B t (u t)) htest y).trans
      (mul_le_mul_of_nonneg_right ((B t).le_opNorm _) (norm_nonneg _))
  have hi : ‖J (u a)‖ ≤ ‖x‖ := by
    obtain ⟨c,ec⟩ := (hu a (left_mem_Icc.mpr hab)).2.1
    apply projection_bound
    simpa only [ec] using hinit c
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  refine le_trans (energy (J := J) (β := β) (γ := γ) ht.1 (hv.mono sub)
    (fun r hr => (hu r (sub hr)).1.mono sub) ?_) (pow_le_pow_left₀ (norm_nonneg _) hi 2)
  intro r hr
  obtain ⟨_,⟨c,ec⟩,_,htest'⟩ := hu r (sub hr)
  have heq := htest' c
  rw [ec] at heq
  rw [heq]
  linarith [hB r (sub hr) (u r)]

lemma sequence_of_modes {ι : Type} [Countable ι] {m : ι → H}
    {a b β γ : ℝ} (hab : a ≤ b) (ho : Orthonormal ℝ (J ∘ m))
    (w : ι → ℝ) (he : ∀ i y, inner ℝ (m i) y = w i * inner ℝ (J (m i)) (J y))
    (B : ℝ → H →L[ℝ] H →L[ℝ] ℝ) (hc : ContinuousOn B (Icc a b))
    (hB : ∀ t ∈ Icc a b, ∀ y, β * ‖y‖^2 ≤ B t y y + γ * ‖J y‖^2) (x : L) :
    ∃ u v : ℕ → ℝ → H,
      (∀ n, ContinuousOn (v n) (Icc a b) ∧ ∀ t ∈ Icc a b,
        HasDerivWithinAt (u n) (v n t) (Icc a b) t ∧
        (∀ y, ‖inner ℝ (J y) (J (v n t))‖ ≤ ‖B t‖ * ‖u n t‖ * ‖y‖) ∧
        Real.exp (-2*γ*(t-a)) * ‖J (u n t)‖^2 +
          (∫ r in a..t, Real.exp (-2*γ*(r-a)) * (2*β*‖u n r‖^2)) ≤ ‖x‖^2) ∧
      ∀ y ∈ Submodule.span ℝ (range m), ∀ᶠ n in atTop,
        inner ℝ (J y) (J (u n a)) = inner ℝ (J y) x ∧
        ∀ t ∈ Icc a b, inner ℝ (J y) (J (v n t)) = -B t (u n t) y := by
  classical
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat ι
  let S := fun n => f ⁻¹' Iic n
  let : ∀ n, Fintype (S n) := fun n => ((finite_Iic n).preimage hf.injOn).fintype
  let e := fun n (i : S n) => m i
  have ho' : ∀ n, Orthonormal ℝ (J ∘ e n) := fun n => ho.comp
    (fun i : S n => i.val) Subtype.val_injective
  choose u v hv hi ht using fun n => approximation hab (ho' n) (fun i => w i)
    (fun i => he i) B hc hB x
  refine ⟨u,v,fun n => ⟨hv n,fun t h => ⟨(ht n t h).1,(ht n t h).2.2.2.2⟩⟩,?_⟩
  intro y hy
  have hm : ∀ᶠ n in atTop, y ∈ range (synth (e n)) := by
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      filter_upwards [eventually_ge_atTop (f i)] with n hn
      let j : S n := ⟨i,hn⟩
      refine ⟨fun k => if k = j then 1 else 0,?_⟩
      rw [synth_apply,Finset.sum_eq_single j]
      · simp [j,e]
      · intro k _ hk
        simp [hk]
      · simp
    | zero => exact Eventually.of_forall fun n => ⟨0,map_zero _⟩
    | add y z _ _ iy iz =>
      filter_upwards [iy,iz] with n hn hn'
      obtain ⟨p,rfl⟩ := hn
      obtain ⟨q,rfl⟩ := hn'
      exact ⟨p+q,map_add _ _ _⟩
    | smul r z _ iz =>
      filter_upwards [iz] with n hn
      obtain ⟨p,rfl⟩ := hn
      exact ⟨r • p,map_smul _ _ _⟩
  filter_upwards [hm] with n hn
  obtain ⟨p,rfl⟩ := hn
  exact ⟨hi n p,fun t h => (ht n t h).2.2.2.1 p⟩

lemma weak_integral {a b : ℝ} {u v : ℝ → H}
    (B : ℝ → H →L[ℝ] H →L[ℝ] ℝ) (hc : ContinuousOn B (Icc a b))
    (du : ∀ r ∈ Icc a b, HasDerivWithinAt u (v r) (Icc a b) r)
    {y : H} {x : L} (hi : inner ℝ (J y) (J (u a)) = inner ℝ (J y) x)
    (hw : ∀ r ∈ Icc a b, inner ℝ (J y) (J (v r)) = -B r (u r) y)
    {t : ℝ} (ht : t ∈ Icc a b) :
    inner ℝ (J y) (J (u t)) + (∫ r in a..t, B r (u r) y) = inner ℝ (J y) x := by
  have cu : ContinuousOn u (Icc a b) := fun r hr => (du r hr).continuousWithinAt
  have sub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have cb : ContinuousOn (fun r => -(B r (u r) y)) (Icc a t) :=
    (((hc.clm_apply cu).clm_apply continuousOn_const).neg).mono sub
  have eq : (∫ r in a..t, -(B r (u r) y)) =
      inner ℝ (J y) (J (u t)) - inner ℝ (J y) (J (u a)) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun r => inner ℝ (J y) (J (u r))) ht.1 _ _ (cb.intervalIntegrable_of_Icc ht.1)
    · exact continuousOn_const.inner (J.continuous.comp_continuousOn (cu.mono sub))
    intro r hr
    have hr' := sub (Ioo_subset_Icc_self hr)
    have hd := J.hasFDerivAt.comp_hasDerivAt r ((du r hr').hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le ht.2)))
    simpa [hw r hr',Function.comp_def] using (hasDerivAt_const r (J y)).inner ℝ hd
  rw [intervalIntegral.integral_neg,hi] at eq
  linarith

lemma unweighted {a t β γ : ℝ} (hat : a ≤ t) (hb : 0 ≤ β) (hg : 0 ≤ γ)
    {u : ℝ → H} (cu : ContinuousOn u (Icc a t)) {x : L}
    (he : Real.exp (-2*γ*(t-a)) * ‖J (u t)‖^2 +
          (∫ r in a..t, Real.exp (-2*γ*(r-a)) * (2*β*‖u r‖^2)) ≤ ‖x‖^2) :
    ‖J (u t)‖^2 + 2*β*(∫ r in a..t, ‖u r‖^2) ≤ Real.exp (2*γ*(t-a)) * ‖x‖^2 := by
  let W := fun r => Real.exp (-2*γ*(r-a))
  have hl : ContinuousOn (fun r => W t * (2*β*‖u r‖^2)) (Icc a t) := by fun_prop
  have hr : ContinuousOn (fun r => W r * (2*β*‖u r‖^2)) (Icc a t) := by unfold W; fun_prop
  have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hat
    (hl.intervalIntegrable_of_Icc hat) (hr.intervalIntegrable_of_Icc hat) (fun r hr' =>
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (show -2*γ*(t-a) ≤ -2*γ*(r-a)
        by nlinarith [hr'.2])) (by positivity))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hm
  rw [show 2*γ*(t-a) = -(-2*γ*(t-a)) by ring,Real.exp_neg,inv_mul_eq_div,
    le_div_iff₀ (Real.exp_pos _)]
  unfold W at hm
  linarith

/-- Galerkin solutions with uniform energy and dual estimates and exact
integrated equations on an increasing family of test spaces. -/
theorem from_expansion {c a b β γ : ℝ} (hs : Dirichlet.Expansion J c)
    (hab : a ≤ b) (hb : 0 < β) (hg : 0 ≤ γ)
    (B : ℝ → H →L[ℝ] H →L[ℝ] ℝ) (hc : ContinuousOn B (Icc a b))
    (hB : ∀ t ∈ Icc a b, ∀ y, β * ‖y‖^2 ≤ B t y y + γ * ‖J y‖^2) (x : L) :
    ∃ (P : Submodule ℝ H) (u v : ℕ → ℝ → H), P.topologicalClosure = ⊤ ∧
      (∀ n, ContinuousOn (v n) (Icc a b) ∧ ∀ t ∈ Icc a b,
        HasDerivWithinAt (u n) (v n t) (Icc a b) t ∧
        (∀ y, ‖inner ℝ (J y) (J (v n t))‖ ≤ ‖B t‖ * ‖u n t‖ * ‖y‖) ∧
        ‖J (u n t)‖^2 + 2*β*(∫ r in a..t, ‖u n r‖^2) ≤
          Real.exp (2*γ*(t-a)) * ‖x‖^2) ∧
      ∀ y ∈ P, ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
        inner ℝ (J y) (J (u n t)) + (∫ r in a..t, B r (u n r) y) = inner ℝ (J y) x := by
  obtain ⟨ι,hι,m,ev,ho,_,hd,_,he,_⟩ := hs
  have hw : ∀ i y, inner ℝ (m i) y = (ev i + c) * inner ℝ (J (m i)) (J y) := by
    intro i y
    rw [add_mul]
    linarith [(he i).2 y]
  obtain ⟨u,v,hu,hm⟩ := sequence_of_modes hab ho _ hw B hc hB x
  refine ⟨_,u,v,hd,fun n => ⟨(hu n).1,fun t ht => ?_⟩,?_⟩
  · obtain ⟨du,db,en⟩ := (hu n).2 t ht
    have cu : ContinuousOn (u n) (Icc a b) := fun r hr => ((hu n).2 r hr).1.continuousWithinAt
    exact ⟨du,db,unweighted ht.1 hb.le hg (cu.mono (Icc_subset_Icc le_rfl ht.2)) en⟩
  · intro y hy
    filter_upwards [hm y hy] with n hn
    exact fun _ ht => weak_integral B hc (fun r hr => ((hu n).2 r hr).1) hn.1 hn.2 ht

end IndexGeometry.GEO12.DirichletKernels.Galerkin

open InnerProductSpace
namespace IndexGeometry.GEO12.DirichletKernels.Galerkin
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

lemma weak_cluster {u : ℕ → H} {R : ℝ} (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ z : H, ‖z‖ ≤ R ∧ ∀ y : H, Tendsto (fun n => inner ℝ (u n) y)
      (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 (inner ℝ z y)) := by
  let F := fun n => StrongDual.toWeakDual (toDual ℝ H (u n))
  let l := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨p,hp,hl⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) R).ultrafilter_le_nhds
    (l.map F) (by
      rw [le_principal_iff]
      change ∀ᶠ n in (l : Filter ℕ), dist (toDual ℝ H (u n)) 0 ≤ R
      exact Eventually.of_forall fun n => by simpa using hu n)
  refine ⟨(toDual ℝ H).symm (WeakDual.toStrongDual p),?_,fun y => ?_⟩
  · simpa [Metric.mem_closedBall] using hp
  · rw [toDual_symm_apply]
    have ht : Tendsto F (l : Filter ℕ) (𝓝 p) := hl
    exact ((WeakDual.eval_continuous y).tendsto p).comp ht


omit [InnerProductSpace ℝ H] [CompleteSpace H] in
lemma time_mem {a b : ℝ} {u : ℝ → H} (hu : ContinuousOn u (Icc a b)) :
    MemLp u 2 (volume.restrict (Icc a b)) := by
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  exact MemLp.of_bound (hu.aestronglyMeasurable measurableSet_Icc) R
    ((ae_restrict_mem measurableSet_Icc).mono hR)

lemma time_cluster {a b R : ℝ} (hab : a ≤ b) {u : ℕ → ℝ → H}
    (hu : ∀ n, ContinuousOn (u n) (Icc a b))
    (hr : ∀ n, (∫ t in a..b, ‖u n t‖^2) ≤ R) :
    ∃ z : ℝ → H, MemLp z 2 (volume.restrict (Icc a b)) ∧
      ∀ f : ℝ → H →L[ℝ] ℝ, ContinuousOn f (Icc a b) →
      Tendsto (fun n => ∫ t in a..b, f t (u n t))
        (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 (∫ t in a..b, f t (z t))) := by
  let U := fun n => (time_mem (hu n)).toLp (u n)
  have hU : ∀ n, ‖U n‖ ≤ Real.sqrt R := by
    intro n
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    have h := hr n
    rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at h
    refine le_trans (le_of_eq (integral_congr_ae ?_)) h
    filter_upwards [(time_mem (hu n)).coeFn_toLp] with t ht
    rw [real_inner_self_eq_norm_sq]
    exact congrArg (fun y : H => ‖y‖^2) ht
  obtain ⟨z,_,hz⟩ := weak_cluster hU
  refine ⟨z,Lp.memLp z,fun f hf => ?_⟩
  let g := fun t => (toDual ℝ H).symm (f t)
  have cg : ContinuousOn g (Icc a b) := (toDual ℝ H).symm.continuous.comp_continuousOn hf
  let G := (time_mem cg).toLp g
  have eq (w : Lp H 2 (volume.restrict (Icc a b))) (v : ℝ → H)
      (hw : ⇑w =ᵐ[volume.restrict (Icc a b)] v) :
      inner ℝ w G = ∫ t in a..b, f t (v t) := by
    rw [real_inner_comm,L2.inner_def,intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [hw,(time_mem cg).coeFn_toLp] with t ht ht'
    rw [ht,show G t = g t from ht']
    exact toDual_symm_apply
  rw [← eq z z EventuallyEq.rfl]
  exact (hz G).congr' (Eventually.of_forall fun n => eq (U n) (u n) (time_mem (hu n)).coeFn_toLp)
variable {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  {J : H →L[ℝ] L} {a b : ℝ}

lemma time_parts (hab : a ≤ b) {k f φ ψ : ℝ → ℝ} {d : ℝ}
    (ck : ContinuousOn k (Icc a b)) (cf : ContinuousOn f (Icc a b))
    (cp : ContinuousOn ψ (Icc a b)) (dp : ∀ t ∈ Icc a b, HasDerivWithinAt φ (ψ t) (Icc a b) t)
    (hb : φ b = 0) (hk : ∀ t ∈ Icc a b, k t + (∫ r in a..t, f r) = d) :
    (∫ t in a..b, φ t * f t - ψ t * k t) = φ a * d := by
  have cφ : ContinuousOn φ (Icc a b) := fun t ht => (dp t ht).continuousWithinAt
  have ca := hk a (left_mem_Icc.mpr hab)
  simp only [intervalIntegral.integral_same,add_zero] at ca
  have cd := (cφ.mul cf).sub (cp.mul ck)
  have eq : (∫ t in a..b, φ t * f t - ψ t * k t) = -(φ b * k b) - -(φ a * k a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun t => -(φ t * k t)) hab _ _ (cd.intervalIntegrable_of_Icc hab)
    · exact (cφ.mul ck).neg
    intro t ht
    have hn := Icc_mem_nhds ht.1 ht.2
    have fi := (cf.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc
      (μ := volume) ht.1.le
    have mf := cf.aestronglyMeasurable measurableSet_Icc (μ := volume)
    have df := intervalIntegral.integral_hasDerivAt_right fi
      (show StronglyMeasurableAtFilter f (𝓝 t) volume from ⟨_,hn,mf⟩)
      (cf.continuousAt hn)
    have dk : HasDerivAt k (-f t) t := by
      apply (df.const_sub d).congr_of_eventuallyEq
      filter_upwards [hn] with r hr using eq_sub_of_add_eq (hk r hr)
    convert (((dp t (Ioo_subset_Icc_self ht)).hasDerivAt hn).mul dk).neg using 1
    simp only [Pi.sub_apply,Pi.mul_apply]; ring
  rw [eq,hb,ca]
  ring

open ContinuousLinearMap
private lemma metrizableOp (X : Type) [NormedAddCommGroup X] : TopologicalSpace.PseudoMetrizableSpace X := inferInstance
private lemma subOp (X : Type) [NormedAddCommGroup X] : ContinuousSub X := inferInstance

omit [CompleteSpace H] in
lemma extend_equation (hab : a ≤ b) {z : ℝ → H} (hz : MemLp z 2 (volume.restrict (Icc a b)))
    (C : ℝ → H →L[ℝ] H →L[ℝ] ℝ) (hc : ContinuousOn C (Icc a b))
    {P : Submodule ℝ H} (hp : P.topologicalClosure = ⊤)
    (g : H → ℝ) (hg : Continuous g)
    (he : ∀ y ∈ P, (∫ t in a..b, C t (z t) y) = g y) :
    ∀ y, (∫ t in a..b, C t (z t) y) = g y := by
  obtain ⟨R,hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (E := H →L[ℝ] H →L[ℝ] ℝ) hc
  let : TopologicalSpace.PseudoMetrizableSpace (H →L[ℝ] H →L[ℝ] ℝ) := metrizableOp (H →L[ℝ] H →L[ℝ] ℝ)
  have iz := hz.integrable (by norm_num)
  have i : Integrable (fun t => C t (z t)) (volume.restrict (Icc a b)) := by
    apply (iz.norm.const_mul R).mono'
    · have hf : Continuous (fun p : (H →L[ℝ] H →L[ℝ] ℝ) × H => p.1 p.2) := by fun_prop
      exact hf.comp_aestronglyMeasurable
        ((hc.aestronglyMeasurable measurableSet_Icc).prodMk iz.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact ((C t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hR t ht) (norm_nonneg _))
  let F := ∫ t in Icc a b, C t (z t)
  have eq (y : H) : (∫ t in a..b, C t (z t) y) = F y := by
    rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
    exact (ContinuousLinearMap.apply ℝ ℝ y).integral_comp_comm i
  have hsub : closure (P : Set H) ⊆ {y | F y = g y} :=
    closure_minimal (fun y hy => (eq y).symm.trans (he y hy)) (isClosed_eq F.continuous hg)
  rw [← P.topologicalClosure_coe,hp] at hsub
  exact fun y => (eq y).trans (hsub (Submodule.mem_top))

def massForm (J : H →L[ℝ] L) : H →L[ℝ] H →L[ℝ] ℝ :=
  (((compL ℝ H L ℝ).flip J).comp ((innerSL ℝ).comp J)).flip

omit [CompleteSpace H] in
lemma weak_equation (hab : a ≤ b) {u : ℕ → ℝ → H} {z : ℝ → H} {x : L}
    (cu : ∀ n, ContinuousOn (u n) (Icc a b))
    (hz : MemLp z 2 (volume.restrict (Icc a b)))
    (lim : ∀ f : ℝ → H →L[ℝ] ℝ, ContinuousOn f (Icc a b) →
      Tendsto (fun n => ∫ t in a..b, f t (u n t))
        (Ultrafilter.of atTop : Ultrafilter ℕ) (𝓝 (∫ t in a..b, f t (z t))))
    (B : ℝ → H →L[ℝ] H →L[ℝ] ℝ) (hc : ContinuousOn B (Icc a b))
    {P : Submodule ℝ H} (hp : P.topologicalClosure = ⊤)
    (hm : ∀ y ∈ P, ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
        inner ℝ (J y) (J (u n t)) + (∫ r in a..t, B r (u n r) y) = inner ℝ (J y) x)
    {φ ψ : ℝ → ℝ} (cp : ContinuousOn ψ (Icc a b))
    (dp : ∀ t ∈ Icc a b, HasDerivWithinAt φ (ψ t) (Icc a b) t) (hb : φ b = 0) :
    ∀ y, (∫ t in a..b, φ t * B t (z t) y - ψ t * inner ℝ (J y) (J (z t))) =
      φ a * inner ℝ (J y) x := by
  let C := fun t => φ t • B t - ψ t • massForm J
  have cφ : ContinuousOn φ (Icc a b) := fun t ht => (dp t ht).continuousWithinAt
  let : ContinuousSub (H →L[ℝ] H →L[ℝ] ℝ) := subOp (H →L[ℝ] H →L[ℝ] ℝ)
  have cc : ContinuousOn C (Icc a b) := (cφ.smul hc).sub (cp.smul continuousOn_const)
  refine extend_equation hab hz C cc hp (fun y => φ a * inner ℝ (J y) x) (by fun_prop) ?_
  intro y hy
  let f := fun t => (ContinuousLinearMap.apply ℝ ℝ y).comp (C t)
  have cf : ContinuousOn f (Icc a b) := continuousOn_const.clm_comp cc
  apply tendsto_nhds_unique (lim f cf)
  apply tendsto_const_nhds.congr'
  filter_upwards [(hm y hy).filter_mono (Ultrafilter.of_le _)] with n hn
  exact (time_parts hab (continuousOn_const.inner (J.continuous.comp_continuousOn (cu n)))
    ((hc.clm_apply (cu n)).clm_apply continuousOn_const) cp dp hb hn).symm

/-- The initial value is encoded by the endpoint term. No regularity
of a representative at the initial time is used in this passage to the limit. -/
theorem weak_evolution {c β γ : ℝ} (hs : Dirichlet.Expansion J c)
    (hab : a ≤ b) (hb : 0 < β) (hg : 0 ≤ γ)
    (B : ℝ → H →L[ℝ] H →L[ℝ] ℝ) (hc : ContinuousOn B (Icc a b))
    (hB : ∀ t ∈ Icc a b, ∀ y, β * ‖y‖^2 ≤ B t y y + γ * ‖J y‖^2) (x : L) :
    ∃ z : ℝ → H, MemLp z 2 (volume.restrict (Icc a b)) ∧
      ∀ φ ψ : ℝ → ℝ, ContinuousOn ψ (Icc a b) →
      (∀ t ∈ Icc a b, HasDerivWithinAt φ (ψ t) (Icc a b) t) → φ b = 0 →
      ∀ y, (∫ t in a..b, φ t * B t (z t) y - ψ t * inner ℝ (J y) (J (z t))) =
        φ a * inner ℝ (J y) x := by
  obtain ⟨P,u,v,hp,hu,hm⟩ := from_expansion hs hab hb hg B hc hB x
  have cu : ∀ n, ContinuousOn (u n) (Icc a b) :=
    fun n t ht => ((hu n).2 t ht).1.continuousWithinAt
  have hr : ∀ n, (∫ t in a..b, ‖u n t‖^2) ≤ Real.exp (2*γ*(b-a)) * ‖x‖^2 / (2*β) := by
    intro n
    apply (le_div_iff₀ (by positivity : 0 < 2*β)).mpr
    linarith [((hu n).2 b (right_mem_Icc.mpr hab)).2.2,sq_nonneg ‖J (u n b)‖]
  obtain ⟨z,hz,lim⟩ := time_cluster hab cu hr
  exact ⟨z,hz,fun _ _ cp dp h => weak_equation hab cu hz lim B hc hp hm cp dp h⟩

end IndexGeometry.GEO12.DirichletKernels.Galerkin

namespace IndexGeometry.GEO12.DirichletKernels
open RicciFlow Geometry
attribute [local instance] kernelMeasurableSpace kernelBorelSpace

/-- Solve from smooth unit densities at b and extract an interior limit.
The boundary estimate supplies its continuous extension. The same forward
adjoint can be used for every approximant by uniqueness on the closed cylinder. -/
theorem exists_kernel : construction := by
  intro M g a b hab hg V D q d
  obtain ⟨f,hf,hsupp,hpole⟩ := approximatePole d (V b)
  have evolution : Galerkin.WeakEvolutionPrinciple := @Galerkin.weak_evolution
  choose u hbd hfinal hsm he hn hi hm hpair using fun n =>
    smooth_data evolution g a b hab hg V D q d (f n) (hf n).1
      (fun x _ => (hf n).2.1 x) (hf n).2.2
  obtain ⟨σ,v,hσ,hv,ev,hlim⟩ :=
    fixed_interior_limit g a b hab hg V D q d u hsm he hn hi hm
  obtain ⟨w,hw,hzero⟩ := boundary_limit g a b hab hg V D q d
    (fun n => u (σ n)) (fun n => f (σ n)) (fun n => hbd (σ n))
    (fun n => hsm (σ n)) (fun n => he (σ n)) (fun n => hn (σ n))
    (fun n => hi (σ n)) (fun n => hm (σ n)) (fun n => hfinal (σ n))
    (fun n => hf (σ n)) (fun U hU => hσ.tendsto_atTop.eventually (hsupp U hU))
    v (fun t ht => (hlim t ht).1) hv
  have smooth : SmoothOnCylinder (Ico a b) D w :=
    hv.congr fun z hz => hw z.1 hz.1 hz.2
  suffices hk : Kernel V D a b q w from ⟨w,hk,kernel_bounds d hg hk⟩
  refine kernel_of_representation d hg hab smooth ?_ hzero ?_
  · intro t ht x hx
    have germ : w t =ᶠ[𝓝 x] v t :=
      (d.opened.eventually_mem hx).mono fun _ hy => hw t ht hy
    rw [Boundary.lap_congr (g t) germ,hw t ht hx]
    exact (ev t ht x hx).congr_of_mem (fun r hr => hw r hr hx) ht
  intro s hs φ hφ
  obtain ⟨h,hh,_⟩ := hpair 0 s hs φ hφ
  refine ⟨h,hh,pairing_of_limit d V hs.2 hφ hh
    (f := fun n => f (σ n)) (u := fun n => u (σ n) s)
    (fun ψ hψ hq => (hpole ψ hψ hq).comp hσ.tendsto_atTop)
    (fun n => hi (σ n) s hs) ?_ ?_ ?_⟩
  · intro x hx
    rw [hw s hs hx]
    exact (hlim s hs).1 x hx
  · obtain ⟨B,hB⟩ := (hlim s hs).2 _ hφ.2.1 hφ.2.2
    exact ⟨B,fun i x hx => by rw [Real.norm_eq_abs]; exact hB i x hx⟩
  intro n
  obtain ⟨k,hk,eq⟩ := hpair (σ n) s hs φ hφ
  refine eq.trans (setIntegral_congr_fun d.opened.measurableSet ?_)
  intro x hx
  exact congrArg (fun y => y * f (σ n) x)
    (adjoint_unique d hg hs hk hh b (right_mem_Icc.mpr hs.2.le) (subset_closure hx))

/-- The adjoint limit already uses the limiting volume. Thus the scalar
pullbacks themselves have the testing limit and every smooth subsequential
limit agrees on the full interior with the Dirichlet kernel. -/
theorem smooth_convergence : convergence := by
  intro M A q p C a b hab g G hg hG hc D d V W u v hu hv
  let F := fun n t (x : M) => v n t (C.map n x)
  obtain ⟨hcont,hcompact⟩ :=
    pointed_interior_limit C a b hab g G hg hG hc D d V W u v hu hv
  exact smooth_of_adjoint_limits d hu F F hcont
    (adjoint_test_limit C a b hab g G hg hG hc D d V W u v hu hv) hcompact

open Pointed
variable {M : Manifold} {A : ℕ → Manifold} {q : M} {p : ∀ n, A n} {D : Set M}

/-- A marked comparison eventually carries the entire compact closure into
the comparison region. Transport local defining functions through the
embedding, retaining a nonzero differential by the chain rule. -/
theorem eventual_domain (C : Comparison q p) (d : Domain D q)
    (hA : ∀ᶠ n in atTop, (A n).model.boundary (A n) = ∅) :
    ∀ᶠ n in atTop, Domain (C.map n '' D) (p n) := by
  let _ : Nonempty M := ⟨q⟩
  filter_upwards [AdjointLimit.eventual_maps C d,image_geometry C d,hA] with n h hgeom hamb
  obtain ⟨c,hcl,_⟩ := h
  obtain ⟨ho,hk,_,hp,_⟩ := hgeom
  refine ⟨hamb,ho,hk,hp,?_⟩
  intro y hy
  have hclosed := (d.compact.image_of_continuousOn (c.smooth.continuousOn.mono hcl)).isClosed
  obtain ⟨x,hx,rfl⟩ := closure_minimal (image_mono subset_closure) hclosed hy.1
  have hfront : x ∈ frontier D := by
    refine ⟨hx,fun hi => hy.2 ?_⟩
    rw [ho.interior_eq]
    exact mem_image_of_mem _ (interior_subset hi)
  obtain ⟨U,hU,hxU,f,hf,hzero,hdf,hpos⟩ := d.regular x hfront
  let ψ := f ∘ Function.invFunOn (C.map n) (C.domain n)
  have eq : EqOn (ψ ∘ C.map n) f (C.domain n) :=
    fun z hz => congrArg f (c.inj.leftInvOn_invFunOn hz)
  have smooth (z) (hz : z ∈ U ∩ C.domain n) :
      ContMDiffAt (A n).model 𝓘(ℝ, ℝ) ∞ ψ (C.map n z) :=
    c.descend hz.2 ((hf.contMDiffAt (hU.mem_nhds hz.1)).congr_of_eventuallyEq
      (eq.eventuallyEq_of_mem (c.opened.mem_nhds hz.2)))
  have hx' : x ∈ U ∩ C.domain n := ⟨hxU,hcl hx⟩
  refine ⟨C.map n '' (U ∩ C.domain n),?_,mem_image_of_mem _ hx',ψ,?_,
    (eq (hcl hx)).trans hzero,?_,?_⟩
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨z,hz,rfl⟩
    rw [← c.map_nhds hz.2]
    exact mem_map.mpr (mem_of_superset ((hU.inter c.opened).mem_nhds hz)
      (fun _ hw => mem_image_of_mem _ hw))
  · rintro _ ⟨z,hz,rfl⟩
    exact (smooth z hz).contMDiffWithinAt
  · intro hz
    apply hdf
    have germ := eq.eventuallyEq_of_mem (c.opened.mem_nhds (hcl hx))
    rw [germ.symm.mfderiv_eq, mfderiv_comp x ((smooth x hx').mdifferentiableAt (by simp))
      ((c.smooth.contMDiffAt (c.opened.mem_nhds (hcl hx))).mdifferentiableAt (by simp)),
      hz, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero]
  rintro _ ⟨z,hz,rfl⟩
  rw [show ψ (C.map n z) = f z from eq hz.2, ← hpos z hz.1]
  refine ⟨?_,mem_image_of_mem _⟩
  rintro ⟨w,hw,he⟩
  exact c.inj (hcl (subset_closure hw)) hz.2 he ▸ hw

/-- In particular, on the boundaryless approximating flows of D04.A05
one can choose kernels on the image domains and obtain smooth convergence
without any prior choice of solutions. -/
theorem exists_converging_kernels (C : Comparison q p) (d : Domain D q)
    (hA : ∀ᶠ n in atTop, (A n).model.boundary (A n) = ∅)
    {a b : ℝ} (hab : a < b) {g : ℝ → RiemannianMetric M}
    {G : ∀ n, ℝ → RiemannianMetric (A n)} (hg : IsFlow g (Icc a b))
    (hG : ∀ᶠ n in atTop, IsFlow (G n) (Icc a b))
    (hc : flowAlong C (fun _ => Icc a b) G (Icc a b) g)
    (V : ∀ t, Volume (g t)) (W : ∀ n t, Volume (G n t)) :
    ∃ (u : ℝ → M → ℝ) (v : ∀ n, ℝ → A n → ℝ),
      Kernel V D a b q u ∧
      (∀ᶠ n in atTop, Kernel (W n) (C.map n '' D) a b (p n) (v n)) ∧
      ∀ x : M, let e := extChartAt M.model x
        smoothLimitOn ((e.target ∩ e.symm ⁻¹' D) ×ˢ Ico a b)
          (fun n z => v n z.2 (C.map n (e.symm z.1))) (fun z => u z.2 (e.symm z.1)) := by
  obtain ⟨u,hu,_⟩ := exists_kernel g a b hab hg V D q d
  obtain ⟨N,hN⟩ := ((eventual_domain C d hA).and hG).exists_forall_of_atTop
  choose! v hv using fun n (hn : N ≤ n) =>
    exists_kernel (G n) a b hab (hN n hn).2 (W n) _ _ (hN n hn).1
  have hker : ∀ᶠ n in atTop, Kernel (W n) (C.map n '' D) a b (p n) (v n) :=
    (eventually_ge_atTop N).mono fun n hn => (hv n hn).1
  exact ⟨u,v,hu,hker,smooth_convergence C a b hab g G hg hG hc D d V W u v hu hker⟩

end IndexGeometry.GEO12.DirichletKernels
