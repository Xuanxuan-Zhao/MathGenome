import Mathlib.Analysis.Calculus.ContDiff.Bounds
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PrincipalSlice

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Principal
open Conversion
variable {i k N : ℕ} {U : Opens (Base i k)} {K : Kernel U} {χ : TestFunction U ℂ ⊤}
  {W : Set (Base i k)} {S : Base i k → ℝ} {b c : Base i k → ℂ}
  {s : ℝ} {h : ℕ → Base i k → ℂ}

variable {Ω : Set (Space i k N)} {φ : Space i k N → ℝ}
    {a : Space i k N → ℂ} {m : ℝ} {Q : Base i k → Space i k N}

section Fourier
open private existsCut zoomSupport from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

/-- Alter the phase off the active directions so that it tends to zero
at the zero section. No regularity of the supplied extension there is used. -/
theorem continuousWave (ha : phaseRepresentation U Ω φ m a K) :
    ∃ ψ : Space i k N → ℝ, (∀ q, q.2 = 0 → ψ q = 0) ∧
      (∀ q ∈ tsupport a, q.2 ≠ 0 → ψ q = φ q) ∧
      Continuous (fun q => Complex.exp (Complex.I * (ψ q : ℂ)) * a q * χ q.1) := by
  classical
  have hp := ha.2.1.1
  obtain ⟨L,hL,hs,hl⟩ := ha.2.2.1
  obtain ⟨C₀,hC₀⟩ := hL.exists_bound_of_continuousOn (hp.2.1.continuousOn.mono hs)
  let C := max C₀ 0
  have hC : ∀ q ∈ L, ‖φ q‖ ≤ C := fun q hq => (hC₀ q hq).trans (le_max_left _ _)
  let ψ := fun q => min (max (φ q) (-(‖q.2‖ * C))) (‖q.2‖ * C)
  have zero : ∀ q, q.2 = 0 → ψ q = 0 := by
    intro q hq
    simp [ψ,hq]
  have active : ∀ q ∈ tsupport a, q.2 ≠ 0 → q ∈ Ω ∧ ψ q = φ q := by
    intro q hq ht
    have he := hl q hq ht
    have hn := norm_pos_iff.mpr ht
    have hm := (hp.1.2 _ (hs he)).2 _ hn
    have eh := hp.2.2 _ (hs he) _ hn
    simp only [smul_inv_smul₀ hn.ne', Prod.mk.eta] at hm eh
    have hb : |φ q| ≤ ‖q.2‖ * C := by
      rw [eh, abs_mul, abs_of_pos hn]
      exact mul_le_mul_of_nonneg_left (hC _ he) hn.le
    exact ⟨hm,by simp only [ψ, max_eq_left (abs_le.mp hb).1, min_eq_left (abs_le.mp hb).2]⟩
  refine ⟨ψ,zero,fun q hq ht => (active q hq ht).2,?_⟩
  rw [continuous_iff_continuousAt]
  intro q
  by_cases ht : q ∈ tsupport a
  · by_cases hc : q.1 ∈ tsupport χ
    · have hψ : ContinuousAt ψ q := by
        by_cases hz : q.2 = 0
        · rw [ContinuousAt,zero q hz]
          have hlim : Tendsto (fun z : Space i k N => ‖z.2‖ * C) (𝓝 q) (𝓝 0) := by
            simpa [hz] using (continuousAt_snd.norm.mul_const C).tendsto (x := q)
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le
            (by simpa using hlim.neg) hlim ?_ (fun z => min_le_right _ _)
          intro z
          exact le_min (le_max_right _ _) (neg_le_self (mul_nonneg (norm_nonneg _)
            (le_max_right _ _)))
        · have hf := hp.2.1.continuousOn.continuousAt (hp.1.1.mem_nhds (active q ht hz).1)
          exact (hf.max (continuousAt_snd.norm.mul_const C).neg).min
            (continuousAt_snd.norm.mul_const C)
      have ham := ha.2.2.2.1.1.1.continuousOn.continuousAt
        ((U.isOpen.prod isOpen_univ).mem_nhds
          (show q ∈ (U : Set _) ×ˢ Set.univ from ⟨χ.tsupport_subset hc,trivial⟩))
      exact ((continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hψ)).cexp.mul ham).mul
        (χ.continuous.continuousAt.comp continuousAt_fst)
    · apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [continuousAt_fst.eventually (notMem_tsupport_iff_eventuallyEq.mp hc)] with z hz
      simp [show χ z.1 = 0 from hz]
  · apply (continuousAt_const (y := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with z hz
    simp [show a z = 0 from hz]

private lemma parametric {d : ℕ} {X : Type} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] {G : X → E d → ℂ}
    {L : Set (E d)} (hL : IsCompact L) (hc : Continuous G.uncurry)
    (hs : ∀ x t, t ∉ L → G x t = 0) :
    Continuous (fun x => ∫ t, G x t) := by
  refine (continuous_parametric_integral_of_continuous (μ := volume) hc hL).congr ?_
  intro x
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (hs x)

theorem cutoffContinuous (ha : phaseRepresentation U Ω φ m a K)
    {ρ : E N → ℂ} (hρ : FrequencyCutoff ρ) {ε : ℝ} (he : ε ≠ 0) :
    Continuous (cutoffWave φ a χ ρ ε) := by
  obtain ⟨ψ,hz,heq,hc⟩ := continuousWave (χ := χ) ha
  let G := fun z t => Complex.exp (Complex.I * (ψ (z,t) : ℂ)) * a (z,t) * χ z * ρ (ε • t)
  have hg : Continuous (fun z => ∫ t, G z t) := by
    apply parametric (zoomSupport hρ.2.1 he)
    · exact hc.mul (hρ.1.continuous.comp (by fun_prop))
    · intro z t ht
      exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (f := fun t => ρ (ε • t)) ht)
  refine (continuous_const (y := phaseFactor (Module.finrank ℝ (Base i k)) N) |>.mul hg).congr ?_
  intro z
  simp only [Pi.mul_apply, cutoffWave, phaseCutoffKernel, euclideanVolume, mul_assoc, ← integral_mul_const]
  congr 1
  apply integral_congr_ae
  have hn : ∀ᵐ t : E N, N = 0 ∨ t ≠ 0 := by
    by_cases h : N = 0
    · exact Eventually.of_forall fun t => Or.inl h
    · have : NeZero N := ⟨h⟩
      simp [ae_iff,h]
  filter_upwards [hn] with t ht
  by_cases hb : a (z,t) = 0
  · simp [G,hb]
  have e : ψ (z,t) = (if N = 0 then fun _ => 0 else φ) (z,t) := by
    split_ifs with h
    · subst N
      exact hz _ (Subsingleton.elim t 0)
    · exact heq _ (subset_tsupport _ hb) (ht.resolve_left h)
  unfold G
  rw [e]
  ring

theorem partialContinuous (ha : phaseRepresentation U Ω φ m a K)
    {ρ : E N → ℂ} (hρ : FrequencyCutoff ρ) {ε : ℝ} (he : ε ≠ 0) (η : E k) :
    Continuous (partialCut φ a χ ρ η ε) := by
  unfold partialCut
  apply parametric (χ.hasCompactSupport.image continuous_snd)
  · exact (cutoffContinuous ha hρ he).mul (by fun_prop)
  · intro x y hy
    have hm : (x,y) ∉ tsupport χ := fun h => hy ⟨_,h,rfl⟩
    simp [cutoffWave,image_eq_zero_of_notMem_tsupport hm]

private def probe (χ : TestFunction U ℂ ⊤) (η : E k) {u : E i → ℝ}
    (hu : ContDiff ℝ ∞ u) : TestFunction U ℂ ⊤  := by
  let g : Base i k → ℂ := fun z => Complex.exp (-Complex.I * (inner ℝ z.2 η : ℂ)) * ↑(u z.1)
  have hg : ContDiff ℝ ∞ g := by
    unfold g
    apply ContDiff.mul
    · exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (contDiff_snd.inner ℝ contDiff_const))).cexp
    · exact Complex.ofRealCLM.contDiff.comp (hu.comp contDiff_fst)
  exact ⟨(χ : Base i k → ℂ) * g, χ.contDiff.mul hg, χ.hasCompactSupport.mul_right,
    tsupport_mul_subset_left.trans χ.tsupport_subset⟩

private theorem pairing (ha : phaseRepresentation U Ω φ m a K)
    {ρ : E N → ℂ} (hρ : FrequencyCutoff ρ) {ε : ℝ} (he : ε ≠ 0) (η : E k)
    {u : E i → ℝ} (hu : ContDiff ℝ ∞ u) :
    (∫ z, phaseCutoffKernel (if N = 0 then fun _ => 0 else φ) a ρ ε z * probe χ η hu z) =
      ∫ x, u x • partialCut φ a χ ρ η ε x := by
  let G : Base i k → ℂ := fun z =>
    u z.1 • (cutoffWave φ a χ ρ ε z * Complex.exp (-Complex.I * (inner ℝ z.2 η : ℂ)))
  have hc : Continuous G := (hu.continuous.comp continuous_fst).smul
    ((cutoffContinuous ha hρ he).mul (by fun_prop))
  have hs : HasCompactSupport G := by
    apply HasCompactSupport.of_support_subset_isCompact χ.hasCompactSupport
    intro z hz
    by_contra h
    exact hz (by simp [G,cutoffWave,image_eq_zero_of_notMem_tsupport h])
  refine Eq.trans (b := ∫ z, G z ∂(volume.prod volume)) ?_ ?_
  · apply integral_congr_ae
    filter_upwards with z
    change _ * (χ z * (Complex.exp (-Complex.I * (inner ℝ z.2 η : ℂ)) * ↑(u z.1))) = _
    simp only [G,cutoffWave,Complex.real_smul]
    ring
  · rw [integral_prod G (hc.integrable_of_hasCompactSupport hs)]
    simp only [G,integral_smul,partialCut]

/-- Uniform convergence of regularized slices along any single positive
null sequence suffices to identify the partial transform as a distribution. -/
theorem transformOfUniform (ha : phaseRepresentation U Ω φ m a K)
    {ρ : E N → ℂ} (hρ : FrequencyCutoff ρ) {ε : ℕ → ℝ}
    (he : Tendsto ε atTop (𝓝[>] 0)) {η : E k} {F : E i → ℂ}
    (hf : TendstoUniformly (fun n => partialCut φ a χ ρ η (ε n)) F atTop) :
    Transform K χ η F := by
  have pos : ∀ᶠ n in atTop, ε n ≠ 0 := he.eventually (show ∀ᶠ r : ℝ in 𝓝[>] 0, r ≠ 0 by
    filter_upwards [self_mem_nhdsWithin] with r hr using ne_of_gt (show 0 < r from hr))
  have cont : ∀ᶠ n in atTop, Continuous (partialCut φ a χ ρ η (ε n)) :=
    pos.mono fun _ hn => partialContinuous ha hρ hn η
  have hc := hf.continuous cont.frequently
  refine ⟨hc,?_⟩
  intro u hu hs
  refine ⟨probe χ η hu,fun z => (mul_assoc _ _ _).symm,?_⟩
  have hlim := (ha.2.2.2.2 ρ hρ (probe χ η hu)).comp he
  have htest : Tendsto (fun n => ∫ x, u x • partialCut φ a χ ρ η (ε n) x)
      atTop (𝓝 (K (probe χ η hu))) :=
    hlim.congr' (pos.mono fun n hn => pairing (χ := χ) ha hρ hn η hu)
  apply tendsto_nhds_unique htest
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖u x‖ * (‖F x‖ + 1)) ?_ ?_ ?_ ?_
  · filter_upwards [cont] with n hn using (hu.continuous.smul hn).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformly_iff.mp hf 1 zero_lt_one] with n hn
    filter_upwards with x
    simp only [norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have e := hn x
    rw [dist_comm] at e
    rw [dist_eq_norm] at e
    exact (norm_le_norm_sub_add _ _).trans (by rw [add_comm]; exact add_le_add le_rfl e.le)
  · exact (hu.continuous.norm.mul (hc.norm.add continuous_const)).integrable_of_hasCompactSupport
      hs.norm.mul_right
  · filter_upwards with x using tendsto_const_nhds.smul (hf.tendsto_at x)

theorem dyadicLimit : Tendsto dyadic atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · unfold dyadic
    simpa only [inv_pow] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num))
  · exact Eventually.of_forall fun n => show 0 < ((2:ℝ)^n)⁻¹ by positivity

theorem slicesLimit {g : ℕ → E i → ℂ} {u : ℕ → ℝ} (hu : Summable u)
    (hb : ∀ᶠ n in atTop, ∀ x, ‖g (n+1) x - g n x‖ ≤ u n) :
    TendstoUniformly g (sumSlices g) atTop := by
  have h := tendstoUniformlyOn_univ.mp (tendstoUniformlyOn_tsum_nat_eventually
    (f := fun n x => g (n+1) x - g n x) hu (s := Set.univ)
    (hb.mono fun n hn x _ => hn x))
  apply Metric.tendstoUniformly_iff.mpr
  intro δ hδ
  filter_upwards [Metric.tendstoUniformly_iff.mp h δ hδ] with n hn
  intro x
  specialize hn x
  rw [Finset.sum_range_sub (fun j => g j x)] at hn
  simpa only [sumSlices, dist_eq_norm, sub_sub_eq_add_sub] using hn

theorem reducedOfBounds (ha : phaseRepresentation U Ω φ m a K)
    {ρ : E N → ℂ} (hρ : FrequencyCutoff ρ)
    (hb : ∀ η, ∃ u : ℕ → ℝ, Summable u ∧ ∀ᶠ n in atTop, ∀ x,
      ‖raw φ a χ ρ η (n+1) x - raw φ a χ ρ η n x‖ ≤ u n) :
    Reduced K χ W S (amplitude φ a χ ρ S) := by
  intro η
  obtain ⟨u,hu,h⟩ := hb η
  refine ⟨sumSlices (raw φ a χ ρ η), transformOfUniform ha hρ dyadicLimit
    (slicesLimit (g := raw φ a χ ρ η) hu h),?_⟩
  intro x _
  unfold amplitude
  rw [mul_div_cancel₀]
  unfold phaseFactor
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (Complex.ofReal_ne_zero.mpr (by positivity))) (Complex.exp_ne_zero _)

end Fourier

section Stationary
open private radial baseEq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry

theorem Chart.recover (hc : Chart Ω φ χ W Q) {q} (hq : q ∈ criticalSet Ω φ)
    {η : E k} (he : ∀ y, (phaseLift φ q).2 (0,y) = inner ℝ y η) :
    (q.1.1,η) ∈ W ∧ Q (q.1.1,η) = q := by
  obtain ⟨v,hv,eq⟩ := hc.2.2.2 _ hq
  have ev := (hc.2.2.1 _ hv).2.2.1
  rw [eq] at ev
  have e : η = v := by
    apply ext_inner_left ℝ
    intro y
    exact (he y).symm.trans (ev y)
  exact e.symm ▸ (show (q.1.1,v) ∈ W ∧ Q (q.1.1,v) = q from ⟨hv,eq⟩)

theorem Chart.scale (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ)
    {p} (hp : p ∈ W) {r : ℝ} (hr : 0 < r) :
    Q (dilate p r) = ((Q p).1, r • (Q p).2) ∧
    generating Q (dilate p r) = r * generating Q p := by
  obtain ⟨hq,hx,hy,_⟩ := hc.2.2.1 p hp
  obtain ⟨hm,he⟩ := ((phaseGeometry hφ).2.2.2 _ hq).2.2.2.1 r hr
  have h := (hc.recover hm (η := r • p.2) (by
    intro y
    rw [he]
    simp [hy,real_inner_smul_right])).2
  change Q ((Q p).1.1,r • p.2) = _ at h
  rw [hx] at h
  exact ⟨h,by simp [generating,dilate,h,real_inner_smul_right]⟩

private theorem derivativeSlice (hφ : IsPhase Ω φ) {p : Base i k} {u : E k × E N}
    (hu : slicePoint p.1 u ∈ Ω) :
    fderiv ℝ (slicePhase φ p) u =
      (fderiv ℝ φ (slicePoint p.1 u)).comp direction -
        (InnerProductSpace.toDual ℝ (E k) p.2).comp (ContinuousLinearMap.fst ℝ (E k) (E N)) := by
  have hd := ((hφ.2.1.contDiffAt (hφ.1.1.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hv : HasFDerivAt (slicePoint p.1) direction u :=
    ((hasFDerivAt_const (𝕜 := ℝ) p.1 u).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have he := (hd.comp u hv).sub
    ((InnerProductSpace.toDual ℝ (E k) p.2).hasFDerivAt.comp u hasFDerivAt_fst)
  refine HasFDerivAt.fderiv (he.congr_of_eventuallyEq ?_)
  filter_upwards with v
  simp [slicePhase,real_inner_comm]

theorem Chart.stationary (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ)
    {p : Base i k} {u : E k × E N} (hu : slicePoint p.1 u ∈ Ω) :
    fderiv ℝ (slicePhase φ p) u = 0 ↔ p ∈ W ∧ Q p = slicePoint p.1 u := by
  rw [derivativeSlice (p := p) hφ.1 hu,sub_eq_zero]
  constructor
  · intro he
    have eq (y : E k) (v : E N) :
        fderiv ℝ φ (slicePoint p.1 u) ((0,y),v) = inner ℝ p.2 y :=
      DFunLike.congr_fun he (y,v)
    have hq : slicePoint p.1 u ∈ criticalSet Ω φ := by
      refine ⟨hu,fun j => ?_⟩
      exact (eq 0 (EuclideanSpace.single j 1)).trans (inner_zero_right _)
    apply hc.recover hq (η := p.2)
    intro y
    rw [baseEq hφ.1 hu,real_inner_comm]
    exact eq y 0
  · rintro ⟨hp,eq⟩
    have hq := (hc.2.2.1 _ hp).1
    have hy := (hc.2.2.1 _ hp).2.2.1
    rw [eq] at hq hy
    rw [(phaseGeometry hφ).2.1] at hq
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ φ (slicePoint p.1 u) ((0,v.1),v.2) = inner ℝ p.2 v.1
    have ht : fderiv ℝ φ (slicePoint p.1 u) (0,v.2) = 0 := DFunLike.congr_fun hq.2 v.2
    specialize hy v.1
    rw [baseEq hφ.1 hu,real_inner_comm] at hy
    rw [show ((0,v.1),v.2) = (((0,v.1),0) : Space i k N) + (0,v.2) by simp,
      map_add,ht,add_zero]
    exact hy

theorem Chart.value (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ)
    {p} (hp : p ∈ W) :
    slicePhase φ p ((Q p).1.2,(Q p).2) = generating Q p := by
  have hq := (hc.2.2.1 _ hp).1
  have he := radial hφ.1 hq.1
  rw [(phaseGeometry hφ).2.1] at hq
  have ht : fderiv ℝ φ (Q p) (0,(Q p).2) = 0 := DFunLike.congr_fun hq.2 (Q p).2
  have ev : slicePoint p.1 ((Q p).1.2,(Q p).2) = Q p := by
    unfold slicePoint
    rw [← (hc.2.2.1 _ hp).2.1]
  rw [slicePhase, ev, ← he,ht,zero_sub]
  rfl

/-- With the output plane wave in the amplitude, the input phase is
nonstationary on every compact annular support of the chart. -/
theorem Chart.separation (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ)
    {L : Set (Space i k N)} (hk : IsCompact L) (hs : L ⊆ Ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E i, ∀ u : E k × E N, slicePoint x u ∈ L →
      c ≤ ‖fderiv ℝ (φ ∘ slicePoint x) u‖ := by
  let g := fun q => ‖(fderiv ℝ φ q).comp (direction (i := i) (k := k) (N := N))‖
  have cg : ContinuousOn g L := by
    intro q hq
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ φ) q :=
      (hφ.1.2.1.contDiffAt (hφ.1.1.1.mem_nhds (hs hq))).fderiv_right (by simp)
    exact (hd.continuousAt.clm_comp continuousAt_const).norm.continuousWithinAt
  have eq (x : E i) (u : E k × E N) (hu : slicePoint x u ∈ L) :
      fderiv ℝ (φ ∘ slicePoint x) u = (fderiv ℝ φ (slicePoint x u)).comp direction := by
    have hd := ((hφ.1.2.1.contDiffAt (hφ.1.1.1.mem_nhds (hs hu))).differentiableAt
      (by simp)).hasFDerivAt
    have hv : HasFDerivAt (slicePoint x) direction u :=
      ((hasFDerivAt_const (𝕜 := ℝ) x u).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd
    exact (hd.comp u hv).fderiv
  have pos : ∀ q ∈ L, 0 < g q := by
    rintro ⟨⟨x,y⟩,t⟩ hq
    have h : slicePoint x (y,t) ∈ L := hq
    apply norm_pos_iff.mpr
    intro hz
    have e : fderiv ℝ (slicePhase φ (x,0)) (y,t) = 0 := by
      rw [derivativeSlice (p := (x,0)) hφ.1 (hs h)]
      simp only [map_zero,ContinuousLinearMap.zero_comp,sub_zero]
      exact hz
    have hm := ((hc.stationary hφ (p := (x,0)) (hs h)).mp e).1
    exact (hc.1.2 _ hm).1 rfl
  obtain ⟨c,hc',hb⟩ := hk.exists_forall_le' cg pos
  exact ⟨c,hc',fun x u hu => by rw [eq x u hu]; exact hb _ hu⟩
end Stationary

section Annuli
open private delta delta_annular existsCut zoomSupport from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

def localWave (ψ : Space i k N → ℝ) (a : Space i k N → ℂ)
    (χ : TestFunction U ℂ ⊤) (η : E k) (q : Space i k N) :=
  Complex.exp (Complex.I * (ψ q : ℂ)) * a q * χ q.1 *
    Complex.exp (-Complex.I * (inner ℝ q.1.2 η : ℂ))

private lemma integralForm (ha : phaseRepresentation U Ω φ m a K)
    {ρ : E N → ℂ} (hρ : FrequencyCutoff ρ) (η : E k) :
    ∃ ψ : Space i k N → ℝ,
      (∀ q ∈ tsupport a, q.2 ≠ 0 → ψ q = φ q) ∧
      Continuous (localWave ψ a χ η) ∧
      ∀ (x : E i) (ε : ℝ), ε ≠ 0 →
        let G := fun u : E k × E N => localWave ψ a χ η (slicePoint x u) * ρ (ε • u.2)
        Integrable G (volume.prod volume) ∧
        partialCut φ a χ ρ η ε x = phaseFactor (i+k) N * ∫ u, G u ∂(volume.prod volume) := by
  obtain ⟨ψ,hz,heq,hc⟩ := continuousWave (χ := χ) ha
  refine ⟨ψ,heq,hc.mul (by fun_prop),?_⟩
  intro x ε he G
  have hg : Integrable G (volume.prod volume) := by
    apply Continuous.integrable_of_hasCompactSupport
    · have hp : Continuous (slicePoint (k := k) (N := N) x) := by unfold slicePoint; fun_prop
      exact ((hc.comp hp).mul (by unfold slicePoint; fun_prop)).mul
        (hρ.1.continuous.comp (by fun_prop))
    · apply HasCompactSupport.of_support_subset_isCompact
        ((χ.hasCompactSupport.image continuous_snd).prod (zoomSupport hρ.2.1 he))
      intro u hu
      change localWave ψ a χ η (slicePoint x u) * ρ (ε • u.2) ≠ 0 at hu
      refine ⟨⟨(x,u.1),subset_tsupport _ ?_,rfl⟩,subset_tsupport _ (right_ne_zero_of_mul hu)⟩
      exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))
  refine ⟨hg,?_⟩
  rw [integral_prod G hg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have dim : Module.finrank ℝ (Base i k) = i+k := by rw [Module.finrank_prod]; simp [E]
  simp only [cutoffWave,phaseCutoffKernel,euclideanVolume,dim,← integral_const_mul,
    ← integral_mul_const]
  apply integral_congr_ae
  have hn : ∀ᵐ t : E N, N = 0 ∨ t ≠ 0 := by
    by_cases h : N = 0
    · exact Eventually.of_forall fun t => Or.inl h
    · have : NeZero N := ⟨h⟩
      simp [ae_iff,h]
  filter_upwards [hn] with t ht
  by_cases hb : a ((x,y),t) = 0
  · simp [G,localWave,slicePoint,hb]
  have e : ψ ((x,y),t) = (if N = 0 then fun _ => 0 else φ) ((x,y),t) := by
    split_ifs with h
    · subst N
      exact hz _ (Subsingleton.elim t 0)
    · exact heq _ (subset_tsupport _ hb) (ht.resolve_left h)
  simp only [G,localWave,slicePoint,e]
  ring

def sliceAmp (a : Space i k N → ℂ) (χ : TestFunction U ℂ ⊤) (η : E k)
    (β : E N → ℂ) (R : ℝ) (q : Space i k N) :=
  a (q.1,R • q.2) * χ q.1 * Complex.exp (-Complex.I * (inner ℝ q.1.2 η : ℂ)) * β q.2

theorem sliceSupport (ha : phaseRepresentation U Ω φ m a K)
    {β : E N → ℂ} (hb : Shells.annular β) :
    ∃ L ⊆ Ω, IsCompact L ∧ ∀ η : E k, ∀ R : ℝ, 0 < R →
      tsupport (sliceAmp a χ η β R) ⊆ L := by
  obtain ⟨D,hd,hs,h⟩ := ha.2.2.1
  let f := fun z : Space i k N × E N => (z.1.1, ‖z.2‖ • z.1.2)
  have ht : ∀ t ∈ tsupport β, t ≠ 0 := by
    rintro _ ht rfl
    exact (notMem_tsupport_iff_eventuallyEq.mpr hb.2.2) ht
  have hk := (hd.prod (show IsCompact (tsupport β) from hb.2.1)).image
    (show Continuous f by unfold f; fun_prop)
  refine ⟨_,?_,hk,?_⟩
  · rintro _ ⟨⟨q,t⟩,⟨hq,ht'⟩,rfl⟩
    exact (ha.2.1.1.1.2 _ (hs hq)).2 _ (norm_pos_iff.mpr (ht _ ht'))
  intro η R hr
  apply closure_minimal _ hk.isClosed
  rintro ⟨z,t⟩ hm
  change a (z,R • t) * χ z * _ * β t ≠ 0 at hm
  have ht' : t ∈ tsupport β := subset_tsupport _ (right_ne_zero_of_mul hm)
  have hz : (z,R • t) ∈ tsupport a := subset_tsupport _
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hm)))
  refine ⟨(_,t),⟨h _ hz (smul_ne_zero hr.ne' (ht t ht')),ht'⟩,?_⟩
  simp only [f,norm_smul,Real.norm_of_nonneg hr.le,smul_smul]
  rw [mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (ht t ht')),
    one_mul, inv_mul_cancel₀ hr.ne',one_smul]


theorem rawDifference (ha : phaseRepresentation U Ω φ m a K)
    {ρ : E N → ℂ} (hρ : FrequencyCutoff ρ) (η : E k) (n : ℕ) (x : E i) :
    let R := (2 : ℝ)^n
    raw φ a χ ρ η (n+1) x - raw φ a χ ρ η n x =
    phaseFactor (i+k) N * (R ^ N : ℝ) *
      ∫ u : E k × E N, Complex.exp (Complex.I * R * (φ (slicePoint x u) : ℂ)) *
        sliceAmp a χ η (delta ρ) R (slicePoint x u) ∂(volume.prod volume) := by
  intro R
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨ψ,he,hc,hg⟩ := integralForm (χ := χ) ha hρ η
  have hd := delta_annular hρ
  let B := fun u : E k × E N => localWave ψ a χ η ((x,u.1),R • u.2) * delta ρ u.2
  have hi : Integrable B (volume.prod volume) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (hc.comp (by fun_prop)).mul (hd.1.continuous.comp continuous_snd)
    apply HasCompactSupport.of_support_subset_isCompact
      ((χ.hasCompactSupport.image continuous_snd).prod hd.2.1)
    intro u hu
    change localWave ψ a χ η ((x,u.1),R • u.2) * delta ρ u.2 ≠ 0 at hu
    refine ⟨⟨(x,u.1),subset_tsupport _ ?_,rfl⟩,subset_tsupport _ (right_ne_zero_of_mul hu)⟩
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))
  have eq (u : E k × E N) : Complex.exp (Complex.I * R * (φ (slicePoint x u) : ℂ)) *
      sliceAmp a χ η (delta ρ) R (slicePoint x u) = B u := by
    by_cases hb : a ((x,u.1),R • u.2) = 0
    · simp [B,localWave,sliceAmp,slicePoint,hb]
    by_cases ht : delta ρ u.2 = 0
    · simp [B,sliceAmp,slicePoint,ht]
    have hu : u.2 ≠ 0 := fun hz => ht (by simp [hz,delta])
    have hmem := subset_tsupport a (show ((x,u.1),R • u.2) ∈ Function.support a from hb)
    have hn := smul_ne_zero hr.ne' hu
    obtain ⟨D,_,hs,hm⟩ := ha.2.2.1
    have hq := hs (hm _ hmem hn)
    have hv := (ha.2.1.1.1.2 _ hq).2 _ (norm_pos_iff.mpr hn)
    simp only [smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)] at hv
    have hw := (ha.2.1.1.1.2 _ hv).2 _ (inv_pos.mpr hr)
    simp only [inv_smul_smul₀ hr.ne'] at hw
    have hh := ha.2.1.1.2.2 _ hw _ hr
    simp only [B,localWave,sliceAmp,slicePoint,he _ hmem hn,hh,Complex.ofReal_mul,
      ← mul_assoc]
  simp_rw [eq]
  have h₁ := hg x (dyadic (n+1)) (by unfold dyadic; positivity)
  have h₀ := hg x (dyadic n) (by unfold dyadic; positivity)
  unfold raw
  rw [h₁.2,h₀.2,← mul_sub,← integral_sub h₁.1 h₀.1,mul_assoc]
  congr 1
  erw [integral_prod _ (h₁.1.sub h₀.1), integral_prod B hi, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  let G := fun t => localWave ψ a χ η ((x,y),t) *
    (ρ (dyadic (n+1) • t) - ρ (dyadic n • t))
  have changeVar : (∫ t, G t) = (R ^ N : ℝ) • ∫ t, G (R • t) := by
    simpa [smul_inv_smul₀ hr.ne',E] using
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E N))
        (fun t => G (R • t)) hr.le
  have d : dyadic (n+1) = (2:ℝ)⁻¹ * R⁻¹ := by rw [dyadic,pow_succ,mul_inv_rev]
  have e (t : E N) : G (R • t) = B (y,t) := by
    simp only [G,B,d,show dyadic n = R⁻¹ from rfl,mul_smul,inv_smul_smul₀ hr.ne',delta]
  simp_rw [e] at changeVar
  rw [Complex.real_smul] at changeVar
  simp only [Pi.sub_apply,slicePoint,← mul_sub]
  exact changeVar

open private partialSmooth jets jets.mul from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open private pullJets fixedJets from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization

private lemma partialPull {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X →L[ℝ] Y) {V : Set Y}
    (hv : IsOpen V) {g : Y → ℂ} (hg : ContDiffOn ℝ ∞ g V) (l : List X)
    {x : X} (hx : A x ∈ V) :
    partials l (g ∘ A) x = partials (l.map A) g (A x) := by
  induction l generalizing x with
  | nil => rfl
  | cons v l ih =>
    have he : partials l (g ∘ A) =ᶠ[𝓝 x] partials (l.map A) g ∘ A := by
      filter_upwards [A.continuous.continuousAt.eventually (hv.mem_nhds hx)] with y hy
      exact ih hy
    have hd := ((partialSmooth hv hg (l.map A)).contDiffAt (hv.mem_nhds hx)).differentiableAt
      (by simp)
    change fderiv ℝ (partials l (g ∘ A)) x v = fderiv ℝ (partials (l.map A) g) (A x) (A v)
    rw [he.fderiv_eq, (hd.hasFDerivAt.comp x A.hasFDerivAt).fderiv]
    rfl

private lemma symbolPull {d : ℕ} (A : E d ≃L[ℝ] Base i k)
    {μ : ℝ} (ha : phaseSymbol U μ a) :
    phaseSymbol (⟨A ⁻¹' (U : Set _), U.isOpen.preimage A.continuous⟩ : Opens (E d)) μ
      (a ∘ A.prodCongr (ContinuousLinearEquiv.refl ℝ (E N))) := by
  let T := (A.prodCongr (ContinuousLinearEquiv.refl ℝ (E N))).toContinuousLinearMap
  refine ⟨ha.1.comp T.contDiff.contDiffOn (fun _ h => ⟨h.1,trivial⟩),?_⟩
  intro L hl hk v w
  obtain ⟨C,hC,h⟩ := ha.2 (A '' L) (Set.image_subset_iff.mpr hl)
    (hk.image A.continuous) (v.map A) w
  refine ⟨C,hC,?_⟩
  rintro ⟨x,t⟩ hx
  have e := partialPull T (U.isOpen.prod isOpen_univ) ha.1
    (v.map (fun x => (x,0)) ++ w.map (fun u => (0,u))) (x := (x,t)) ⟨hl hx.1,trivial⟩
  change ‖partials _ (a ∘ T) (x,t)‖ ≤ _
  rw [e]
  simpa [T,List.map_append,List.map_map,Function.comp_def] using
    h (A x,t) ⟨⟨x,hx.1,rfl⟩,trivial⟩

private def scaledInput (a : Space i k N → ℂ) (μ R : ℝ) (q : Space i k N) :=
  (R ^ (-μ) : ℝ) • a (q.1,R • q.2)

private lemma scaledJetsFor {μ : ℝ} (ha : phaseSymbol U μ a)
    {L : Set (Space i k N)} (hk : IsCompact L)
    (hs : L ⊆ (U : Set _) ×ˢ {t | t ≠ 0}) (M : ℕ) {ι : Type} (R : ι → ℝ) (hr : ∀ n, 1 ≤ R n) :
    jets L M (fun n : ι => scaledInput a μ (R n)) := by
  let A : E (i+k) ≃L[ℝ] Base i k := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod]; simp [E])
  let T := A.prodCongr (ContinuousLinearEquiv.refl ℝ (E N))
  let V : Opens (E (i+k)) := ⟨A ⁻¹' (U : Set _), U.isOpen.preimage A.continuous⟩
  have ht : phaseSymbol V μ (a ∘ T) := symbolPull A ha
  have hm : T.symm '' L ⊆ (V : Set _) ×ˢ {t | t ≠ 0} := by
    rintro _ ⟨q,hq,rfl⟩
    refine ⟨?_,(hs hq).2⟩
    change A (A.symm q.1) ∈ U
    rw [A.apply_symm_apply]
    exact (hs hq).1
  let g := fun (n : ι) (z : E (i+k) × E N) =>
    ((R n) ^ (-μ) : ℝ) • (a ∘ T) (z.1, (R n) • z.2)
  have hg (n : ι) : ContDiffOn ℝ ∞ (g n) ((V : Set _) ×ˢ Set.univ) :=
    by
      let D : E (i+k) × E N → E (i+k) × E N := fun z => (z.1,(R n) • z.2)
      have hd : ContDiff ℝ ∞ D := by unfold D; fun_prop
      have hm : Set.MapsTo D ((V : Set _) ×ˢ Set.univ) ((V : Set _) ×ˢ Set.univ) :=
        fun _ h => ⟨h.1,trivial⟩
      exact (contDiffOn_const (c := ((R n)^(-μ) : ℝ))).smul (ht.1.comp hd.contDiffOn hm)
  intro j _
  obtain ⟨C,hC⟩ := Shells.rescaling ht _ hm (hk.image T.symm.continuous) j
  have hmap : Set.MapsTo T.symm L ((V : Set _) ×ˢ Set.univ) :=
    fun q hq => ⟨(hm ⟨q,hq,rfl⟩).1,trivial⟩
  have h := pullJets T.symm T.symm.continuous (map_add T.symm) (map_smul T.symm)
    (V.isOpen.prod isOpen_univ) hg hmap (Set.Subset.rfl) j (C := C)
    (fun n q hq => hC _ (hr n) _ ⟨q,hq,rfl⟩)
  have eg (n : ι) : g n ∘ T.symm = scaledInput a μ (R n) := by
    ext q
    simp [g,T,scaledInput]
  simp_rw [eg] at h
  exact h

private lemma scaledJets {μ : ℝ} (ha : phaseSymbol U μ a)
    {L : Set (Space i k N)} (hk : IsCompact L)
    (hs : L ⊆ (U : Set _) ×ˢ {t | t ≠ 0}) (M : ℕ) :
    jets L M (fun n : ℕ => scaledInput a μ (2^n)) := by
  exact scaledJetsFor ha hk hs M (fun n : ℕ => 2^n)
    (fun _ => one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

open private Family Family.mk Amp Amp.mk Sep baseEstimate from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization

private abbrev Param (i k N : ℕ) := (E i × (E k × E N)) × ℝ
private def flatten (z : Param i k N) := slicePoint z.1.1 z.1.2

set_option maxHeartbeats 800000 in
private lemma ibp (hc : Chart Ω φ χ W Q) (hφ : NondegeneratePhase Ω φ)
    {L : Set (Space i k N)} (hk : IsCompact L) (hs : L ⊆ Ω)
    {g : ℕ → Space i k N → ℂ} (hg : ∀ n, ContDiffOn ℝ ∞ (g n) Ω)
    (ht : ∀ n, tsupport (g n) ⊆ L) (hb : ∀ M, jets L M g) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : E i),
      ‖∫ u : E k × E N, Complex.exp (Complex.I * ↑((2:ℝ)^n) * (φ (slicePoint x u) : ℂ)) *
        g n (slicePoint x u) ∂(volume.prod volume)‖ ≤ C * (((2:ℝ)^n) ^ M)⁻¹ := by
  let F := flatten (i := i) (k := k) (N := N)
  have hf : ContDiff ℝ ∞ F := by unfold F flatten slicePoint; fun_prop
  let embed : Space i k N → Param i k N := fun q => ((q.1.1,q.1.2,q.2),0)
  have he : Continuous embed := by unfold embed; fun_prop
  have hsub : embed '' L ⊆ F ⁻¹' Ω := by
    rintro _ ⟨q,hq,rfl⟩
    exact hs hq
  have ho := hφ.1.1.1
  have hfam : Family (F ⁻¹' L) (embed '' L) (F ⁻¹' Ω) (φ ∘ F)
      (fun _ : ℕ => 0) (fun n => 2^n) :=
    Family.mk (hk.image he) (ho.preimage hf.continuous) hsub
      (hφ.1.2.1.comp hf.contDiffOn (fun _ h => h))
      (fun _ z h => ⟨F (z,0),h,rfl⟩) (fun _ => one_le_pow₀ (by norm_num))
  have hamp : Amp (F ⁻¹' L) (embed '' L) (F ⁻¹' Ω) (fun n => g n ∘ F) := by
    refine Amp.mk (fun n z hz => ht n (tsupport_comp_subset_preimage _ hf.continuous hz))
      (fun n => (hg n).comp hf.contDiffOn (fun _ h => h)) ?_
    intro l j hj
    obtain ⟨C,_,hC⟩ := hb l j hj
    apply pullJets F hf.continuous (fun _ _ => rfl) (fun _ _ => rfl) ho hg
      (V := F ⁻¹' Ω) (fun _ h => h) hsub j (C := C)
    rintro n _ ⟨q,hq,rfl⟩
    exact hC n q hq
  obtain ⟨c,hc',h⟩ := hc.separation hφ hk hs
  have sep : Sep (F ⁻¹' L) (φ ∘ F) (fun _ : ℕ => 0) :=
    ⟨c,hc',fun _ x u hu => h x u hu⟩
  exact baseEstimate (volume.prod volume) hfam hamp sep M

set_option maxHeartbeats 900000 in
private lemma annularEstimate (hc : Chart Ω φ χ W Q) (ha : phaseRepresentation U Ω φ m a K)
    {β : E N → ℂ} (hb : Shells.annular β) (η : E k) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x : E i),
      let R := (2:ℝ)^n
      ‖∫ u : E k × E N, Complex.exp (Complex.I * R * (φ (slicePoint x u) : ℂ)) *
        sliceAmp a χ η β R (slicePoint x u) ∂(volume.prod volume)‖ ≤
          R ^ phaseOrder (i+k) N m * (C * (R ^ M)⁻¹) := by
  let μ := phaseOrder (i+k) N m
  have hs : phaseSymbol U μ a := by
    have dim : Module.finrank ℝ (Base i k) = i+k := by rw [Module.finrank_prod]; simp [E]
    unfold μ
    rw [← dim]
    exact ha.2.2.2.1.1
  obtain ⟨L,hL,hk,ht⟩ := sliceSupport (χ := χ) ha hb
  have ho := ha.2.1.1.1.1
  let f : Space i k N → ℂ := fun q =>
    χ q.1 * Complex.exp (-Complex.I * (inner ℝ q.1.2 η : ℂ)) * β q.2
  have hf : ContDiff ℝ ∞ f := by
    unfold f
    apply ContDiff.mul _ (hb.1.comp contDiff_snd)
    exact (χ.contDiff.comp contDiff_fst).mul
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        ((contDiff_snd.comp contDiff_fst).inner ℝ contDiff_const))).cexp)
  let g := fun (n : ℕ) q => scaledInput a μ (2^n) q * f q
  have he (n : ℕ) (q) : g n q = (((2:ℝ)^n)^(-μ) : ℝ) • sliceAmp a χ η β (2^n) q := by
    simp only [g,scaledInput,f,sliceAmp,smul_mul_assoc,mul_assoc]
  have hsup : ∀ n, tsupport (g n) ⊆ L := by
    intro n
    refine Set.Subset.trans (closure_mono ?_) (ht η (2^n) (by positivity))
    intro q hq
    exact fun h => hq (by rw [he, show sliceAmp a χ η β (2^n) q = 0 from h,smul_zero])
  have hsc (n : ℕ) : ContDiffOn ℝ ∞ (scaledInput a μ (2^n)) Ω := by
    let D : Space i k N → Space i k N := fun q => (q.1,((2:ℝ)^n) • q.2)
    have hd : ContDiff ℝ ∞ D := by unfold D; fun_prop
    have hm : Set.MapsTo D Ω ((U : Set _) ×ˢ Set.univ) :=
      fun _ h => ⟨(ha.1 h).1,trivial⟩
    exact (contDiffOn_const (c := (((2:ℝ)^n)^(-μ) : ℝ))).smul (hs.1.comp hd.contDiffOn hm)
  have hj : ∀ l, jets L l g := fun l =>
    jets.mul (scaledJets hs hk (fun q hq => ⟨(ha.1 (hL hq)).1,(ha.2.1.1.1.2 q (hL hq)).1⟩) l)
      (fixedJets hk ho hL hf.contDiffOn l) ho hL hsc (fun _ => hf.contDiffOn)
  obtain ⟨C,hC,hi⟩ := ibp (g := g) hc ha.2.1 hk hL
    (fun n => (hsc n).mul hf.contDiffOn) hsup hj M
  refine ⟨C,hC,?_⟩
  intro n x R
  specialize hi n x
  have hr : 0 < R := by unfold R; positivity
  simp_rw [he,mul_smul_comm] at hi
  rw [integral_smul,norm_smul,Real.norm_of_nonneg (by positivity),Real.rpow_neg hr.le] at hi
  exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr μ)).mp hi

theorem sliceBounds (hc : Chart Ω φ χ W Q) (ha : phaseRepresentation U Ω φ m a K)
    {ρ : E N → ℂ} (hρ : FrequencyCutoff ρ) :
    ∀ η, ∃ u : ℕ → ℝ, Summable u ∧ ∀ᶠ n in atTop, ∀ x,
      ‖raw φ a χ ρ η (n+1) x - raw φ a χ ρ η n x‖ ≤ u n := by
  intro η
  let μ := phaseOrder (i+k) N m
  obtain ⟨M,hM⟩ := exists_nat_gt (μ + (N:ℝ))
  obtain ⟨C,hC,h⟩ := annularEstimate hc ha (delta_annular hρ) η M
  let r := (2:ℝ) ^ (μ + N - M)
  have hl : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hM)
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  refine ⟨_,(summable_geometric_of_lt_one hr hl).mul_left (‖phaseFactor (i+k) N‖ * C),
    Eventually.of_forall fun n x => ?_⟩
  rw [rawDifference ha hρ]
  let R := (2:ℝ)^n
  have hp : 0 < R := by unfold R; positivity
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg (by positivity : 0 ≤ (2:ℝ)^n) N)]
  apply (mul_le_mul_of_nonneg_left (h n x) (by positivity)).trans
  change ‖phaseFactor (i+k) N‖ * R^N * (R ^ μ * (C * (R ^ M)⁻¹)) ≤
    ‖phaseFactor (i+k) N‖ * C * r^n
  have e : r^n = R ^ (μ + N - M) := by
    unfold r R
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), mul_comm _ (n:ℝ),
      Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
  rw [e,Real.rpow_sub hp,Real.rpow_add hp,Real.rpow_natCast,Real.rpow_natCast,
    div_eq_mul_inv]
  exact le_of_eq (by ring)

/-- The localized partial Fourier transform exists for each fixed output
frequency, and the mixed coefficient can be computed by dyadic cutoffs. -/
theorem chartReduction (hc : Chart Ω φ χ W Q) (ha : phaseRepresentation U Ω φ m a K)
    {ρ : E N → ℂ} (hρ : FrequencyCutoff ρ) :
    Reduced K χ W (generating Q) (amplitude φ a χ ρ (generating Q)) := by
  exact reducedOfBounds ha hρ (sliceBounds hc ha hρ)

theorem normalizedLimit (hc : Chart Ω φ χ W Q) (ha : phaseRepresentation U Ω φ m a K)
    {ρ : E N → ℂ} (hρ : FrequencyCutoff ρ) (p : Base i k) (_hp : p ∈ W) :
    Tendsto (fun n => partialCut φ a χ ρ p.2 (dyadic n) p.1 /
      (↑((2 * π : ℝ) ^ k) * phaseFactor (i+k) k * Complex.exp (Complex.I * generating Q p)))
      atTop (𝓝 (amplitude φ a χ ρ (generating Q) p)) := by
  obtain ⟨u,hu,h⟩ := sliceBounds hc ha hρ p.2
  exact ((slicesLimit (g := raw φ a χ ρ p.2) hu h).tendsto_at p.1).div_const _

end Annuli

open private smoothInt from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization

/- The cutoff localizes every potentially nonsmooth factor to its smooth locus. -/
set_option maxHeartbeats 800000 in
theorem nearSmooth (hc : Chart Ω φ χ W Q) (ha : phaseRepresentation U Ω φ m a K)
    {β : Base i k × (E k × E N) → ℂ} (hb : Admissible Ω W β)
    {R : ℝ} (_hr : 1 ≤ R) : ContDiffOn ℝ ∞ (near φ a χ Q β R) W := by
  let f := fun z : Base i k × (E k × E N) =>
    Complex.exp (Complex.I * (R : ℂ) * ↑(slicePhase φ z.1 z.2 - generating Q z.1)) *
      β z * χ (slicePoint z.1.1 z.2).1 * a ((slicePoint z.1.1 z.2).1,R • z.2.2)
  have fk : HasCompactSupport f := by
    apply HasCompactSupport.intro hb.2.1
    intro z hz
    simp [f, image_eq_zero_of_notMem_tsupport hz]
  have hf : ContDiff ℝ ∞ f := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport β
    · obtain ⟨hw,ho⟩ := hb.2.2 hz
      have hp := ha.2.1.1
      have hφ := hp.2.1.contDiffAt (hp.1.1.mem_nhds ho)
      have hq := hc.2.1.contDiffAt (hc.1.1.mem_nhds hw)
      have hu : ((slicePoint z.1.1 z.2).1,R • z.2.2) ∈
          (U : Set (Base i k)) ×ˢ (Set.univ : Set (E N)) := ⟨(ha.1 ho).1, trivial⟩
      have ham := ha.2.2.2.1.1.1.contDiffAt ((U.isOpen.prod isOpen_univ).mem_nhds hu)
      have hd : ContDiffAt ℝ ∞ (fun w : Base i k × (E k × E N) =>
          slicePoint w.1.1 w.2) z := by unfold slicePoint; fun_prop
      have hs : ContDiffAt ℝ ∞ (fun w : Base i k × (E k × E N) =>
          slicePhase φ w.1 w.2 - generating Q w.1) z :=
        ((hφ.comp z hd).sub (contDiffAt_snd.fst.inner ℝ contDiffAt_fst.snd)).sub
          (((hq.comp z contDiffAt_fst).fst.snd.inner ℝ contDiffAt_fst.snd).neg)
      exact (((contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp z hs)).cexp.mul
        hb.1.contDiffAt).mul (χ.contDiff.contDiffAt.comp z hd.fst)).mul
          (ham.comp z (hd.fst.prodMk (by fun_prop)))
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
      simp [f, show β w = 0 from hw]
  exact (contDiff_const.mul (smoothInt (volume.prod volume) hf fk)).contDiffOn

end JointExpansions.AN19.Principal
