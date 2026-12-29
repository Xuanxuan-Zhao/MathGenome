import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FixedFiberExpansion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.FlatPhaseKernel
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.NormalSubstitution
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C05_03
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.NormalQuadratic
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_02

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FixedFiberExpansion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FlatPhaseKernel
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.NormalSubstitution
/-!
# Mixed generating functions and clean phase reduction

The mixed chart and its degree-one generating function are constructed in
`geometry_conditional`. The proofs of this result, the constants in
`factors_conditional`, and the coefficient limit in `topTerm_conditional`
are independent of the three analytic statements.

The last theorem `reduction_conditional` takes those statements as arguments.
Its main step is `reduceOnPatch`, which constructs a single symbol
for the Fourier inversion, the differentiated expansion and the leading
density. The proof uses two compact sets together in `commonExpansion`.
One covers the rescaled stationary points of the shell integrals. The
other contains the stationary support of the input's leading coefficient.
This gives a partition valid for both the error estimates and the fiber
integral. The cutoff and nonstationary corrections are included in
`totalSymbol` before proving its expansion.
-/

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory Module
open scoped ContDiff Real
namespace JointExpansions.AN19.Reduction
open Mixed

/-! ## The order, the leading input and the mixed generating function -/

section Preliminary
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

theorem factors_conditional : Expected.factors := by
  intro d N k e he μ R hR
  dsimp only [order,phaseFactor]
  have h : 0 < 2 * π := by positivity
  have hn : ((N + k - e : ℕ) : ℝ) = N + (k : ℝ) - e := by
    rw [Nat.cast_sub (by omega),Nat.cast_add]
  rw [hn]
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_add hR, ← Real.rpow_add hR]
    congr 1
    ring
  · rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, ← Real.rpow_natCast, ← Real.rpow_neg h.le,
      ← Real.rpow_add h, ← Real.rpow_add h, ← Real.rpow_add h]
    congr 2
    ring

theorem topTerm_conditional : Expected.topTerm := by
  rintro d N U μ a ⟨_,χ,b,hχ,hb,hr⟩
  refine ⟨b 0,?_⟩
  intro z hz t ht
  obtain ⟨M,hM⟩ := hχ.2.2
  obtain ⟨C,hC⟩ := Shells.rescaling (U := U) (hr 1 (by decide)) {(z,t)}
    (Set.singleton_subset_iff.mpr ⟨hz,ht⟩) isCompact_singleton 0
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun R : ℝ => R⁻¹ * C) ?_ (by simpa using
      (tendsto_inv_atTop_zero.mul_const C : Tendsto (fun R : ℝ => R⁻¹ * C) atTop _))
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_gt_atTop (M / ‖t‖)] with R hR hRt
  have hp := zero_lt_one.trans_le hR
  have hc := hM (R • t) (by rw [norm_smul,Real.norm_of_nonneg hp.le]
                            exact (div_lt_iff₀ (norm_pos_iff.mpr ht)).mp hRt)
  have h := hC R hR (z,t) rfl
  simp only [norm_iteratedFDeriv_zero,Finset.sum_range_one,hc,one_mul,
    (hb 0).2 z hz t ht R hp,Nat.cast_zero,sub_zero,Nat.cast_one] at h
  have eq : R⁻¹ • ((R ^ (-(μ - 1)) : ℝ) •
      (a (z,R • t) - (R ^ μ : ℝ) • b 0 (z,t))) =
      (R ^ (-μ) : ℝ) • a (z,R • t) - b 0 (z,t) := by
    rw [smul_smul, ← Real.rpow_neg_one, ← Real.rpow_add hp,
      show -1 + -(μ - 1) = -μ by ring, smul_sub, smul_smul, ← Real.rpow_add hp,
      neg_add_cancel,Real.rpow_zero,one_smul]
  rw [← eq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

variable {d N : ℕ} {I J : Submodule ℝ (E d)}

private lemma rayExtension {W : Set (Coord I J)} (hw : IsOpen W)
    {f : Coord I J → ℝ} (hf : ContDiffOn ℝ ∞ f W)
    (hom : ∀ p ∈ W, ∀ r : ℝ, 0 < r → scale p r ∈ W → f (scale p r) = r * f p) :
    ∃ S : Coord I J → ℝ, Set.EqOn S f W ∧ ContDiffOn ℝ ∞ S (rays W) ∧
      ∀ p ∈ W, ∀ r : ℝ, 0 < r → S (scale p r) = r * S p := by
  classical
  have aux (x : Coord I J) : ∃ a : ℝ, ∀ p ∈ W, ∀ r : ℝ, 0 < r →
      x = scale p r → a = r * f p := by
    by_cases hx : x ∈ rays W
    · obtain ⟨q,hq,s,hs,rfl⟩ := hx
      refine ⟨s * f q,?_⟩
      intro p hp r hr he
      have e : scale p (s⁻¹ * r) = q := by
        simpa [scale,smul_smul,hs.ne'] using
          (congrArg (fun y => scale y s⁻¹) he).symm
      have h := hom p hp (s⁻¹ * r) (by positivity) (e.symm ▸ hq)
      rw [e] at h
      rw [h]
      field_simp
    · exact ⟨0,fun p hp r hr he => (hx ⟨p,hp,r,hr,he⟩).elim⟩
  choose S hS using aux
  have eq : Set.EqOn S f W := fun p hp => by
    simpa using hS p p hp 1 one_pos (by simp [scale])
  refine ⟨S,eq,?_,fun p hp r hr => by rw [eq hp]; exact hS _ p hp r hr rfl⟩
  rintro _ ⟨p,hp,r,hr,rfl⟩
  let L : Coord I J → Coord I J := fun y => scale y r⁻¹
  have hl : ContDiff ℝ ∞ L := by unfold L scale; fun_prop
  have hm : L (scale p r) ∈ W := by simpa [L,scale,smul_smul,hr.ne']
  have hh : ContDiffAt ℝ ∞ (fun y => r * f (L y)) (scale p r) :=
    contDiffAt_const.mul ((hf.contDiffAt (hw.mem_nhds hm)).comp _ hl.contDiffAt)
  apply ContDiffAt.contDiffWithinAt
  apply hh.congr_of_eventuallyEq
  filter_upwards [hl.continuous.continuousAt (hw.mem_nhds hm)] with y hy
  exact hS y (L y) hy r hr (by simp [L,scale,smul_smul,hr.ne'])

theorem geometry_conditional : Expected.geometry := by
  intro d N e U Ω φ Λ _ hc q hq
  obtain ⟨I,J,A,B,g,W,V,hij,hs,hw,hv,hv₀,hw₀,hg,hf,left,right⟩ :=
    mixedCoordinates hc.2.2.2.1 q hq
  obtain ⟨S,eq,ds,hom⟩ := rayExtension hw hf (fun p hp => (right p hp).2.2.2.1)
  refine ⟨I,J,A,B,g,W,V,S,hij,hs,hw,hw₀,hv,hv₀,eq,hg,ds,left,?_⟩
  intro p hp
  obtain ⟨hv',hm,hn,_,hd,_⟩ := right p hp
  refine ⟨hv',hm,hn,hom p hp,?_,?_⟩
  · have h : S =ᶠ[𝓝 p] generating I J B g :=
      (hw.eventually_mem hp).mono fun _ hx => eq hx
    rw [h.fderiv_eq]
    exact hd
  · intro u hu
    exact Normal.normalQuadratic A B g p u hc hij hs hu hm
      ((hw.eventually_mem hp).mono fun _ hx => hg.contDiffAt (hw.mem_nhds hx))
      ((hv.eventually_mem hv'.1).mono fun y hy hy' => (left y ⟨hy,hy'⟩).2)

open private liftDiff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedCoordinates

variable {U : Opens (E d)} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ}
  {Λ : Set (Cot (E d))} {a : E d × E N → ℂ} {μ : ℝ}

theorem nondegenerate (h : IsCleanPhase Ω φ 0 Λ) : NondegeneratePhase Ω φ := by
  refine ⟨h.1,?_⟩
  intro q hq
  have hi : phaseLift φ q ∈ Λ := h.2.2.1 ▸ Set.mem_image_of_mem (phaseLift φ) hq
  refine ⟨?_, (h.2.2.2.1 _ hi).1⟩
  let D := phaseThetaDifferential φ q
  have surj : Function.Surjective D := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    have hr : finrank ℝ (LinearMap.range D) = N - 0 := (h.2.2.2.2 q hq).1
    simp [hr]
  have he (j : Fin N) (v : E d × E N) : fderiv ℝ (phasePartial φ j) q v = D v j :=
    DFunLike.congr_fun (hasFDerivAt_pi'.mp (liftDiff h.1 hq.1).2.hasFDerivAt j).fderiv v
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  obtain ⟨v,hv⟩ := surj (Pi.single i 1)
  have hh := DFunLike.congr_fun hc v
  simp [he,hv,Pi.single_apply] at hh
  exact hh

theorem zeroExcessKernel (h : localizedCleanPhase U Ω φ 0 Λ μ a) :
    ∃ K : DistributionSpace U,
      phaseKernel U Ω φ (μ - (Module.finrank ℝ (E d) : ℝ) / 4 + (N : ℝ) / 2) a K ∧
      (∀ L, phaseKernel U Ω φ (μ - (Module.finrank ℝ (E d) : ℝ) / 4 + (N : ℝ) / 2) a L →
        L = K) ∧
      smoothWavefrontSet K ⊆ {p | ∃ q ∈ criticalSet Ω φ ∩ phaseEssentialSupport a,
        (phaseLift φ q).1 = p.1 ∧ ∀ z, (phaseLift φ q).2 z = dot z p.2} := by
  apply phaseWavefront.2 h.1 (nondegenerate h.2.1) h.2.2.2.1
  convert h.2.2.1 using 1
  unfold phaseOrder
  ring

/-- On compact annuli the classical expansion holds in every joint jet,
with the full inverse power factored out before taking derivatives. -/
theorem annularExpansion (h : classicalPhaseAmplitude U μ a) :
    ∃ b : ℕ → E d × E N → ℂ,
      (∀ i, ContDiffOn ℝ ∞ (b i) ((U : Set (E d)) ×ˢ {t | t ≠ 0})) ∧
      ∀ K ⊆ (U : Set (E d)) ×ˢ {u : E N | u ≠ 0}, IsCompact K →
      ∀ l j : ℕ, ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ p ∈ K,
        ‖iteratedFDeriv ℝ j (fun q : E d × E N =>
          (R ^ (-(μ - l)) : ℝ) • (a (q.1,R • q.2) -
            ∑ i ∈ Finset.range l, (R ^ (μ - i) : ℝ) • b i q)) p‖ ≤ C := by
  obtain ⟨ha,χ,b,hχ,hb,hr⟩ := h
  refine ⟨b,fun i => (hb i).1,?_⟩
  intro K hs hk l j
  have rem : phaseSymbol U (μ - l)
      (fun q => a q - ∑ i ∈ Finset.range l, χ q.2 * b i q) := by
    by_cases hl : l = 0
    · simpa [hl] using ha
    exact hr l (Nat.pos_of_ne_zero hl)
  obtain ⟨C,hC⟩ := Shells.rescaling (U := U) rem K hs hk j
  refine ⟨C,?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨M,hM⟩ := hχ.2.2
  obtain ⟨y,hy,hmin⟩ := hk.exists_isMinOn hne continuous_snd.norm.continuousOn
  have hy' : 0 < ‖y.2‖ := norm_pos_iff.mpr (hs hy).2
  filter_upwards [eventually_ge_atTop (1 : ℝ),eventually_gt_atTop (M / ‖y.2‖)] with R hR hM'
  intro p hp
  have hr' := zero_lt_one.trans_le hR
  have hm : M < ‖R • p.2‖ := by
    rw [norm_smul,Real.norm_of_nonneg hr'.le]
    exact ((div_lt_iff₀ hy').mp hM').trans_le (mul_le_mul_of_nonneg_left (hmin hp) hr'.le)
  have eq : (fun q : E d × E N => (R ^ (-(μ - l)) : ℝ) • (a (q.1,R • q.2) -
            ∑ i ∈ Finset.range l, (R ^ (μ - i) : ℝ) • b i q)) =ᶠ[𝓝 p]
      (fun q => (R ^ (-(μ - l)) : ℝ) • (a (q.1,R • q.2) -
            ∑ i ∈ Finset.range l, χ (R • q.2) * b i (q.1,R • q.2))) := by
    have ho := U.isOpen.prod (isOpen_ne_fun continuous_id
      (continuous_const (y := (0 : E N))))
    have hn : Continuous (fun q : E d × E N => ‖R • q.2‖) := by fun_prop
    filter_upwards [ho.eventually_mem (hs hp), hn.continuousAt.eventually (lt_mem_nhds hm)]
      with q hq hmq
    simp only [hM _ hmq, one_mul, fun i => (hb i).2 q.1 hq.1 q.2 hq.2 R hr']
  rw [(eq.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
  exact hC R hR p hp

/-! ## Windowed inversion and regularity for fixed cutoffs -/

section Windows
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

def transform (f : X → ℂ) (v : X) : ℂ :=
  ∫ y, Complex.exp (-Complex.I * inner ℝ v y) * f y

private lemma windowSwap (f ψ : X → ℂ) (hf : Continuous f) (hi : Integrable f)
    (hp : Continuous ψ) (ha : Integrable ψ) (z : X) (c : ℂ) :
    (∫ y, f y * (c * ∫ v, Complex.exp (Complex.I * inner ℝ v (z-y)) * ψ v)) =
      c * ∫ v, Complex.exp (Complex.I * inner ℝ v z) * transform f v * ψ v := by
  let g := fun y v : X => f y * (Complex.exp (Complex.I * inner ℝ v (z-y)) * ψ v)
  have hg : Integrable (Function.uncurry g) (volume.prod volume) := by
    apply (hi.mul_prod ha).mono
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry g
      fun_prop
    · filter_upwards with p
      simp [Function.uncurry,g,Complex.norm_exp]
  have h (v : X) : (∫ y, g y v) =
      Complex.exp (Complex.I * inner ℝ v z) * transform f v * ψ v := by
    rw [transform,← integral_const_mul,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    unfold g
    rw [inner_sub_right, Complex.ofReal_sub, mul_sub, sub_eq_add_neg, Complex.exp_add,neg_mul]
    ring
  simp_rw [← h]
  rw [← integral_integral_swap hg, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [g,integral_const_mul]
  ring

/-- Pointwise cutoff convergence and compact frequency bounds suffice for
inversion against every smooth frequency window. -/
theorem windowLimit (f : ℝ → X → ℂ) (ψ : X → ℂ) (hp : Continuous ψ)
    (ha : HasCompactSupport ψ) (hf : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Continuous (f ε) ∧ Integrable (f ε))
    (F : X → ℂ) (ht : ∀ v ∈ tsupport ψ,
      Tendsto (fun ε => transform (f ε) v) (𝓝[>] 0) (𝓝 (F v)))
    (hb : ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ tsupport ψ, ‖transform (f ε) v‖ ≤ C)
    (z : X) (c : ℂ) :
    Tendsto (fun ε => ∫ y, f ε y *
      (c * ∫ v, Complex.exp (Complex.I * inner ℝ v (z-y)) * ψ v)) (𝓝[>] 0)
      (𝓝 (c * ∫ v, Complex.exp (Complex.I * inner ℝ v z) * F v * ψ v)) := by
  have hi : Integrable ψ := hp.integrable_of_hasCompactSupport ha
  obtain ⟨C,hC⟩ := hb
  let G := fun ε v => Complex.exp (Complex.I * inner ℝ v z) * transform (f ε) v * ψ v
  suffices ht' : Tendsto (fun ε => ∫ v, G ε v) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ v, Complex.exp (Complex.I * inner ℝ v z) * F v * ψ v)) by
    apply (ht'.const_mul c).congr'
    filter_upwards [hf] with ε hε
    exact (windowSwap _ _ hε.1 hε.2 hp hi z c).symm
  refine tendsto_integral_filter_of_dominated_convergence (fun v => C * ‖ψ v‖)
    ?_ ?_ (hi.norm.const_mul C) ?_
  · filter_upwards [hf] with ε hε
    have hm : StronglyMeasurable (transform (f ε)) := by
      unfold transform
      apply StronglyMeasurable.integral_prod_right
      apply Continuous.stronglyMeasurable
      have := hε.1
      unfold Function.uncurry
      fun_prop
    have hw : Continuous (fun v : X => Complex.exp (Complex.I * inner ℝ v z)) := by fun_prop
    exact ((hw.stronglyMeasurable.mul hm).mul hp.stronglyMeasurable).aestronglyMeasurable
  · filter_upwards [hC] with ε hε
    filter_upwards with v
    by_cases hv : v ∈ tsupport ψ
    · simpa [G,Complex.norm_exp] using mul_le_mul_of_nonneg_right (hε v hv) (norm_nonneg (ψ v))
    · simp [G,image_eq_zero_of_notMem_tsupport hv]
  · filter_upwards with v
    by_cases hv : v ∈ tsupport ψ
    · exact ((ht v hv).const_mul _).mul_const _
    · simp [G,image_eq_zero_of_notMem_tsupport hv]
end Windows

def slice (φ : E d × E N → ℝ) (a : E d × E N → ℂ) (χ : E N → ℂ)
    (x : I) (ε : ℝ) (y : J) :=
  phaseCutoffKernel φ a χ ε ((x : E d) + (y : E d))

theorem inversionOfTransform {W : Set (Coord I J)} {S : Coord I J → ℝ} {b : Coord I J → ℂ}
    (hf : ∀ χ, FrequencyCutoff χ → ∀ x : I, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Continuous (slice (J := J) φ a χ x ε) ∧ Integrable (slice (J := J) φ a χ x ε))
    (ht : ∀ χ, FrequencyCutoff χ → ∀ x : I,
      let η := InnerProductSpace.toDual ℝ J
      let F := fun ε => transform (slice (J := J) φ a χ x ε)
      (∀ v, (x,η v) ∈ rays W → Tendsto (fun ε => F ε v) (𝓝[>] 0)
        (𝓝 (↑((2 * π : ℝ) ^ finrank ℝ J) * phaseFactor d (finrank ℝ J) *
          Complex.exp (Complex.I * S (x,η v)) * b (x,η v)))) ∧
      ∀ K : Set J, IsCompact K → (∀ v ∈ K, (x,η v) ∈ rays W) →
        ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ K, ‖F ε v‖ ≤ C) :
    Inversion φ a W S b := by
  intro χ hχ x
  obtain ⟨lim,bound⟩ := ht χ hχ x
  refine ⟨lim,?_⟩
  intro ψ hp hk hs z
  let η := InnerProductSpace.toDual ℝ J
  let c : ℂ := ↑((2 * π : ℝ) ^ finrank ℝ J)
  let k := phaseFactor d (finrank ℝ J)
  let F := fun v : J => c * k * Complex.exp (Complex.I * S (x,η v)) * b (x,η v)
  have h := windowLimit _ ψ hp.continuous hk (hf χ hχ x) F
    (fun v hv => lim v (hs v hv)) (bound _ hk hs) z c⁻¹
  have hc : c ≠ 0 := by unfold c; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have he (v : J) : Complex.exp (Complex.I * inner ℝ v z) * F v * ψ v =
      c * (k * (Complex.exp (Complex.I * ((η v z : ℂ) + ↑(S (x,η v)))) *
        b (x,η v) * ψ v)) := by
    unfold F
    rw [mul_add,Complex.exp_add]
    change Complex.exp (Complex.I * ↑(η v z)) * _ * _ = _
    ring
  simp_rw [he,integral_const_mul,inv_mul_cancel_left₀ hc] at h
  exact h

open private lowSmooth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_02

theorem cutoffKernelRegular {e : ℕ} (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hne : Λ.Nonempty) (χ : E N → ℂ) (hχ : FrequencyCutoff χ) :
    ∀ ε : ℝ, 0 < ε → ContDiff ℝ ∞ (phaseCutoffKernel φ a χ ε) ∧
      HasCompactSupport (phaseCutoffKernel φ a χ ε) := by
  obtain ⟨q,hq⟩ := hne
  rw [← h.2.1.2.2.1] at hq
  obtain ⟨u,hu,_⟩ := hq
  have hz := (h.2.1.1.1.2 _ hu.1).1
  let _ : Nontrivial (E N) := ⟨u.2,0,hz⟩
  have hn : N ≠ 0 := by
    intro he
    subst N
    exact hz (Subsingleton.elim _ _)
  obtain ⟨K,hk,hs,ha⟩ := h.2.2.2.1
  let L := Prod.fst '' K
  have hl : IsCompact L := hk.image continuous_fst
  have hl' : L ⊆ (U : Set (E d)) := by
    rintro _ ⟨p,hp,rfl⟩
    exact (h.1 (hs hp)).1
  intro ε hε
  let F := phaseCutoffKernel φ a χ ε
  have off (z : E d) (hz' : z ∉ L) : F z = 0 := by
    unfold F phaseCutoffKernel
    rw [integral_eq_zero_of_ae, mul_zero]
    have hz0 : ∀ᵐ t ∂(volume : Measure (E N)), t ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hz0] with t ht
    have ht' : (z,t) ∉ tsupport a := fun hzt =>
      hz' ⟨_,ha _ hzt ht,rfl⟩
    simp [image_eq_zero_of_notMem_tsupport ht']
  have hd : FrequencyCutoff (fun t => χ (ε • t)) := by
    refine ⟨hχ.1.comp (by change ContDiff ℝ ∞ (fun t : E N => ε • t); fun_prop),?_,?_⟩
    · exact hχ.2.1.comp_homeomorph (Homeomorph.smulOfNeZero ε hε.ne')
    · have ht : Continuous (fun t : E N => ε • t) := by fun_prop
      exact (ht.tendsto (0 : E N)).eventually (show ∀ᶠ t in 𝓝 (ε • (0 : E N)), χ t = 1 by simpa using hχ.2.2)
  have cf : ContDiff ℝ ∞ F := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hzl : z ∈ L
    · have hd' := lowSmooth (U := U) h.2.1.1 h.2.2.2.1 h.2.2.1.1 (.inl hn) hd
      have he : F = phaseCutoffKernel φ a (fun t => χ (ε • t)) 1 := by
        funext z; simp [F,phaseCutoffKernel]
      rw [he]
      exact
        (hd'.contDiffAt (U.isOpen.mem_nhds (hl' hzl)))
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        ((hl.isClosed.isOpen_compl.eventually_mem hzl).mono fun w hw => off w hw)
  exact ⟨cf,HasCompactSupport.intro hl off⟩

theorem sliceRegularAt {e : ℕ} (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hne : Λ.Nonempty) (χ : E N → ℂ) (hχ : FrequencyCutoff χ) (x : I) :
    ∀ ε : ℝ, 0 < ε →
      Continuous (slice (J := J) φ a χ x ε) ∧ Integrable (slice (J := J) φ a χ x ε) := by
  intro ε hε
  obtain ⟨cf,hk⟩ := cutoffKernelRegular h hne χ hχ ε hε
  let i : J → E d := fun y => (x : E d) + (y : E d)
  have hi : Isometry i := Isometry.of_dist_eq fun y z => by
    simp only [i,dist_add_left]
    rfl
  have cs : Continuous (slice (J := J) φ a χ x ε) := cf.continuous.comp hi.continuous
  refine ⟨cs,cs.integrable_of_hasCompactSupport ?_⟩
  exact hk.comp_isClosedEmbedding hi.isClosedEmbedding

theorem sliceRegular {e : ℕ} (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hne : Λ.Nonempty) (χ : E N → ℂ) (hχ : FrequencyCutoff χ) (x : I) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      Continuous (slice (J := J) φ a χ x ε) ∧ Integrable (slice (J := J) φ a χ x ε) := by
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact sliceRegularAt h hne χ hχ x ε hε

/-! ## Limits of partial transforms for continuous cutoff scales -/

section Cutoff
open Shells Mixed.Localization
open private delta delta_annular existsCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

/-- Decay at a fixed annular profile suffices even for a continuous cutoff
parameter. Compare two dyadic sequences with different starting scales
by applying decay once more to a fixed difference of profiles. -/
private lemma continuousScaleLimit {X : Type} {K : Set X} (F : ℝ → X → ℂ)
    (hd : ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ x ∈ K,
      ‖F (r*L) x - F L x‖ ≤ C * L⁻¹) :
    ∃ g : X → ℂ, (∀ x ∈ K, Tendsto (fun L => F L x) atTop (𝓝 (g x))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ x ∈ K, ‖F L x - g x‖ ≤ C * L⁻¹ := by
  obtain ⟨C,hC,h⟩ := hd 2 (by norm_num)
  obtain ⟨A,hA⟩ := eventually_atTop.1 (h.and (eventually_gt_atTop (0 : ℝ)))
  let D := fun (L : ℝ) (x : X) (n : ℕ) => F (2^(n+1)*L) x - F (2^n*L) x
  let G := fun L x => (∑' n, D L x n) + F L x
  have seq (L : ℝ) (hL : A ≤ L) (x : X) (hx : x ∈ K) :
      Tendsto (fun n : ℕ => F (2^n*L) x) atTop (𝓝 (G L x)) ∧
      ‖F L x - G L x‖ ≤ (2*C) * L⁻¹ := by
    have hp := (hA L hL).2
    have hg : HasSum (fun n : ℕ => ((2:ℝ)⁻¹)^n * (C * L⁻¹)) (2*(C*L⁻¹)) := by
      convert (hasSum_geometric_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹)
        (by norm_num)).mul_right (C * L⁻¹) using 1
      norm_num
    have hb (n : ℕ) : ‖D L x n‖ ≤ ((2:ℝ)⁻¹)^n * (C * L⁻¹) := by
      have hl : A ≤ (2:ℝ)^n * L := hL.trans (le_mul_of_one_le_left hp.le
        (one_le_pow₀ (by norm_num)))
      simpa only [D,pow_succ',mul_assoc,mul_inv_rev,inv_pow,mul_comm,mul_left_comm] using
        (hA _ hl).1 x hx
    have hs := Summable.of_norm_bounded hg.summable hb
    constructor
    · apply (hs.hasSum.tendsto_sum_nat.add_const (F L x)).congr'
      filter_upwards with n
      change (∑ i ∈ Finset.range n, D L x i) + F L x = _
      rw [show (∑ i ∈ Finset.range n, D L x i) = _ from
        Finset.sum_range_sub (fun i => F (2^i*L) x) n]
      simp
    · unfold G
      rw [add_comm _ (F L x),sub_add_cancel_left, norm_neg, mul_assoc]
      exact hs.hasSum.norm_le_of_bounded hg hb
  have est : ∀ᶠ L : ℝ in atTop, ∀ x ∈ K, ‖F L x - G A x‖ ≤ (2*C)*L⁻¹ := by
    filter_upwards [eventually_ge_atTop A] with L hL
    intro x hx
    have ha := (hA A le_rfl).2
    have hp := (hA L hL).2
    obtain ⟨B,_,hb⟩ := hd (L/A) (by positivity)
    have ht : Tendsto (fun n : ℕ => (2:ℝ)^n * A) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const ha
    have h0 : Tendsto (fun n : ℕ => F (2^n*L) x - F (2^n*A) x) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (g := fun n : ℕ => B*((2:ℝ)^n*A)⁻¹) ?_
        (by simpa using (tendsto_inv_atTop_zero.comp ht).const_mul B)
      filter_upwards [ht.eventually hb] with n hn
      have hh := hn x hx
      rw [show L / A * (2^n * A) = 2^n*L by field_simp] at hh
      exact hh
    have eq := sub_eq_zero.mp (tendsto_nhds_unique
      ((seq L hL x hx).1.sub (seq A le_rfl x hx).1) h0)
    rw [← eq]
    exact (seq L hL x hx).2

  refine ⟨G A,?_,2*C,by positivity,est⟩
  · intro x hx
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun L : ℝ => (2*C)*L⁻¹) ?_
      (by simpa using (tendsto_inv_atTop_zero.const_mul (2*C) :
        Tendsto (fun L : ℝ => (2*C)*L⁻¹) atTop _))
    exact est.mono fun _ h => h x hx

/-- Smooth cutoffs for a compact part of a mixed patch. -/
private lemma cutoffOn {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {K O : Set X} (hk : IsCompact K) (ho : IsOpen O) (hs : K ⊆ O) :
    ∃ b : X → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ O ∧
      ∀ x ∈ K, b x = 1 := by
  obtain ⟨T,ht,hi,hsub⟩ := exists_compact_between hk ho hs
  obtain ⟨m,hm,_,hm',he⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) isOpen_interior hk.isClosed hi
  have h : tsupport (Complex.ofRealCLM ∘ m) ⊆ T := by
    apply closure_minimal _ ht.isClosed
    intro x hx
    apply interior_subset
    rw [← hm']
    exact fun hx' => hx (by simp [show m x = 0 from hx'])
  exact ⟨_,Complex.ofRealCLM.contDiff.comp hm,ht.of_isClosed_subset (isClosed_tsupport _) h,
    h.trans hsub,fun x hx => by simp [(he x).mp hx]⟩

def projected (J : Submodule ℝ (E d)) (Ω : Set (E d × E N)) (φ : E d × E N → ℝ) :=
  ∀ q ∈ criticalSet Ω φ, (phaseLift φ q).2.comp J.subtypeL ≠ 0

def punctured (I J : Submodule ℝ (E d)) := {p : Coord I J | p.2 ≠ 0}

private lemma openPunctured : IsOpen (punctured I J) :=
  isOpen_ne_fun continuous_snd continuous_const

/-- A rescaled annular profile can be implemented by a single compact
mixed localizer, independent of both large parameters. -/
private lemma annularLocalizer (h : IsPhase Ω φ) (ha : angularLocalization Ω a)
    (hj : projected J Ω φ) {ψ : E N → ℂ} (hψ : annular ψ)
    {P : Set (Coord I J)} (hp : IsCompact P) (hs : P ⊆ punctured I J) :
    ∃ b : Patch I J N → ℂ, Localized I J Ω φ (punctured I J) b ∧
      ∀ p ∈ P, ∀ u : Variables J N, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ L : ℝ, 0 < L →
        a ((point I J p u).1,L • u.2) * b ((p,u),t) =
          a ((point I J p u).1,L • u.2) * ψ u.2 := by
  obtain ⟨K,hk,hsub,hl⟩ := ha
  let Q := fun z : Patch I J N => point I J z.1.1 z.1.2
  have cq : Continuous Q := by unfold Q point; fun_prop
  let F := fun z : (E d × E N) × E N => (z.1.1,‖z.2‖ • z.1.2)
  let M := F '' (K ×ˢ tsupport ψ)
  have hm : IsCompact M := (hk.prod hψ.2.1.isCompact).image (by unfold F; fun_prop)
  have hm' : M ⊆ Ω := by
    rintro _ ⟨⟨q,v⟩,⟨hq,hv⟩,rfl⟩
    have hn : v ≠ 0 := by
      rintro rfl
      exact (notMem_tsupport_iff_eventuallyEq.mpr hψ.2.2) hv
    exact (h.1.2 q (hsub hq)).2 _ (norm_pos_iff.mpr hn)
  let Y := (fun z : (E d × E N) × Coord I J => z.1.1 - (z.2.1 : E d)) '' (M ×ˢ P)
  have hy : IsCompact Y := (hm.prod hp).image (by fun_prop)
  have hjiso : Isometry (Subtype.val : J → E d) := fun _ _ => rfl
  have hy' := hjiso.isClosedEmbedding.isCompact_preimage hy
  let D := (P ×ˢ (((Subtype.val : J → E d) ⁻¹' Y) ×ˢ tsupport ψ)) ×ˢ Set.Icc (0:ℝ) 1
  have hd : IsCompact D := (hp.prod (hy'.prod hψ.2.1.isCompact)).prod isCompact_Icc
  have ho : IsOpen (Q ⁻¹' Ω ∩ {z | z.1.1 ∈ punctured I J}) :=
    (h.1.1.preimage cq).inter (openPunctured.preimage continuous_fst.fst)
  obtain ⟨m,cm,km,sm,em⟩ := cutoffOn (X := Patch I J N) (O := (Q ⁻¹' Ω) ∩ {z | z.1.1 ∈ punctured I J}) (K := D ∩ (Q ⁻¹' M)) (hd.inter_right (hm.isClosed.preimage cq)) ho
    (by intro z hz; exact ⟨hm' hz.2,hs hz.1.1.1⟩)
  let b := fun z : Patch I J N => m z * ψ z.1.2.2
  have sb : tsupport b ⊆ tsupport m := tsupport_mul_subset_left
  refine ⟨b,⟨cm.mul (hψ.1.comp contDiff_fst.snd.snd),
    km.isCompact.of_isClosed_subset (isClosed_tsupport _) sb,?_⟩,?_⟩
  · intro z hz _
    obtain ⟨hz₁,hz₂⟩ := sm (sb hz)
    exact ⟨hz₁,hz₂,hz₂,fun hc => hj _ hc⟩
  intro p hp' u t ht L hL
  let x := (point I J p u).1
  by_cases hz : a (x,L • u.2) = 0
  · change a (x,L • u.2) * _ = a (x,L • u.2) * _
    rw [hz,zero_mul,zero_mul]
  by_cases hu : ψ u.2 = 0
  · simp [b,hu]
  have ht' := subset_tsupport ψ hu
  have hn : u.2 ≠ 0 := fun he =>
    (notMem_tsupport_iff_eventuallyEq.mpr hψ.2.2) (he ▸ ht')
  have hx : (x,u.2) ∈ M := by
    have hh := hl (x,L • u.2) (subset_tsupport _ hz) (smul_ne_zero hL.ne' hn)
    refine ⟨(_,u.2),⟨hh,ht'⟩,?_⟩
    simp only [F,norm_smul,Real.norm_of_nonneg hL.le,smul_smul]
    rw [mul_inv_rev, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn),
      one_mul, inv_mul_cancel₀ hL.ne',one_smul]
  have hu' : (u.1 : E d) ∈ Y := by
    refine ⟨((x,u.2),p),⟨hx,hp'⟩,?_⟩
    simp [x,point]
  have he := em ((p,u),t) ⟨⟨⟨hp',hu',ht'⟩,ht⟩,hx⟩
  simp [b,he]

/-- The projected covectors need only be nonzero on critical points of a
conic subdomain containing the angular support of the retained amplitude. -/
def RestrictedProjection (J : Submodule ℝ (E d)) (Ω : Set (E d × E N))
    (φ : E d × E N → ℝ) (a : E d × E N → ℂ) :=
  ∃ D ⊆ Ω, IsPhase D φ ∧ angularLocalization D a ∧ projected J D φ

lemma localizedAnnular (hj : RestrictedProjection J Ω φ a)
    {ψ : E N → ℂ} (hψ : annular ψ)
    {P : Set (Coord I J)} (hp : IsCompact P) (hs : P ⊆ punctured I J) :
    ∃ b : Patch I J N → ℂ, Localized I J Ω φ (punctured I J) b ∧
      ∀ p ∈ P, ∀ u : Variables J N, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ L : ℝ, 0 < L →
        a ((point I J p u).1,L • u.2) * b ((p,u),t) =
          a ((point I J p u).1,L • u.2) * ψ u.2 := by
  obtain ⟨D,hd,hδ,ha,hj⟩ := hj
  obtain ⟨b,hb,he⟩ := annularLocalizer hδ ha hj hψ hp hs
  refine ⟨b,⟨hb.1,hb.2.1,?_⟩,he⟩
  intro z hz ht
  obtain ⟨hm,hp',hn,hc⟩ := hb.2.2 z hz ht
  exact ⟨hd hm,hp',hn,fun h => hc ⟨hm,h.2⟩⟩

def partialTransform (φ : E d × E N → ℝ) (a : E d × E N → ℂ) (ψ : E N → ℂ)
    (L : ℝ) (p : Coord I J) :=
  ∫ y : J, Complex.exp (-Complex.I * p.2 y) * slice φ a ψ p.1 L⁻¹ y

open private inputData waveData factor osc wave weight scaledAmp phase readPoint sliceInt smoothInt
  from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization

set_option maxHeartbeats 3000000 in
private lemma annularIdentity (h : IsPhase Ω φ) (hu : Ω ⊆ (U : Set (E d)) ×ˢ Set.univ)
    (ha : phaseSymbol U μ a)
    {b : Patch I J N → ℂ} (hb : Localized I J Ω φ (punctured I J) b)
    (ψ : E N → ℂ) (L : ℝ) (hl : 1 ≤ L) (p : Coord I J)
    (he : ∀ u : Variables J N, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ l : ℝ, 0 < l →
        a ((point I J p u).1,l • u.2) * b ((p,u),t) =
          a ((point I J p u).1,l • u.2) * ψ u.2) :
    partialTransform φ a ψ L p =
      phaseFactor d N * shell I J volume φ a (fun _ => 0) b L 1 p := by
  have hp := zero_lt_one.trans_le hl
  obtain ⟨H,A⟩ := inputData (L := fun _ : Unit => L) (R := fun _ => 1)
    h hu ha openPunctured (contDiffOn_const (c := (0:ℝ))) hb (fun _ => hl) (fun _ => le_rfl)
  obtain ⟨hf,hk⟩ := waveData H A ()
  let t := L / (L+1)
  have ht : t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold t; positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  let F := wave (phase φ (fun _ => 0)) (weight a μ b L) t (L+1)
  have hi : Integrable (fun u : Variables J N => F (p,u)) (volume.prod volume) :=
    sliceInt (volume.prod volume) hf hk p
  rw [factor volume φ a μ _ b L 1 hl,Pi.smul_apply,Complex.real_smul]
  change _ = phaseFactor d N * (_ * ∫ u, F (p,u) ∂(volume.prod volume))
  rw [integral_prod _ hi,← integral_const_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  let z := (p.1 : E d) + (y : E d)
  let G := fun θ : E N => Complex.exp (Complex.I * (φ (z,θ) : ℂ)) * (a (z,θ) * ψ (L⁻¹ • θ))
  have hg : (∫ θ, G θ) = (L ^ N : ℝ) • ∫ u, G (L • u) := by
    simpa [smul_inv_smul₀ hp.ne', E] using
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E N))
        (fun u => G (L • u)) hp.le
  change Complex.exp (-Complex.I * p.2 y) *
    (phaseFactor (finrank ℝ (E d)) N * (∫ θ, G θ)) = _
  rw [hg,show finrank ℝ (E d) = d by simp [E],Complex.real_smul]
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  have eq : a (z,L • u) * b ((p,(y,u)),t) = a (z,L • u) * ψ u :=
    he (y,u) t ht L hp
  change _ = phaseFactor d N * (↑(L ^ (μ + N) : ℝ) *
    (Complex.exp (Complex.I * ↑(L+1) * ↑(t * φ (z,u) - (1-t) * (p.2 y + 0))) *
    (((L ^ (-μ) : ℝ) • a (z,L • u)) * b ((p,(y,u)),t))))
  simp only [G,inv_smul_smul₀ hp.ne',Complex.real_smul,mul_assoc,eq]
  by_cases hn : a (z,L • u) * ψ u = 0
  · simp [hn]
  have hm : ((p,(y,u)),t) ∈ tsupport b := by
    apply subset_tsupport
    exact right_ne_zero_of_mul (eq.symm ▸ hn)
  have ho : (z,u) ∈ Ω := (hb.2.2 _ hm ht).1
  have ez : Complex.I * ↑(L+1) * ↑(t * φ (z,u) - (1-t) * (p.2 y + 0)) =
      -Complex.I * p.2 y + Complex.I * (φ (z,L • u) : ℂ) := by
    rw [h.2.2 (z,u) ho L hp]
    unfold t
    push_cast
    have hn' : (L : ℂ) + 1 ≠ 0 := by exact_mod_cast (show L+1 ≠ 0 by positivity)
    field_simp
    ring
  rw [← mul_assoc Complex.I,ez,Complex.exp_add,Real.rpow_add hp,Real.rpow_natCast,Real.rpow_neg hp.le]
  push_cast
  have hn' : ((L ^ μ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos hp μ).ne'
  field_simp

variable {e : ℕ}

/-- High input shells tend to zero uniformly on a compact set of
punctured output frequencies. -/
theorem annularDecay (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hj : RestrictedProjection J Ω φ a) {ψ : E N → ℂ} (hψ : annular ψ)
    {P : Set (Coord I J)} (hp : IsCompact P) (hs : P ⊆ punctured I J) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ p ∈ P,
      ‖partialTransform φ a ψ L p‖ ≤ C * L⁻¹ := by
  obtain ⟨b,hb,he⟩ := localizedAnnular hj hψ hp hs
  obtain ⟨δ,hd,hh⟩ := (localization I J (volume.prod volume) h.2.1.1 h.1 h.2.2.1.1 openPunctured
    (contDiffOn_const (c := (0:ℝ))) hb).1
  obtain ⟨C,hC,hb'⟩ := hh 0 1
  refine ⟨‖phaseFactor d N‖ * C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1/δ)] with L hl hl'
  intro p hp'
  have ha := hb' L 1 hl le_rfl (.inr (.inl (by rw [mul_comm]; exact (div_le_iff₀ hd).mp hl'))) p
  simp only [jetNorm,norm_iteratedFDeriv_zero,pow_one] at ha
  rw [annularIdentity h.2.1.1 h.1 h.2.2.1.1 hb ψ L hl p (he _ hp'),norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha.trans (mul_le_mul_of_nonneg_left
    (inv_anti₀ (by linarith) (by linarith)) hC)) (norm_nonneg _)

private lemma innerIntegrable (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hn : N ≠ 0) {χ : E N → ℂ} (hc : FrequencyCutoff χ)
    {L : ℝ} (hl : 0 < L) (z : E d) :
    Integrable (fun t => Complex.exp (Complex.I * (φ (z,t) : ℂ)) *
      (a (z,t) * χ (L⁻¹ • t))) := by
  let _ : NeZero N := ⟨hn⟩
  have h0 : ∀ᵐ t : E N, t ≠ 0 := by simp [ae_iff]
  have ht (t : E N) (ht : t ≠ 0) (ha : a (z,t) ≠ 0) : (z,t) ∈ Ω := by
    obtain ⟨K,_,hs,hk⟩ := h.2.2.2.1
    have hm := (h.2.1.1.1.2 _ (hs (hk (z,t) (subset_tsupport _ ha) ht))).2 ‖t‖
      (norm_pos_iff.mpr ht)
    simpa [smul_inv_smul₀ (norm_ne_zero_iff.mpr ht)] using hm
  by_cases hz : z ∈ U
  · have hm : Measurable (Ω.indicator φ) := by
      classical
      exact h.2.1.1.2.1.continuousOn.measurable_piecewise continuous_zero.continuousOn
        h.2.1.1.1.1.measurableSet
    have hw : Measurable (fun t => Complex.exp (Complex.I * ((Ω.indicator φ (z,t) : ℝ) : ℂ))) := by
      fun_prop
    have ha : Continuous (fun t => a (z,t)) :=
      h.2.2.1.1.1.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
        (fun _ => ⟨hz,trivial⟩)
    have hi : Integrable (fun t => a (z,t) * χ (L⁻¹ • t)) := by
      apply (ha.mul (hc.1.continuous.comp (by change Continuous (fun t : E N => L⁻¹ • t); fun_prop))).integrable_of_hasCompactSupport
      exact (hc.2.1.comp_homeomorph (Homeomorph.smulOfNeZero L⁻¹ (inv_ne_zero hl.ne'))).mul_left
    have hw' := hi.mono (hw.aestronglyMeasurable.mul hi.aestronglyMeasurable)
      (Eventually.of_forall fun t => by simp [Complex.norm_exp])
    apply hw'.congr
    filter_upwards [h0] with t ht'
    by_cases hne : a (z,t) = 0
    · simp [hne]
    rw [Pi.mul_apply,Set.indicator_of_mem (ht _ ht' hne)]
  · apply (integrable_zero (E N) ℂ volume).congr
    filter_upwards [h0] with t ht'
    have ha : a (z,t) = 0 := by
      by_contra he
      exact hz (h.1 (ht t ht' he)).1
    simp [ha]

private lemma scaledCut {χ : E N → ℂ} (hc : FrequencyCutoff χ) {r : ℝ} (hr : 0 < r) :
    FrequencyCutoff (fun u => χ (r⁻¹ • u)) := by
  have he : ContDiff ℝ ∞ (fun u : E N => r⁻¹ • u) := by fun_prop
  refine ⟨hc.1.comp he,hc.2.1.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ (by positivity)),?_⟩
  exact (he.continuous.tendsto 0).eventually (show ∀ᶠ t in 𝓝 (r⁻¹ • (0 : E N)), χ t = 1 by
    simpa using hc.2.2)

private lemma annularSub {χ τ : E N → ℂ} (hc : FrequencyCutoff χ) (ht : FrequencyCutoff τ) :
    annular (χ - τ) := by
  refine ⟨hc.1.sub ht.1,hc.2.1.sub ht.2.1,?_⟩
  filter_upwards [hc.2.2,ht.2.2] with u hu hu'
  simp [hu,hu']

private lemma outerIntegrable (h : localizedCleanPhase U Ω φ e Λ μ a) (hne : Λ.Nonempty)
    {χ : E N → ℂ} (hc : FrequencyCutoff χ) {L : ℝ} (hl : 0 < L) (p : Coord I J) :
    Integrable (fun y : J => Complex.exp (-Complex.I * p.2 y) * slice φ a χ p.1 L⁻¹ y) := by
  have hi := (sliceRegularAt (J := J) h hne χ hc p.1 _ (inv_pos.mpr hl)).2
  refine hi.mono ((show Continuous (fun y : J => Complex.exp (-Complex.I * p.2 y)) by
    fun_prop).aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with y
  simp [Complex.norm_exp]

private lemma partialSub (h : localizedCleanPhase U Ω φ e Λ μ a) (hne : Λ.Nonempty)
    {χ τ : E N → ℂ} (hc : FrequencyCutoff χ) (ht : FrequencyCutoff τ)
    {L : ℝ} (hl : 0 < L) (p : Coord I J) :
    partialTransform φ a χ L p - partialTransform φ a τ L p =
    partialTransform φ a (χ - τ) L p := by
  have hn : N ≠ 0 := by
    rw [← h.2.1.2.2.1] at hne
    obtain ⟨u,hu⟩ := Set.image_nonempty.mp hne
    have hz := (h.2.1.1.1.2 _ hu.1).1
    rintro rfl
    exact hz (Subsingleton.elim _ _)
  unfold partialTransform
  rw [← integral_sub (outerIntegrable h hne hc hl p) (outerIntegrable h hne ht hl p)]
  apply integral_congr_ae
  filter_upwards with y
  rw [← mul_sub]
  unfold slice phaseCutoffKernel euclideanVolume
  rw [← mul_sub,← integral_sub (innerIntegrable h hn hc hl _) (innerIntegrable h hn ht hl _)]
  simp only [Pi.sub_apply,mul_sub]

private lemma partialScale (χ : E N → ℂ) (L r : ℝ) (p : Coord I J) :
    partialTransform φ a χ (r*L) p =
      partialTransform φ a (fun u => χ (r⁻¹ • u)) L p := by
  simp only [partialTransform,slice,phaseCutoffKernel,mul_inv,smul_smul]

private lemma cutoffComparison (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hne : Λ.Nonempty) (hj : RestrictedProjection J Ω φ a)
    {P : Set (Coord I J)} (hp : IsCompact P) (hs : P ⊆ punctured I J)
    {χ τ : E N → ℂ} (hc : FrequencyCutoff χ) (ht : FrequencyCutoff τ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ p ∈ P,
      ‖partialTransform φ a χ L p - partialTransform φ a τ L p‖ ≤ C * L⁻¹ := by
  obtain ⟨C,hC,hb⟩ := annularDecay h hj (annularSub hc ht) hp hs
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,eventually_gt_atTop (0:ℝ)] with L hL hl
  intro p hP
  rw [partialSub h hne hc ht hl]
  exact hL p hP

private noncomputable def referenceCut (N : ℕ) := Classical.choose (existsCut N)

def partialLimit (φ : E d × E N → ℝ) (a : E d × E N → ℂ) (p : Coord I J) :=
  limUnder atTop (fun L => partialTransform φ a (referenceCut N) L p)

theorem partialConvergence (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hne : Λ.Nonempty) (hj : RestrictedProjection J Ω φ a)
    {P : Set (Coord I J)} (hp : IsCompact P) (hs : P ⊆ punctured I J)
    {χ : E N → ℂ} (hc : FrequencyCutoff χ) :
    (∀ p ∈ P, Tendsto (fun L => partialTransform φ a χ L p) atTop
      (𝓝 (partialLimit φ a p))) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ p ∈ P,
      ‖partialTransform φ a χ L p - partialLimit φ a p‖ ≤ C * L⁻¹ := by
  have hδ (r : ℝ) (hr : 0 < r) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ p ∈ P,
      ‖partialTransform φ a χ (r*L) p - partialTransform φ a χ L p‖ ≤ C * L⁻¹ := by
    simp_rw [partialScale χ _ r]
    exact cutoffComparison h hne hj hp hs (scaledCut hc hr) hc
  obtain ⟨g,hg,C,hC,hb⟩ := continuousScaleLimit (partialTransform φ a χ) hδ
  obtain ⟨B,_,hd⟩ := cutoffComparison h hne hj hp hs
    (show FrequencyCutoff (referenceCut N) from Classical.choose_spec (existsCut N)) hc
  have eq (p) (hP : p ∈ P) : partialLimit φ a p = g p := by
    have hz : Tendsto (fun L => partialTransform φ a (referenceCut N) L p -
        partialTransform φ a χ L p) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (g := fun L : ℝ => B*L⁻¹) (hd.mono fun _ hL => hL p hP)
        (by simpa using (tendsto_inv_atTop_zero.const_mul B :
          Tendsto (fun L : ℝ => B*L⁻¹) atTop _))
    have H := hz.add (hg p hP)
    simp only [sub_add_cancel,zero_add] at H
    exact H.limUnder_eq
  refine ⟨fun p hP => by rw [eq p hP]; exact hg p hP, C,hC,?_⟩
  filter_upwards [hb] with L hL
  intro p hP
  rw [eq p hP]
  exact hL p hP

def conversion (d k : ℕ) (s : ℝ) : ℂ :=
  ↑((2 * π : ℝ) ^ k) * phaseFactor d k * Complex.exp (Complex.I * s)

lemma conversion_ne_zero (d k : ℕ) (s : ℝ) : conversion d k s ≠ 0 := by
  unfold conversion phaseFactor
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (Complex.ofReal_ne_zero.mpr (by positivity))) (Complex.exp_ne_zero _)

def reducedSymbol (φ : E d × E N → ℝ) (a : E d × E N → ℂ)
    (S : Coord I J → ℝ) (p : Coord I J) : ℂ :=
  partialLimit φ a p / conversion d (finrank ℝ J) (S p)

private lemma partialBound (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hne : Λ.Nonempty) (hj : RestrictedProjection J Ω φ a)
    {χ : E N → ℂ} (hc : FrequencyCutoff χ) (x : I) {K : Set J} (hk : IsCompact K)
    (hs : ∀ v ∈ K, (x,InnerProductSpace.toDual ℝ J v) ∈ punctured I J) :
    ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ K,
      ‖transform (slice (J := J) φ a χ x ε) v‖ ≤ C := by
  let i : J → Coord I J := fun v => (x,InnerProductSpace.toDual ℝ J v)
  have hi : Continuous i := continuous_const.prodMk (InnerProductSpace.toDual ℝ J).continuous
  have him : i '' K ⊆ punctured I J := by
    rintro _ ⟨v,hv,rfl⟩
    exact hs v hv
  obtain ⟨C,hC,hest⟩ := (partialConvergence h hne hj (hk.image hi) him hc).2
  obtain ⟨L,hL,hL'⟩ := (hest.and (eventually_ge_atTop (1:ℝ))).exists
  let A := ∫ y : J, ‖slice φ a χ x L⁻¹ y‖
  have h₀ (v : J) : ‖partialTransform φ a χ L (i v)‖ ≤ A := by
    unfold partialTransform
    refine (norm_integral_le_integral_norm _).trans ?_
    simp [Complex.norm_exp,A,i]
  refine ⟨C + (C + A),?_⟩
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually (hest.and (eventually_ge_atTop (1:ℝ)))]
    with ε he
  intro v hv
  have hv' : i v ∈ i '' K := ⟨v,hv,rfl⟩
  have aux (R : ℝ) (hr : 1 ≤ R)
      (he' : ‖partialTransform φ a χ R (i v) - partialLimit φ a (i v)‖ ≤ C * R⁻¹) :
      ‖partialTransform φ a χ R (i v) - partialLimit φ a (i v)‖ ≤ C :=
    he'.trans (mul_le_of_le_one_right hC (inv_le_one_of_one_le₀ hr))
  have h₁ := aux L hL' (hL _ hv')
  have h₂ := aux ε⁻¹ he.2 (he.1 _ hv')
  have hh : ‖partialTransform φ a χ ε⁻¹ (i v)‖ ≤ C + (C + A) := by
    have h₃ := norm_sub_le (partialTransform φ a χ L (i v))
      (partialTransform φ a χ L (i v) - partialLimit φ a (i v))
    rw [sub_sub_cancel] at h₃
    have h₄ := norm_add_le (partialTransform φ a χ ε⁻¹ (i v) - partialLimit φ a (i v))
      (partialLimit φ a (i v))
    rw [sub_add_cancel] at h₄
    linarith [h₀ v]
  unfold partialTransform at hh
  rw [inv_inv] at hh
  exact hh

theorem projectedInversion (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hne : Λ.Nonempty) (hj : RestrictedProjection J Ω φ a)
    {W : Set (Coord I J)} (hw : W ⊆ punctured I J) (S : Coord I J → ℝ) :
    Inversion φ a W S (reducedSymbol φ a S) := by
  have hr : rays W ⊆ punctured I J := by
    rintro _ ⟨p,hp,r,rp,rfl⟩
    exact smul_ne_zero rp.ne' (show p.2 ≠ 0 from hw hp)
  apply inversionOfTransform (sliceRegular h hne)
  intro χ hc x
  constructor
  · intro v hv
    let p : Coord I J := (x,InnerProductSpace.toDual ℝ J v)
    have h₁ := (partialConvergence h hne hj (isCompact_singleton (x := p))
      (Set.singleton_subset_iff.mpr (hr hv)) hc).1 p rfl
    have h₂ := h₁.comp tendsto_inv_nhdsGT_zero
    change Tendsto _ _ (𝓝 (conversion d (finrank ℝ J) (S p) *
      (partialLimit φ a p / conversion d (finrank ℝ J) (S p))))
    rw [mul_div_cancel₀ _ (conversion_ne_zero _ _ _)]
    simp only [Function.comp_def,partialTransform,inv_inv] at h₂
    exact h₂
  · intro K hk hs
    exact partialBound h hne hj hc x hk (fun v hv => hr (hs v hv))

private lemma compactAround {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {O : Set X} (ho : IsOpen O) {x : X} (hx : x ∈ O) :
    ∃ K : Set X, IsCompact K ∧ K ∈ 𝓝 x ∧ K ⊆ O := by
  let := FiniteDimensional.proper ℝ X
  obtain ⟨K,hK,hs,hsub⟩ := exists_compact_between isCompact_singleton ho
    (Set.singleton_subset_iff.mpr hx)
  exact ⟨K,hK,mem_interior_iff_mem_nhds.mp (hs (Set.mem_singleton x)),hsub⟩

/-- The partial Fourier transform of a compactly supported smooth kernel
is jointly smooth in the untouched base coordinates and the output covector. -/
private lemma smoothPartial {f : E d → ℂ} (hf : ContDiff ℝ ∞ f)
    (hk : HasCompactSupport f) :
    ContDiff ℝ ∞ (fun p : Coord I J => ∫ y : J,
      Complex.exp (-Complex.I * p.2 y) * f ((p.1 : E d) + (y : E d))) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  obtain ⟨K,hK,hp,_⟩ := compactAround (X := Coord I J) isOpen_univ (Set.mem_univ p)
  obtain ⟨b,hb,hb',_,he⟩ := cutoffOn hK isOpen_univ (Set.subset_univ K)
  let F := fun z : Coord I J × J => b z.1 * (Complex.exp (-Complex.I * z.1.2 z.2) *
    f ((z.1.1 : E d) + (z.2 : E d)))
  have hF : ContDiff ℝ ∞ F := by
    have hg := contDiff_fst.snd.clm_apply (𝕜 := ℝ) (n := ∞)
      (contDiff_snd (E := Coord I J) (F := J))
    exact (hb.comp contDiff_fst).mul
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hg)).cexp.mul
        (hf.comp ((I.subtypeL.contDiff.comp contDiff_fst.fst).add
          (J.subtypeL.contDiff.comp contDiff_snd))))
  have hY := (hk.isCompact.prod hb'.isCompact).image
    (show Continuous (fun z : E d × Coord I J => z.1 - (z.2.1 : E d)) by fun_prop)
  have hjiso : Isometry (Subtype.val : J → E d) := fun _ _ => rfl
  have hF' : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hb'.isCompact.prod (hjiso.isClosedEmbedding.isCompact_preimage hY))
    rintro ⟨x,y⟩ hxy
    have hx := subset_tsupport b (left_ne_zero_of_mul hxy)
    have hy := subset_tsupport f (right_ne_zero_of_mul (right_ne_zero_of_mul hxy))
    exact ⟨hx,⟨(_,x),⟨hy,hx⟩,by simp⟩⟩
  apply (smoothInt volume hF hF').contDiffAt.congr_of_eventuallyEq
  filter_upwards [hp] with x hx
  simp [F,he x hx]

private lemma sumZero {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {f : ℕ → X → ℂ} {g : X → ℂ} {p : X}
    (h : HasSum (fun n => iteratedFDeriv ℝ 0 (f n) p) (iteratedFDeriv ℝ 0 g p)) :
    Summable (fun n => f n p) := by
  exact ((continuousMultilinearCurryFin0 ℝ X ℂ).toContinuousLinearEquiv.toContinuousLinearMap.hasSum h).summable

theorem partialSeries (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hne : Λ.Nonempty) (hj : RestrictedProjection J Ω φ a)
    {χ : E N → ℂ} (hc : FrequencyCutoff χ)
    {P : Set (Coord I J)} (hp : IsCompact P) (hs : P ⊆ punctured I J) :
    ∃ b : Patch I J N → ℂ, Localized I J Ω φ (punctured I J) b ∧ ∀ p ∈ P,
      partialLimit φ a p = partialTransform φ a χ 1 p +
        phaseFactor d N * ∑' n : ℕ, shell I J volume φ a (fun _ => 0) b (2^n) 1 p := by
  obtain ⟨b,hb,he⟩ := localizedAnnular hj (delta_annular hc) hp hs
  refine ⟨b,hb,?_⟩
  intro p hP
  let G := fun n : ℕ => partialTransform φ a χ (2^n) p
  let F := fun n : ℕ => shell I J volume φ a (fun _ => 0) b (2^n) 1 p
  have hG : Tendsto G atTop (𝓝 (partialLimit φ a p)) :=
    ((partialConvergence h hne hj hp hs hc).1 p hP).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have eq (n : ℕ) : G (n+1) - G n = phaseFactor d N * F n := by
    unfold G F
    rw [pow_succ',partialScale,partialSub h hne (scaledCut hc (by norm_num : (0:ℝ) < 2))
      hc (by positivity)]
    exact annularIdentity h.2.1.1 h.1 h.2.2.1.1 hb (delta χ) (2^n)
      (one_le_pow₀ (by norm_num)) p (he p hP)
  obtain ⟨_,hh⟩ := (localization I J (volume.prod volume) h.2.1.1 h.1 h.2.2.1.1
    openPunctured (contDiffOn_const (c := (0:ℝ))) hb).2.1 1 le_rfl
  have sm : Summable F := sumZero (X := Coord I J)
    (f := fun n => shell I J (volume.prod volume) φ a (fun _ => 0) b (2^n) 1)
    (hh 0 p)
  have ht := (sm.hasSum.mul_left (phaseFactor d N)).tendsto_sum_nat
  apply tendsto_nhds_unique hG
  apply (ht.const_add (partialTransform φ a χ 1 p)).congr'
  filter_upwards with n
  change _ + (∑ i ∈ Finset.range n, phaseFactor d N * F i) = G n
  simp only [← eq]
  rw [Finset.sum_range_sub G n]
  simp only [G,pow_zero]
  abel

theorem partialSmooth (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hne : Λ.Nonempty) (hj : RestrictedProjection J Ω φ a) :
    ContDiffOn ℝ ∞ (partialLimit φ a) (punctured I J) := by
  obtain ⟨χ,hc⟩ := existsCut N
  obtain ⟨hf,hk⟩ := cutoffKernelRegular h hne χ hc 1 one_pos
  have hbase : ContDiff ℝ ∞ (partialTransform (I := I) (J := J) φ a χ 1) := by
    unfold partialTransform slice
    rw [inv_one]
    exact smoothPartial hf hk
  intro p hp
  obtain ⟨P,hP,hsub,hP'⟩ := compactAround (X := Coord I J) openPunctured hp
  obtain ⟨b,hb,he⟩ := partialSeries h hne hj hc hP hP'
  have ht := (localization I J (volume.prod volume) h.2.1.1 h.1 h.2.2.1.1
    openPunctured (contDiffOn_const (c := (0:ℝ))) hb).2.1 1 le_rfl |>.1
  apply ContDiffAt.contDiffWithinAt
  apply (hbase.add ((contDiff_const (c := phaseFactor d N)).mul ht)).contDiffAt.congr_of_eventuallyEq
  filter_upwards [hsub] with x hx
  exact he x hx

end Cutoff

/-! ## Recovering smooth homogeneous coefficients from estimates on annuli -/

section Homogeneity
open Mixed.Localization

def AnnularBounds (W : Set (Coord I J)) (m : ℝ) (b : Coord I J → ℂ)
    (c : ℕ → Coord I J → ℂ) : Prop :=
  ∀ K ⊆ W, IsCompact K → ∀ l j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ R : ℝ, 1 ≤ R → ∀ p ∈ K,
      jetNorm j (fun x => b (scale x R) -
        ∑ i ∈ Finset.range l, (R ^ (m - i) : ℝ) • c i x) p ≤ C * R ^ (m - l)

variable {W : Set (Coord I J)} {m : ℝ} {b : Coord I J → ℂ}
  {c : ℕ → Coord I J → ℂ}

private def extract (m : ℝ) (b : Coord I J → ℂ) (c : ℕ → Coord I J → ℂ)
    (l : ℕ) (p : Coord I J) (R : ℝ) : ℂ :=
  (R ^ (-(m-l)) : ℝ) • (b (scale p R) -
    ∑ i ∈ Finset.range l, (R ^ (m - i) : ℝ) • c i p)

theorem AnnularBounds.coeff (h : AnnularBounds W m b c)
    {p} (hp : p ∈ W) (l : ℕ) :
    Tendsto (extract m b c l p) atTop (𝓝 (c l p)) := by
  obtain ⟨C,hC,hb⟩ := h {p} (Set.singleton_subset_iff.mpr hp) isCompact_singleton (l+1) 0
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun R : ℝ => C * R⁻¹) ?_
    (by simpa using (tendsto_inv_atTop_zero.const_mul C :
      Tendsto (fun R : ℝ => C * R⁻¹) atTop _))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
  have hr := zero_lt_one.trans_le hR
  have he := hb R hR p rfl
  simp only [jetNorm,norm_iteratedFDeriv_zero,Finset.sum_range_succ,← sub_sub] at he
  let z := b (scale p R) - ∑ i ∈ Finset.range l, (R ^ (m - i) : ℝ) • c i p
  have eq : extract m b c l p R - c l p =
      (R ^ (-(m-l)) : ℝ) • (z - (R ^ (m-l) : ℝ) • c l p) := by
    rw [smul_sub,smul_smul,← Real.rpow_add hr,neg_add_cancel,Real.rpow_zero,one_smul]
    rfl
  rw [eq,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  apply (mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hr.le _)).trans
  rw [mul_left_comm,← Real.rpow_add hr,Nat.cast_succ,show -(m-l)+(m-(l+1:ℝ)) = -1 by ring,
    Real.rpow_neg_one]

theorem AnnularBounds.hom (h : AnnularBounds W m b c)
    {p} (hp : p ∈ W) {r : ℝ} (hr : 0 < r) (hrp : scale p r ∈ W) (l : ℕ) :
    c l (scale p r) = (r ^ (m-l) : ℝ) • c l p := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    have ht := (h.coeff hp l).comp (tendsto_id.atTop_mul_const hr)
    apply tendsto_nhds_unique (h.coeff hrp l)
    apply (ht.const_smul (r ^ (m-l) : ℝ)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    change _ • extract m b c l p (R*r) = extract m b c l (scale p r) R
    have eq : scale (scale p r) R = scale p (R*r) := by simp [scale,smul_smul]
    have es : (∑ i ∈ Finset.range l, (R ^ (m - i) : ℝ) • c i (scale p r)) =
        ∑ i ∈ Finset.range l, ((R*r) ^ (m - i) : ℝ) • c i p := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ih i (Finset.mem_range.mp hi),smul_smul,Real.mul_rpow hR.le hr.le]
    unfold extract
    rw [eq,es,smul_smul,Real.mul_rpow hR.le hr.le,mul_left_comm,
      ← Real.rpow_add hr,add_neg_cancel,Real.rpow_zero,mul_one]

private lemma extendCoeff (h : AnnularBounds W m b c) (hw : IsOpen W)
    (j : ℕ) (hc : ContDiffOn ℝ ∞ (c j) W) :
    ∃ H : Coord I J → ℂ, Set.EqOn H (c j) W ∧ ContDiffOn ℝ ∞ H (rays W) ∧
      ∀ x ∈ rays W, ∀ r : ℝ, 0 < r → H (scale x r) = (r ^ (m-j) : ℝ) • H x := by
  classical
  have aux (x : Coord I J) : ∃ a : ℂ, ∀ p ∈ W, ∀ r : ℝ, 0 < r →
      x = scale p r → a = (r ^ (m-j) : ℝ) • c j p := by
    by_cases hx : x ∈ rays W
    · obtain ⟨q,hq,s,hs,rfl⟩ := hx
      refine ⟨(s ^ (m-j) : ℝ) • c j q,?_⟩
      intro p hp r hr he
      have eq : scale p (s⁻¹ * r) = q := by
        simpa [scale,smul_smul,hs.ne'] using
          (congrArg (fun y => scale y s⁻¹) he).symm
      have he' := h.hom hp (r := s⁻¹*r) (by positivity) (eq.symm ▸ hq) j
      rw [eq] at he'
      rw [he',smul_smul,← Real.mul_rpow hs.le (by positivity),mul_inv_cancel_left₀ hs.ne']
    · exact ⟨0,fun p hp r hr he => (hx ⟨p,hp,r,hr,he⟩).elim⟩
  choose H hH using aux
  refine ⟨H,fun p hp => by simpa using hH p p hp 1 one_pos (by simp [scale]),?_,?_⟩
  · rintro _ ⟨p,hp,r,hr,rfl⟩
    let L : Coord I J → Coord I J := fun y => scale y r⁻¹
    have hl : ContDiff ℝ ∞ L := by unfold L scale; fun_prop
    have hm : L (scale p r) ∈ W := by simpa [L,scale,smul_smul,hr.ne']
    have hh : ContDiffAt ℝ ∞ (fun y => (r ^ (m-j) : ℝ) • c j (L y)) (scale p r) :=
      ((hc.contDiffAt (hw.mem_nhds hm)).comp _ hl.contDiffAt).const_smul _
    apply ContDiffAt.contDiffWithinAt
    apply hh.congr_of_eventuallyEq
    filter_upwards [hl.continuous.continuousAt (hw.mem_nhds hm)] with y hy
    exact hH y (L y) hy r hr (by simp [L,scale,smul_smul,hr.ne'])
  · rintro _ ⟨p,hp,s,hs,rfl⟩ r hr
    rw [hH _ p hp s hs rfl,smul_smul,← Real.mul_rpow hr.le hs.le]
    exact hH _ p hp _ (mul_pos hr hs) (by simp [scale,smul_smul])

/-- Once uniform estimates have been proved on an open annular patch,
the same coefficients give a classical expansion on its whole cone. -/
theorem AnnularBounds.expand (h : AnnularBounds W m b c) (hw : IsOpen W)
    (hb : ContDiffOn ℝ ∞ b (rays W)) (hc : ∀ j, ContDiffOn ℝ ∞ (c j) W) :
    ∃ H, Expansion W m b H ∧ ∀ j, Set.EqOn (H j) (c j) W := by
  choose H he hh using fun j => extendCoeff h hw j (hc j)
  refine ⟨H,⟨hb,hh,?_⟩,he⟩
  intro K hs hk l j
  obtain ⟨C,hC,hb'⟩ := h K hs hk l j
  refine ⟨C,hC,?_⟩
  intro R hR p hp
  have eq : (fun x => b (scale x R) - ∑ i ∈ Finset.range l, (R ^ (m-i) : ℝ) • H i x)
      =ᶠ[𝓝 p] (fun x => b (scale x R) - ∑ i ∈ Finset.range l, (R ^ (m-i) : ℝ) • c i x) := by
    filter_upwards [hw.eventually_mem (hs hp)] with x hx
    simp only [fun i => he i hx]
  unfold jetNorm
  rw [(eq.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds]
  exact hb' R hR p hp

theorem reducedSmooth {e : ℕ} (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hne : Λ.Nonempty) (hj : RestrictedProjection J Ω φ a) (hw : W ⊆ punctured I J)
    {S : Coord I J → ℝ} (hs : ContDiffOn ℝ ∞ S (rays W)) :
    ContDiffOn ℝ ∞ (reducedSymbol φ a S) (rays W) := by
  have hr : rays W ⊆ punctured I J := by
    rintro _ ⟨p,hp,r,rp,rfl⟩
    exact smul_ne_zero rp.ne' (show p.2 ≠ 0 from hw hp)
  have hconv : ContDiffOn ℝ ∞ (fun p => conversion d (finrank ℝ J) (S p)) (rays W) :=
    contDiffOn_const.mul (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hs)).cexp
  unfold reducedSymbol
  simp only [div_eq_mul_inv]
  exact ((partialSmooth h hne hj).mono hr).mul (hconv.inv (fun _ _ => conversion_ne_zero _ _ _))

/-- Assembly on a projected patch from annular estimates. The coefficient
functions are smooth on W. Their homogeneity follows from uniqueness. -/
theorem projectedExpansion {e : ℕ} (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hne : Λ.Nonempty) (hj : RestrictedProjection J Ω φ a) (hw : W ⊆ punctured I J) (ho : IsOpen W)
    {S : Coord I J → ℝ} (hs : ContDiffOn ℝ ∞ S (rays W))
    (hc : ∀ j, ContDiffOn ℝ ∞ (c j) W)
    (he : AnnularBounds W m (reducedSymbol φ a S) c) :
    ∃ H, Expansion W m (reducedSymbol φ a S) H ∧
      Inversion φ a W S (reducedSymbol φ a S) ∧ ∀ j, Set.EqOn (H j) (c j) W := by
  obtain ⟨H,hH,hH'⟩ := he.expand ho (reducedSmooth h hne hj hw hs) hc
  exact ⟨H,hH,projectedInversion h hne hj hw S,hH'⟩

open private affineJet from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization

private lemma compactJetBound {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : Set X} (ho : IsOpen V) {K : Set X} (hk : IsCompact K) (hs : K ⊆ V)
    {f : ℝ × X → ℂ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0 ×ˢ V))
    (j : ℕ) (m : ℝ) (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R ∈ Set.Icc (1:ℝ) A, ∀ x ∈ K,
      jetNorm j (fun y => f (R,y)) x ≤ C * R ^ m := by
  let L := ContinuousLinearMap.inr ℝ ℝ X
  have hu := (isOpen_Ioi (a := (0:ℝ))).prod ho
  have hm : Set.Icc (1:ℝ) A ×ˢ K ⊆ Set.Ioi (0:ℝ) ×ˢ V :=
    fun _ h => ⟨zero_lt_one.trans_le h.1.1,hs h.2⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod hk).exists_bound_of_continuousOn
    (f := fun z => ‖iteratedFDeriv ℝ j f z‖ * ‖L‖^j / z.1 ^ m) (by
      intro z hz
      have ha := ((hf.contDiffAt (hu.mem_nhds (hm hz))).iteratedFDeriv_right
        (m := ∞) (i := j) (by simp)).continuousAt
      have hp : 0 < z.1 := (hm hz).1
      exact ((ha.norm.mul continuousAt_const).div
        (Real.continuousAt_rpow_const _ m (.inl hp.ne') |>.comp continuousAt_fst)
        (Real.rpow_pos_of_pos hp m).ne').continuousWithinAt)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro R hR x hx
  have hh := affineJet L (R,0) hu hf (x := x) (by
    simpa [L] using hm (show (R,x) ∈ Set.Icc (1:ℝ) A ×ˢ K from ⟨hR,hx⟩)) j
  simp [L] at hh
  refine hh.trans ((div_le_iff₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hR.1) m)).mp ?_)
  exact (le_abs_self _).trans ((hC (R,x) ⟨hR,hx⟩).trans (le_max_left _ _))

private lemma smoothScale {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ContDiff ℝ ∞ (fun z : ℝ × (X × Y) => (z.2.1,z.1 • z.2.2)) :=
  contDiff_snd.fst.prodMk (contDiff_fst.smul contDiff_snd.snd)

/-- It suffices to estimate the high frequency tail. The remaining
bounded interval of radii is controlled using joint smoothness. -/
theorem annularBoundsOfEventually (hw : IsOpen W)
    (hb : ContDiffOn ℝ ∞ b (rays W)) (hc : ∀ j, ContDiffOn ℝ ∞ (c j) W)
    (he : ∀ K ⊆ W, IsCompact K → ∀ l j : ℕ, ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ p ∈ K,
      jetNorm j (fun x => b (scale x R) -
        ∑ i ∈ Finset.range l, (R ^ (m - i) : ℝ) • c i x) p ≤ C * R ^ (m - l)) :
    AnnularBounds W m b c := by
  intro K hs hk l j
  obtain ⟨C,hh⟩ := he K hs hk l j
  obtain ⟨A,hA⟩ := eventually_atTop.1 hh
  let f := fun z : ℝ × Coord I J => b (scale z.2 z.1) -
    ∑ i ∈ Finset.range l, (z.1 ^ (m-i) : ℝ) • c i z.2
  have hf : ContDiffOn ℝ ∞ f (Set.Ioi 0 ×ˢ W) := by
    have hL : ContDiff ℝ ∞ (fun z : ℝ × Coord I J => scale z.2 z.1) := by
      exact smoothScale (X := I) (Y := J →L[ℝ] ℝ)
    refine (hb.comp hL.contDiffOn (fun z hz => ⟨z.2,hz.2,z.1,hz.1,rfl⟩)).sub ?_
    apply ContDiffOn.sum
    intro i _
    exact (contDiffOn_fst.rpow_const_of_ne (fun _ hz => ne_of_gt hz.1)).smul
      ((hc i).comp contDiffOn_snd (fun _ hz => hz.2))
  obtain ⟨B,hB,hb'⟩ := compactJetBound hw hk hs hf j (m-l) A
  refine ⟨max B C,hB.trans (le_max_left _ _),?_⟩
  intro R hr p hp
  have hn := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hr) (m-l)).le
  rcases le_total R A with h | h
  · exact (hb' R ⟨hr,h⟩ p hp).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hn)
  · exact (hA R h p hp).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn)

end Homogeneity

/-! ## Finite partitions and compactness of the leading support -/

section Partition
open scoped Manifold

/-- A finite family of smooth chart cutoffs summing to one on a whole
neighborhood of the compact stationary locus. The leftover amplitude
then has support disjoint from that locus. -/
theorem finiteChartPartition {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {K : Set X} (hk : IsCompact K)
    (V : K → Set X) (hv : ∀ x : K, V x ∈ 𝓝 (x : X)) :
    ∃ l : ℕ, ∃ (q : Fin l → K) (ρ : Fin l → X → ℝ),
      (∀ i, ContDiff ℝ ∞ (ρ i) ∧ HasCompactSupport (ρ i) ∧ tsupport (ρ i) ⊆ V (q i) ∧
        ∀ x, 0 ≤ ρ i x) ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∑ i, ρ i y = 1 := by
  classical
  let := FiniteDimensional.proper ℝ X
  choose C hc hm hs using fun x : K => compactAround isOpen_interior
    (mem_interior_iff_mem_nhds.mpr (hv x))
  obtain ⟨t,ht⟩ := hk.elim_nhds_subcover' (fun x hx => interior (C ⟨x,hx⟩))
    (fun x hx => isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr (hm ⟨x,hx⟩)))
  let q : Fin (Fintype.card t) → K := fun i => ((Fintype.equivFin t).symm i).val
  let U := fun i => interior (C (q i))
  have ho : IsOpen (⋃ i, U i) := isOpen_iUnion fun i => isOpen_interior
  have hsub : K ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨z,hz,hxz⟩ := Set.mem_iUnion₂.mp (ht hx)
    refine Set.mem_iUnion.mpr ⟨Fintype.equivFin t ⟨z,hz⟩,?_⟩
    simpa [U,q] using hxz
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between hk ho hsub
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,X)
    hL.isClosed U (fun _ => isOpen_interior) hLU
  refine ⟨_,q,fun i => ρ i,?_,?_⟩
  · intro i
    have h : tsupport (ρ i) ⊆ C (q i) := (hρ i).trans interior_subset
    exact ⟨contMDiff_iff_contDiff.mp (ρ i).contMDiff,
      (hc _).of_isClosed_subset (isClosed_tsupport _) h,
      h.trans ((hs _).trans interior_subset),ρ.nonneg i⟩
  · intro x hx
    filter_upwards [mem_interior_iff_mem_nhds.mp (hKL hx)] with y hy
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hy

end Partition

section LeadingSupport

open private baseEq scaleDiff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry

private lemma criticalScale (h : IsPhase Ω φ) {q} (hq : q ∈ criticalSet Ω φ)
    {r : ℝ} (hr : 0 < r) :
    (q.1,r • q.2) ∈ criticalSet Ω φ ∧
      (phaseLift φ (q.1,r • q.2)).2 = r • (phaseLift φ q).2 := by
  have hm := (h.1.2 q hq.1).2 r hr
  refine ⟨⟨hm,?_⟩,?_⟩
  · intro j
    let v : E d × E N := (0,EuclideanSpace.single j 1)
    have hv : (v.1,r • v.2) = r • v := by simp [v]
    have he := scaleDiff h hq.1 hr v
    rw [hv,map_smul,show fderiv ℝ φ q v = 0 from hq.2 j, mul_zero] at he
    exact (smul_eq_zero.mp he).resolve_left hr.ne'
  · rw [baseEq h hm,baseEq h hq.1]
    ext z
    change fderiv ℝ φ (q.1,r • q.2) (z,0) = r * fderiv ℝ φ q (z,0)
    simpa only [smul_zero] using scaleDiff h hq.1 hr (z,0)

private lemma topDirection {K : Set (E d × E N)} (hk : IsCompact K)
    (hl : ∀ q ∈ tsupport a, q.2 ≠ 0 → (q.1, ‖q.2‖⁻¹ • q.2) ∈ K)
    {a₀} (ht : TopTerm U μ a a₀) {q : E d × E N}
    (hu : q.1 ∈ U) (hn : q.2 ≠ 0) (hq : q ∈ tsupport a₀) :
    (q.1, ‖q.2‖⁻¹ • q.2) ∈ K := by
  let f : E d × E N → E d × E N := fun z => (z.1,‖z.2‖⁻¹ • z.2)
  have hf : ContinuousAt f q :=
    continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul continuousAt_snd)
  by_contra hx
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hq
  filter_upwards [hf.eventually (hk.isClosed.isOpen_compl.eventually_mem hx),
    continuousAt_fst.eventually (U.isOpen.eventually_mem hu),
    continuousAt_snd.eventually (isClosed_singleton.isOpen_compl.eventually_mem hn)] with z hz hzu hzn
  change a₀ z = 0
  apply tendsto_nhds_unique (ht z.1 hzu z.2 hzn)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  have he : a (z.1,R • z.2) = 0 := by
    by_contra ha
    have hm := hl _ (subset_tsupport _ ha) (smul_ne_zero hR.ne' hzn)
    apply hz
    simpa [f,norm_smul,Real.norm_of_nonneg hR.le,mul_inv_rev,smul_smul,mul_assoc,hR.ne'] using hm
  rw [he,smul_zero]

private lemma compactRestriction {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} (hk : IsCompact K) {f : X → Y} (hf : ContinuousOn f K)
    {L : Set Y} (hl : IsClosed L) : IsCompact (K ∩ f ⁻¹' L) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hi := (hl.preimage (continuousOn_iff_continuous_domRestrict.mp hf)).isCompact.image
    continuous_subtype_val
  convert hi using 1
  ext x
  constructor
  · exact fun h => ⟨⟨x,h.1⟩,h.2,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z.property,hz⟩

/-- The normalized input is supported in a compact set of critical
directions. The radial scale over a compact cotangent patch is the
quotient of two nonzero covector norms. This yields joint compactness,
including for a top coefficient specified only by a scaling limit. -/
theorem compactLeadingLocus {e : ℕ} (h : localizedCleanPhase U Ω φ e Λ μ a)
    {a₀ : E d × E N → ℂ} (ht : TopTerm U μ a a₀)
    {L : Set (Cot (E d))} (hl : IsCompact L) (hs : L ⊆ Λ) :
    IsCompact ((criticalSet Ω φ ∩ phaseLift φ ⁻¹' L) ∩ tsupport a₀) := by
  obtain ⟨K,hk,hsub,ha⟩ := h.2.2.2.1
  have hp := h.2.1.1
  have nz (u) (hu : u ∈ criticalSet Ω φ) : (phaseLift φ u).2 ≠ 0 :=
    (h.2.1.2.2.2.1 _ (h.2.1.2.2.1 ▸ Set.mem_image_of_mem _ hu)).1
  have hc : IsCompact (K ∩ criticalSet Ω φ) := by
    let F := fun u j => phasePartial φ j u
    have hf : ContinuousOn F K := fun u hu =>
      (liftDiff hp (hsub hu)).2.continuousAt.continuousWithinAt
    have he : K ∩ criticalSet Ω φ = K ∩ F ⁻¹' {0} := by
      ext u
      exact ⟨fun hu => ⟨hu.1,funext hu.2.2⟩,
        fun hu => ⟨hu.1,hsub hu.1,fun j => congrFun (show F u = 0 from hu.2) j⟩⟩
    rw [he]
    exact compactRestriction hk hf isClosed_singleton
  let R := fun z : Cot (E d) × (E d × E N) => ‖z.1.2‖ / ‖(phaseLift φ z.2).2‖
  let F := fun z : Cot (E d) × (E d × E N) => (z.2.1,R z • z.2.2)
  let T := L ×ˢ (K ∩ criticalSet Ω φ)
  have hr : ContinuousOn R T := by
    intro z hz
    have H := (liftDiff hp hz.2.2.1).1.continuousAt
    exact (continuousAt_fst.snd.norm.div (H.comp continuousAt_snd).snd.norm
      (norm_ne_zero_iff.mpr (nz _ hz.2.2))).continuousWithinAt
  have hf : ContinuousOn F T :=
    continuousOn_snd.fst.prodMk (hr.smul continuousOn_snd.snd)
  have hm : IsCompact (F '' T) := (hl.prod hc).image_of_continuousOn hf
  have hcrit : F '' T ⊆ criticalSet Ω φ := by
    rintro _ ⟨z,hz,rfl⟩
    have h₁ := norm_pos_iff.mpr (h.2.1.2.2.2.1 _ (hs hz.1)).1
    have h₂ := norm_pos_iff.mpr (nz _ hz.2.2)
    exact (criticalScale hp hz.2.2 (div_pos h₁ h₂)).1
  have he : ((criticalSet Ω φ ∩ phaseLift φ ⁻¹' L) ∩ tsupport a₀) =
      ((F '' T ∩ phaseLift φ ⁻¹' L) ∩ tsupport a₀) := by
    ext u
    refine ⟨fun hu => ⟨⟨?_,hu.1.2⟩,hu.2⟩,
      fun hu => ⟨⟨hcrit hu.1.1,hu.1.2⟩,hu.2⟩⟩
    have hn := (hp.1.2 u hu.1.1.1).1
    have hr' := inv_pos.mpr (norm_pos_iff.mpr hn)
    have hu' := topDirection hk ha ht (h.1 hu.1.1.1).1 hn hu.2
    obtain ⟨hd,he⟩ := criticalScale hp hu.1.1 hr'
    refine ⟨(phaseLift φ u,(u.1,‖u.2‖⁻¹ • u.2)),⟨hu.1.2,hu',hd⟩,?_⟩
    have hx := norm_ne_zero_iff.mpr (nz _ hu.1.1)
    simp only [F,R,he,norm_smul,Real.norm_of_nonneg hr'.le,smul_smul]
    rw [show ‖(phaseLift φ u).2‖ / (‖u.2‖⁻¹ * ‖(phaseLift φ u).2‖) * ‖u.2‖⁻¹ = 1 by
      have := norm_ne_zero_iff.mpr hn
      field_simp,one_smul]
  rw [he]
  exact (compactRestriction hm (f := phaseLift φ) (fun u hu =>
    (liftDiff hp (hcrit hu).1).1.continuousAt.continuousWithinAt) hl.isClosed).inter_right
    (isClosed_tsupport _)

/-- Pass to the actual mixed variables of integration. The support
condition uses only the leading coefficient on the open phase domain. -/
def leadingSet (Ω : Set (E d × E N)) (φ : E d × E N → ℝ) (a₀ : E d × E N → ℂ)
    (g : Coord I J → Cot (E d)) (P : Set (Coord I J)) :=
  {z : Coord I J × (J × E N) | z.1 ∈ P ∧ Normal.point z.1 z.2 ∈
    stationaryFiber Ω φ (g z.1) ∩ tsupport a₀}

theorem compactLeadingSet {e : ℕ} (h : localizedCleanPhase U Ω φ e Λ μ a)
    {a₀ : E d × E N → ℂ} (ht : TopTerm U μ a a₀)
    {P : Set (Coord I J)} (hp : IsCompact P) {g : Coord I J → Cot (E d)}
    (hg : ContinuousOn g P) (hs : Set.MapsTo g P Λ) :
    IsCompact (leadingSet Ω φ a₀ g P) := by
  let K := ((criticalSet Ω φ ∩ phaseLift φ ⁻¹' (g '' P)) ∩ tsupport a₀)
  have hk : IsCompact K := compactLeadingLocus h ht (hp.image_of_continuousOn hg)
    (Set.image_subset_iff.mpr hs)
  let Y := (fun z : Coord I J × (E d × E N) => (z.2.1 - (z.1.1 : E d), z.2.2)) '' (P ×ˢ K)
  have hy : IsCompact Y := (hp.prod hk).image (by fun_prop)
  let i := fun u : J × E N => ((u.1 : E d),u.2)
  have hi : Isometry i := fun _ _ => rfl
  let T := P ×ˢ (i ⁻¹' Y)
  have ht' : IsCompact T := hp.prod (hi.isClosedEmbedding.isCompact_preimage hy)
  let Q := fun z : Coord I J × (J × E N) => Normal.point z.1 z.2
  have hQ : Continuous Q := by unfold Q Normal.point; fun_prop
  have hu := ht'.inter_right (hk.isClosed.preimage hQ)
  let F := fun z : Coord I J × (J × E N) => phaseLift φ (Q z) - g z.1
  have hf : ContinuousOn F (T ∩ Q ⁻¹' K) := by
    apply ContinuousOn.sub
    · exact fun z hz => ((liftDiff h.2.1.1 (show Q z ∈ K from hz.2).1.1.1).1.continuousAt.comp
        hQ.continuousAt).continuousWithinAt
    · exact hg.comp continuousOn_fst (fun _ hz => hz.1.1)
  have he : leadingSet Ω φ a₀ g P = (T ∩ Q ⁻¹' K) ∩ F ⁻¹' {0} := by
    ext z
    constructor
    · rintro ⟨hz,⟨hc,he⟩,hs'⟩
      have eq : phaseLift φ (Q z) = g z.1 := he
      have hm : Q z ∈ K := ⟨⟨hc,⟨z.1,hz,eq.symm⟩⟩,hs'⟩
      refine ⟨⟨⟨hz,?_⟩,hm⟩,sub_eq_zero.mpr eq⟩
      exact ⟨(z.1,Q z),⟨hz,hm⟩,by simp [Q,Normal.point,i]⟩
    · rintro ⟨⟨hz,hm⟩,he⟩
      have hh : Q z ∈ K := hm
      exact ⟨hz.1,⟨hh.1.1,sub_eq_zero.mp (show F z = 0 from he)⟩,hh.2⟩
  rw [he]
  exact compactRestriction hu hf isClosed_singleton

end LeadingSupport

namespace Piece

variable {e n : ℕ} (P : Piece J N e n) (ρ : Coord I J × (J × E N) → ℝ)
    (p : Coord I J)

/-- Restrict a joint partition to the stationary graph at parameter p. -/
def restrictWeight : Piece J N e n := { P with weight := fun t => ρ (p,P.center t) }

theorem restrictValid {q : Cot (E d)} (hv : P.Valid Ω φ p q)
    (hc : ContDiff ℝ ∞ ρ) (hk : HasCompactSupport ρ) (hn : ∀ z, 0 ≤ ρ z)
    (hs : ∀ y, (p,y) ∈ tsupport ρ → (P.T.symm y).1 ∈ P.U) :
    (P.restrictWeight ρ p).Valid Ω φ p q := by
  obtain ⟨hd,hm,ho,hf,_,_,_,_,he⟩ := hv
  let K := {y : J × E N | (p,y) ∈ tsupport ρ}
  have hk' : IsCompact K := by
    have hclosed : IsClosed K := (isClosed_tsupport ρ).preimage
      (continuous_const.prodMk continuous_id : Continuous (fun y : J × E N => (p,y)))
    exact (hk.isCompact.image continuous_snd).of_isClosed_subset hclosed
      (fun y hy => ⟨(p,y),hy,rfl⟩)
  let T := (fun y => (P.T.symm y).1) '' K
  have ht : IsCompact T := hk'.image (continuous_fst.comp P.T.symm.continuous)
  have htu : T ⊆ P.U := Set.image_subset_iff.mpr hs
  let w := fun t => ρ (p,P.center t)
  have hw : tsupport w ⊆ T := by
    apply closure_minimal _ ht.isClosed
    intro t ht'
    exact ⟨P.center t,subset_tsupport ρ ht',by simp [center]⟩
  refine ⟨hd,hm,ho,hf,?_,ht.of_isClosed_subset (isClosed_tsupport w) hw,
    hw.trans htu,fun _ => hn _,he⟩
  change ContDiff ℝ ∞ w
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases h : t ∈ tsupport w
  · have hd' := hf.contDiffAt (ho.mem_nhds (htu (hw h)))
    have hcenter : ContDiffAt ℝ ∞ P.center t :=
      P.T.contDiff.contDiffAt.comp t (contDiffAt_id.prodMk hd')
    exact hc.contDiffAt.comp t (contDiffAt_const.prodMk hcenter)
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp h)

theorem restrictShare (y : J × E N)
    (hg : (p,y) ∈ tsupport ρ → P.center (P.T.symm y).1 = y) :
    (P.restrictWeight ρ p).share y = ρ (p,y) := by
  classical
  change (if P.center (P.T.symm y).1 = y then ρ (p,P.center (P.T.symm y).1) else 0) = _
  split_ifs with h
  · rw [h]
  · exact (image_eq_zero_of_notMem_tsupport (mt hg h)).symm

end Piece

/-- Use graph charts on the compact stationary set. The neighborhoods
must be small enough for the graph description wherever the corresponding
partition function can be nonzero. -/
theorem leadingPartition {e : ℕ} (h : localizedCleanPhase U Ω φ e Λ μ a)
    {a₀ : E d × E N → ℂ} (ht : TopTerm U μ a a₀)
    {P : Set (Coord I J)} (hp : IsCompact P) {g : Coord I J → Cot (E d)}
    (hg : ContinuousOn g P) (hs : Set.MapsTo g P Λ)
    (A : leadingSet Ω φ a₀ g P → Coord I J → Piece J N e (N + finrank ℝ J - e))
    (V : leadingSet Ω φ a₀ g P → Set (Coord I J × (J × E N)))
    (hv : ∀ z, V z ∈ 𝓝 z.val)
    (ha : ∀ z, ∀ p ∈ P, (A z p).Valid Ω φ p (g p))
    (hu : ∀ z, ∀ p ∈ P, ∀ y, (p,y) ∈ V z → ((A z p).T.symm y).1 ∈ (A z p).U)
    (hc : ∀ z, ∀ p ∈ P, ∀ y, (p,y) ∈ V z → (p,y) ∈ leadingSet Ω φ a₀ g P →
      (A z p).center ((A z p).T.symm y).1 = y) :
    ∃ l : ℕ, ∃ (q : Fin l → leadingSet Ω φ a₀ g P)
        (ρ : Fin l → Coord I J × (J × E N) → ℝ),
      (∀ i, ContDiff ℝ ∞ (ρ i) ∧ HasCompactSupport (ρ i) ∧ tsupport (ρ i) ⊆ V (q i) ∧
        ∀ x, 0 ≤ ρ i x) ∧
      (∀ z ∈ leadingSet Ω φ a₀ g P, ∀ᶠ w in 𝓝 z, ∑ i, ρ i w = 1) ∧
      ∀ p ∈ P, Leading Ω φ e a₀ p (g p)
        (↑((2 * π : ℝ) ^ (-(e : ℝ) / 2)) *
          ∑ i, ((A (q i) p).restrictWeight (ρ i) p).contribution φ a₀ p) := by
  obtain ⟨l,q,ρ,hρ,hsum⟩ := finiteChartPartition (compactLeadingSet h ht hp hg hs) V hv
  refine ⟨l,q,ρ,hρ,hsum,?_⟩
  intro p hp'
  refine ⟨l,fun i => (A (q i) p).restrictWeight (ρ i) p,?_,?_,rfl⟩
  · intro i
    obtain ⟨hd,hk,hs',hn⟩ := hρ i
    exact Piece.restrictValid _ _ _ (ha _ _ hp') hd hk hn (fun y hy => hu _ _ hp' y (hs' hy))
  · intro y hy
    have hm : (p,y) ∈ leadingSet Ω φ a₀ g P := ⟨hp',hy⟩
    refine Eq.trans (Finset.sum_congr rfl ?_) (hsum (p,y) hm).self_of_nhds
    intro i _
    exact Piece.restrictShare _ _ _ _ fun h' => hc _ p hp' y ((hρ i).2.2.1 h') hm

/-! ## Linear splitting and uniqueness of the normal critical point -/

section Graph
open JointExpansions.AN19.Normal AN15 Measure
variable {e n : ℕ}

theorem volumeFactor (T : (E e × E n) ≃L[ℝ] (J × E N)) :
    ∃ D : ℝ, 0 < D ∧ Measure.map T volume = ENNReal.ofReal D⁻¹ • volume := by
  let μ := Measure.map T (volume.prod volume)
  let ν : Measure (J × E N) := (volume.prod volume)
  have : IsAddHaarMeasure μ := T.isAddHaarMeasure_map (volume.prod volume)
  let c := addHaarScalarFactor μ ν
  have hc : 0 < c := addHaarScalarFactor_pos_of_isAddHaarMeasure μ ν
  refine ⟨(c : ℝ)⁻¹, inv_pos.mpr (by exact_mod_cast hc),?_⟩
  rw [inv_inv,ENNReal.ofReal_coe_nnreal]
  exact isAddLeftInvariant_eq_smul μ ν

private theorem diagCritical {s z : Rn n} (hs : ∀ i, s i = -1 ∨ s i = 1)
    (hz : fderiv ℝ (fun x => QuadraticMap.weightedSumSquares ℝ s x) z = 0) : z = 0 := by
  let l := fun i : Fin n => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (((l i).hasFDerivAt (x := z)).mul (l i).hasFDerivAt).const_smul (s i)
  simp only [QuadraticMap.weightedSumSquares_apply] at hz
  rw [show fderiv ℝ (fun x : Rn n => ∑ i, s i • (x i * x i)) z = _ from h.fderiv] at hz
  funext i
  have e := DFunLike.congr_fun hz (Pi.single i 1)
  simp [l,Pi.single_apply, Finset.sum_add_distrib] at e
  exact e.resolve_left (by rcases hs i with h | h <;> simp [h])

theorem normalUnique {P W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {f : P → W → ℝ} {p : P} (h : Normal.Reduction f p) :
    ∀ᶠ z in 𝓝 (p,(0 : W)), HasFDerivAt (f z.1) (0 : W →L[ℝ] ℝ) z.2 → z.2 = 0 := by
  obtain ⟨s,Y,X,hs,_,hc,hy,hx⟩ := h
  let F := fun z : P × W => (z.1,Y z)
  have ht : Tendsto F (𝓝 (p,0)) (𝓝 (p,0)) := by
    have t := (continuousAt_fst.prodMk hy.self_of_nhds.1.continuousAt).tendsto
    rw [hc.self_of_nhds.1] at t
    exact t
  have t0 : Tendsto (fun x : P × W => (x.1,(0 : W))) (𝓝 (p,0)) (𝓝 (p,0)) :=
    continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  filter_upwards [hy.eventually_nhds,ht.eventually hx.eventually_nhds,
    continuousAt_fst.eventually hc,t0.eventually hy] with z hz hv ha h0
  intro hd
  let B := fun u : Rn (finrank ℝ W) => X (z.1,u)
  have hb : B (Y z) = z.2 := hz.self_of_nhds.2.1
  have db : DifferentiableAt ℝ B (Y z) :=
    (hv.self_of_nhds.1.differentiableAt (by simp)).comp (Y z) (f := fun u => (z.1,u)) (by fun_prop)
  have tb : Tendsto B (𝓝 (Y z)) (𝓝 z.2) := hb ▸ db.continuousAt.tendsto
  have tz : Tendsto (fun u => (z.1,B u)) (𝓝 (Y z)) (𝓝 z) :=
    tendsto_const_nhds.prodMk_nhds tb
  have tv : Tendsto (fun u => (z.1,u)) (𝓝 (Y z)) (𝓝 (F z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have eq : (fun u => QuadraticMap.weightedSumSquares ℝ s u) =ᶠ[𝓝 (Y z)]
      fun u => (2 : ℝ) * (f z.1 (B u) - f z.1 0) := by
    filter_upwards [tz.eventually hz,tv.eventually hv] with u hu eu
    have e : f z.1 (B u) - f z.1 0 = (1/2 : ℝ) *
        QuadraticMap.weightedSumSquares ℝ s (Y (z.1,B u)) := hu.2.2
    rw [show Y (z.1,B u) = u from eu.2] at e
    rw [e]; ring
  rw [← hb] at hd
  have d := ((hd.comp (Y z) db.hasFDerivAt).sub_const (f z.1 0)).const_mul (2 : ℝ)
  have ey : Y z = 0 := diagCritical hs (by rw [eq.fderiv_eq]; simpa using d.fderiv)
  rw [← hb,ey]
  have eq0 : X (z.1,Y (z.1,0)) = 0 := h0.2.1
  rw [ha.1] at eq0
  exact eq0

open private readZero readPhase phaseSmooth smoothPoint from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.NormalQuadratic

private theorem stationaryDerivative (h : IsPhase Ω φ) {A : E d →L[ℝ] I}
    {p : Coord I J} {y : J × E N} {q : Cot (E d)}
    (hm : project I J A q = p) (hy : point p y ∈ stationaryFiber Ω φ q) :
    HasFDerivAt (Normal.phase φ p) (0 : (J × E N) →L[ℝ] ℝ) y := by
  have he : phaseLift φ (point p y) = q := hy.2
  have hg : gradient J φ (point p y) = (p.2,0) := by
    unfold gradient
    rw [he]
    exact Prod.ext (congrArg Prod.snd hm) (funext hy.1.2)
  have hd := (phaseSmooth h hy.1.1).differentiableAt (by simp)
  have hz : fderiv ℝ (Normal.phase φ p) y = 0 := by
    apply readZero
    rw [readPhase ((h.2.1.contDiffAt (h.1.1.mem_nhds hy.1.1)).differentiableAt (by simp)),
      hg,sub_self]
  rw [← hz]
  exact hd.hasFDerivAt

theorem graphSplitting {K W : Submodule ℝ (J × E N)} {L : J × E N →L[ℝ] K}
    (hl : ∀ t : K, L t = t) (hw : LinearMap.ker L.toLinearMap = W)
    (k : E e ≃L[ℝ] K) (b : E n ≃L[ℝ] W) :
    ∃ T : (E e × E n) ≃L[ℝ] (J × E N),
      (∀ t v, T (t,v) = (k t : J × E N) + b v) ∧ ∀ y, k (T.symm y).1 = L y := by
  have hc : IsCompl K W := hw ▸ LinearMap.isCompl_of_proj (f := L.toLinearMap) hl
  let T := (k.prodCongr b).trans (K.prodEquivOfIsCompl W hc).toContinuousLinearEquiv
  refine ⟨T,fun _ _ => rfl,?_⟩
  intro y
  obtain ⟨⟨t,v⟩,rfl⟩ := T.surjective y
  rw [T.symm_apply_apply]
  have hz : L (b v) = 0 := LinearMap.mem_ker.mp (hw.symm ▸ (b v).property)
  change k t = L ((k t : J × E N) + b v)
  rw [map_add,hl,hz,add_zero]

end Graph

end Preliminary

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
variable {d N e n : ℕ} {I J : Submodule ℝ (E d)}
variable {U : Opens (E d)} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ}
  {Λ : Set (Cot (E d))} {a : E d × E N → ℂ} {μ : ℝ}

/-! ## Uniform bounds under a smooth change of variables -/

section DerivativeBounds
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Take simultaneous bounds on a finite jet, with a common threshold. -/
lemma uniformJet {f : ℝ → Y → ℂ} {K : Set Y}
    (h : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ p ∈ K,
        ‖iteratedFDeriv ℝ j (f R) p‖ ≤ C) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, ∀ j ≤ n, ∀ p ∈ K,
        ‖iteratedFDeriv ℝ j (f R) p‖ ≤ C := by
  choose C hC using h
  refine ⟨∑ i ∈ Finset.range (n+1), |C i|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  filter_upwards [(eventually_all_finset (Finset.range (n+1))).mpr fun i _ => hC i] with R hR
  intro i hi p hp
  have hm := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  exact (hR i hm p hp).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) hm))

lemma smoothWeight {O : Set X} (ho : IsOpen O) {w : X → ℂ} (hw : ContDiff ℝ ∞ w)
    (hs : tsupport w ⊆ O) {f : X → ℂ} (hf : ContDiffOn ℝ ∞ f O) :
    ContDiff ℝ ∞ (fun x => w x * f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ tsupport w
  · exact hw.contDiffAt.mul (hf.contDiffAt (ho.mem_nhds (hs hx)))
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
  exact mul_eq_zero_of_left hz _

open private jets jets.mul from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open private fixedJets from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization

lemma transportJet {O : Set X} {V : Set Y} (ho : IsOpen O) (hv : IsOpen V)
    {w : X → ℂ} (hw : ContDiff ℝ ∞ w) (hk : HasCompactSupport w) (hs : tsupport w ⊆ O)
    {q : X → Y} (hq : ContDiffOn ℝ ∞ q O) (hm : Set.MapsTo q O V)
    {f : ℝ → Y → ℂ} (hf : ∀ R : ℝ, 1 ≤ R → ContDiffOn ℝ ∞ (f R) V)
    (h : ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ p ∈ q '' tsupport w,
        ‖iteratedFDeriv ℝ j (f R) p‖ ≤ C) (n : ℕ) :
    ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ x,
      ‖iteratedFDeriv ℝ n (fun z => w z * f R (q z)) x‖ ≤ C := by
  obtain ⟨C,hC,A,hA⟩ := (show ∃ C : ℝ, 0 ≤ C ∧ ∃ A : ℝ, ∀ R ≥ A, 1 ≤ R ∧
      ∀ j ≤ n, ∀ x ∈ q '' tsupport w, ‖iteratedFDeriv ℝ j (f R) x‖ ≤ C from by
    obtain ⟨C,hC,hE⟩ := uniformJet h n
    exact ⟨C,hC,eventually_atTop.mp ((eventually_ge_atTop (1:ℝ)).and hE)⟩)
  have bound (i : ℕ) : ∃ D : ℝ, ∀ x ∈ tsupport w, ‖iteratedFDeriv ℝ i q x‖ ≤ D :=
    hk.isCompact.exists_bound_of_continuousOn fun x hx =>
      ((hq.contDiffAt (ho.mem_nhds (hs hx))).iteratedFDeriv_right (m := ∞)
        (by simp)).continuousAt.continuousWithinAt
  choose D hD using bound
  let B := 1 + ∑ i ∈ Finset.range (n+1), |D i|
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  let g := fun R : Set.Ici A => f R ∘ q
  have hg (R : Set.Ici A) : ContDiffOn ℝ ∞ (g R) O := (hf _ (hA _ R.2).1).comp hq hm
  have hj : jets (tsupport w) n g := by
    intro j hj
    have hp := zero_lt_one.trans_le hB
    refine ⟨j.factorial * C * B ^ j,by positivity,fun R x hx => ?_⟩
    rw [← iteratedFDerivWithin_of_isOpen _ ho (hs hx)]
    apply norm_iteratedFDerivWithin_comp_le (hf _ (hA _ R.2).1) hq (by simp)
      hv.uniqueDiffOn ho.uniqueDiffOn hm (hs hx)
    · intro i hi
      rw [iteratedFDerivWithin_of_isOpen _ hv (hm (hs hx))]
      exact (hA _ R.2).2 i (hi.trans hj) _ (Set.mem_image_of_mem _ hx)
    intro i hi hij
    rw [iteratedFDerivWithin_of_isOpen _ ho (hs hx)]
    apply (hD _ _ hx).trans
    apply (le_abs_self _).trans
    apply le_trans _ (le_self_pow₀ hB (by omega : i ≠ 0))
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact Finset.single_le_sum (f := fun i => |D i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (by omega))
  have hj' := jets.mul (fixedJets hk.isCompact ho hs hw.contDiffOn n) hj ho hs
    (fun _ => hw.contDiffOn) hg
  obtain ⟨M,hM,hM'⟩ := hj' n le_rfl
  refine ⟨M,?_⟩
  filter_upwards [eventually_ge_atTop A] with R hR
  intro x
  by_cases hx : x ∈ tsupport w
  · exact hM' ⟨R,hR⟩ x hx
  have he : (fun z => w z * f R (q z)) =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with z hz
    exact mul_eq_zero_of_left hz _
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  by_cases hn : n = 0
  · simpa [hn]
  simpa [iteratedFDeriv_const_of_ne hn]

end DerivativeBounds

/-! ## Normalized input profiles and the expansion on a fixed fiber -/

section FiberEstimates

open AN15

def unitDomain (U : Opens (E d)) (N : ℕ) := (U : Set (E d)) ×ˢ {t : E N | t ≠ 0}

def sample (a : E d × E N → ℂ) (μ R : ℝ) (x : E d × E N) :=
  (R ^ (-μ) : ℝ) • a (x.1,R • x.2)

def residual {X : Type} (b : ℝ → X → ℂ) (c : ℕ → X → ℂ) (l : ℕ) (R : ℝ) :=
  (R ^ (l : ℝ) : ℝ) • (b R - ∑ i ∈ Finset.range l, (R ^ (-(i:ℝ)) : ℝ) • c i)

structure Profiles (U : Opens (E d)) (μ : ℝ) (a : E d × E N → ℂ)
    (b : ℕ → E d × E N → ℂ) : Prop where
  smooth : ∀ R ≥ 1, ContDiffOn ℝ ∞ (sample a μ R) (unitDomain U N)
  coeff : ∀ i, ContDiffOn ℝ ∞ (b i) (unitDomain U N)
  top : TopTerm U μ a (b 0)
  estimate : ∀ K ⊆ unitDomain U N, IsCompact K → ∀ l j, ∃ C : ℝ, ∀ᶠ R in atTop, ∀ x ∈ K,
    ‖iteratedFDeriv ℝ j (residual (sample a μ) b l R) x‖ ≤ C

theorem profiles (ha : classicalPhaseAmplitude U μ a) : ∃ b, Profiles U μ a b := by
  obtain ⟨b,hb,he⟩ := annularExpansion ha
  have eq (R : ℝ) (hr : 0 < R) (l : ℕ) :
      residual (sample a μ) b l R = fun q : E d × E N =>
        (R ^ (-(μ - l)) : ℝ) • (a (q.1,R • q.2) -
          ∑ i ∈ Finset.range l, (R ^ (μ - i) : ℝ) • b i q) := by
    ext1 q
    simp only [residual,Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,sample,smul_sub,
      Finset.smul_sum,smul_smul,← Real.rpow_add hr]
    simp only [show (l:ℝ) + -μ = -(μ-l) by ring,
      show ∀ i : ℕ, (l:ℝ) + -i = -(μ-l) + (μ-i) from fun i => by ring]
  have est (K) (hs : K ⊆ unitDomain U N) (hk : IsCompact K) (l j : ℕ) :
      ∃ C : ℝ, ∀ᶠ R in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (residual (sample a μ) b l R) x‖ ≤ C := by
    obtain ⟨C,hC⟩ := he K hs hk l j
    refine ⟨C,?_⟩
    filter_upwards [hC,eventually_gt_atTop (0:ℝ)] with R hR hr
    rw [eq R hr]; exact hR
  refine ⟨b,?_,hb,?_,est⟩
  · intro R _
    exact (ha.1.1.comp (f := fun q : E d × E N => (q.1,R • q.2))
      (contDiffOn_fst.prodMk (contDiffOn_snd.const_smul R))
      (fun _ hx => ⟨hx.1,trivial⟩)).const_smul _
  intro z hz t ht
  obtain ⟨C,hC⟩ := est {(z,t)} (Set.singleton_subset_iff.mpr ⟨hz,ht⟩) isCompact_singleton 1 0
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (g := fun R : ℝ => C / R)
    ?_ (tendsto_const_nhds.div_atTop tendsto_id)
  filter_upwards [hC,eventually_gt_atTop (0:ℝ)] with R hr hp
  rw [le_div_iff₀ hp,mul_comm]
  simpa [residual,norm_smul,Real.norm_of_nonneg hp.le,sample] using hr (z,t) rfl

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def UniformExpansion (F : ℝ → P → ℂ) (c : ℕ → P → ℂ) :=
  (∀ R ≥ 1, ContDiff ℝ ∞ (F R)) ∧ (∀ i, ContDiff ℝ ∞ (c i)) ∧
  ∀ K : Set P, IsCompact K → ∀ l j : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ R : ℝ in atTop, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ j (F R - ∑ i ∈ Finset.range l, (R ^ (-(i:ℝ))) • c i) p‖ ≤
        C * R ^ (-(l : ℝ))

def quadraticWave (H : Matrix (Fin n) (Fin n) ℝ) (R : ℝ) (y : E n) :=
  Complex.exp (Complex.I * R * ↑(dot y (H.toEuclideanLin y)) / 2)

def phaseIndex (H : Matrix (Fin n) (Fin n) ℝ) :=
  Complex.exp (Complex.I * π * ↑(hessianSignature H) / 4)

def prefactor (n : ℕ) (R : ℝ) := (R / (2 * π)) ^ ((n : ℝ) / 2)

theorem fiberAsymptotics (expan : FixedFiberExpansion.Expected.expansion)
    {b : ℕ → E d × E N → ℂ} (hb : Profiles U μ a b)
    {O : Set (P × (E n × E e))} (ho : IsOpen O)
    {w : P × (E n × E e) → ℂ} (hw : ContDiff ℝ ∞ w) (hk : HasCompactSupport w)
    (hs : tsupport w ⊆ O)
    {q : P × (E n × E e) → E d × E N} (hq : ContDiffOn ℝ ∞ q O)
    (hm : Set.MapsTo q O (unitDomain U N))
    (H : Matrix (Fin n) (Fin n) ℝ) (hh : H.IsHermitian) (hd : H.det ≠ 0) :
    ∃ c : ℕ → P → ℂ, UniformExpansion (fun R p =>
      prefactor n R • ∫ z : E n × E e, quadraticWave H R z.1 *
        (w (p,z) * sample a μ R (q (p,z)))) c ∧
      ∀ p, c 0 p = phaseIndex H / ↑(Real.sqrt |H.det|) *
        ∫ t : E e, w (p,0,t) * b 0 (q (p,0,t)) := by
  let A := fun R z => w z * sample a μ R (q z)
  let B := fun i z => w z * b i (q z)
  have he (l j : ℕ) : ∃ C : ℝ, ∀ᶠ R : ℝ in atTop, ∀ x,
      ‖iteratedFDeriv ℝ j (residual A B l R) x‖ ≤ C := by
    have hv : IsOpen (unitDomain U N) := U.isOpen.prod isOpen_ne
    have hr (R : ℝ) (hR : 1 ≤ R) :
        ContDiffOn ℝ ∞ (residual (sample a μ) b l R) (unitDomain U N) := by
      unfold residual
      refine ContDiffOn.const_smul (R ^ (l:ℝ)) (f := sample a μ R - ∑ i ∈ Finset.range l, (R ^ (-(i:ℝ))) • b i) ?_
      apply (hb.smooth R hR).sub
      simp only [show (∑ i ∈ Finset.range l, (R ^ (-(i:ℝ))) • b i) =
        fun x => ∑ i ∈ Finset.range l, (R ^ (-(i:ℝ))) • b i x by
          ext1; simp]
      exact ContDiffOn.sum fun i _ => (hb.coeff _).const_smul _
    have eq (R : ℝ) : residual A B l R =
        fun z => w z * residual (sample a μ) b l R (q z) := by
      ext1 z
      simp only [residual,Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,A,B,Complex.real_smul,
        mul_sub,Finset.mul_sum]
      simp only [mul_left_comm,mul_comm,mul_assoc]
    simp_rw [eq]
    exact transportJet ho hv hw hk hs hq hm hr
      (hb.estimate _ (Set.image_subset_iff.mpr (fun _ hx => hm (hs hx)))
        (hk.isCompact.image_of_continuousOn (hq.continuousOn.mono hs)) l) j
  obtain ⟨hf,c,hc,h0,hest⟩ := expan H hh hd A B (tsupport w) hk.isCompact
    (fun R hR => ⟨smoothWeight ho hw hs ((hb.smooth R hR).comp hq hm),tsupport_mul_subset_left⟩)
    (fun i => ⟨smoothWeight ho hw hs ((hb.coeff i).comp hq hm),tsupport_mul_subset_left⟩) he
  exact ⟨c,⟨hf,hc,hest⟩,h0⟩
end

end FiberEstimates

/-! ## Volume on graphs and the data of a quadratic chart -/

section GraphCoordinates

open AN15 JointExpansions.AN19.Normal
variable {g : Coord I J → Cot (E d)} {S : Coord I J → ℝ}
abbrev Param (I J : Submodule ℝ (E d)) (N : ℕ) := Coord I J × (J × E N)
abbrev Model (I J : Submodule ℝ (E d)) (e n : ℕ) := Coord I J × (E n × E e)

def readInput (z : Param I J N) := point z.1 z.2

lemma smoothInput : ContDiff ℝ ∞ (readInput (I := I) (J := J) (N := N)) :=
  ((I.subtypeL.contDiff.comp contDiff_fst.fst).add
    (J.subtypeL.contDiff.comp contDiff_snd.fst)).prodMk contDiff_snd.snd

theorem Piece.integral_graph (P : Piece J N e n) {p : Coord I J} {q : Cot (E d)}
    (hv : P.Valid Ω φ p q) (F : J × E N → ℂ) (hi : Integrable F) :
    (∫ y, F y) = P.D • ∫ t, ∫ v, F (P.T (t,P.f t + v)) := by
  have ht : MeasurableEmbedding P.T := P.T.toHomeomorph.measurableEmbedding
  have hI : Integrable (F ∘ P.T) (volume.prod volume) := by
    change Integrable (F ∘ P.T) volume
    apply ht.integrable_map_iff.mp
    rw [hv.2.1]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  have eq : (∫ t, ∫ v, F (P.T (t,P.f t + v))) = ∫ z, F (P.T z) := by
    change _ = ∫ z, (F ∘ P.T) z ∂(volume.prod volume)
    rw [integral_prod _ hI]
    exact integral_congr_ae (Eventually.of_forall fun t =>
      integral_add_left_eq_self (fun v => F (P.T (t,v))) (P.f t))
  rw [eq,← ht.integral_map,hv.2.1,integral_smul_measure,ENNReal.toReal_ofReal
    (inv_nonneg.mpr hv.1.le),smul_inv_smul₀ hv.1.ne']

/-- A single chart with the *same* normal change in the oscillatory
integral and in the density on its critical manifold. -/
structure Morse (Ω : Set (E d × E N)) (φ : E d × E N → ℝ) (e n : ℕ)
    (g : Coord I J → Cot (E d)) (S : Coord I J → ℝ) (A : E d →L[ℝ] I) where
  G : Coord I J → Piece J N e n
  O : Set (Param I J N)
  V : Set (Model I J e n)
  fw : Param I J N → Model I J e n
  back : Model I J e n → J × E N
  dens : Model I J e n → ℝ
  H : Matrix (Fin n) (Fin n) ℝ
  symm : H.IsHermitian
  det : |H.det| = 1
  valid : ∀ p, (G p).Valid Ω φ p (g p)
  source : ∀ z ∈ O, readInput z ∈ Ω ∧ ((G z.1).T.symm z.2).1 ∈ (G z.1).U
  graph : ∀ z ∈ O, project I J A (g z.1) = z.1 →
    readInput z ∈ stationaryFiber Ω φ (g z.1) →
    (G z.1).center ((G z.1).T.symm z.2).1 = z.2
  opened : IsOpen V
  forward : ContinuousOn fw O
  maps : Set.MapsTo fw O V
  inv : ∀ z ∈ V, fw (z.1,back z) = z
  smooth : ContDiffOn ℝ ∞ back V ∧ ContDiffOn ℝ ∞ dens V
  phaseEq : ∀ z ∈ V, phase φ z.1 (back z) - S z.1 =
    dot z.2.1 (H.toEuclideanLin z.2.1) / 2
  zero : ∀ p t, ((p,0,t) ∈ V ↔ t ∈ (G p).U) ∧ (t ∈ (G p).U →
    back (p,0,t) = (G p).center t ∧
    dens (p,0,t) = (G p).D / Real.sqrt |((G p).H φ p t).det| ∧
    hessianSignature ((G p).H φ p t) = hessianSignature H)
  change : ∀ p (F : J × E N → ℂ), Continuous F → HasCompactSupport F →
    (∀ y ∈ tsupport F, (p,y) ∈ O) →
    (∫ u, F u) = ∫ t, ∫ y in {y | (p,y,t) ∈ V}, dens (p,y,t) • F (back (p,y,t))

lemma slice_support {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → ℂ} {L : Y → X} (hl : Continuous L) :
    tsupport (F ∘ L) ⊆ L ⁻¹' tsupport F :=
  closure_minimal (fun _ hy => subset_tsupport F hy) ((isClosed_tsupport _).preimage hl)

lemma sign_det {s : Fin n → ℝ} (hs : ∀ i, s i = -1 ∨ s i = 1) :
    |(Matrix.diagonal s).det| = 1 := by
  rw [Matrix.det_diagonal,Finset.abs_prod]
  exact Finset.prod_eq_one (fun i _ => by rcases hs i with h|h <;> simp [h])

end GraphCoordinates

/-! ## Normal substitution near a point of the stationary fiber -/

section NormalCoordinates
set_option synthInstance.maxSize 16384

open AN15 JointExpansions.AN19.Normal
variable {g : Coord I J → Cot (E d)} {S : Coord I J → ℝ}

lemma chartSmooth {K W : Submodule ℝ (J × E N)} {c : Coord I J × K → J × E N}
    {p : Coord I J × K} (h : IsPhase Ω φ)
    (hc : ∀ᶠ a in 𝓝 p, ContDiffAt ℝ ∞ c a)
    (hp : point p.1 (c p) ∈ Ω) :
    ∀ᶠ z : (Coord I J × K) × W in 𝓝 (p,0),
      ContDiffAt ℝ ∞ (fun u => phase φ u.1.1 (c u.1 + W.subtypeL u.2)) z := by
  let Y := fun z : (Coord I J × K) × W => c z.1 + W.subtypeL z.2
  let Q := fun z : (Coord I J × K) × W => point z.1.1 (Y z)
  have sy : ∀ᶠ z in 𝓝 (p,(0 : W)), ContDiffAt ℝ ∞ Y z := by
    filter_upwards [continuousAt_fst.eventually hc] with z hz
    have hW : ContDiff ℝ ∞ (fun z : (Coord I J × K) × W => W.subtypeL z.2) := by fun_prop
    exact (hz.comp z contDiffAt_fst).add hW.contDiffAt
  have sq : ∀ᶠ z in 𝓝 (p,(0 : W)), ContDiffAt ℝ ∞ Q z := by
    filter_upwards [sy] with z hz
    exact smoothInput.contDiffAt.comp z (contDiffAt_fst.fst.prodMk hz)
  have hq : Q (p,0) ∈ Ω := by simpa [Q,Y] using hp
  filter_upwards [sy,sq,sq.self_of_nhds.continuousAt.eventually (h.1.1.eventually_mem hq)]
    with z hy hz hmem
  exact ((h.2.1.contDiffAt (h.1.1.mem_nhds hmem)).comp z hz).sub
    (contDiffAt_fst.fst.snd.clm_apply hy.fst)

set_option maxHeartbeats 5000000 in
theorem fitChart (sub : NormalSubstitution.Expected)
    {x : Coord I J} {y : J × E N} (A : E d →L[ℝ] I)
    (h : IsPhase Ω φ) (hc : Normal.Chart Ω φ e g S x y) :
    ∃ M : Morse Ω φ e (N + finrank ℝ J - e) g S A, M.O ∈ 𝓝 (x,y) := by
  obtain ⟨K,W,L,c,hk,hw,hl,he,ce,cp,hr⟩ := hc
  let n := N + finrank ℝ J - e
  let k : E e ≃L[ℝ] K := ContinuousLinearEquiv.ofFinrankEq (by rw [hk]; simp [E])
  let b : E n ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq (by rw [hw]; simp [E,n])
  obtain ⟨T,hT,ht⟩ := graphSplitting hl he k b
  obtain ⟨D,hD,hd⟩ := volumeFactor T
  let F := fun z : Coord I J × K => fun w : W => Normal.phase φ z.1 (c z + w)
  have hu := normalUnique hr
  obtain ⟨s,U,V,Y,X,hs,ou,ux,ov,vx,hy,hX,hz,hi⟩ := sub (x,L y) F b
    (chartSmooth h (cp.mono fun _ ha => ha.1) cp.self_of_nhds.2.2.1.1.1) hr
  let jac := NormalSubstitution.J X
  have ht0 : ∀ᶠ a in 𝓝 (x,L y), (a,(0:E n)) ∈ V :=
    (continuousAt_id.prodMk (continuousAt_const (y := (0:E n)))).eventually (ov.eventually_mem vx)
  obtain ⟨B,hB,ho,hx⟩ := mem_nhds_iff.mp (cp.and (ht0.and hz))
  let f := fun p t => (T.symm (c (p,k t))).2
  let G := fun p : Coord I J => (⟨T,D,{t | (p,k t) ∈ B},f p,0⟩ : Piece J N e n)
  have hcenter (p : Coord I J) (t : E e) (ha : (p,k t) ∈ B) :
      (G p).center t = c (p,k t) := by
    have eq := k.injective ((ht (c (p,k t))).trans (hB ha).1.2.1)
    change T (t,(T.symm (c (p,k t))).2) = _
    apply T.symm.injective
    rw [T.symm_apply_apply]
    exact Prod.ext eq.symm rfl
  have hshift (p : Coord I J) (t : E e) (ha : (p,k t) ∈ B) (v : E n) :
      T (t,f p t + v) = c (p,k t) + (b v : J × E N) := by
    have ec : T (t,f p t) = c (p,k t) := hcenter p t ha
    rw [hT] at ec
    rw [hT,map_add,Submodule.coe_add,← add_assoc,ec]
  have hessEq (p : Coord I J) (t : E e) (ha : (p,k t) ∈ B) :
      (G p).H φ p t = NormalSubstitution.H (fun v => F (p,k t) (b v)) := by
    unfold Piece.H NormalSubstitution.H
    dsimp only [G]
    simp_rw [hshift p t ha]
    rfl
  have hvalid (p : Coord I J) : (G p).Valid Ω φ p (g p) := by
    refine ⟨hD,hd,ho.preimage (show Continuous (fun t => (p,k t)) by fun_prop),
      ?_,contDiff_const,by simp [HasCompactSupport,G],by simp [G],fun _ => le_rfl,?_⟩
    · intro t ht'
      have dc := (hB (show (p,k t) ∈ B from ht')).1.1
      exact (T.symm.contDiff.contDiffAt.comp t (dc.comp t
        (f := fun v => (p,k v)) (by fun_prop))).snd.contDiffWithinAt
    intro t ht'
    have ha : (p,k t) ∈ B := ht'
    rw [hcenter p t ha,hessEq p t ha]
    exact ⟨(hB ha).1.2.2.1,(hB ha).2.2.2.2.1⟩
  let P := fun z : Param I J N => (z.1,L z.2)
  let disp := fun z : Param I J N => (T.symm z.2).2 - (T.symm (c (P z))).2
  let w := fun z => b (disp z)
  let old := fun z => (P z,disp z)
  have dP : ContDiff ℝ ∞ P := contDiff_fst.prodMk (L.contDiff.comp contDiff_snd)
  have do' (z) (ha : P z ∈ B) : ContinuousAt old z := by
    have dc : ContinuousAt (c ∘ P) z := (hB ha).1.1.continuousAt.comp dP.continuous.continuousAt
    exact dP.continuous.continuousAt.prodMk
      ((T.symm.continuous.continuousAt.comp continuousAt_snd).snd.sub
        (T.symm.continuous.continuousAt.comp dc).snd)
  have tp : Tendsto P (𝓝 (x,y)) (𝓝 (x,L y)) := dP.continuous.continuousAt
  have to' : Tendsto old (𝓝 (x,y)) (𝓝 ((x,L y),0)) := by
    simpa [old,disp,P,ce] using (do' (x,y) hx).tendsto
  have tw : Tendsto w (𝓝 (x,y)) (𝓝 0) := by
    simpa [Function.comp_def,w,old] using (b.continuous.tendsto 0).comp (continuousAt_snd.tendsto.comp to')
  let O := {z | P z ∈ B ∧ old z ∈ U ∧ readInput z ∈ Ω ∧
    (HasFDerivAt (F (P z)) (0 : W →L[ℝ] ℝ) (w z) → w z = 0)}
  have mem : O ∈ 𝓝 (x,y) := by
    have hq : readInput (x,y) ∈ Ω := by
      have hc' := cp.self_of_nhds.2.2.1.1.1
      rw [ce] at hc'
      exact hc'
    exact (tp.eventually (ho.eventually_mem hx)).and ((to'.eventually (ou.eventually_mem ux)).and
      ((smoothInput.continuous.continuousAt.eventually (h.1.1.eventually_mem hq)).and
        ((tp.prodMk_nhds tw).eventually hu)))
  let fw := fun z : Param I J N => (z.1,Y (old z),(T.symm z.2).1)
  let a' := fun z : Model I J e n => (z.1,k z.2.2)
  let new := fun z => (a' z,z.2.1)
  let target := a' ⁻¹' B ∩ new ⁻¹' V
  let back := fun z => c (a' z) + W.subtypeL (b (X (new z)))
  let dens := fun z => D * jac (new z)
  have da : ContDiff ℝ ∞ a' := contDiff_fst.prodMk (k.contDiff.comp contDiff_snd.snd)
  have dn : ContDiff ℝ ∞ new := da.prodMk contDiff_snd.fst
  have inv (z : Param I J N) (ha : P z ∈ B) :
      c (P z) + W.subtypeL (w z) = z.2 := by
    let t := (T.symm z.2).1
    have ht' : (z.1,k t) = P z := Prod.ext rfl (ht z.2)
    have ee := hshift z.1 t (ht'.symm ▸ ha) (disp z)
    rw [ht'] at ee
    refine ee.symm.trans ?_
    have ec : f z.1 t = (T.symm (c (P z))).2 := by unfold f; rw [ht']
    rw [ec,show (T.symm (c (P z))).2 + disp z = (T.symm z.2).2 from add_sub_cancel _ _]
    exact T.apply_symm_apply _
  have atB (z : Model I J e n) (hz' : z ∈ target) : a' z ∈ B := hz'.1
  have atV (z : Model I J e n) (hz' : z ∈ target) : new z ∈ V := hz'.2
  refine ⟨⟨G,O,target,fw,back,dens,Matrix.diagonal s,Matrix.isHermitian_diagonal s,sign_det hs,
    hvalid,?_,?_,(ho.preimage da.continuous).inter (ov.preimage dn.continuous),
    ?_,?_,?_,⟨?_,?_⟩,?_,?_,?_⟩,mem⟩
  · intro z hz'
    refine ⟨hz'.2.2.1,?_⟩
    change (z.1,k (T.symm z.2).1) ∈ B
    rw [ht]; exact hz'.1
  · intro z hz' hm hst
    have ds := stationaryDerivative h hm hst
    rw [← inv z hz'.1] at ds
    have db : HasFDerivAt (fun u : W => c (P z) + (u : J × E N)) W.subtypeL (w z) := by
      simpa only [zero_add] using! (hasFDerivAt_const (c (P z)) (w z) (𝕜 := ℝ)).add
        (W.subtypeL.hasFDerivAt (x := w z))
    have ew := inv z hz'.1
    have dc := ds.comp (w z) db
    have hw' := hz'.2.2.2 (by simpa [F,P, Function.comp_def] using dc)
    rw [hw',map_zero,add_zero] at ew
    apply Eq.trans (hcenter z.1 (T.symm z.2).1 (by rw [ht]; exact hz'.1))
    rw [ht]; exact ew
  · intro z hz'
    exact (continuousAt_fst.prodMk (((hy _ hz'.2.1).1.continuousAt.comp
      (do' z hz'.1)).prodMk (T.symm.continuous.continuousAt.comp continuousAt_snd).fst)).continuousWithinAt
  · intro z hz'
    have he' : a' (fw z) = P z := Prod.ext rfl (ht z.2)
    change a' (fw z) ∈ B ∧ (a' (fw z),Y (old z)) ∈ V
    rw [he']
    exact ⟨hz'.1,(hy _ hz'.2.1).2.1⟩
  · intro z hz'
    have bt : (T.symm (back z)) = (z.2.2,f z.1 z.2.2 + X (new z)) := by
      rw [← T.symm_apply_apply (z.2.2,f z.1 z.2.2 + X (new z)),hshift _ _ (atB _ hz')]
      rfl
    have pa : P (z.1,back z) = a' z := by
      unfold P a'
      rw [← ht,bt]
    have eq : old (z.1,back z) = (a' z,X (new z)) := by
      unfold old disp
      rw [pa,bt]
      exact Prod.ext rfl (add_sub_cancel_left _ _)
    unfold fw
    rw [bt,eq,(hX _ (atV _ hz')).2.2.1]
  · intro z hz'
    have dx := (hX _ (atV _ hz')).1.comp z dn.contDiffAt
    exact (((hB (atB _ hz')).1.1.comp z da.contDiffAt).add
      (W.subtypeL.contDiff.contDiffAt.comp z (b.contDiff.contDiffAt.comp z dx))).contDiffWithinAt
  · intro z hz'
    exact (contDiffAt_const.mul ((hX _ (atV _ hz')).2.2.2.1.comp z dn.contDiffAt)).contDiffWithinAt
  · intro z hz'
    have hh := (hX _ (atV _ hz')).2.2.2.2.2
    change phase φ z.1 (back z) - phase φ z.1 (c (a' z) + W.subtypeL (b 0)) = _ at hh
    rw [map_zero,map_zero,add_zero] at hh
    rw [← (hB (atB _ hz')).1.2.2.2]
    exact hh
  · intro p t
    have hz' (ha : (p,k t) ∈ B) := (hB ha).2
    refine ⟨⟨fun h => h.1,fun h => ⟨h,(hz' h).1⟩⟩,?_⟩
    intro ha
    obtain ⟨_,_,eq,_,hj,hsig⟩ := hz' ha
    rw [hessEq p t ha,hcenter p t ha]
    refine ⟨?_,?_,hsig⟩
    · change c (p,k t) + W.subtypeL (b (X ((p,k t),0))) = _
      rw [eq,map_zero,map_zero,add_zero]
    · change D * NormalSubstitution.J X ((p,k t),0) = D / _
      rw [hj,mul_one_div]
  · intro p H ch kh sh
    rw [Piece.integral_graph _ (hvalid p) H (ch.integrable_of_hasCompactSupport kh),← integral_smul]
    apply integral_congr_ae
    filter_upwards with t
    let l := fun v => T (t,f p t + v)
    have cl : Continuous l := by unfold l; fun_prop
    have sl : ∀ v ∈ tsupport (H ∘ l), (p,l v) ∈ O :=
      fun v hv => sh (l v) (slice_support cl hv)
    have eq (v) : old (p,l v) = ((p,k t),v) := by
      unfold old disp P l
      rw [← ht,T.symm_apply_apply]
      exact Prod.ext rfl (add_sub_cancel_left _ _)
    by_cases ha : (p,k t) ∈ B
    · have kl : HasCompactSupport (H ∘ l) := by
        apply HasCompactSupport.of_support_subset_isCompact (kh.isCompact.image
          (show Continuous (fun u => (T.symm u).2 - f p t) by fun_prop))
        intro v hv
        exact ⟨l v,subset_tsupport H hv,by simp [l]⟩
      have sub' : tsupport (H ∘ l) ⊆ {v | ((p,k t),v) ∈ U} := by
        intro v hv
        change ((p,k t),v) ∈ U
        rw [← eq v]
        exact (sl v hv).2.1
      have ee : {y | (p,y,t) ∈ target} = {y | ((p,k t),y) ∈ V} :=
        Set.ext fun y => ⟨fun h => h.2,fun h => ⟨ha,h⟩⟩
      change D • (∫ v, (H ∘ l) v) = _
      rw [hi (p,k t) _ (ch.comp cl) kl sub',← integral_smul,ee]
      apply integral_congr_ae
      filter_upwards with y
      simp only [Function.comp_apply,l,hshift p t ha,smul_smul]
      rfl
    · have hz'' (v) : H (l v) = 0 := by
        by_contra hn
        have he := (sl v (subset_tsupport _ hn)).1
        apply ha
        have eh : P (p,l v) = (p,k t) := congrArg Prod.fst (eq v)
        rw [← eh]; exact he
      have ee : {y | (p,y,t) ∈ target} = ∅ := Set.eq_empty_of_forall_notMem fun _ h => ha h.1
      change D • (∫ v, H (l v)) = ∫ y in {y | (p,y,t) ∈ target}, dens (p,y,t) • H (back (p,y,t))
      simp [hz'',ee]

end NormalCoordinates

/-! ## The expansion and leading integral in one chart -/

section LocalizedExpansion

open AN15 JointExpansions.AN19.Normal
open private sliceInt from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization
variable {g : Coord I J → Cot (E d)} {S : Coord I J → ℝ} {A : E d →L[ℝ] I}

def phaseWave (φ : E d × E N → ℝ) (S : Coord I J → ℝ)
    (R : ℝ) (z : Param I J N) :=
  Complex.exp (Complex.I * R * ↑(phase φ z.1 z.2 - S z.1))

def mainTerm (φ : E d × E N → ℝ) (a : E d × E N → ℂ) (μ : ℝ)
    (S : Coord I J → ℝ) (n : ℕ) (ρ : Param I J N → ℝ) (R : ℝ) (p : Coord I J) :=
  prefactor n R • ∫ u : J × E N, phaseWave φ S R (p,u) *
    (↑(ρ (p,u)) * sample a μ R (point p u))

structure Bump {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (ρ : Z → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  compact : HasCompactSupport ρ
  nonneg : ∀ z, 0 ≤ ρ z

lemma compactSlice {P X : Type} [NormedAddCommGroup P] [NormedAddCommGroup X]
    {f : P × X → ℝ} (hk : HasCompactSupport f) (p : P) :
    IsCompact {y | (p,y) ∈ tsupport f} :=
  (hk.isCompact.image continuous_snd).of_isClosed_subset
    ((isClosed_tsupport f).preimage (continuous_const.prodMk continuous_id :
      Continuous (fun y : X => (p,y)))) (fun y hy => ⟨(p,y),hy,rfl⟩)

lemma waveRegular {b : ℕ → E d × E N → ℂ} (h : IsPhase Ω φ)
    (hu : Ω ⊆ (U : Set (E d)) ×ˢ Set.univ) (hb : Profiles U μ a b)
    {ρ : Param I J N → ℝ} (hr : Bump ρ)
    (hs : ∀ z ∈ tsupport ρ, readInput z ∈ Ω)
    (S : Coord I J → ℝ) {R : ℝ} (hR : 1 ≤ R) (p : Coord I J) :
    let F := fun u => phaseWave φ S R (p,u) * (↑(ρ (p,u)) * sample a μ R (point p u))
    ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ ∀ u ∈ tsupport F, (p,u) ∈ tsupport ρ := by
  intro F
  have sub : tsupport F ⊆ {u | (p,u) ∈ tsupport ρ} := by
    apply closure_minimal _ (compactSlice hr.compact p).isClosed
    intro y hy
    exact subset_tsupport ρ (fun he => hy (by simp [F,he]))
  refine ⟨?_,(compactSlice hr.compact p).of_isClosed_subset (isClosed_tsupport _) sub,
    fun _ hy => sub hy⟩
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ tsupport F
  · have hy' := hs (p,y) (sub hy)
    have hq : ContDiffAt ℝ ∞ (point p (N := N)) y :=
      smoothInput.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id)
    have hp : ContDiffAt ℝ ∞ (phase φ p) y :=
      ((h.2.1.contDiffAt (h.1.1.mem_nhds hy')).comp y hq).sub
        (p.2.contDiff.contDiffAt.comp _ contDiffAt_fst)
    have hd : ContDiffAt ℝ ∞ (fun u => ρ (p,u)) y :=
      hr.smooth.contDiffAt.comp _ (contDiffAt_const.prodMk contDiffAt_id)
    have hm : point p y ∈ unitDomain U N := ⟨(hu hy').1,(h.1.2 _ hy').1⟩
    have ho : IsOpen (unitDomain U N) := U.isOpen.prod isOpen_ne
    exact ((contDiffAt_const (c := Complex.I * (R : ℂ))).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (hp.sub (contDiffAt_const (c := S p))))).cexp.mul
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hd).mul
        (((hb.smooth R hR).contDiffAt (ho.mem_nhds hm)).comp _ hq))
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy)

namespace Morse
variable (M : Morse Ω φ e n g S A) (ρ : Param I J N → ℝ)
def inverse (z : Model I J e n) : Param I J N := (z.1,M.back z)
def weight : Model I J e n → ℂ :=
  M.V.indicator (fun z => ↑(M.dens z) * ↑(ρ (M.inverse z)))

lemma weightData (hr : Bump ρ) (hs : tsupport ρ ⊆ M.O) :
    ContDiff ℝ ∞ (M.weight ρ) ∧ HasCompactSupport (M.weight ρ) ∧
    ∀ z ∈ tsupport (M.weight ρ), z ∈ M.V ∧ M.inverse z ∈ tsupport ρ := by
  have hk := hr.compact.isCompact.image_of_continuousOn (M.forward.mono hs)
  have ht : tsupport (M.weight ρ) ⊆ M.fw '' tsupport ρ := by
    apply closure_minimal _ hk.isClosed
    intro z hz
    have hv : z ∈ M.V := of_not_not fun h => hz (Set.indicator_of_notMem h _)
    exact ⟨M.inverse z,subset_tsupport ρ (fun he => hz (by
      simp [weight,Set.indicator_of_mem hv,he])),M.inv z hv⟩
  have mem (z) (hz : z ∈ tsupport (M.weight ρ)) : z ∈ M.V :=
    Set.image_subset_iff.mpr (fun _ h => M.maps (hs h)) (ht hz)
  have hi : ContDiffOn ℝ ∞ M.inverse M.V := contDiffOn_fst.prodMk M.smooth.1
  refine ⟨?_,hk.of_isClosed_subset (isClosed_tsupport _) ht,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport (M.weight ρ)
    · have hv := M.opened.mem_nhds (mem z hz)
      apply ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (M.smooth.2.contDiffAt hv)).mul
        ((Complex.ofRealCLM.contDiff.comp hr.smooth).contDiffAt.comp _ (hi.contDiffAt hv))).congr_of_eventuallyEq
      filter_upwards [hv] with u hu
      exact Set.indicator_of_mem hu _
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  intro z hz
  refine ⟨mem z hz,?_⟩
  by_contra h
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
  filter_upwards [(hi.continuousOn.continuousAt (M.opened.mem_nhds (mem z hz))).eventually
    (notMem_tsupport_iff_eventuallyEq.mp h),M.opened.eventually_mem (mem z hz)] with y hy hv
  simp [weight,Set.indicator_of_mem hv,show ρ (M.inverse y) = 0 from hy]

theorem expansion (expan : FixedFiberExpansion.Expected.expansion)
    {b : ℕ → E d × E N → ℂ} (h : IsPhase Ω φ)
    (hu : Ω ⊆ (U : Set (E d)) ×ˢ Set.univ) (hb : Profiles U μ a b)
    (hr : Bump ρ) (hs : tsupport ρ ⊆ M.O) :
    ∃ c, UniformExpansion (mainTerm φ a μ S n ρ) c ∧
      ∀ p, c 0 p = ((M.G p).restrictWeight ρ p).contribution φ (b 0) p := by
  let Q := readInput ∘ M.inverse
  have hd : ContDiffOn ℝ ∞ Q M.V :=
    smoothInput.comp_contDiffOn (contDiffOn_fst.prodMk M.smooth.1)
  let O := M.V ∩ Q ⁻¹' unitDomain U N
  have ho : IsOpen O :=
    hd.continuousOn.isOpen_inter_preimage M.opened (U.isOpen.prod isOpen_ne)
  obtain ⟨hw,hk,ht⟩ := M.weightData ρ hr hs
  have hsub : tsupport (M.weight ρ) ⊆ O := by
    intro z hz
    have hm := (M.source _ (hs (ht _ hz).2)).1
    exact ⟨(ht _ hz).1,(hu hm).1,(h.1.2 _ hm).1⟩
  have hn : M.H.det ≠ 0 := abs_ne_zero.mp (M.det ▸ one_ne_zero)
  obtain ⟨c,he,hc⟩ := fiberAsymptotics expan hb ho hw hk hsub
    (hd.mono Set.inter_subset_left) (fun _ h => h.2) M.H M.symm hn
  let W := fun R (z : Model I J e n) => quadraticWave M.H R z.2.1 *
        (M.weight ρ z * sample a μ R (Q z))
  have eq (R) (hR : 1 ≤ R) : mainTerm φ a μ S n ρ R =
      fun p => prefactor n R • ∫ v, W R (p,v) := by
    funext p
    apply congrArg (fun x : ℂ => prefactor n R • x)
    have sw : ContDiff ℝ ∞ (W R) := by
      have hp : ContDiff ℝ ∞ (fun z : Model I J e n => quadraticWave M.H R z.2.1) := by
        unfold quadraticWave
        have hdot : ContDiff ℝ ∞ (fun z : Model I J e n =>
            dot z.2.1 (M.H.toEuclideanLin z.2.1)) := by
          change ContDiff ℝ ∞ (fun z : Model I J e n => inner ℝ z.2.1 (M.H.toEuclideanLin z.2.1))
          exact contDiff_snd.fst.inner ℝ
            (M.H.toEuclideanLin.toContinuousLinearMap.contDiff.comp contDiff_snd.fst)
        exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hdot)).div_const _).cexp
      exact hp.mul (smoothWeight ho hw hsub
        ((hb.smooth R hR).comp (hd.mono Set.inter_subset_left) (fun _ h => h.2)))
    have kw : HasCompactSupport (W R) := hk.mul_right.mul_left
    have iw := sliceInt (volume.prod volume) sw kw p
    let F := fun u => phaseWave φ S R (p,u) * (↑(ρ (p,u)) * sample a μ R (point p u))
    obtain ⟨hf,kf,sf⟩ := waveRegular h hu hb hr (fun z hz => (M.source z (hs hz)).1) S hR p
    change (∫ u, F u) = ∫ v, W R (p,v) ∂(volume.prod volume)
    rw [M.change p F hf.continuous kf (fun y hy => hs (sf y hy)),integral_prod_symm _ iw]
    apply integral_congr_ae
    filter_upwards with t
    have h0 (y) (hy : y ∉ {y | (p,y,t) ∈ M.V}) : W R (p,y,t) = 0 := by
      simp [W,weight,Set.indicator_of_notMem (show (p,y,t) ∉ M.V from hy)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    apply setIntegral_congr_fun
      (M.opened.measurableSet.preimage (show Measurable (fun y : E n => (p,y,t)) by fun_prop))
    intro y hy
    have ee : phaseWave φ S R (p,M.back (p,y,t)) = quadraticWave M.H R y := by
      unfold phaseWave quadraticWave
      rw [show phase φ p (M.back (p,y,t)) - S p =
        dot y (M.H.toEuclideanLin y) / 2 from M.phaseEq _ hy]
      push_cast
      rw [mul_div_assoc]
    simp only [F,ee,W,weight,Set.indicator_of_mem (show (p,y,t) ∈ M.V from hy),
      Complex.real_smul,Q,Function.comp_apply,readInput,inverse]
    ring
  refine ⟨c,⟨fun R hR => (eq R hR).symm ▸ he.1 R hR,he.2.1,?_⟩,?_⟩
  · intro K hK l j
    obtain ⟨C,hC,hE⟩ := he.2.2 K hK l j
    refine ⟨C,hC,?_⟩
    filter_upwards [hE,eventually_ge_atTop (1:ℝ)] with R hR hr'
    rw [eq R hr']; exact hR
  intro p
  rw [hc,M.det,Real.sqrt_one,Complex.ofReal_one,div_one,← integral_const_mul]
  let P := M.G p
  have h0 (t) (ht' : t ∉ P.U) : phaseIndex M.H *
      (M.weight ρ (p,0,t) * b 0 (Q (p,0,t))) = 0 := by
    simp [weight,Set.indicator_of_notMem (mt (M.zero p t).1.mp ht')]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  apply setIntegral_congr_fun (M.valid p).2.2.1.measurableSet
  intro t ht'
  obtain ⟨ec,ed,es⟩ := (M.zero p t).2 ht'
  have eh : ((M.G p).restrictWeight ρ p).H φ p t = (M.G p).H φ p t := rfl
  simp only [weight,Set.indicator_of_mem ((M.zero p t).1.mpr ht'),Q,Function.comp_apply,
    inverse,readInput,ec,ed,eh,es,phaseIndex]
  change _ = b 0 (point p (P.center t)) * phaseIndex M.H *
    ↑(ρ (p,P.center t) * P.D / Real.sqrt |(P.H φ p t).det|)
  unfold P phaseIndex
  push_cast
  ring
end Morse

end LocalizedExpansion

/-! ## Summation of differentiated expansions -/

section FiniteSums
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
lemma smoothRemainder {F : X → ℂ} {c : ℕ → X → ℂ} (h : ContDiff ℝ ∞ F)
    (hc : ∀ i, ContDiff ℝ ∞ (c i)) (R : ℝ) (l : ℕ) :
    ContDiff ℝ ∞ (F - ∑ i ∈ Finset.range l, (R ^ (-(i:ℝ))) • c i) := by
  refine h.sub ?_
  rw [show (∑ i ∈ Finset.range l, (R ^ (-(i:ℝ))) • c i) =
    fun x => ∑ i ∈ Finset.range l, (R ^ (-(i:ℝ))) • c i x by ext1; simp]
  exact ContDiff.sum fun _ _ => (hc _).const_smul _

lemma UniformExpansion.sum {ι : Type} [Fintype ι] {F : ι → ℝ → X → ℂ} {c : ι → ℕ → X → ℂ}
    (h : ∀ i, UniformExpansion (F i) (c i)) :
    UniformExpansion (fun R x => ∑ i, F i R x) (fun j x => ∑ i, c i j x) := by
  refine ⟨fun R hr => ContDiff.sum fun i _ => (h i).1 R hr,
    fun j => ContDiff.sum fun i _ => (h i).2.1 j,?_⟩
  intro K hK l j
  choose C hC hB using fun i => (h i).2.2 K hK l j
  refine ⟨∑ i, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  filter_upwards [eventually_all.mpr hB,eventually_ge_atTop (1:ℝ)] with R hr hR
  intro p hp
  let r := fun i => F i R - ∑ k ∈ Finset.range l, (R ^ (-(k:ℝ))) • c i k
  have eq : (fun x => ∑ i, F i R x) -
      ∑ k ∈ Finset.range l, (R ^ (-(k:ℝ))) • (fun x => ∑ i, c i k x) =
      fun x => ∑ i, r i x := by
    ext1 x
    simp only [Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,r,Finset.sum_sub_distrib,Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.range l)]
  rw [eq,iteratedFDeriv_fun_sum_apply (f := r) (fun i _ =>
    ((smoothRemainder ((h i).1 R hR) (h i).2.1 R l).of_le (by simp)).contDiffAt),Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hr i p hp)
end FiniteSums

/-! ## A single finite partition for the integral and the leading density -/

section CommonPartition

open JointExpansions.AN19.Normal
variable {g : Coord I J → Cot (E d)} {S : Coord I J → ℝ} {A : E d →L[ℝ] I}

def normConst (e : ℕ) : ℂ := ↑((2 * π : ℝ) ^ (-(e:ℝ) / 2))

theorem commonExpansion (expan : FixedFiberExpansion.Expected.expansion)
    (sub : NormalSubstitution.Expected)
    {b : ℕ → E d × E N → ℂ} (h : IsPhase Ω φ)
    (hu : Ω ⊆ (U : Set (E d)) ×ˢ Set.univ) (hb : Profiles U μ a b)
    {K : Set (Param I J N)} (hk : IsCompact K)
    (hc : ∀ z ∈ K, Chart Ω φ e g S z.1 z.2)
    {W : Set (Coord I J)} (hm : ∀ p ∈ W, project I J A (g p) = p)
    {a₀ : E d × E N → ℂ}
    (ha : ∀ p ∈ W, ∀ u ∈ stationaryFiber Ω φ (g p), b 0 u = a₀ u)
    (hs : leadingSet Ω φ a₀ g W ⊆ K) :
    ∃ ρ : Param I J N → ℝ, Bump ρ ∧ (∀ z ∈ tsupport ρ, readInput z ∈ Ω) ∧
      (∀ z ∈ K, ∀ᶠ w in 𝓝 z, ρ w = 1) ∧
      ∃ c, UniformExpansion (mainTerm φ a μ S (N + finrank ℝ J - e) ρ) c ∧
        ∀ p ∈ W, Leading Ω φ e a₀ p (g p) (normConst e * c 0 p) := by
  classical
  let n := N + finrank ℝ J - e
  choose C hC using fun z : K => fitChart sub A h (hc z z.2)
  obtain ⟨l,q,r,hr,ht⟩ := finiteChartPartition hk (fun z => (C z).O) hC
  let M := fun i => C (q i)
  have br (i) : Bump (r i) := ⟨(hr i).1,(hr i).2.1,(hr i).2.2.2⟩
  have sr (i) : tsupport (r i) ⊆ (M i).O := (hr i).2.2.1
  let ρ := fun z => ∑ i, r i z
  have hρ : IsCompact (⋃ i, tsupport (r i)) := isCompact_iUnion (fun i => (br i).compact.isCompact)
  have sρ : tsupport ρ ⊆ ⋃ i, tsupport (r i) := by
    apply closure_minimal _ hρ.isClosed
    intro x hx
    by_contra h'
    exact hx (Finset.sum_eq_zero fun i _ =>
      image_eq_zero_of_notMem_tsupport (fun hi => h' (Set.mem_iUnion_of_mem i hi)))
  have bρ : Bump ρ := ⟨ContDiff.sum fun i _ => (br i).smooth,
    hρ.of_isClosed_subset (isClosed_tsupport _) sρ,
    fun _ => Finset.sum_nonneg fun i _ => (br i).nonneg _⟩
  have so (i) (z) (hz : z ∈ tsupport (r i)) := ((M i).source z (sr i hz)).1
  choose c he h0 using fun i => (M i).expansion (r i) expan h hu hb (br i) (sr i)
  refine ⟨ρ,bρ,?_,ht,fun j p => ∑ i, c i j p,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (sρ hz)
    exact so i z hi
  · have eq (R : ℝ) (hR : 1 ≤ R) :
        mainTerm φ a μ S n ρ R = fun p => ∑ i, mainTerm φ a μ S n (r i) R p := by
      funext p
      let F := fun i u => phaseWave φ S R (p,u) * (↑(r i (p,u)) * sample a μ R (point p u))
      have hi (i) (_ : i ∈ Finset.univ) : Integrable (F i) := by
        obtain ⟨hf,kf,_⟩ := waveRegular h hu hb (br i) (so i) S hR p
        exact hf.continuous.integrable_of_hasCompactSupport kf
      change _ = ∑ i, prefactor n R • (∫ u, F i u)
      rw [← Finset.smul_sum,← integral_finsetSum _ hi]
      simp only [mainTerm,F,ρ,Complex.ofReal_sum,Finset.sum_mul,Finset.mul_sum]
    have H := UniformExpansion.sum he
    refine ⟨fun R hR => (eq R hR).symm ▸ H.1 R hR,H.2.1,?_⟩
    intro L hL i j
    obtain ⟨D,hD,hB⟩ := H.2.2 L hL i j
    refine ⟨D,hD,?_⟩
    filter_upwards [hB,eventually_ge_atTop (1:ℝ)] with R hR hl
    rw [eq R hl]; exact hR
  intro p hp
  let P := fun i => ((M i).G p).restrictWeight (r i) p
  have hv (i) : (P i).Valid Ω φ p (g p) :=
    Piece.restrictValid _ _ _ ((M i).valid _) (br i).smooth (br i).compact (br i).nonneg
      (fun _ h' => ((M i).source _ (sr i h')).2)
  refine ⟨l,P,hv,?_,?_⟩
  · intro y hy
    have hm' : (p,y) ∈ K := hs ⟨hp,hy⟩
    refine Eq.trans (Finset.sum_congr rfl ?_) (ht _ hm').self_of_nhds
    intro i _
    exact Piece.restrictShare _ _ _ _ fun h' =>
      (M i).graph _ (sr i h') (hm p hp) hy.1
  · apply congrArg (fun x => normConst e * x)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h0]
    apply setIntegral_congr_fun (hv i).2.2.1.measurableSet
    intro t ht'
    have hy := ((hv i).2.2.2.2.2.2.2.2 t ht').1
    change b 0 (point p ((P i).center t)) * _ * _ = _
    rw [ha p hp _ hy]

end CommonPartition

/-! ## Preservation of symbol estimates by angular localization -/

section AngularMultipliers

open private Shells.partialSmooth asPartial dilation mixedList weightRatio jets jets.mul
  from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open private fixedJets from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization
open Shells

/-! Symbol multiplication by smooth angular cutoffs. To recover ordered
derivative bounds, rescale back from a sphere after bounding the full jet. -/

def dir (z : E d × E N) := (z.1,‖z.2‖⁻¹ • z.2)

lemma dirScale {R : ℝ} (hr : 0 < R) (z : E d × E N) :
    dir (z.1,R • z.2) = dir z := by
  simp [dir,norm_smul,Real.norm_of_nonneg hr.le,smul_smul,hr.ne']

lemma dirSmooth {z : E d × E N} (hn : z.2 ≠ 0) : ContDiffAt ℝ ∞ dir z :=
  contDiffAt_fst.prodMk (((contDiffAt_snd.norm ℝ hn).inv
    (norm_ne_zero_iff.mpr hn)).smul contDiffAt_snd)

lemma scaleWord {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {O : Set X}
    (ho : IsOpen O) {f : X → ℂ} (hf : ContDiffOn ℝ ∞ f O)
    (D : X →L[ℝ] X) {R : ℝ} (hr : 0 < R) (μ : ℝ) (v : List (X × ℕ))
    (hv : ∀ z ∈ v, D z.1 = (R ^ (z.2:ℝ)) • z.1) :
    let l := v.map Prod.fst
    ∀ x, D x ∈ O → partials l (fun y => (R ^ (-μ)) • f (D y)) x =
      (R ^ (((v.map Prod.snd).sum:ℝ) - μ)) • partials l f (D x) := by
  induction v with
  | nil => simp [partials]
  | cons z v ih =>
    intro l x hx
    have hv' := ih (fun y hy => hv _ (List.mem_cons_of_mem _ hy))
    let L := v.map Prod.fst
    have eq : partials L (fun y => (R ^ (-μ)) • f (D y)) =ᶠ[𝓝 x]
        fun y => (R ^ (((v.map Prod.snd).sum:ℝ) - μ)) • partials L f (D y) :=
      (D.continuous.continuousAt.eventually (ho.eventually_mem hx)).mono hv'
    have hd := ((Shells.partialSmooth ho hf L).contDiffAt
      (ho.mem_nhds hx)).differentiableAt (by simp)
    have h := ((hd.hasFDerivAt.comp x D.hasFDerivAt).const_smul
      (R ^ (((v.map Prod.snd).sum:ℝ) - μ))).congr_of_eventuallyEq eq
    change fderiv ℝ (partials L _) x z.1 = _ • fderiv ℝ (partials L f) (D x) z.1
    rw [h.fderiv,smul_apply,ContinuousLinearMap.comp_apply,
      hv z List.mem_cons_self,map_smul,smul_smul,← Real.rpow_add hr]
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_comm (z.2 : ℝ),sub_add_eq_add_sub]

lemma transferSymbol {f : E d × E N → ℂ} (hf : ContDiffOn ℝ ∞ f ((U : Set (E d)) ×ˢ Set.univ))
    (ha : phaseSymbol U μ a) {m : E d × E N → ℂ} (hm : ContDiff ℝ ∞ m)
    {T : ℝ} (h : ∀ z : E d × E N, T < ‖z.2‖ → f z = m (dir z) * a z) :
    phaseSymbol U μ f := by
  refine ⟨hf,?_⟩
  intro K hK hk v w
  let B := ((U : Set (E d)) ×ˢ (Set.univ : Set (E N)))
  have ho : IsOpen B := U.isOpen.prod isOpen_univ
  let V := unitDomain U N
  have hv : IsOpen V := U.isOpen.prod isOpen_ne
  let L := K ×ˢ Metric.sphere (0 : E N) 1
  have hl : IsCompact L := hk.prod (isCompact_sphere _ _)
  have hs : L ⊆ V := fun x hx => ⟨hK hx.1,norm_pos_iff.mp
    (by simp [show ‖x.2‖ = 1 by simpa [Metric.mem_sphere] using hx.2])⟩
  let l := mixedList v w
  let s := μ - w.length
  let G := fun R : Set.Ici (1:ℝ) => sample a μ R
  have hg (R) : ContDiffOn ℝ ∞ (G R) V :=
    (ha.1.comp (dilation d N R.val).contDiff.contDiffOn (fun _ hz => ⟨hz.1,trivial⟩)).const_smul _
  have hj : jets L l.length G := by
    intro j _
    obtain ⟨C,hC⟩ := rescaling (U := U) ha L hs hl j
    exact ⟨max C 0, le_max_right _ _,fun R _ hx => (hC R R.2 _ hx).trans (le_max_left _ _)⟩
  have hd : ContDiffOn ℝ ∞ (m ∘ dir) V := fun _ hz =>
    (hm.contDiffAt.comp _ (dirSmooth hz.2)).contDiffWithinAt
  obtain ⟨D,hD,hD'⟩ := jets.mul (fixedJets hl hv hs hd _) hj hv hs (fun _ => hd) hg
    l.length le_rfl
  let A := D * ∏ i : Fin l.length, ‖l.get i‖
  have hA : 0 ≤ A := mul_nonneg hD (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have bound (q : E d × E N) (hq : q ∈ L) (R : ℝ) (hR : 1 ≤ R) (ht : T < R) :
      (R ^ (-s)) * ‖partials l f (q.1,R • q.2)‖ ≤ A := by
    let dR := dilation d N R
    have hp := zero_lt_one.trans_le hR
    have de : T < ‖(dR q).2‖ := by
      change T < ‖R • q.2‖
      rw [norm_smul,Real.norm_of_nonneg hp.le,show ‖q.2‖ = 1 by simpa [Metric.mem_sphere] using hq.2,mul_one]
      exact ht
    let F := fun x => m (dir x) * G ⟨R,hR⟩ x
    have eq : (fun x => (R ^ (-μ)) • f (dR x)) =ᶠ[𝓝 q] F := by
      filter_upwards [dR.continuous.snd.norm.continuousAt.eventually (lt_mem_nhds de)] with x hx
      rw [h _ hx]
      change _ • (m (dir (x.1,R • x.2)) * a _) = _
      rw [dirScale hp]
      simp [F,G,sample,dR,dilation,Complex.real_smul,mul_left_comm]
    let z : List ((E d × E N) × ℕ) := (v.map fun u => ((u,(0:E N)),(0:ℕ))) ++
      (w.map fun u => (((0:E d),u),(1:ℕ)))
    have hz : ∀ y ∈ z, dR y.1 = (R ^ (y.2:ℝ)) • y.1 := by
      simp [z,dR,dilation,Prod.smul_mk]
      rintro a b m (⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩) <;> simp
    have e := scaleWord ho hf dR hp μ z hz q ⟨hK hq.1,trivial⟩
    have e1 : z.map Prod.fst = l := by simp [z,l,mixedList,Function.comp_def]
    have e2 : (z.map Prod.snd).sum = w.length := by
      simp [z,Function.comp_def,List.map_const']
    rw [e1,e2,← neg_sub] at e
    have sm : ContDiffOn ℝ ∞ (fun x => (R ^ (-μ)) • f (dR x)) V :=
      (hf.comp dR.contDiff.contDiffOn fun _ hx => ⟨hx.1,trivial⟩).const_smul _
    have e3 := asPartial hv sm l.get (hs hq)
    dsimp only at e3
    rw [List.ofFn_get,e, (eq.iteratedFDeriv ℝ l.length).eq_of_nhds] at e3
    change _ * ‖partials l f (dR q)‖ ≤ _
    rw [← Real.norm_of_nonneg (Real.rpow_nonneg hp.le (-s)),← norm_smul,← e3]
    exact ((iteratedFDeriv ℝ l.length F q).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hD' ⟨R,hR⟩ q hq) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
  have hr (x : E d × E N) : 0 < rho x.2 := by unfold rho; positivity
  have cr : Continuous (fun x : E d × E N => rho x.2 ^ s) :=
    (show Continuous (fun x : E d × E N => rho x.2) by unfold rho; fun_prop).rpow_const
      (fun x => Or.inl (hr x).ne')
  obtain ⟨D',hD''⟩ := (hk.prod (isCompact_closedBall (0:E N) (max 1 T))).exists_bound_of_continuousOn
    (((Shells.partialSmooth ho hf l).continuousOn.norm.div cr.continuousOn (fun x _ =>
      (Real.rpow_pos_of_pos (hr x) s).ne')).mono (Set.prod_mono hK (Set.subset_univ _)))
  obtain ⟨C,hC⟩ := weightRatio hl (fun q hq => (hs hq).2) (-s)
  refine ⟨max (max D' 0) (A*C),(le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro z hz
  change ‖partials l f z‖ ≤ _ * rho z.2 ^ s
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos (hr z) s)]
  by_cases he : ‖z.2‖ ≤ max 1 T
  · exact le_max_of_le_left (le_max_of_le_left ((le_abs_self _).trans (hD'' z
      ⟨hz.1,by simpa [Metric.mem_closedBall] using he⟩)))
  have ht := max_lt_iff.mp (not_le.mp he)
  have hp := zero_lt_one.trans ht.1
  have hl' : dir z ∈ L := ⟨hz.1,by simp [dir,norm_smul,hp.ne']⟩
  have h1 := bound (dir z) hl' _ ht.1.le ht.2
  have h2 := hC _ ht.1.le _ hl'
  simp only [dir,smul_inv_smul₀ hp.ne',Prod.mk.eta] at h1 h2
  apply le_max_of_le_right
  have h3 := mul_le_mul h1 h2 (Real.rpow_nonneg (div_nonneg (hr z).le hp.le) _) hA
  rw [Real.div_rpow (hr z).le hp.le] at h3
  convert h3 using 1
  rw [Real.rpow_neg (hr z).le]
  have := (Real.rpow_pos_of_pos hp (-s)).ne'
  field_simp

end AngularMultipliers

/-! ## The classical amplitude after the high frequency cutoff -/

section HighFrequencies

def high (χ : E N → ℂ) (m : E d × E N → ℂ) (a : E d × E N → ℂ) (z : E d × E N) :=
  (1 - χ z.2) * m (dir z) * a z

lemma highFormula {χ : E N → ℂ} (hc : FrequencyCutoff χ) :
    ∃ T : ℝ, ∀ (m a : E d × E N → ℂ) (z : E d × E N), T < ‖z.2‖ →
      high χ m a z = m (dir z) * a z := by
  obtain ⟨T,hT⟩ := hc.2.1.isCompact.isBounded.exists_norm_le
  refine ⟨T,fun m a z hz => ?_⟩
  have ht : z.2 ∉ tsupport χ := fun h => (hT z.2 h).not_gt hz
  simp [high,image_eq_zero_of_notMem_tsupport ht]

lemma highClassical {χ : E N → ℂ} (hc : FrequencyCutoff χ)
    {m : E d × E N → ℂ} (hm : ContDiff ℝ ∞ m)
    (ha : classicalPhaseAmplitude U μ a) :
    classicalPhaseAmplitude U μ (high χ m a) := by
  obtain ⟨hf,σ,b,hσ,hb,he⟩ := ha
  obtain ⟨T,hT⟩ := highFormula (d := d) hc
  let B := (U : Set (E d)) ×ˢ (Set.univ : Set (E N))
  have ho : IsOpen B := U.isOpen.prod isOpen_univ
  have hh : ContDiffOn ℝ ∞ (high χ m a) B := by
    intro z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hn : z.2 = 0
    · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      have ht : Tendsto Prod.snd (𝓝 z) (𝓝 (0:E N)) := hn ▸ continuousAt_snd
      filter_upwards [ht.eventually hc.2.2] with x hx
      simp [high,hx]
    exact (((contDiffAt_const (c := (1:ℂ))).sub (hc.1.contDiffAt.comp _ contDiffAt_snd)).mul
      (hm.contDiffAt.comp _ (dirSmooth hn))).mul (hf.1.contDiffAt (ho.mem_nhds hz))
  let c := fun i z => m (dir z) * b i z
  have hcs (i) : ContDiffOn ℝ ∞ (c i) (unitDomain U N) :=
    (show ContDiffOn ℝ ∞ (m ∘ dir) (unitDomain U N) from fun _ hz =>
      (hm.contDiffAt.comp _ (dirSmooth hz.2)).contDiffWithinAt).mul (hb i).1
  refine ⟨transferSymbol hh hf hm (hT m a),σ,c,hσ,fun i => ⟨hcs i,?_⟩,?_⟩
  · intro x hx t ht R hR
    simp [c,dirScale hR (x,t),(hb i).2 _ hx t ht R hR,Complex.real_smul,mul_left_comm]
  intro k hk
  apply transferSymbol _ (he k hk) hm (T := T)
  · intro z hz
    rw [hT m a z hz]
    simp only [c,mul_sub,Finset.mul_sum,mul_left_comm (m _)]
  refine hh.sub (ContDiffOn.sum fun i _ => ?_)
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases hn : z.2 = 0
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    have ht : Tendsto Prod.snd (𝓝 z) (𝓝 (0:E N)) := hn ▸ continuousAt_snd
    filter_upwards [ht.eventually hσ.2.1] with x hx
    simp [hx]
  exact (hσ.1.contDiffAt.comp _ contDiffAt_snd).mul
    ((hcs i).contDiffAt ((U.isOpen.prod isOpen_ne).mem_nhds ⟨hz.1,hn⟩))

lemma highData {χ : E N → ℂ} (hc : FrequencyCutoff χ)
    {m : E d × E N → ℂ} (hm : ContDiff ℝ ∞ m)
    (h : localizedCleanPhase U Ω φ e Λ μ a) :
    localizedCleanPhase U Ω φ e Λ μ (high χ m a) := by
  have ha : tsupport (high χ m a) ⊆ tsupport a := tsupport_mul_subset_right
  refine ⟨h.1,h.2.1,highClassical hc hm h.2.2.1,?_,?_⟩
  · obtain ⟨K,hK,hs,ht⟩ := h.2.2.2.1
    exact ⟨K,hK,hs,fun z hz => ht z (ha hz)⟩
  · intro p hp
    rw [show stationaryFiber Ω φ p ∩ tsupport (high χ m a) =
        (stationaryFiber Ω φ p ∩ tsupport a) ∩ tsupport (high χ m a) by
          ext z; exact ⟨fun h => ⟨⟨h.1,ha h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩]
    exact (h.2.2.2.2 p hp).inter_right (isClosed_tsupport _)

lemma topHigh {χ : E N → ℂ} (hc : FrequencyCutoff χ)
    {m a₀ a₁ : E d × E N → ℂ} (ha : TopTerm U μ a a₀)
    (hb : TopTerm U μ (high χ m a) a₁)
    {z : E d × E N} (hz : z ∈ unitDomain U N) :
    a₁ z = m (dir z) * a₀ z := by
  obtain ⟨T,hT⟩ := highFormula (d := d) hc
  refine tendsto_nhds_unique (hb z.1 hz.1 z.2 hz.2) ?_
  refine Tendsto.congr' ?_ ((ha z.1 hz.1 z.2 hz.2).const_mul (m (dir z))) 
  filter_upwards [eventually_gt_atTop (T / ‖z.2‖),eventually_gt_atTop (0:ℝ)] with R hr hp
  have ht : T < ‖R • z.2‖ := by
    rw [norm_smul,Real.norm_of_nonneg hp.le]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hz.2)).mp hr
  change m (dir z) * ((R ^ (-μ) : ℝ) • a (z.1,R • z.2)) = (R ^ (-μ) : ℝ) • high χ m a (z.1,R • z.2)
  rw [hT m a (z.1,R • z.2) ht,dirScale hp z,Complex.real_smul,Complex.real_smul,mul_left_comm]

end HighFrequencies

/-! ## Restricting to a cone with nonzero projected covectors -/

section Projection

open private liftDiff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedCoordinates

def stretch (q : Cot (E d)) (r : ℝ) : Cot (E d) := (q.1,r • q.2)
def directions (V : Set (Cot (E d))) : Set (Cot (E d)) :=
  {q | ∃ r : ℝ, 0 < r ∧ stretch q r ∈ V}
def safe (Ω : Set (E d × E N)) (φ : E d × E N → ℝ) (V : Set (Cot (E d))) :=
  {u ∈ Ω | u ∈ criticalSet Ω φ → phaseLift φ u ∈ directions V}

variable {V L : Set (Cot (E d))}

lemma directions_scale {u : Cot (E d)} {r : ℝ} (hr : 0 < r) (hu : u ∈ directions V) :
    stretch u r ∈ directions V := by
  obtain ⟨s,hs,he⟩ := hu
  refine ⟨s/r,by positivity,?_⟩
  simpa [stretch,smul_smul,hr.ne'] using he

lemma criticalScale' (h : IsPhase Ω φ) {q} (hq : q ∈ criticalSet Ω φ)
    {r : ℝ} (hr : 0 < r) :
    phaseLift φ (q.1,r • q.2) = stretch (phaseLift φ q) r :=
  Prod.ext rfl (criticalScale h hq hr).2

lemma safePhase (h : IsPhase Ω φ) (hv : IsOpen V) :
    IsPhase (safe Ω φ V) φ := by
  refine ⟨⟨?_,?_⟩,h.2.1.mono (fun _ hz => hz.1),fun q hq => h.2.2 q hq.1⟩
  · rw [isOpen_iff_mem_nhds]
    intro z hz
    by_cases hc : z ∈ criticalSet Ω φ
    · obtain ⟨r,hr,he⟩ := hz.2 hc
      have ht : ContinuousAt (fun q => stretch (phaseLift φ q) r) z := by
        have c := (liftDiff h hz.1).1.continuousAt
        exact c.fst.prodMk ((continuousAt_const (y := r)).smul c.snd)
      filter_upwards [h.1.1.eventually_mem hz.1,ht.eventually (hv.eventually_mem he)] with u hu hm
      exact ⟨hu,fun _ => ⟨r,hr,hm⟩⟩
    have ne : (fun j => phasePartial φ j z) ≠ 0 :=
      fun e => hc ⟨hz.1,fun j => congrFun e j⟩
    filter_upwards [h.1.1.eventually_mem hz.1,
      (liftDiff h hz.1).2.continuousAt.eventually (eventually_ne_nhds ne)] with u hu hn
    exact ⟨hu,fun e => (hn (funext e.2)).elim⟩
  intro z hz
  refine ⟨(h.1.2 z hz.1).1,fun r hr => ⟨(h.1.2 z hz.1).2 r hr,?_⟩⟩
  intro hc
  have hc' : z ∈ criticalSet Ω φ := by
    simpa [smul_smul,hr.ne'] using (criticalScale h hc (inv_pos.mpr hr)).1
  rw [criticalScale' h hc' hr]
  exact directions_scale hr (hz.2 hc')

lemma safeProjected (A : E d →L[ℝ] I) (hv : ∀ y ∈ V, (project I J A y).2 ≠ 0) :
    projected J (safe Ω φ V) φ := by
  intro z hz he
  obtain ⟨r,hr,hm⟩ := hz.1.2 ⟨hz.1.1,hz.2⟩
  apply hv _ hm
  change r • (phaseLift φ z).2.comp J.subtypeL = 0
  rw [he,smul_zero]

lemma chooseMask (h : localizedCleanPhase U Ω φ e Λ μ a) (hv : IsOpen V)
    (hl : IsCompact L) (hs : L ⊆ V) (hn : ∀ y ∈ L, y.2 ≠ 0) :
    ∃ m : E d × E N → ℂ, ContDiff ℝ ∞ m ∧ HasCompactSupport m ∧
      tsupport m ⊆ safe Ω φ V ∧
      ∀ u ∈ criticalSet Ω φ, phaseLift φ u ∈ directions L →
        ((u ∈ tsupport a → ∀ᶠ z in 𝓝 (dir u), m z = 1) ∧
        ∀ a₀, TopTerm U μ a a₀ → m (dir u) * a₀ u = a₀ u) := by
  obtain ⟨K,hk,hsub,ha⟩ := h.2.2.2.1
  have hp := h.2.1.1
  have nz (u) (hu : u ∈ criticalSet Ω φ) : (phaseLift φ u).2 ≠ 0 :=
    (h.2.1.2.2.2.1 _ (h.2.1.2.2.1 ▸ Set.mem_image_of_mem _ hu)).1
  have hc : IsCompact (K ∩ criticalSet Ω φ) := by
    let F := fun u j => phasePartial φ j u
    have hf : ContinuousOn F K := fun u hu =>
      (liftDiff hp (hsub hu)).2.continuousAt.continuousWithinAt
    have he : K ∩ criticalSet Ω φ = K ∩ F ⁻¹' {0} := by
      ext u
      exact ⟨fun hu => ⟨hu.1,funext hu.2.2⟩,
        fun hu => ⟨hu.1,hsub hu.1,fun j => congrFun (show F u = 0 from hu.2) j⟩⟩
    rw [he]
    exact compactRestriction hk hf isClosed_singleton
  let F := fun y : Cot (E d) => stretch y ‖y.2‖⁻¹
  have cf (y : Cot (E d)) (he : y.2 ≠ 0) : ContinuousAt F y :=
    continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.mpr he)).smul
      continuousAt_snd)
  let D := (K ∩ criticalSet Ω φ) ∩ (F ∘ phaseLift φ) ⁻¹' (F '' L)
  have hd : IsCompact D := compactRestriction hc
    (fun z hz => ((cf _ (nz _ hz.2)).comp (liftDiff hp hz.2.1).1.continuousAt).continuousWithinAt)
    (hl.image_of_continuousOn (fun y hy => (cf _ (hn y hy)).continuousWithinAt)).isClosed
  have ds : D ⊆ safe Ω φ V := by
    rintro z ⟨hz,y,hy,eq⟩
    refine ⟨hz.2.1,fun _ => ?_⟩
    have hy' := norm_pos_iff.mpr (hn y hy)
    have hz' := norm_pos_iff.mpr (nz z hz.2)
    refine ⟨‖y.2‖ * ‖(phaseLift φ z).2‖⁻¹,by positivity,?_⟩
    have e := congrArg (fun u => stretch u ‖y.2‖) eq.symm
    change stretch (F (phaseLift φ z)) _ = stretch (F y) _ at e
    have e' : stretch (phaseLift φ z) (‖y.2‖ * ‖(phaseLift φ z).2‖⁻¹) = y := by
      simpa [F,stretch,smul_smul,hy'.ne'] using e
    rw [e']; exact hs hy
  obtain ⟨M,hM,hD,hMV⟩ := exists_compact_between hd (safePhase hp hv).1.1 ds
  obtain ⟨m,hm,km,sm,em⟩ := cutoffOn hM (safePhase hp hv).1.1 hMV
  refine ⟨m,hm,km,sm,?_⟩
  intro u hu hdir
  have hz := (hp.1.2 _ hu.1).1
  have hunit (hku : dir u ∈ K) : ∀ᶠ z in 𝓝 (dir u), m z = 1 := by
    have hr := inv_pos.mpr (norm_pos_iff.mpr hz)
    have hdu : dir u ∈ criticalSet Ω φ := (criticalScale hp hu hr).1
    have hm' : phaseLift φ (dir u) ∈ directions L := by
      unfold dir; rw [criticalScale' hp hu hr]; exact directions_scale hr hdir
    obtain ⟨r,rp,hx⟩ := hm'
    have hm'' : dir u ∈ D := by
      refine ⟨⟨hku,hdu⟩,_,hx,?_⟩
      simp [F,stretch,norm_smul,Real.norm_of_nonneg rp.le,smul_smul,rp.ne']
    filter_upwards [mem_interior_iff_mem_nhds.mp (hD hm'')] with z hz
    exact em z hz
  refine ⟨fun ha' => hunit (ha _ ha' hz),?_⟩
  intro a₀ ht
  by_cases h0 : a₀ u = 0
  · simp [h0]
  have hku : dir u ∈ K := by
    by_contra hn'
    apply h0
    apply tendsto_nhds_unique (ht _ (h.1 hu.1).1 _ hz)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    have he : a (u.1,R • u.2) = 0 := by
      by_contra he'
      have hk' : dir (u.1,R • u.2) ∈ K := ha _ (subset_tsupport _ he') (smul_ne_zero hR.ne' hz)
      rw [dirScale hR] at hk'
      exact hn' hk'
    rw [he,smul_zero]
  rw [(hunit hku).self_of_nhds,one_mul]

end Projection

/-! ## The low frequency term and the discarded directions -/

section SmoothCorrection

lemma positiveN (h : IsCleanPhase Ω φ e Λ) (hne : Λ.Nonempty) : 0 < N := by
  rw [← h.2.2.1] at hne
  obtain ⟨u,hu⟩ := Set.image_nonempty.mp hne
  have hz := (h.1.1.2 _ hu.1).1
  apply Nat.pos_of_ne_zero
  rintro rfl
  exact hz (Subsingleton.elim _ _)

lemma smallCut (N : ℕ) : ∃ χ : E N → ℂ, FrequencyCutoff χ ∧ ∀ u ∈ tsupport χ, ‖u‖ ≤ 1 := by
  obtain ⟨χ,hχ,hk,hs,he⟩ := cutoffOn (isCompact_closedBall (0:E N) (1/2))
    (Metric.isOpen_ball (x := 0) (ε := 1)) (Metric.closedBall_subset_ball (by norm_num))
  exact ⟨χ,⟨hχ,hk,(Metric.eventually_nhds_iff_ball.mpr ⟨(1:ℝ)/2,by norm_num,fun x hx =>
    he x (Metric.ball_subset_closedBall hx)⟩)⟩, fun u hu => by
      simpa using (Metric.mem_ball.mp (hs hu)).le⟩

lemma largeCut (N : ℕ) : ∃ χ : E N → ℂ, FrequencyCutoff χ ∧ ∀ u, ‖u‖ ≤ 1 → χ u = 1 := by
  obtain ⟨χ,hχ,hk,_,he⟩ := cutoffOn (isCompact_closedBall (0:E N) 1)
    isOpen_univ (Set.subset_univ _)
  refine ⟨χ,⟨hχ,hk,?_⟩,fun u hu => he u (by simpa using hu)⟩
  filter_upwards [Metric.closedBall_mem_nhds (0:E N) one_pos] with u hu
  exact he u hu

lemma highSupport {m : E d × E N → ℂ} {χ : E N → ℂ} {u : E d × E N} (hn : u.2 ≠ 0)
    (hu : u ∈ tsupport (high χ m a)) : dir u ∈ tsupport m := by
  by_contra he
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hu
  filter_upwards [(dirSmooth hn).continuousAt.eventually
    (notMem_tsupport_iff_eventuallyEq.mp he)] with z hz
  simp [high,show m (dir z) = 0 from hz]

lemma angularHigh {χ : E N → ℂ} {m : E d × E N → ℂ} (hk : HasCompactSupport m)
    {D : Set (E d × E N)} (hs : tsupport m ⊆ D) : angularLocalization D (high χ m a) :=
  ⟨_,hk.isCompact,hs,fun _ hu hn => highSupport hn hu⟩

def correction (φ : E d × E N → ℝ) (a a' : E d × E N → ℂ) (F : E d → ℂ) :=
  ∀ χ : E N → ℂ, FrequencyCutoff χ → ∃ (f : ℝ → E d → ℂ) (K : Set (E d)),
    IsCompact K ∧ TendstoUniformly f F (𝓝[>] 0) ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ContDiff ℝ ∞ (f ε) ∧ tsupport (f ε) ⊆ K ∧
      phaseCutoffKernel φ a χ ε = phaseCutoffKernel φ a' χ ε + f ε

lemma cutoffSplit (h : localizedCleanPhase U Ω φ e Λ μ a) (hne : Λ.Nonempty)
    {χ : E N → ℂ} (hc : FrequencyCutoff χ) {m : E d × E N → ℂ} (hm : ContDiff ℝ ∞ m)
    {τ : E N → ℂ} (ht : FrequencyCutoff τ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, phaseCutoffKernel φ a τ ε =
      phaseCutoffKernel φ (high χ m a) τ ε +
      (phaseCutoffKernel φ (high χ (1-m) a) τ ε + phaseCutoffKernel φ a χ 1) := by
  have hn := (positiveN h.2.1 hne).ne'
  have hM := highData hc hm h
  have hD := highData (m := 1-m) hc (contDiff_const.sub hm) h
  have hl : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x ∈ tsupport χ, τ (ε • x) = 1 := by
    obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff_ball.mp ht.2.2
    obtain ⟨M,hM⟩ := hc.2.1.isCompact.isBounded.exists_norm_le
    let B := max M 1
    have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
    have hb' (x) (hx : x ∈ tsupport χ) : ‖x‖ ≤ B := (hM x hx).trans (le_max_left _ _)
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (div_pos hδ hB)] with ε hε
    intro x hx
    apply hb
    rw [Metric.mem_ball,dist_zero_right,norm_smul]
    rw [Metric.mem_ball,dist_zero_right] at hε
    exact (mul_le_mul_of_nonneg_left (hb' _ hx) (norm_nonneg _)).trans_lt
      ((lt_div_iff₀ hB).mp hε)
  filter_upwards [hl.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε hε hpos
  funext x
  have hi {f : E d × E N → ℂ} (hf : localizedCleanPhase U Ω φ e Λ μ f)
      {τ : E N → ℂ} (ht : FrequencyCutoff τ) {r : ℝ} (hr : 0 < r) :
      Integrable (fun t => Complex.exp (Complex.I * (φ (x,t) : ℂ)) * (f (x,t) * τ (r • t))) := by
    simpa only [inv_inv] using innerIntegrable hf hn ht (inv_pos.mpr hr) x
  simp only [Pi.add_apply,phaseCutoffKernel,euclideanVolume,← mul_add]
  erw [← integral_add (hi hD ht hpos) (hi h hc one_pos),
    ← integral_add (hi hM ht hpos) ((hi hD ht hpos).add (hi h hc one_pos))]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  by_cases h0 : χ t = 0
  · simp only [Pi.add_apply,high,h0,one_smul,Pi.sub_apply,Pi.one_apply]
    ring
  simp only [Pi.add_apply,high,one_smul,hε t (subset_tsupport _ h0),Pi.sub_apply,Pi.one_apply]
  ring

lemma smoothCorrection (flat : FlatPhaseKernel.Expected.smoothLimit)
    (h : localizedCleanPhase U Ω φ e Λ μ a) (hne : Λ.Nonempty)
    {χ : E N → ℂ} (hc : FrequencyCutoff χ) (h1 : ∀ u, ‖u‖ ≤ 1 → χ u = 1)
    {m : E d × E N → ℂ} (hm : ContDiff ℝ ∞ m)
    (hon : ∀ u ∈ criticalSet Ω φ ∩ tsupport a, ∀ᶠ z in 𝓝 (dir u), m z = 1) :
    ∃ F : E d → ℂ, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ correction φ a (high χ m a) F := by
  let b := high χ (1-m) a
  have hb : localizedCleanPhase U Ω φ e Λ μ b := highData hc (contDiff_const.sub hm) h
  have hz (u : E d × E N) (hu : ‖u.2‖ ≤ 1) : b u = 0 := by simp [b,high,h1 _ hu]
  have ho (u) (hu : u ∈ criticalSet Ω φ) (_ : 1 < ‖u.2‖) : u ∉ tsupport b := by
    intro he
    have ha : u ∈ tsupport a := tsupport_mul_subset_right he
    have hs := highSupport (h.2.1.1.1.2 _ hu.1).1 he
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hs
    filter_upwards [hon _ ⟨hu,ha⟩] with z he
    simp [he]
  obtain ⟨F,K,hF,kF,hK,_,ht⟩ := flat (positiveN h.2.1 hne) h.1 h.2.1
    hb.2.2.1.1 hb.2.2.2.1 hz ⟨1,one_pos,ho⟩
  let L := phaseCutoffKernel φ a χ 1
  obtain ⟨cl,kl⟩ := cutoffKernelRegular h hne _ hc 1 one_pos
  refine ⟨F+L,hF.add cl,kF.add kl,?_⟩
  intro τ hτ
  refine ⟨fun ε => phaseCutoffKernel φ b τ ε + L,K ∪ tsupport L,hK.union kl.isCompact,?_,?_⟩
  · rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    filter_upwards [Metric.tendstoUniformly_iff.mp (ht τ hτ).2 δ hδ] with ε hε
    intro x; simpa using hε x
  filter_upwards [cutoffSplit h hne hc hm hτ,self_mem_nhdsWithin] with ε he hp
  exact ⟨(cutoffKernelRegular hb hne _ hτ ε hp).1.add cl,(tsupport_add _ _).trans
    (Set.union_subset_union (fun _ hs => (ht τ hτ).1 ε hp hs) (Set.Subset.refl _)),he⟩

end SmoothCorrection

/-! ## Partial Fourier transform of a compact smooth correction -/

section RapidDecay

open Mixed.Localization
open private Family Family.mk Amp Amp.mk Sep osc oscData allJets fixedJets wave
  from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization

structure Rapid {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ℝ → P → ℂ) : Prop where
  smooth : ∀ R : ℝ, 1 ≤ R → ContDiff ℝ ∞ (F R)
  bound : ∀ j M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ p,
      jetNorm j (F R) p ≤ C * (R^M)⁻¹

def ft (F : E d → ℂ) (p : Coord I J) :=
  ∫ y : J, Complex.exp (-Complex.I * p.2 y) * F ((p.1 : E d) + y)

def removePhase (s R : ℝ) := Complex.exp (-Complex.I * R * s)

theorem compactRapid {F : E d → ℂ} (hf : ContDiff ℝ ∞ F) (hk : HasCompactSupport F)
    {W : Set (Coord I J)} (ho : IsOpen W) (hn : W ⊆ punctured I J)
    {S : Coord I J → ℝ} (hs : ContDiffOn ℝ ∞ S W)
    {K : Set (Coord I J)} (hK : IsCompact K) (hsub : K ⊆ W) :
    ∃ G : ℝ → Coord I J → ℂ, Rapid G ∧ ∀ R : ℝ, ∀ p ∈ K,
      G R p = removePhase (S p) R * ft F (scale p R) := by
  obtain ⟨b,hb,kb,sb,eb⟩ := cutoffOn hK ho hsub
  obtain ⟨m,hm,km,_,em⟩ := cutoffOn (isCompact_singleton (x := (0:ℝ))) isOpen_univ
    (Set.subset_univ _)
  let X := (Coord I J × J) × ℝ
  let Φ := fun z : X => -(z.1.1.2 z.1.2 + S z.1.1)
  let a := fun z : X => b z.1.1 * m z.2 * F ((z.1.1.1 : E d) + (z.1.2 : E d))
  let O : Set X := {z | z.1.1 ∈ W}
  have opened : IsOpen O := ho.preimage continuous_fst.fst
  have hΦ : ContDiffOn ℝ ∞ Φ O :=
    ((contDiffOn_fst.fst.snd.clm_apply contDiffOn_fst.snd).add
      (hs.comp contDiffOn_fst.fst (fun _ hz => hz))).neg
  have ha : ContDiff ℝ ∞ a :=
    ((hb.comp contDiff_fst.fst).mul (hm.comp contDiff_snd)).mul
      (hf.comp ((I.subtypeL.contDiff.comp contDiff_fst.fst.fst).add
        (J.subtypeL.contDiff.comp contDiff_fst.snd)))
  let Y := (fun z : E d × Coord I J => z.1 - (z.2.1 : E d)) '' (tsupport F ×ˢ tsupport b)
  have hY : IsCompact Y := (hk.isCompact.prod kb.isCompact).image (by fun_prop)
  have hi : Isometry (Subtype.val : J → E d) := fun _ _ => rfl
  let D := (tsupport b ×ˢ ((Subtype.val : J → E d) ⁻¹' Y)) ×ˢ tsupport m
  have hd : IsCompact D := (kb.isCompact.prod (hi.isClosedEmbedding.isCompact_preimage hY)).prod
    km.isCompact
  have sa : tsupport a ⊆ D := by
    apply closure_minimal _ hd.isClosed
    rintro ⟨⟨p,y⟩,t⟩ hz
    have hx := subset_tsupport b (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
    have hy := subset_tsupport F (right_ne_zero_of_mul hz)
    exact ⟨⟨hx,⟨(_,p),⟨hy,hx⟩,by simp⟩⟩,subset_tsupport m
      (right_ne_zero_of_mul (left_ne_zero_of_mul hz))⟩
  have so : D ⊆ O := fun _ hz => sb hz.1.1
  let t := fun _ : Set.Ici (1:ℝ) => (0:ℝ)
  let r := fun i : Set.Ici (1:ℝ) => i.val
  have h : Family D D O Φ t r := Family.mk hd opened so hΦ (fun _ _ hx => hx) (fun i => i.2)
  have hA : Amp D D O (fun _ : Set.Ici (1:ℝ) => a) :=
    Amp.mk (fun _ => sa) (fun _ => ha.contDiffOn) (fixedJets hd opened so ha.contDiffOn)
  have sep : Sep D Φ t := by
    obtain ⟨c,hc,hc'⟩ := kb.isCompact.exists_forall_le'
      (f := fun p => ‖p.2‖) continuous_snd.norm.continuousOn
      (fun p hp => norm_pos_iff.mpr (show p.2 ≠ 0 from hn (sb hp)))
    refine ⟨c,hc,?_⟩
    intro i p y hy
    have he : fderiv ℝ (fun u => Φ ((p,u),t i)) y = -p.2 :=
      ((p.2.hasFDerivAt.add_const (S p)).neg).fderiv
    rw [he]; exact (hc' p hy.1.1).trans_eq (norm_neg p.2).symm
  refine ⟨fun R => osc volume Φ a 0 R,⟨fun R hR => (oscData volume h hA ⟨R,hR⟩).1,?_⟩,?_⟩
  · intro j M
    obtain ⟨C,hC,hb'⟩ := allJets volume h hA sep j M
    exact ⟨C,hC,fun R hR => hb' ⟨R,hR⟩⟩
  intro R p hp
  unfold osc ft removePhase
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [wave,Φ,a,eb p hp,em _ rfl,one_mul,scale,smul_apply,
    smul_eq_mul,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_add,← mul_assoc,← Complex.exp_add]
  congr 2
  ring

end RapidDecay

/-! ## The full symbol and compact frequency windows -/

section FourierInversion

variable {a' : E d × E N → ℂ} {F : E d → ℂ} {W : Set (Coord I J)} {S : Coord I J → ℝ}
def totalSymbol (φ : E d × E N → ℝ) (a' : E d × E N → ℂ) (S : Coord I J → ℝ)
    (F : E d → ℂ) (p : Coord I J) :=
  (partialLimit φ a' p + ft F p) / conversion d (finrank ℝ J) (S p)

lemma totalSmooth (h : localizedCleanPhase U Ω φ e Λ μ a') (hne : Λ.Nonempty)
    (hj : RestrictedProjection J Ω φ a') (hF : ContDiff ℝ ∞ F) (hk : HasCompactSupport F)
    (hw : W ⊆ punctured I J) (hs : ContDiffOn ℝ ∞ S (rays W)) :
    ContDiffOn ℝ ∞ (totalSymbol φ a' S F) (rays W) := by
  have hr : rays W ⊆ punctured I J := by
    rintro _ ⟨p,hp,r,rp,rfl⟩
    exact smul_ne_zero rp.ne' (show p.2 ≠ 0 from hw hp)
  have hconv : ContDiffOn ℝ ∞ (fun p => conversion d (finrank ℝ J) (S p)) (rays W) :=
    contDiffOn_const.mul (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn hs)).cexp
  unfold totalSymbol
  simp only [div_eq_mul_inv]
  exact (((partialSmooth h hne hj).mono hr).add
    (smoothPartial hF hk).contDiffOn).mul (hconv.inv (fun _ _ => conversion_ne_zero _ _ _))

lemma totalInversion (h : localizedCleanPhase U Ω φ e Λ μ a)
    (ha' : localizedCleanPhase U Ω φ e Λ μ a') (hne : Λ.Nonempty)
    (hj : RestrictedProjection J Ω φ a') (hF : ContDiff ℝ ∞ F)
    (hc : correction φ a a' F) (hw : W ⊆ punctured I J) (S : Coord I J → ℝ) :
    Inversion φ a W S (totalSymbol φ a' S F) := by
  have hr : rays W ⊆ punctured I J := by
    rintro _ ⟨p,hp,r,rp,rfl⟩
    exact smul_ne_zero rp.ne' (show p.2 ≠ 0 from hw hp)
  apply inversionOfTransform (sliceRegular h hne)
  intro χ hχ x
  obtain ⟨f,K,hK,ht,he⟩ := hc χ hχ
  let L : J → E d := fun y => (x:E d) + y
  have hl : Isometry L := Isometry.of_dist_eq fun y z => by
    simp only [L,dist_add_left]
    rfl
  let Y := L ⁻¹' K
  have hy : IsCompact Y := hl.isClosedEmbedding.isCompact_preimage hK
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
  let Z := Y.indicator (fun _ => B+1)
  have iz : Integrable Z :=
    (integrableOn_const (μ := volume) (C := B+1) hy.measure_lt_top.ne).integrable_indicator hy.measurableSet
  let η := InnerProductSpace.toDual ℝ J
  let D := fun ε (v y : J) => Complex.exp (-Complex.I * (η v y : ℂ)) * f ε (L y)
  have hd : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ v, (Continuous (D ε v) ∧ ∀ y, ‖D ε v y‖ ≤ Z y) ∧
      transform (slice (J := J) φ a χ x ε) v =
        transform (slice (J := J) φ a' χ x ε) v + ∫ y, D ε v y := by
    filter_upwards [he,Metric.tendstoUniformly_iff.mp ht 1 one_pos,
      sliceRegular (J := J) ha' hne χ hχ x] with ε he' ht' hi
    intro v
    have c : Continuous (D ε v) :=
      (show Continuous (fun y => Complex.exp (-Complex.I * (η v y : ℂ))) by fun_prop).mul
        (he'.1.continuous.comp hl.continuous)
    have b (y) : ‖D ε v y‖ ≤ Z y := by
      simp only [D,norm_mul,Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.I_re,
        Complex.ofReal_im,zero_mul,mul_zero,sub_zero,neg_zero,Real.exp_zero,one_mul]
      by_cases hy : y ∈ Y
      · rw [show Z y = B+1 from Set.indicator_of_mem hy _]
        have e := ht' (L y)
        rw [dist_comm,dist_eq_norm_sub] at e
        linarith [hB _ (show L y ∈ K from hy),norm_sub_norm_le (f ε (L y)) (F (L y))]
      · have h0 := image_eq_zero_of_notMem_tsupport (f := f ε) (x := L y) (fun h => hy (he'.2.1 h))
        simp [Z,h0,hy]
    refine ⟨⟨c,b⟩,?_⟩
    have di := iz.mono' c.aestronglyMeasurable (Eventually.of_forall b)
    have ii : Integrable (fun y : J => Complex.exp (-Complex.I * inner ℝ v y) *
        slice φ a' χ x ε y) := by
      apply hi.2.mono
      · exact ((show Continuous (fun y : J => Complex.exp (-Complex.I * inner ℝ v y))
          by fun_prop).mul hi.1).aestronglyMeasurable
      filter_upwards with y
      simp [Complex.norm_exp]
    unfold transform
    rw [← integral_add ii di]
    apply integral_congr_ae
    filter_upwards with y
    unfold slice
    rw [he'.2.2,Pi.add_apply,mul_add]
    rfl
  constructor
  · intro v hv
    let p := (x,η v)
    have h₁ := (partialConvergence ha' hne hj (isCompact_singleton (x := p))
      (Set.singleton_subset_iff.mpr (hr hv)) hχ).1 p rfl
    have h₂ := h₁.comp tendsto_inv_nhdsGT_zero
    simp only [Function.comp_def,partialTransform,inv_inv] at h₂
    have h₃ : Tendsto (fun ε => ∫ y, D ε v y) (𝓝[>] 0) (𝓝 (ft F p)) :=
      tendsto_integral_filter_of_dominated_convergence Z
        (hd.mono fun ε hε => (hε v).1.1.aestronglyMeasurable)
        (hd.mono fun ε hε => Eventually.of_forall (hε v).1.2) iz
        (Eventually.of_forall fun y => (ht.tendsto_at (L y)).const_mul _)
    change Tendsto _ _ (𝓝 (conversion d (finrank ℝ J) (S p) *
      ((partialLimit φ a' p + ft F p) / conversion d (finrank ℝ J) (S p))))
    rw [mul_div_cancel₀ _ (conversion_ne_zero _ _ _)]
    exact (h₂.add h₃).congr' (hd.mono fun _ hε => (hε v).2.symm)
  · intro T kt st
    obtain ⟨C,hC⟩ := partialBound ha' hne hj hχ x kt (fun v hv => hr (st v hv))
    refine ⟨C + ∫ y, Z y,?_⟩
    filter_upwards [hC,hd] with ε hε hε'
    intro v hv
    rw [(hε' v).2]
    exact (norm_add_le _ _).trans (add_le_add (hε v hv)
      (norm_integral_le_of_norm_le iz (Eventually.of_forall (hε' v).1.2)))

end FourierInversion

/-! ## Scaling of the partially transformed integral -/

section TwoScales

open Shells Mixed.Localization
open private delta delta_annular from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open private inputData waveData factor osc wave weight scaledAmp phase readPoint sliceInt
  from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization

variable {χ : E N → ℂ} {W : Set (Coord I J)} {S : Coord I J → ℝ}
  {ρ : Param I J N → ℝ} {b : Patch I J N → ℂ}

def localizedWave (φ : E d × E N → ℝ) (a : E d × E N → ℂ)
    (S : Coord I J → ℝ) (ρ : Param I J N → ℝ) (R : ℝ) (p : Coord I J) (u : J × E N) :=
  phaseWave φ S R (p,u) * (↑(ρ (p,u)) * a ((Normal.point p u).1,R • u.2))

def batch (φ : E d × E N → ℝ) (a : E d × E N → ℂ)
    (S : Coord I J → ℝ) (ρ : Param I J N → ℝ) (χ : E N → ℂ)
    (L R : ℝ) (p : Coord I J) :=
  (R ^ N : ℝ) • ∫ u : J × E N, localizedWave φ a S ρ R p u * χ (L⁻¹ • R • u.2)

lemma batchRegular {c : ℕ → E d × E N → ℂ} (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hc : Profiles U μ a c) (hr : Bump ρ) (hs : ∀ z ∈ tsupport ρ, readInput z ∈ Ω)
    (hχ : Continuous χ) (L : ℝ) {R : ℝ} (hR : 1 ≤ R) (p : Coord I J) :
    Integrable (fun u : J × E N => localizedWave φ a S ρ R p u * χ (L⁻¹ • R • u.2))
      (volume.prod volume) := by
  obtain ⟨hf,hk,_⟩ := waveRegular h.2.1.1 h.1 hc hr hs S hR p
  have hp := zero_lt_one.trans_le hR
  let F := fun u => phaseWave φ S R (p,u) * (↑(ρ (p,u)) * sample a μ R (Normal.point p u))
  have eq : localizedWave φ a S ρ R p = (R ^ μ : ℝ) • F := by
    funext u
    simp only [localizedWave,Pi.smul_apply,F,sample,Complex.real_smul,Real.rpow_neg hp.le,
      Complex.ofReal_inv]
    have hn : (↑(R ^ μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos hp μ).ne'
    field_simp
    rfl
  rw [eq]
  exact ((hf.continuous.const_smul (R ^ μ)).mul
    (hχ.comp (show Continuous (fun u : J × E N => L⁻¹ • R • u.2) by fun_prop))).integrable_of_hasCompactSupport
      (hk.smul_left.mul_right)

lemma scaleIntegral {R : ℝ} (hR : 0 < R) (G : E N → ℂ) :
    (∫ θ, G θ) = (R ^ N : ℝ) • ∫ u, G (R • u) := by
  simpa [smul_inv_smul₀ hR.ne', E] using
    Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (E N))
      (fun u => G (R • u)) hR.le

lemma twoScales {R L : ℝ} (hR : 0 < R) (hL : 0 < L) (G : E N → ℂ) :
    (R ^ N : ℝ) • (∫ θ, G θ) = (L ^ N : ℝ) • ∫ u, G ((L/R) • u) := by
  have h := scaleIntegral hR (fun u => G (R⁻¹ • u))
  rw [scaleIntegral hL] at h
  simp only [inv_smul_smul₀ hR.ne',smul_smul,← div_eq_inv_mul] at h
  exact h.symm

def Matches (a : E d × E N → ℂ) (χ : E N → ℂ) (ρ : Param I J N → ℝ)
    (b : Patch I J N → ℂ) (p : Coord I J) :=
  ∀ (L R : ℝ), 0 < L → 0 < R → ∀ u : J × E N,
    a ((Normal.point p u).1,L • u.2) * b ((p,u),L/(L+R)) =
      a ((Normal.point p u).1,L • u.2) * χ u.2 * (1 - ↑(ρ (p,u.1,(L/R) • u.2)))

lemma exponentialEq (h : IsPhase Ω φ) {p : Coord I J} {u : J × E N}
    (hu : Normal.point p u ∈ Ω) (S : Coord I J → ℝ)
    {L R : ℝ} (hl : 0 < L) (hr : 0 < R) :
    let e := removePhase (S p) R * Complex.exp (-Complex.I * ↑((scale p R).2 u.1)) *
      Complex.exp (Complex.I * ↑(φ ((Normal.point p u).1,L • u.2)))
    e = Complex.exp (Complex.I * ↑(L+R) * ↑(reduced I J φ S (L/(L+R)) p u)) ∧
    e = phaseWave φ S R (p,u.1,(L/R) • u.2) := by
  dsimp only [removePhase,scale,phaseWave,Normal.phase,reduced,point,Normal.point]
  have h₁ := h.2.2 (Normal.point p u) hu L hl
  have h₂ := h.2.2 (Normal.point p u) hu (L/R) (by positivity)
  simp only [Normal.point] at h₁ h₂
  rw [h₁,h₂,← Complex.exp_add,← Complex.exp_add]
  simp only [smul_apply,smul_eq_mul]
  have hn : (L:ℂ)+R ≠ 0 := by exact_mod_cast (show L+R ≠ 0 by positivity)
  have hr' : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  constructor <;> congr 1 <;> push_cast <;> field_simp <;> ring

end TwoScales

/-! ## Separation of the stationary integral from a shell -/

section ShellIdentity

open Shells Mixed.Localization
open private delta delta_annular from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open private inputData waveData factor osc wave weight scaledAmp phase readPoint sliceInt
  from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization

variable {χ : E N → ℂ} {W : Set (Coord I J)} {S : Coord I J → ℝ}
  {ρ : Param I J N → ℝ} {b : Patch I J N → ℂ}

lemma combineIntegrals {L R : ℝ} (hl : 0 < L) (hr : 0 < R)
    {F G : J × E N → ℂ} (hf : Integrable F (volume.prod volume))
    (hg : Integrable G (volume.prod volume)) :
    (L ^ N : ℝ) • (∫ u, F u) + (R ^ N : ℝ) • (∫ u, G u) =
      (L ^ N : ℝ) • ∫ y, ∫ om, F (y,om) + G (y,(L/R) • om) := by
  change _ • (∫ u, F u ∂(volume.prod volume)) + _ • (∫ u, G u ∂(volume.prod volume)) = _
  erw [integral_prod F hf,integral_prod G hg,← integral_smul,← integral_smul,← integral_smul,
    ← integral_add (hf.integral_prod_left.smul (L^N)) (hg.integral_prod_left.smul (R^N))]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae,hg.prod_right_ae] with y hfy hgy
  have hi := hgy.comp_smul (show L/R ≠ 0 by positivity)
  simp only [Pi.smul_apply]
  rw [twoScales hr hl,← smul_add,integral_add hfy hi]

def shellWave (φ : E d × E N → ℝ) (a : E d × E N → ℂ) (S : Coord I J → ℝ)
    (b : Patch I J N → ℂ) (L R : ℝ) (p : Coord I J) (u : J × E N) :=
  Complex.exp (Complex.I * ↑(L+R) * ↑(reduced I J φ S (L/(L+R)) p u)) *
    (a ((Normal.point p u).1,L • u.2) * b ((p,u),L/(L+R)))

lemma shellIntegrable' (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hw : IsOpen W) (hs : ContDiffOn ℝ ∞ S W) (hb : Localized I J Ω φ W b)
    {L R : ℝ} (hl : 1 ≤ L) (hr : 1 ≤ R) (p : Coord I J) :
    Integrable (shellWave φ a S b L R p) (volume.prod volume) := by
  obtain ⟨H,A⟩ := inputData (L := fun _ : Unit => L) (R := fun _ => R)
    h.2.1.1 h.1 h.2.2.1.1 hw hs hb (fun _ => hl) (fun _ => hr)
  obtain ⟨hf,hk⟩ := waveData H A ()
  let F := wave (phase φ S) (weight a μ b L) (L/(L+R)) (L+R)
  have hi : Integrable (fun u => F (p,u)) (volume.prod volume) :=
    sliceInt (volume.prod volume) hf hk p
  have eq : shellWave φ a S b L R p = fun u => (L ^ μ : ℝ) • F (p,u) := by
    funext u
    have hp := zero_lt_one.trans_le hl
    change _ = (L ^ μ : ℝ) • (Complex.exp (Complex.I * ↑(L+R) *
      ↑(reduced I J φ S (L/(L+R)) p u)) * (((L ^ (-μ) : ℝ) •
      a ((Normal.point p u).1,L • u.2)) * b ((p,u),L/(L+R))))
    simp only [shellWave,Complex.real_smul,Real.rpow_neg hp.le,Complex.ofReal_inv]
    have hn : (↑(L ^ μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos hp μ).ne'
    field_simp
  rw [eq]
  exact hi.smul (L^μ)

lemma shellIdentity {c : ℕ → E d × E N → ℂ} (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hc : Profiles U μ a c) (hw : IsOpen W) (hs : ContDiffOn ℝ ∞ S W) (hb : Localized I J Ω φ W b)
    (hr : Bump ρ) (hsρ : ∀ z ∈ tsupport ρ, readInput z ∈ Ω)
    (hχ : annular χ) {L R : ℝ} (hL : 1 ≤ L) (hR : 1 ≤ R) (p : Coord I J)
    (he : Matches a χ ρ b p) :
    removePhase (S p) R * partialTransform φ a χ L (scale p R) =
      phaseFactor d N * (shell I J volume φ a S b L R p + batch φ a S ρ χ L R p) := by
  have hl := zero_lt_one.trans_le hL
  have hp := zero_lt_one.trans_le hR
  have eq := combineIntegrals hl hp (shellIntegrable' h hw hs hb hL hR p)
    (batchRegular (S := S) h hc hr hsρ hχ.1.continuous L hR p)
  change _ = phaseFactor d N * ((L^N : ℝ) • (∫ u, shellWave φ a S b L R p u) +
      (R^N : ℝ) • (∫ u, localizedWave φ a S ρ R p u * χ (L⁻¹ • R • u.2)))
  rw [eq,partialTransform,Complex.real_smul,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  let z := (p.1:E d) + (y:E d)
  let G := fun θ : E N => Complex.exp (Complex.I * ↑(φ (z,θ))) * (a (z,θ) * χ (L⁻¹ • θ))
  change removePhase (S p) R * (Complex.exp (-Complex.I * (scale p R).2 y) *
    (phaseFactor (finrank ℝ (E d)) N * (∫ θ, G θ))) = _
  rw [scaleIntegral hl,show finrank ℝ (E d) = d by simp [E],Complex.real_smul]
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with om
  let u : J × E N := (y,om)
  have ea : a (z,L • om) * b ((p,(y,om)),L/(L+R)) =
      a (z,L • om) * χ om * (1 - ↑(ρ (p,y,(L/R) • om))) := he L R hl hp u
  have er : R • (L/R) • om = L • om := by rw [smul_smul,mul_div_cancel₀ _ hp.ne']
  simp only [G,shellWave,localizedWave,Normal.point,er,inv_smul_smul₀ hl.ne']
  unfold z at ea
  rw [ea]
  by_cases hz : a (z,L • om) = 0
  · unfold z at hz ⊢; simp [hz]
  by_cases hom : χ om = 0
  · simp [hom]
  have hn : om ≠ 0 := by rintro rfl; exact hom hχ.2.2.self_of_nhds
  obtain ⟨K,_,hk,ha⟩ := h.2.2.2.1
  have hm : dir (z,L • om) ∈ Ω :=
    hk (ha _ (subset_tsupport _ hz) (smul_ne_zero hl.ne' hn))
  rw [dirScale hl (z,om)] at hm
  have hu : Normal.point p u ∈ Ω := by
    simpa [dir,Normal.point,z,u,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)] using
      (h.2.1.1.1.2 _ hm).2 _ (norm_pos_iff.mpr hn)
  obtain ⟨e1,e2⟩ := exponentialEq h.2.1.1 hu S hl hp
  dsimp only [u,Normal.point] at e1 e2
  rw [← e1,← e2]
  unfold z
  ring

end ShellIdentity

/-! ## Summing the shell identities by telescoping -/

section ShellSeries

open Shells Mixed.Localization
open private delta delta_annular from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
variable {χ : E N → ℂ} {W : Set (Coord I J)} {S : Coord I J → ℝ}
  {ρ : Param I J N → ℝ} {b : Patch I J N → ℂ}

lemma batchDifference {c : ℕ → E d × E N → ℂ} (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hc : Profiles U μ a c) (hr : Bump ρ) (hs : ∀ z ∈ tsupport ρ, readInput z ∈ Ω)
    (hχ : FrequencyCutoff χ) (L : ℝ) {R : ℝ} (hR : 1 ≤ R) (p : Coord I J) :
    batch φ a S ρ χ (2*L) R p - batch φ a S ρ χ L R p =
      batch φ a S ρ (delta χ) L R p := by
  have hi l := batchRegular (S := S) h hc hr hs hχ.1.continuous l hR p
  unfold batch
  erw [← smul_sub,← integral_sub (hi (2*L)) (hi L)]
  simp only [delta,mul_inv,smul_smul,mul_sub,mul_assoc]
  rfl

def stationaryIntegral (φ : E d × E N → ℝ) (a : E d × E N → ℂ)
    (S : Coord I J → ℝ) (ρ : Param I J N → ℝ) (R : ℝ) (p : Coord I J) :=
  (R ^ N : ℝ) • ∫ u, localizedWave φ a S ρ R p u

lemma batchLimit (hr : Bump ρ) (hχ : FrequencyCutoff χ) (R : ℝ) (p : Coord I J) :
    ∀ᶠ n : ℕ in atTop, batch φ a S ρ χ (2^n) R p = stationaryIntegral φ a S ρ R p := by
  obtain ⟨B,hB⟩ := hr.compact.isCompact.exists_bound_of_continuousOn
    (f := fun z => R • z.2.2) (by fun_prop)
  obtain ⟨δ,hδ,hχ'⟩ := Metric.eventually_nhds_iff_ball.mp hχ.2.2
  have ht : Tendsto (fun n : ℕ => ((2:ℝ)^n)⁻¹ * B) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).mul_const B
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with n hn
  apply congrArg (fun x : ℂ => (R^N : ℝ) • x)
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : (p,u) ∈ tsupport ρ
  · have he : ((2:ℝ)^n)⁻¹ • R • u.2 ∈ Metric.ball (0:E N) δ := by
      rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left (hB _ hu) (by positivity)).trans_lt hn
    rw [hχ' _ he,mul_one]
  simp [localizedWave,image_eq_zero_of_notMem_tsupport hu]

lemma zeroCuts (hχ : ∀ u ∈ tsupport χ, ‖u‖ ≤ 1)
    (hz : ∀ z : E d × E N, ‖z.2‖ ≤ 1 → a z = 0)
    (R : ℝ) (p : Coord I J) :
    partialTransform φ a χ 1 (scale p R) = 0 ∧ batch φ a S ρ χ 1 R p = 0 := by
  have he (z : E d) (u : E N) : a (z,u) * χ u = 0 := by
    by_cases hu : u ∈ tsupport χ
    · rw [hz _ (hχ _ hu),zero_mul]
    rw [image_eq_zero_of_notMem_tsupport hu,mul_zero]
  constructor
  · simp [partialTransform,slice,phaseCutoffKernel,he]
  simp [batch,localizedWave,mul_assoc,he]

def tailSum (φ : E d × E N → ℝ) (a : E d × E N → ℂ) (S : Coord I J → ℝ)
    (b : Patch I J N → ℂ) (R : ℝ) (p : Coord I J) :=
  ∑' n : ℕ, shell I J volume φ a S b (2^n) R p

theorem seriesIdentity {c : ℕ → E d × E N → ℂ} (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hne : Λ.Nonempty) (hj : RestrictedProjection J Ω φ a)
    (hc : Profiles U μ a c) (hw : IsOpen W) (hs : ContDiffOn ℝ ∞ S W)
    (hb : Localized I J Ω φ W b)
    (hr : Bump ρ) (hsρ : ∀ z ∈ tsupport ρ, readInput z ∈ Ω)
    (hχ : FrequencyCutoff χ) (hχ0 : ∀ u ∈ tsupport χ, ‖u‖ ≤ 1)
    (hz : ∀ z : E d × E N, ‖z.2‖ ≤ 1 → a z = 0)
    {R : ℝ} (hR : 1 ≤ R) (p : Coord I J) (hp : p.2 ≠ 0)
    (he : Matches a (delta χ) ρ b p) :
    removePhase (S p) R * partialLimit φ a (scale p R) =
      phaseFactor d N * (tailSum φ a S b R p + stationaryIntegral φ a S ρ R p) := by
  let G := fun n : ℕ => partialTransform φ a χ (2^n) (scale p R)
  let H := fun n : ℕ => batch φ a S ρ χ (2^n) R p
  let F := fun n : ℕ => shell I J volume φ a S b (2^n) R p
  have hp' : scale p R ∈ punctured I J := smul_ne_zero (zero_lt_one.trans_le hR).ne' hp
  have hG : Tendsto G atTop (𝓝 (partialLimit φ a (scale p R))) :=
    ((partialConvergence h hne hj isCompact_singleton
      (Set.singleton_subset_iff.mpr hp') hχ).1 _ rfl).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have eq (n : ℕ) : removePhase (S p) R * (G (n+1) - G n) =
      phaseFactor d N * (F n + (H (n+1) - H n)) := by
    unfold G H
    rw [pow_succ',partialScale,partialSub h hne (scaledCut hχ (by norm_num : (0:ℝ) < 2))
      hχ (by positivity),batchDifference h hc hr hsρ hχ _ hR]
    exact shellIdentity h hc hw hs hb hr hsρ (delta_annular hχ)
      (one_le_pow₀ (by norm_num)) hR p he
  obtain ⟨_,hh⟩ := (localization I J (volume.prod volume) h.2.1.1 h.1 h.2.2.1.1
    hw hs hb).2.1 R hR
  have sm : Summable F := sumZero (X := Coord I J)
    (f := fun n => shell I J (volume.prod volume) φ a S b (2^n) R) (hh 0 p)
  apply tendsto_nhds_unique (hG.const_mul _)
  apply ((sm.hasSum.tendsto_sum_nat.add_const (stationaryIntegral φ a S ρ R p)).const_mul
    (phaseFactor d N)).congr'
  filter_upwards [batchLimit (φ := φ) (a := a) (S := S) hr hχ R p] with n hn
  have hh' := Finset.sum_congr (s₁ := Finset.range n) rfl (fun i _ => eq i)
  rw [← Finset.mul_sum,← Finset.mul_sum,Finset.sum_range_sub G,
    Finset.sum_add_distrib,Finset.sum_range_sub H] at hh'
  have e₀ := zeroCuts (φ := φ) (S := S) (ρ := ρ) hχ0 hz R p
  have g0 : G 0 = 0 := by simpa only [G,pow_zero] using e₀.1
  have h0 : H 0 = 0 := by simpa only [H,pow_zero] using e₀.2
  rw [g0,h0,sub_zero,sub_zero,show H n = _ from hn] at hh'
  exact hh'.symm

end ShellSeries

/-! ## Compactness and rescaling of the stationary set of the shells -/

section StationaryLocus

open Mixed.Localization
open private liftDiff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedCoordinates
open private projections from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.NormalQuadratic

variable {χ : E N → ℂ} {W P : Set (Coord I J)} {S : Coord I J → ℝ}
    {V : Set (Cot (E d))} {g : Coord I J → Cot (E d)}
    {ρ : Param I J N → ℝ} {b : Patch I J N → ℂ}
    {A : E d →L[ℝ] I} {B : E d →L[ℝ] J}

def rescalePoint (z : Patch I J N) : Param I J N :=
  (z.1.1,z.1.2.1,(z.2 / (1-z.2)) • z.1.2.2)

lemma rescaleSmooth {z : Patch I J N} (hz : z.2 ≠ 1) : ContDiffAt ℝ ∞ rescalePoint z := by
  have hn : 1 - z.2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  exact contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk
    ((contDiffAt_snd.div (contDiffAt_const.sub contDiffAt_snd) hn).smul contDiffAt_fst.snd.snd))

def shellCrit (Ω : Set (E d × E N)) (φ : E d × E N → ℝ)
    (b : Patch I J N → ℂ) :=
  {z ∈ tsupport b | z.2 ∈ Set.Icc (0:ℝ) 1 ∧ readInput z.1 ∈ criticalSet Ω φ ∧
    z.2 • (phaseLift φ (readInput z.1)).2.comp J.subtypeL = (1-z.2) • z.1.1.2}

lemma critInterior (hb : Localized I J Ω φ W b) {z} (hz : z ∈ shellCrit Ω φ b) :
    z.2 ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨_,_,hp,hc⟩ := hb.2.2 _ hz.1 hz.2.1
  obtain ⟨_,ht,hu,he⟩ := hz
  exact ⟨ht.1.lt_of_ne (by intro h; apply hp; simpa [← h] using he.symm),
    ht.2.lt_of_ne (by intro h; apply hc hu; simpa [h,readInput,Normal.point,point] using he)⟩

lemma compactCrit (h : IsPhase Ω φ) (hb : Localized I J Ω φ W b) :
    IsCompact (rescalePoint '' shellCrit Ω φ b) := by
  let D := tsupport b ∩ {z | z.2 ∈ Set.Icc (0:ℝ) 1}
  have hd : IsCompact D := hb.2.1.isCompact.inter_right (isClosed_Icc.preimage continuous_snd)
  let F := fun z : Patch I J N =>
    ((fun j => phasePartial φ j (readInput z.1)),
      z.2 • (phaseLift φ (readInput z.1)).2.comp J.subtypeL - (1-z.2) • z.1.1.2)
  have hf : ContinuousOn F D := by
    intro z hz
    obtain ⟨c,d⟩ := liftDiff (q := readInput z.1) h (hb.2.2 z hz.1 hz.2).1
    have cq : ContinuousAt (fun z : Patch I J N => readInput z.1) z :=
      smoothInput.continuous.continuousAt.comp continuousAt_fst
    have cl := (c.continuousAt.comp (f := fun z : Patch I J N => readInput z.1) cq).snd
    exact ((d.continuousAt.comp (f := fun z : Patch I J N => readInput z.1) cq).prodMk
      ((continuousAt_snd.smul (cl.clm_comp continuousAt_const)).sub
        (((continuousAt_const (y := (1:ℝ))).sub continuousAt_snd).smul continuousAt_fst.fst.snd))).continuousWithinAt
  have he : shellCrit Ω φ b = D ∩ F ⁻¹' {0} := by
    ext z
    constructor
    · rintro ⟨hz,ht,hc,hp⟩
      exact ⟨⟨hz,ht⟩,Prod.ext (funext hc.2) (sub_eq_zero.mpr hp)⟩
    · rintro ⟨⟨hz,ht⟩,hf⟩
      have eq : F z = 0 := hf
      exact ⟨hz,ht,⟨(hb.2.2 z hz ht).1,fun j => congrFun (congrArg Prod.fst eq) j⟩,
        sub_eq_zero.mp (congrArg Prod.snd eq)⟩
  have hk : IsCompact (shellCrit Ω φ b) := he ▸ compactRestriction hd hf isClosed_singleton
  exact hk.image_of_continuousOn fun z hz =>
    (rescaleSmooth (critInterior hb hz).2.ne).continuousAt.continuousWithinAt

lemma firstProj (hij : IsCompl I J) (hab : ∀ z, (A z : E d) + (B z : E d) = z)
    (x : I) (y : J) : A ((x:E d) + y) = x ∧ B ((x:E d) + y) = y := by
  have he := congrArg (I.projectionOnto J hij) (hab ((x:E d)+y))
  have hf := congrArg (J.projectionOnto I hij.symm) (hab ((x:E d)+y))
  simp only [map_add,Submodule.projectionOnto_apply_left,Submodule.projectionOnto_apply_right,
    add_zero,zero_add] at he hf
  rw [map_add,map_add]; exact ⟨he,hf⟩

lemma critFiber (h : IsPhase Ω φ) (hij : IsCompl I J)
    (hab : ∀ z, (A z : E d) + (B z : E d) = z)
    (hb : Localized I J (safe Ω φ V) φ W b)
    (hg : ∀ u ∈ criticalSet Ω φ, phaseLift φ u ∈ directions V →
      project I J A (phaseLift φ u) ∈ W → g (project I J A (phaseLift φ u)) = phaseLift φ u)
    {z : Param I J N} (hz : z ∈ rescalePoint '' shellCrit (safe Ω φ V) φ b) :
    z.1 ∈ W ∧ readInput z ∈ stationaryFiber Ω φ (g z.1) := by
  obtain ⟨u,hu,rfl⟩ := hz
  have ht := critInterior hb hu
  obtain ⟨_,hw,_,_⟩ := hb.2.2 _ hu.1 hu.2.1
  have hc : readInput u.1 ∈ criticalSet Ω φ := ⟨hu.2.2.1.1.1,hu.2.2.1.2⟩
  let r := u.2 / (1-u.2)
  have hr : 0 < r := div_pos ht.1 (sub_pos.mpr ht.2)
  have hc' : readInput (rescalePoint u) ∈ criticalSet Ω φ := (criticalScale h hc hr).1
  have eq : phaseLift φ (readInput (rescalePoint u)) =
      stretch (phaseLift φ (readInput u.1)) r := criticalScale' h hc hr
  have hd : phaseLift φ (readInput (rescalePoint u)) ∈ directions V :=
    eq.symm ▸ directions_scale hr (hu.2.2.1.1.2 hc)
  have ep : project I J A (phaseLift φ (readInput (rescalePoint u))) = u.1.1 := by
    rw [eq]
    refine Prod.ext (firstProj hij hab _ _).1 ?_
    change r • (phaseLift φ (readInput u.1)).2.comp J.subtypeL = u.1.1.2
    unfold r
    rw [div_eq_inv_mul,mul_smul,hu.2.2.2,inv_smul_smul₀ (sub_pos.mpr ht.2).ne']
  have eh := hg _ hc' hd (ep.symm ▸ hw)
  rw [ep] at eh
  exact ⟨hw,hc',eh.symm⟩

lemma mixedMask (h : IsPhase Ω φ) (ha : angularLocalization Ω a)
    (hj : projected J Ω φ) (hχ : Shells.annular χ) (hw : IsOpen W)
    (hn : W ⊆ punctured I J) (hp : IsCompact P) (hs : P ⊆ W) :
    ∃ b : Patch I J N → ℂ, Localized I J Ω φ W b ∧
      ∀ p ∈ P, ∀ u : Variables J N, ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ L : ℝ, 0 < L →
        a ((point I J p u).1,L • u.2) * b ((p,u),t) =
          a ((point I J p u).1,L • u.2) * χ u.2 := by
  obtain ⟨b,hb,he⟩ := annularLocalizer h ha hj hχ hp (hs.trans hn)
  obtain ⟨m,hm,_,sm,em⟩ := cutoffOn hp hw hs
  let M := fun z : Patch I J N => b z * m z.1.1
  have sb : tsupport M ⊆ tsupport b := tsupport_mul_subset_left
  refine ⟨M,⟨hb.1.mul (hm.comp contDiff_fst.fst),hb.2.1.mul_right,?_⟩,?_⟩
  · intro z hz ht
    obtain ⟨hq,_,hp,hc⟩ := hb.2.2 _ (sb hz) ht
    have s : tsupport M ⊆ tsupport (m ∘ fun z : Patch I J N => z.1.1) :=
      tsupport_mul_subset_right
    exact ⟨hq,sm (slice_support (F := m) (L := fun z : Patch I J N => z.1.1) continuous_fst.fst (a := z) (s hz)),hp,hc⟩
  intro p hp u t ht L hl
  simp only [M,em p hp,mul_one,he p hp u t ht L hl]

end StationaryLocus

/-! ## Removal of the stationary set with a smooth cutoff -/

section NonstationaryPart

open Mixed.Localization

variable {χ : E N → ℂ} {W P : Set (Coord I J)} {S : Coord I J → ℝ}
    {ρ : Param I J N → ℝ} {b : Patch I J N → ℂ}

def awayPart (b : Patch I J N → ℂ) (ρ : Param I J N → ℝ) (z : Patch I J N) :=
  b z * (1 - ↑(ρ (rescalePoint z)))

lemma awayLocalized (h : IsPhase Ω φ) {D : Set (E d × E N)} (hd : D ⊆ Ω)
    (hb : Localized I J D φ W b) (hr : Bump ρ) (hs : ∀ z ∈ tsupport ρ, readInput z ∈ Ω)
    (h1 : ∀ z ∈ rescalePoint '' shellCrit D φ b, ∀ᶠ w in 𝓝 z, ρ w = 1) :
    Localized I J Ω φ W (awayPart b ρ) ∧ Away I J Ω φ (awayPart b ρ) := by
  have sub : tsupport (awayPart b ρ) ⊆ tsupport b := tsupport_mul_subset_left
  refine ⟨⟨?_,hb.2.1.mul_right,?_⟩,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport b
    case neg =>
      exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (mt (@sub z) hz))
    by_cases ht : z.2 = 1
    case neg =>
      exact hb.1.contDiffAt.mul (contDiffAt_const.sub
        ((Complex.ofRealCLM.contDiff.comp hr.smooth).contDiffAt.comp _ (rescaleSmooth ht)))
    obtain ⟨C,hC⟩ := hr.compact.isCompact.exists_bound_of_continuousOn
      (f := fun z => z.2.2) continuous_snd.snd.continuousOn
    have hn : z.1.2.2 ≠ 0 :=
      (h.1.2 _ (hd (hb.2.2 z hz (by simp [ht])).1)).1
    have he : ∀ᶠ w : Patch I J N in 𝓝 z,
        C * ‖1-w.2‖ < ‖w.2 • w.1.2.2‖ := by
      exact (isOpen_lt (by fun_prop : Continuous (fun w : Patch I J N => C * ‖1-w.2‖))
        (by fun_prop : Continuous (fun w : Patch I J N => ‖w.2 • w.1.2.2‖))).eventually_mem
          (by simp [ht,hn])
    apply hb.1.contDiffAt.congr_of_eventuallyEq
    filter_upwards [he] with w hw
    have he' : rescalePoint w ∉ tsupport ρ := by
      intro hw'
      by_cases h0 : 1-w.2 = 0
      · have ne : (w.2/(1-w.2)) • w.1.2.2 ≠ 0 := (h.1.2 _ (hs _ hw')).1
        simp [h0] at ne
      have hC' := hC _ hw'
      change ‖(w.2/(1-w.2)) • w.1.2.2‖ ≤ C at hC'
      rw [div_eq_inv_mul,mul_smul,norm_smul,norm_inv,inv_mul_le_iff₀
        (norm_pos_iff.mpr h0),mul_comm] at hC'
      exact hw.not_ge hC'
    simp [awayPart,image_eq_zero_of_notMem_tsupport he']
  · intro z hz ht
    obtain ⟨hm,hp,hn,hc⟩ := hb.2.2 _ (sub hz) ht
    exact ⟨hd hm,hp,hn,fun h => hc ⟨hm,h.2⟩⟩
  intro z hz ht q hc eq
  have hh : z ∈ shellCrit D φ b := ⟨sub hz,⟨ht.1.le,ht.2.le⟩,
    ⟨(hb.2.2 _ (sub hz) ⟨ht.1.le,ht.2.le⟩).1,hc.2⟩,eq⟩
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
  filter_upwards [(rescaleSmooth ht.2.ne).continuousAt.eventually
    (h1 _ (Set.mem_image_of_mem _ hh))] with w hw
  simp [awayPart,hw]

lemma removeMain (p : Coord I J) (he : ∀ u : Variables J N,
    ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ L : ℝ, 0 < L →
      a ((point I J p u).1,L • u.2) * b ((p,u),t) =
        a ((point I J p u).1,L • u.2) * χ u.2) (ρ : Param I J N → ℝ) :
    Matches a χ ρ (awayPart b ρ) p := by
  intro L R hL hR u
  have ht : L/(L+R) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  have eq : L/(L+R)/(1-L/(L+R)) = L/R := by
    have e : 1 - L/(L+R) = R/(L+R) := by field_simp; ring
    rw [e]; field_simp
  unfold awayPart rescalePoint
  simp only [eq,← mul_assoc]
  exact congrArg (fun x : ℂ => x * (1 - ↑(ρ (p,u.1,(L/R) • u.2)))) (he u _ ht _ hL)

end NonstationaryPart

/-! ## Combining the constants and the differentiated remainders -/

section Normalization

open Mixed.Localization
def inverseFactor (d k : ℕ) := (↑((2*π : ℝ)^k) * phaseFactor d k)⁻¹

lemma normalize (d N k e : ℕ) (he : e ≤ N) (μ R : ℝ) (hp : 0 < R) :
    let n := N + k - e
    inverseFactor d k * phaseFactor d N * (↑(R^N * R^μ / prefactor n R : ℝ) : ℂ) =
      normConst e * ↑(R ^ order μ N k e : ℝ) := by
  intro n
  obtain ⟨h1,h2⟩ := factors_conditional d N k e he μ R hp
  have ht : 0 < 2 * π := by positivity
  have eq : (R^N * R^μ / prefactor n R : ℝ) =
      (2 * π) ^ ((n:ℝ)/2) * R ^ order μ N k e := by
    rw [← h1,prefactor,Real.div_rpow hp.le ht.le,neg_div,Real.rpow_neg hp.le]
    change _ = _ * (R^N * R^μ * (R^((n:ℝ)/2))⁻¹)
    rw [div_div_eq_mul_div,div_eq_mul_inv]
    ring
  have hh : phaseFactor d k ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have eq' : inverseFactor d k * phaseFactor d N * ↑((2*π:ℝ)^((n:ℝ)/2)) = normConst e := by
    apply mul_left_cancel₀ hh
    refine Eq.trans ?_ h2
    rw [inverseFactor,mul_inv]
    unfold n
    field_simp
  rw [eq,Complex.ofReal_mul,← mul_assoc,eq']

lemma mainScaling {S : Coord I J → ℝ} {ρ : Param I J N → ℝ} (p : Coord I J)
    {R : ℝ} (hp : 0 < R) (μ : ℝ) (n : ℕ) :
    stationaryIntegral φ a S ρ R p =
      (R^N * R^μ / prefactor n R : ℝ) • mainTerm φ a μ S n ρ R p := by
  have hf : prefactor n R ≠ 0 := by unfold prefactor; positivity
  unfold stationaryIntegral mainTerm
  rw [smul_smul,div_mul_cancel₀ _ hf,mul_smul]
  apply congrArg (fun x : ℂ => (R^N : ℝ) • x)
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards with u
  simp only [localizedWave,sample,Complex.real_smul,Real.rpow_neg hp.le,Complex.ofReal_inv]
  have hn : (↑(R ^ μ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hp μ).ne'
  field_simp
  rfl

lemma conversion_inv (s R : ℝ) (d k : ℕ) :
    (conversion d k (R*s))⁻¹ = inverseFactor d k * removePhase s R := by
  unfold conversion inverseFactor removePhase
  rw [mul_inv,← Complex.exp_neg,Complex.ofReal_mul,← mul_assoc,neg_mul,neg_mul]

theorem normalizedSymbol (he : e ≤ N) (μ : ℝ)
    {S T : Coord I J → ℝ} {ρ : Param I J N → ℝ} {F : E d → ℂ}
    (p : Coord I J) {R : ℝ} (hp : 0 < R) (ht : T (scale p R) = R * S p)
    {E G : ℂ}
    (hs : removePhase (S p) R * partialLimit φ a (scale p R) =
      phaseFactor d N * (E + stationaryIntegral φ a S ρ R p))
    (hg : G = removePhase (S p) R * ft F (scale p R)) :
    let k := finrank ℝ J
    totalSymbol φ a T F (scale p R) =
      normConst e * ((R ^ order μ N k e : ℝ) • mainTerm φ a μ S (N+k-e) ρ R p) +
      (inverseFactor d k * phaseFactor d N * E + inverseFactor d k * G) := by
  intro k
  rw [totalSymbol,ht,div_eq_mul_inv,conversion_inv,mul_comm, mul_assoc, mul_add, hs,← hg,
    mainScaling p hp μ (N+k-e),Complex.real_smul,Complex.real_smul]
  have hn := normalize d N k e he μ R hp
  rw [← mul_assoc (normConst e),← hn]
  unfold k
  ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {G H : ℝ → X → ℂ}
lemma Rapid.add (h : Rapid G) (h' : Rapid H) : Rapid (fun R => G R + H R) := by
  refine ⟨fun R hR => (h.smooth R hR).add (h'.smooth R hR),?_⟩
  intro j M
  obtain ⟨C,hC,hB⟩ := h.bound j M
  obtain ⟨D,hD,hB'⟩ := h'.bound j M
  refine ⟨C+D,by positivity,fun R hr x => ?_⟩
  rw [jetNorm,iteratedFDeriv_add_apply ((h.smooth R hr).of_le (by simp)).contDiffAt
    ((h'.smooth R hr).of_le (by simp)).contDiffAt,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hB R hr x) (hB' R hr x))

lemma Rapid.constMul (h : Rapid G) (z : ℂ) : Rapid (fun R => z • G R) := by
  refine ⟨fun R hR => (h.smooth R hR).const_smul z,?_⟩
  intro j M
  obtain ⟨C,hC,hB⟩ := h.bound j M
  refine ⟨‖z‖ * C,by positivity,fun R hr x => ?_⟩
  rw [jetNorm,iteratedFDeriv_const_smul_apply ((h.smooth R hr).of_le (by simp)).contDiffAt,
    norm_smul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB _ hr x) (norm_nonneg _)

lemma Rapid.any (h : Rapid G) (j : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ p, jetNorm j (G R) p ≤ C * R ^ s := by
  obtain ⟨M,hM⟩ := exists_nat_gt (-s)
  obtain ⟨C,hC,hB⟩ := h.bound j M
  refine ⟨C,hC,fun R hr p => (hB _ hr p).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  rw [← Real.rpow_natCast,← Real.rpow_neg (zero_le_one.trans hr)]
  exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)

lemma weightedJet {j : ℕ} {m C E R : ℝ} {l : ℕ} {z : ℂ} {p : X}
    {r d : X → ℂ} (dr : ContDiff ℝ (j:ℕ∞ω) r) (dd : ContDiff ℝ (j:ℕ∞ω) d)
    (hp : 0 < R) (hr : ‖iteratedFDeriv ℝ j r p‖ ≤ C * R ^ (-(l:ℝ)))
    (hd : jetNorm j d p ≤ E * R ^ (m-l)) :
    ‖iteratedFDeriv ℝ j (z • (R^m) • r + d) p‖ ≤ (‖z‖ * C + E) * R ^ (m-l) := by
  have drR : ContDiff ℝ (j:ℕ∞ω) ((R^m) • r) := dr.const_smul (R^m)
  have drZ : ContDiff ℝ (j:ℕ∞ω) (z • (R^m) • r) := drR.const_smul z
  rw [iteratedFDeriv_add_apply drZ.contDiffAt dd.contDiffAt,
    iteratedFDeriv_const_smul_apply drR.contDiffAt,
    iteratedFDeriv_const_smul_apply dr.contDiffAt,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ hd)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hp.le _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_left hr (Real.rpow_nonneg hp.le m)).trans
  rw [mul_left_comm,← Real.rpow_add hp,sub_eq_add_neg]

theorem expansionWithError {W : Set (Coord I J)} (hw : IsOpen W)
    {f : Coord I J → ℂ} (hf : ContDiffOn ℝ ∞ f (rays W))
    {B : ℝ → Coord I J → ℂ} {c : ℕ → Coord I J → ℂ} (hb : UniformExpansion B c)
    {D : ℝ → Coord I J → ℂ} (hd : Rapid D) (m : ℝ) (z : ℂ)
    (he : ∀ R : ℝ, 1 ≤ R → ∀ p ∈ W, f (scale p R) = z * ((R ^ m : ℝ) • B R p) + D R p) :
    ∃ H, Expansion W m f H ∧ ∀ p ∈ W, H 0 p = z * c 0 p := by
  let a := fun i => z • c i
  have ha : ∀ i, ContDiffOn ℝ ∞ (a i) W := fun i => ((hb.2.1 i).const_smul z).contDiffOn
  suffices e : AnnularBounds W m f a by
    obtain ⟨H,hH,he'⟩ := e.expand hw hf ha
    exact ⟨H,hH,fun _ hp => he' _ hp⟩
  apply annularBoundsOfEventually hw hf ha
  intro K hs hk l j
  obtain ⟨C,hC,hB⟩ := hb.2.2 K hk l j
  obtain ⟨E,hE,hD⟩ := hd.any j (m-l)
  refine ⟨‖z‖ * C + E,?_⟩
  filter_upwards [hB,eventually_ge_atTop (1:ℝ)] with R hr hR
  have hp := zero_lt_one.trans_le hR
  let r := B R - ∑ i ∈ Finset.range l, (R ^ (-(i:ℝ))) • c i
  have dr : ContDiff ℝ (j:ℕ∞ω) r :=
    (smoothRemainder (hb.1 R hR) hb.2.1 R l).of_le (by simp)
  intro p hP
  have eq : (fun x => f (scale x R) - ∑ i ∈ Finset.range l, (R ^ (m-i) : ℝ) • a i x) =ᶠ[𝓝 p]
      (z • ((R ^ m : ℝ) • r)) + D R := by
    filter_upwards [hw.eventually_mem (hs hP)] with x hx
    simp only [he _ hR _ hx,a,r,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,Finset.sum_apply,
      smul_eq_mul,smul_sub,Finset.smul_sum,smul_smul,← Real.rpow_add hp,sub_eq_add_neg (a := m)]
    simp only [Complex.real_smul,mul_left_comm]
    ring
  unfold jetNorm
  rw [(eq.iteratedFDeriv ℝ j).eq_of_nhds]
  exact weightedJet dr ((hd.smooth R hR).of_le (by simp)) hp (hr p hP) (hD _ hR p)

end Normalization

/-! ## Reduction on a relatively compact mixed patch -/

section PatchReduction

open Mixed.Localization
open private delta delta_annular from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
variable {A : E d →L[ℝ] I} {B : E d →L[ℝ] J} {g : Coord I J → Cot (E d)}
    {W P W' : Set (Coord I J)} {V L : Set (Cot (E d))}
    {S T : Coord I J → ℝ}

lemma leadingCongr {c c' : E d × E N → ℂ} (hc : TopTerm U μ a c) (hc' : TopTerm U μ a c')
    (h : IsPhase Ω φ) (hu : Ω ⊆ (U : Set (E d)) ×ˢ Set.univ)
    {p : Coord I J} {q : Cot (E d)} {v : ℂ} (he : Leading Ω φ e c p q v) :
    Leading Ω φ e c' p q v := by
  obtain ⟨l,G,hv,hg,eq⟩ := he
  have ce : Set.EqOn c' c Ω := fun u hz => tendsto_nhds_unique
    (hc' _ (hu hz).1 _ (h.1.2 _ hz).1) (hc _ (hu hz).1 _ (h.1.2 _ hz).1)
  refine ⟨l,G,hv,?_,?_⟩
  · rintro y ⟨hy,hm⟩
    refine hg y ⟨hy,?_⟩
    by_contra hn
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hm
    filter_upwards [h.1.1.eventually_mem hy.1.1,notMem_tsupport_iff_eventuallyEq.mp hn]
      with z hz hz'
    exact (ce hz).trans hz'
  rw [eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  apply setIntegral_congr_fun (hv i).2.2.1.measurableSet
  intro t ht
  dsimp only
  rw [ce ((hv i).2.2.2.2.2.2.2.2 t ht).1.1.1]

/-- Geometry needed on the larger patch for the stationary partition. -/
structure PatchData (Ω : Set (E d × E N)) (φ : E d × E N → ℝ) (e : ℕ)
    (Λ : Set (Cot (E d))) (A : E d →L[ℝ] I) (B : E d →L[ℝ] J)
    (g : Coord I J → Cot (E d)) (S : Coord I J → ℝ) (W : Set (Coord I J))
    (V : Set (Cot (E d))) : Prop where
  compl : IsCompl I J
  split : ∀ z, (A z : E d) + (B z : E d) = z
  opened : IsOpen W
  away : W ⊆ punctured I J
  smooth : ContDiffOn ℝ ∞ S W
  cont : ContinuousOn g W
  maps : Set.MapsTo g W Λ
  proj : ∀ p ∈ W, project I J A (g p) = p
  charts : ∀ p ∈ W, ∀ u ∈ stationaryFiber Ω φ (g p),
    Normal.Chart Ω φ e g S p (B u.1,u.2)
  openV : IsOpen V
  pv : ∀ y ∈ V, (project I J A y).2 ≠ 0
  lift : ∀ u ∈ criticalSet Ω φ, phaseLift φ u ∈ directions V →
    project I J A (phaseLift φ u) ∈ W → g (project I J A (phaseLift φ u)) = phaseLift φ u

lemma PatchData.chartAt (dta : PatchData Ω φ e Λ A B g S W V)
    {z : Param I J N} (hz : z.1 ∈ W) (hc : readInput z ∈ stationaryFiber Ω φ (g z.1)) :
    Normal.Chart Ω φ e g S z.1 z.2 := by
  have h := dta.charts _ hz _ hc
  change Normal.Chart Ω φ e g S z.1 (B ((z.1.1:E d) + z.2.1),z.2.2) at h
  rw [(firstProj dta.compl dta.split z.1.1 z.2.1).2] at h
  exact h

def Result (U : Opens (E d)) (Ω : Set (E d × E N)) (φ : E d × E N → ℝ)
    (e : ℕ) (g : Coord I J → Cot (E d)) (W : Set (Coord I J)) (S : Coord I J → ℝ)
    (μ : ℝ) (a : E d × E N → ℂ) :=
    ∃ (b : Coord I J → ℂ) (h : ℕ → Coord I J → ℂ),
        Expansion W (order μ N (finrank ℝ J) e) b h ∧
        Inversion φ a W S b ∧
        ∀ a₀ : E d × E N → ℂ, TopTerm U μ a a₀ →
          ∀ p ∈ W, Leading Ω φ e a₀ p (g p) (h 0 p)

set_option maxHeartbeats 4500000 in
theorem reduceOnPatch (expan : FixedFiberExpansion.Expected.expansion)
    (flat : FlatPhaseKernel.Expected.smoothLimit) (sub : NormalSubstitution.Expected)
    (dta : PatchData Ω φ e Λ A B g S W V)
    (hne : Λ.Nonempty)
    (hp : IsCompact P) (hpw : P ⊆ W) (hw : IsOpen W') (hwp : W' ⊆ P)
    (ht : ContDiffOn ℝ ∞ T (rays W')) (hts : ∀ p ∈ W', ∀ R : ℝ, 0 < R → T (scale p R) = R * S p)
    (hl : IsCompact L) (hLV : L ⊆ V) (hgl : Set.MapsTo g P L)
    (h : localizedCleanPhase U Ω φ e Λ μ a)
    (hs : ∀ u ∈ criticalSet Ω φ ∩ tsupport a, phaseLift φ u ∈ directions L) :
    Result U Ω φ e g W' T μ a := by
  have hd := h.2.1.1
  obtain ⟨a₀,h₀⟩ := topTerm_conditional h.2.2.1
  have nz (y) (hy : y ∈ L) : y.2 ≠ 0 := by
    intro he
    apply dta.pv y (hLV hy)
    change y.2.comp J.subtypeL = 0
    rw [he]; rfl
  obtain ⟨m,hm,km,sm,em⟩ := chooseMask h dta.openV hl hLV nz
  obtain ⟨χ,hχ,hχ1⟩ := largeCut N
  let a' := high χ m a
  have ha' : localizedCleanPhase U Ω φ e Λ μ a' := highData hχ hm h
  have hzero (u : E d × E N) (hu : ‖u.2‖ ≤ 1) : a' u = 0 := by simp [a',high,hχ1 _ hu]
  obtain ⟨F,hF,kF,hcorr⟩ := smoothCorrection flat h hne hχ hχ1 hm
    (fun u hu => (em u hu.1 (hs u hu)).1 hu.2)
  let D := safe Ω φ V
  have hD : IsPhase D φ := safePhase hd dta.openV
  have DΩ : D ⊆ Ω := fun _ hu => hu.1
  have hpr : projected J D φ := safeProjected A dta.pv
  have hloc : angularLocalization D a' := angularHigh km sm
  have hj : RestrictedProjection J Ω φ a' := ⟨D,DΩ,hD,hloc,hpr⟩
  obtain ⟨c,hc⟩ := profiles ha'.2.2.1
  have htop (p) (hP : p ∈ P) (u) (hu : u ∈ stationaryFiber Ω φ (g p)) : c 0 u = a₀ u := by
    have hL : phaseLift φ u ∈ directions L := by
      rw [show phaseLift φ u = g p from hu.2]
      exact ⟨1,one_pos,by simpa [stretch] using hgl hP⟩
    exact (topHigh hχ h₀ hc.top (z := u) ⟨(h.1 hu.1.1).1,(hd.1.2 _ hu.1.1).1⟩).trans
      ((em u hu.1 hL).2 a₀ h₀)
  obtain ⟨τ,hτ,kτ⟩ := smallCut N
  obtain ⟨b,hb,he⟩ := mixedMask hD hloc hpr (delta_annular hτ) dta.opened dta.away hp hpw
  let K := rescalePoint '' shellCrit D φ b ∪ leadingSet Ω φ a₀ g P
  have hk : IsCompact K := (compactCrit hD hb).union (compactLeadingSet h h₀ hp
    (dta.cont.mono hpw) (fun _ hy => dta.maps (hpw hy)))
  have hv : ∀ z ∈ K, Normal.Chart Ω φ e g S z.1 z.2 := by
    rintro z (hz|hz)
    · obtain ⟨hz',hf⟩ := critFiber hd dta.compl dta.split hb dta.lift hz
      exact dta.chartAt hz' hf
    exact dta.chartAt (hpw hz.1) hz.2.1
  obtain ⟨ρ,hr,sr,er,f,hf,ef⟩ := commonExpansion expan sub hd h.1 hc hk hv
    (fun p hp => dta.proj p (hpw hp)) htop (show leadingSet Ω φ a₀ g P ⊆ K from Set.subset_union_right)
  obtain ⟨haway,away⟩ := awayLocalized hd DΩ hb hr sr (fun z hz => er z (Or.inl hz))
  let H := tailSum φ a' S (awayPart b ρ)
  have hH : Rapid H := by
    have HH := (localization I J (volume.prod volume) hd h.1 ha'.2.2.1.1
      dta.opened dta.smooth haway).2
    exact ⟨fun R hR => (HH.1 R hR).1,HH.2 away⟩
  obtain ⟨G,hG,eG⟩ := compactRapid hF kF dta.opened dta.away dta.smooth hp hpw
  let k := finrank ℝ J
  let B := totalSymbol φ a' T F
  have hn := (hwp.trans hpw).trans dta.away
  have hB : ContDiffOn ℝ ∞ B (rays W') := totalSmooth ha' hne hj hF kF hn ht
  have hR := (hH.constMul (inverseFactor d k * phaseFactor d N)).add
    (hG.constMul (inverseFactor d k))
  obtain ⟨C,hC,eC⟩ := expansionWithError hw hB hf hR (order μ N k e) (normConst e) (by
    intro R hR p hP
    have hp' := hwp hP
    have hr' := zero_lt_one.trans_le hR
    exact normalizedSymbol h.2.1.2.1 μ p hr' (hts _ hP _ hr')
      (seriesIdentity ha' hne hj hc dta.opened dta.smooth haway hr sr hτ kτ hzero hR p
        (hn hP) (removeMain p (he p hp') ρ)) (eG R _ hp'))
  refine ⟨B,C,hC,totalInversion h ha' hne hj hF hcorr hn T,?_⟩
  intro a₁ h₁ p hP
  rw [eC p hP]
  exact leadingCongr h₀ h₁ hd h.1 (ef p (hwp hP))

end PatchReduction

/-! ## Choice of neighborhoods before the amplitude is given -/

section Neighborhoods

/-- On smaller input and output neighborhoods, a positive dilation taking
the lift into the input neighborhood can be undone in the original inverse
chart. The scale is recovered from the projected covectors. -/
lemma liftNeighborhoods (A : E d →L[ℝ] I) {q : Cot (E d)} {V : Set (Cot (E d))}
    (hv : IsOpen V) (hq : q ∈ V) (hn : (project I J A q).2 ≠ 0) :
    ∃ (W : Set (Coord I J)) (D : Set (Cot (E d))),
      IsOpen W ∧ project I J A q ∈ W ∧ IsOpen D ∧ q ∈ D ∧
      (∀ y ∈ D, (project I J A y).2 ≠ 0) ∧
      ∀ u : Cot (E d), u ∈ directions D → project I J A u ∈ W → u ∈ V := by
  let m := project I J A
  obtain ⟨v,hv₀⟩ : ∃ v : J, (m q).2 v ≠ 0 := by
    by_contra! h
    apply hn
    exact ContinuousLinearMap.ext h
  let a := fun z : Coord I J => z.2 v
  have ha : Continuous a := continuous_snd.clm_apply continuous_const
  let F := fun z : Coord I J × Cot (E d) => stretch z.2 (a z.1 / a (m z.2))
  have hh : a (m q) ≠ 0 := hv₀
  have hc : ContinuousAt F (m q,q) := by
    have h₁ : ContinuousAt (fun z : Coord I J × Cot (E d) => z.1) (m q,q) := continuousAt_fst
    have h₂ : ContinuousAt (fun z : Coord I J × Cot (E d) => z.2) (m q,q) := continuousAt_snd
    have hr := (ha.continuousAt.comp h₁).div ((ha.comp m.continuous).continuousAt.comp h₂) hh
    exact h₂.fst.prodMk (hr.smul h₂.snd)
  have he : F (m q,q) ∈ V := by simpa [F,stretch,hh] using hq
  have ht := hc.eventually (hv.eventually_mem he)
  rw [nhds_prod_eq,eventually_prod_iff] at ht
  obtain ⟨u,hu,v',hv',huv⟩ := ht
  obtain ⟨W,hW,ow,pw⟩ := mem_nhds_iff.mp hu
  obtain ⟨D,hD,od,qd⟩ := mem_nhds_iff.mp
    (hv'.and ((ha.comp m.continuous).continuousAt.eventually (eventually_ne_nhds hh)))
  refine ⟨W,D,ow,pw,od,qd,?_,?_⟩
  · intro y hy e
    exact (hD hy).2 (show (m y).2 v = 0 by rw [show (m y).2 = 0 from e]; rfl)
  rintro z ⟨r,hr,hd⟩ hz
  have hF : F (m z,stretch z r) ∈ V := huv (hW hz) (hD hd).1
  have en : a (m (stretch z r)) = r * a (m z) := rfl
  have hne : a (m z) ≠ 0 := by
    intro e
    apply (hD hd).2
    exact en.trans (by rw [e,mul_zero])
  have eq : a (m z) / a (m (stretch z r)) * r = 1 := by
    rw [en]
    field_simp
  change stretch (stretch z r) (a (m z) / a (m (stretch z r))) ∈ V at hF
  have ee : stretch (stretch z r) (a (m z) / a (m (stretch z r))) = z :=
    Prod.ext rfl (by
      change (a (m z) / a (m (stretch z r))) • r • z.2 = z.2
      rw [smul_smul,eq,one_smul])
  rwa [ee] at hF

/-- Conditional assembly of the clean phase reduction. The three arguments
retain the complete quantified statements of the analytic inputs. -/
theorem reduction_conditional (expan : FixedFiberExpansion.Expected.expansion)
    (flat : FlatPhaseKernel.Expected.smoothLimit) (sub : NormalSubstitution.Expected) :
    Expected.reduction := by
  intro d N e U Ω φ Λ hu h q hq
  obtain ⟨I,J,A,B,g,W,V,T,hij,hab,ow,pw,ov,qv,eq,dg,dt,left,right⟩ :=
    geometry_conditional hu h q hq
  let m := project I J A
  let S := generating I J B g
  have nz := (right _ pw).2.2.1
  obtain ⟨W₁,D,ow₁,pw₁,od,qd,pd,hd⟩ := liftNeighborhoods A ov qv nz
  let O := W ∩ W₁
  have oo : IsOpen O := ow.inter ow₁
  have ds : ContDiffOn ℝ ∞ S W := by
    have hr : W ⊆ rays W := fun p hp => ⟨p,hp,1,one_pos,by simp [scale]⟩
    exact (dt.mono hr).congr eq.symm
  have data : PatchData Ω φ e Λ A B g S O D := by
    refine ⟨hij,hab,oo,fun p hp => (right p hp.1).2.2.1,ds.mono Set.inter_subset_left,
      dg.continuousOn.mono Set.inter_subset_left,fun p hp => (right p hp.1).1.2,
      fun p hp => (right p hp.1).2.1,fun p hp => (right p hp.1).2.2.2.2.2,od,pd,?_⟩
    intro u hc hD hp
    have hl : phaseLift φ u ∈ Λ := h.2.2.1 ▸ Set.mem_image_of_mem _ hc
    exact (left _ ⟨hd _ hD hp.2,hl⟩).2
  obtain ⟨L,hL,qL,hLD⟩ := compactAround od qd
  have gm : g (m q) = q := (left _ ⟨qv,hq⟩).2
  have qL' := mem_interior_iff_mem_nhds.mpr qL
  have ho := data.cont.isOpen_inter_preimage oo (t := interior L) isOpen_interior
  have hp : m q ∈ O ∩ g ⁻¹' interior L := ⟨⟨pw,pw₁⟩,by simpa only [Set.mem_preimage,gm] using qL'⟩
  obtain ⟨P,hP,hpP,hPO⟩ := compactAround ho hp
  let W' := interior P
  let V' := V ∩ m ⁻¹' W'
  have hwo : W' ⊆ O := fun _ hx => (hPO (interior_subset hx)).1
  have hw : W' ⊆ W := fun _ hx => (hwo hx).1
  have hw' : m q ∈ W' := mem_interior_iff_mem_nhds.mpr hpP
  have ov' : IsOpen V' := ov.inter (isOpen_interior.preimage m.continuous)
  have hv' : q ∈ V' := ⟨qv,hw'⟩
  have hT : ContDiffOn ℝ ∞ T (rays W') := dt.mono (by
    rintro _ ⟨p,hp,r,hr,rfl⟩
    exact ⟨p,hw hp,r,hr,rfl⟩)
  refine ⟨I,J,A,B,g,W',V',T,hij,hab,isOpen_interior,hw',ov',hv',eq.mono hw,
    dg.mono hw,hT,?_,?_,?_⟩
  · intro y hy
    exact ⟨hy.1.2,(left y ⟨hy.1.1,hy.2⟩).2⟩
  · intro p hp
    obtain ⟨hv,hm,hh⟩ := right p (hw hp)
    refine ⟨⟨⟨hv.1,?_⟩,hv.2⟩,hm,hh⟩
    change project I J A (g p) ∈ W'
    rwa [hm]
  obtain ⟨C,hC,hqC,hCV⟩ := compactAround (ov'.inter isOpen_interior)
    (show q ∈ V' ∩ interior L from ⟨hv',qL'⟩)
  have hc : closure (interior C) ⊆ C := closure_minimal interior_subset hC.isClosed
  refine ⟨interior C,isOpen_interior,mem_interior_iff_mem_nhds.mpr hqC,
    fun _ hx => (hCV (hc hx)).1,hC.of_isClosed_subset isClosed_closure hc,?_⟩
  intro μ a ha hs
  apply reduceOnPatch expan flat sub data ⟨q,hq⟩ hP (fun _ hx => (hPO hx).1)
    isOpen_interior interior_subset hT _ hL hLD (fun _ hx => interior_subset (hPO hx).2) ha
  · intro u hu
    obtain ⟨r,hr,hm⟩ := hs u hu
    exact ⟨r,hr,interior_subset (hCV (interior_subset hm)).2⟩
  intro p hp r hr
  exact ((right p (hw hp)).2.2.2.1 r hr).trans (congrArg (r * ·) (eq (hw hp)))

end Neighborhoods

end JointExpansions.AN19.Reduction

theorem _root_.«JointExpansions».«AN19».«Reduction».«factors» : _root_.«JointExpansions».«AN19».«Reduction».«Expected».«factors» :=
  @_root_.«JointExpansions».«AN19».«Reduction».«factors_conditional»
theorem _root_.«JointExpansions».«AN19».«Reduction».«geometry» : _root_.«JointExpansions».«AN19».«Reduction».«Expected».«geometry» :=
  @_root_.«JointExpansions».«AN19».«Reduction».«geometry_conditional»
theorem _root_.«JointExpansions».«AN19».«Reduction».«reduction» : _root_.«JointExpansions».«AN19».«Reduction».«Expected».«reduction» :=
  @_root_.«JointExpansions».«AN19».«Reduction».«reduction_conditional» (@_root_.«JointExpansions».«AN19».«FixedFiberExpansion».«expansion») (@_root_.«JointExpansions».«AN19».«FlatPhaseKernel».«smoothLimit») (@_root_.«JointExpansions».«AN19».«NormalSubstitution».«substitution»)
theorem _root_.«JointExpansions».«AN19».«Reduction».«topTerm» : _root_.«JointExpansions».«AN19».«Reduction».«Expected».«topTerm» :=
  @_root_.«JointExpansions».«AN19».«Reduction».«topTerm_conditional»
