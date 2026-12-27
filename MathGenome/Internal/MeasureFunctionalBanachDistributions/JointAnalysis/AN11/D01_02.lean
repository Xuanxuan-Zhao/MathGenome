import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D01_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.VectorIntegral
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.VectorTesting
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.MollifierTests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D02_07
import MathGenome.Internal.FourierSobolev.P102.U4.DistributionMollification
import Batteries.Tactic.OpenPrivate

noncomputable section
open P102.U4 TopologicalSpace Filter MeasureTheory Bornology Set
open scoped Topology ContDiff
namespace JointAnalysis.AN11.Regularization
open private scaledTest scaledSupport from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.MollifierTests
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {d : ℕ} {U V : Opens (Space d)} {E : Type*} [AddCommGroup E]
    [Module ℂ E] [Module ℝ E] [IsScalarTower ℝ ℂ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℂ E] [LocallyConvexSpace ℝ E]
    [T2Space E] (T : TestSpace ℂ U →L[ℂ] E)
    {ρ : Space d → ℂ} (hr : ContDiff ℝ ∞ ρ) (hs : tsupport ρ ⊆ Metric.closedBall 0 1)
    (hi : (∫ z, ρ z) = 1)
def D (T : TestSpace ℂ U →L[ℂ] E) (ρ : Space d → ℂ) (ε : ℝ)
    (l : List (Fin d)) (x : Space d) : E := by
  classical
  exact if h : ∃ φ : TestSpace ℂ U, ∀ y, φ y = partialWord (scaledKernel ρ ε) l (x-y)
    then T h.choose else 0

theorem D_eq {ε : ℝ} {l : List (Fin d)} {x : Space d} (φ : TestSpace ℂ U)
    (h : ∀ y, φ y = partialWord (scaledKernel ρ ε) l (x-y)) : D T ρ ε l x = T φ := by
  have e := Exists.intro (p := fun φ : TestSpace ℂ U =>
    ∀ y, φ y = partialWord (scaledKernel ρ ε) l (x-y)) φ h
  unfold D
  rw [dite_eq_left e]
  exact congrArg T (TestFunction.ext fun y => (e.choose_spec y).trans (h y).symm)

include hr hs hi in
theorem smooth (ε : ℝ) (he : 0 < ε) (l : List (Fin d)) (x : Space d)
    (hx : Metric.closedBall x ε ⊆ (U : Set (Space d))) :
    (∃ φ : TestSpace ℂ U, (∀ y, φ y = partialWord (scaledKernel ρ ε) l (x - y)) ∧
          D T ρ ε l x = T φ) ∧ ContinuousAt (D T ρ ε l) x ∧
        ∀ i : Fin d, Tendsto (fun t : ℝ =>
          (t : ℂ)⁻¹ • (D T ρ ε l (x + t • coordinateVector d i) - D T ρ ε l x))
            (𝓝[≠] 0) (𝓝 (D T ρ ε (i :: l) x)) := by
  obtain ⟨W,K,hxW,hK,F,hF⟩ := smoothTranslates d ℂ U ρ hr hs hi ε he x hx
  let A := T.comp (stageInclusion ℂ hK)
  have eq (w y) (hy : y ∈ W) : D T ρ ε w y = A (F w y) :=
    D_eq T _ (hF w y hy).1
  refine ⟨⟨stageInclusion ℂ hK (F l x), (hF l x hxW).1, eq l x hxW⟩, ?_, ?_⟩
  · exact (A.continuous.continuousAt.comp (hF l x hxW).2.1).congr
      (eventuallyEq_of_mem (W.isOpen.mem_nhds hxW) fun y hy => (eq l y hy).symm)
  intro i
  rw [eq (i :: l) x hxW]
  apply ((A.continuous.tendsto _).comp ((hF l x hxW).2.2 i)).congr'
  have ht : Tendsto (fun t : ℝ => x + t • coordinateVector d i) (𝓝[≠] 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + t • coordinateVector d i) := by fun_prop
    have hh := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simp only [zero_smul, add_zero] at hh
    exact hh
  filter_upwards [ht (W.isOpen.mem_nhds hxW)] with t ht'
  simp only [Function.comp_apply, eq _ _ ht', eq _ _ hxW, RCLike.real_smul_eq_coe_smul (K := ℂ),
    map_smul, map_sub, RCLike.ofReal_inv]
  rfl

theorem dual_ext {x y : E} (h : ∀ L : E →L[ℂ] ℂ, L x = L y) : x = y := by
  by_contra hne
  obtain ⟨L,hL⟩ := AN07.C04_01.separatesPoints ℂ E
    ⟨⟨inferInstance,inferInstance⟩,inferInstance⟩ x y hne
  exact hL (h L)

def Pair (T : TestSpace ℂ U →L[ℂ] E) (ρ : Space d → ℂ) (ε : ℝ)
    (R : TestSpace ℂ V →L[ℂ] E) : Prop :=
  ∀ (φ : TestSpace ℂ V) (ψ : TestSpace ℂ U),
    (∀ y, ψ y = ∫ z, scaledKernel ρ ε z * φ (y + z)) → R φ = T ψ

include hr hs in
theorem regular (h : V ≤ U) {ε : ℝ} (he : 0 < ε)
    (hv : ∀ x ∈ V, Metric.closedBall x ε ⊆ (U : Set (Space d))) :
    ∃ R : TestSpace ℂ V →L[ℂ] E, Pair T ρ ε R ∧
      ∀ φ : TestSpace ℂ V, VectorIntegralSpec.Represents volume
        (fun x => φ x • D T ρ ε [] x) (R φ) := by
  let r := scaledTest ρ hr hs ε he
  have vd : (V : Set (Space d)) ⊆ convolutionDomain U r := by
    intro x hx z hz
    apply hv x hx
    simpa [Metric.mem_closedBall, dist_eq_norm] using scaledSupport hs he hz
  have hp (S : DistributionSpace ℂ U) (φ : TestSpace ℂ V) :
      ∃ ψ : TestSpace ℂ U, (∀ y, ψ y = ∫ z, scaledKernel ρ ε z * φ (y + z)) ∧
        (∫ x, localConvolution S r x * φ x) = S ψ := by
    have hz : ⇑(zeroExtension ℂ h φ) = φ := by
      simp [zeroExtension, TestFunction.monoCLM_apply, h]
    obtain ⟨ψ,hψ,_,heq⟩ := Mollification.integralPairing d ℂ U S r (zeroExtension ℂ h φ)
      (by rw [hz]; exact φ.tsupport_subset.trans vd)
    rw [hz] at heq
    refine ⟨ψ, fun y => ?_, heq⟩
    rw [hψ, Mollification.reflectedSmoothing, hz, ← integral_add_left_eq_self
      (fun x => r (x-y) * φ x) y]
    simp only [add_sub_cancel_left]
    rfl
  choose g hg _ using hp 0
  let f := fun φ => T (g φ)
  let s := fun L : E →L[ℂ] ℂ => localConvolution (L.comp T) r
  have eq (L : E →L[ℂ] ℂ) (φ : TestSpace ℂ V) :
      L (f φ) = ∫ x, s L x * φ x := by
    obtain ⟨ψ,hψ,hp'⟩ := hp (L.comp T) φ
    have e : ψ = g φ := TestFunction.ext fun y => (hψ y).trans (hg φ y).symm
    rw [e] at hp'
    exact hp'.symm
  have reg (L : E →L[ℂ] ℂ) (φ : TestSpace ℂ V) :
      L (f φ) = regularDistribution V (s L) φ := by
    have hc : ContinuousOn (s L) V :=
      (localConvolution_smooth d ℂ U (L.comp T) r).continuousOn.mono vd
    rw [eq, regular_pairing d ℂ V _ (hc.locallyIntegrableOn V.isOpen.measurableSet)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [φ.zero_on_compl hx]).symm
  let A : TestSpace ℂ V →ₗ[ℂ] E :=
    { toFun := f
      map_add' := fun φ ψ => dual_ext fun L => by rw [map_add L, reg, reg, reg, map_add]
      map_smul' := fun c φ => dual_ext fun L => by
        simp only [RingHom.id_apply, map_smul L, reg, map_smul] }
  have hc : Continuous A := by
    apply (VectorTesting.test V A).1.mpr
    intro L
    have e : L ∘ A = ⇑(regularDistribution V (s L)) := funext (reg L)
    rw [e]
    exact ContinuousLinearMap.continuous _
  refine ⟨⟨A,hc⟩, fun φ ψ hψ => congrArg T (TestFunction.ext fun y =>
    (hg φ y).trans (hψ y).symm), fun φ L => (eq L φ).trans ?_⟩
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change s L x * φ x = L (φ x • D T ρ ε [] x)
  rw [map_smul, smul_eq_mul, mul_comm]
  by_cases hx : x ∈ V
  · have hd := vd hx
    rw [D_eq T (ρ := ρ) (ε := ε) (l := []) (x := x) (convolutionTest r x hd) (fun _ => rfl)]
    simp only [s, localConvolution, dite_eq_left hd, ContinuousLinearMap.comp_apply]
  · simp [φ.zero_on_compl hx]

include hr hs hi in
theorem uniform (h : V ≤ U) (R : ℝ → TestSpace ℂ V →L[ℂ] E)
    (hp : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Pair T ρ ε (R ε))
    (H : Set (TestSpace ℂ V)) (hH : IsVonNBounded ℂ H)
    (q : Seminorm ℂ E) (hq : Continuous q) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ φ ∈ H, q (R ε φ - T (zeroExtension ℂ h φ)) < a := by
  obtain ⟨K,hK,S,rfl,hS⟩ := (AN07.D02_07.boundedCriterion d ℂ V H).mp
    ((AN07.BoundedSets.bounded_iff_isVonNBounded ℂ H).mpr hH)
  obtain ⟨L,hL,hKL,hLU⟩ := exists_compact_between K.isCompact U.isOpen (hK.trans h)
  let K' : Compacts (Space d) := ⟨L,hL⟩
  obtain ⟨m,C,hC,hb⟩ := (VectorTesting.test U T.toLinearMap).2.mp T.continuous K' hLU q hq
  obtain ⟨B,hB⟩ := hS (m+1)
  let I := ∫ z, ‖z‖ * ‖ρ z‖
  have hI : 0 ≤ I := integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have ht : Tendsto (fun ε : ℝ => C * (Real.sqrt d * ε * B * I)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ => C * (Real.sqrt d * ε * B * I)) := by fun_prop
    simpa only [mul_zero,zero_mul] using
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  filter_upwards [hp, reflectedEstimate d ℂ ρ hr hs hi K K' hKL,
    ht.eventually_lt_const ha, self_mem_nhdsWithin] with ε heq he ha' (he' : 0 < ε)
  rintro _ ⟨φ,hφ,rfl⟩
  obtain ⟨ψ,δ,hψ,hδ,hd⟩ := he φ
  have e : stageInclusion ℂ (K := K') (Ω := U) hLU δ =
      stageInclusion ℂ hLU ψ - zeroExtension ℂ h (stageInclusion ℂ hK φ) := by
    apply TestFunction.ext
    intro y
    change δ y = ψ y - zeroExtension ℂ h (stageInclusion ℂ hK φ) y
    rw [(zeroExtensionProperties d ℂ V U h _).1]
    exact hδ y
  rw [heq (stageInclusion ℂ hK φ) (stageInclusion ℂ (K := K') hLU ψ) hψ, ← map_sub, ← e]
  apply (hb δ).trans_lt
  apply lt_of_le_of_lt _ ha'
  exact mul_le_mul_of_nonneg_left ((hd m).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hB (mem_image_of_mem _ hφ))
      (mul_nonneg (Real.sqrt_nonneg _) he'.le)) hI)) hC.le

theorem localRegularization : LocalRegularization := by
  intro d U E _ _ _ _ _ _ _ _ _ _ T ρ hr hs hi
  refine ⟨D T ρ, smooth T hr hs hi, ?_⟩
  intro V hc h
  have hv : V ≤ U := subset_closure.trans h
  obtain ⟨b,hb,hsub⟩ := hc.exists_cthickening_subset_open U.isOpen h
  have small : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧
      ∀ x ∈ V, Metric.closedBall x ε ⊆ (U : Set (Space d)) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)]
      with ε (he : 0 < ε) (heb : ε < b)
    exact ⟨he, fun x hx y hy => hsub (Metric.mem_cthickening_of_dist_le y x b _
      (subset_closure hx) ((Metric.mem_closedBall.mp hy).trans heb.le))⟩
  have ex (ε : ℝ) : ∃ R : TestSpace ℂ V →L[ℂ] E,
      (0 < ε ∧ ∀ x ∈ V, Metric.closedBall x ε ⊆ (U : Set (Space d))) →
      Pair T ρ ε R ∧ ∀ φ : TestSpace ℂ V, VectorIntegralSpec.Represents volume
        (fun x => φ x • D T ρ ε [] x) (R φ) := by
    by_cases he : 0 < ε ∧ ∀ x ∈ V, Metric.closedBall x ε ⊆ (U : Set (Space d))
    · obtain ⟨R,hR⟩ := regular T hr hs hv he.1 he.2
      exact ⟨R, fun _ => hR⟩
    · exact ⟨0, fun e => (he e).elim⟩
  choose R hR using ex
  refine ⟨R, small.mono fun _ e => e.2, small.mono fun ε e => (hR ε e).2, ?_⟩
  intro l H hH q hq a ha
  filter_upwards [uniform T hr hs hi hv R (small.mono fun ε e => (hR ε e).1)
    _ (hH.image (testPartialWord V l)) q hq a ha] with ε he
  intro φ hφ
  rw [← smul_sub, map_smul_eq_mul]
  simpa only [norm_pow, norm_neg, norm_one, one_pow, one_mul] using
    he (testPartialWord V l φ) (mem_image_of_mem _ hφ)

end JointAnalysis.AN11.Regularization
