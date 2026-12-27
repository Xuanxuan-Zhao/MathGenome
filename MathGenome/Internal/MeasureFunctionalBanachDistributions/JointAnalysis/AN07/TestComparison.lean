import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TestComparison
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.Tests

noncomputable section
namespace JointAnalysis.AN07
open TopologicalSpace ExpandedFA.Distributions
open scoped BoundedContinuousFunction
open ContDiffMapSupportedIn

section Transport
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (𝕜 : Type) [RCLike 𝕜]

def pullStep (e : F ≃L[ℝ] E) {K : Compacts E} {L : Compacts F}
    (h : ∀ x, e x ∈ K → x ∈ L) :
    ContDiffMapSupportedIn E 𝕜 ⊤ K →L[𝕜] ContDiffMapSupportedIn F 𝕜 ⊤ L := by
  let A : ContDiffMapSupportedIn E 𝕜 ⊤ K →ₗ[𝕜] ContDiffMapSupportedIn F 𝕜 ⊤ L :=
    { toFun f := ⟨f ∘ e.toContinuousLinearMap, f.contDiff.comp e.toContinuousLinearMap.contDiff,
        fun x hx => f.zero_on_compl (fun hx' => hx (h x hx'))⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨A, WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms 𝕜 ..)
    (ContDiffMapSupportedIn.withSeminorms 𝕜 ..) A (.of_real fun i => ?_)⟩
  refine ⟨{i}, ‖e.toContinuousLinearMap‖ ^ i, fun f => ?_⟩
  rw [Finset.sup_singleton]
  apply (ContDiffMapSupportedIn.seminorm_top_le_iff 𝕜
    (mul_nonneg (by positivity) (apply_nonneg _ _)) i (A f)).2
  intro x _
  change ‖iteratedFDeriv ℝ i (f ∘ e.toContinuousLinearMap) x‖ ≤ _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ f.contDiff x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const, Finset.card_fin, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_apply_le_seminorm_top 𝕜) (by positivity)

def pullTest (e : F ≃L[ℝ] E) {U : Opens E} {V : Opens F}
    (h : ∀ x, e x ∈ U → x ∈ V) :
    TestFunction U 𝕜 ⊤ →L[𝕜] TestFunction V 𝕜 ⊤ := by
  let A : TestFunction U 𝕜 ⊤ →ₗ[𝕜] TestFunction V 𝕜 ⊤ :=
    { toFun f := ⟨f ∘ e.toHomeomorph, f.contDiff.comp e.contDiff, by
        unfold HasCompactSupport
        rw [tsupport_comp_eq_preimage]
        exact e.toHomeomorph.isCompact_preimage.mpr f.hasCompactSupport, by
        rw [tsupport_comp_eq_preimage]
        exact fun x hx => h x (f.tsupport_subset hx)⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨A, (TestFunction.continuous_iff_continuous_comp A).2 fun K hK => ?_⟩
  let L : Compacts F := ⟨e ⁻¹' (K : Set E), e.toHomeomorph.isCompact_preimage.mpr K.isCompact⟩
  have hL : (L : Set F) ⊆ V := fun x hx => h x (hK hx)
  exact ((TestFunction.ofSupportedInCLM 𝕜 hL).comp
    (pullStep 𝕜 e (K := K) (L := L) (fun _ hx => hx))).continuous

end Transport

variable {d : ℕ} (𝕜 : Type) [RCLike 𝕜]

def stepEquiv (K : Compacts (Space d)) :
    FixedSupport d 𝕜 K ≃L[𝕜] Step 𝕜 (coordCompact K) :=
  ContinuousLinearEquiv.equivOfInverse
    (pullStep 𝕜 (coordinates d).symm (K := K) (L := coordCompact K) fun _ hx => hx)
    (pullStep 𝕜 (coordinates d) fun _ hx => hx)
    (fun _ => rfl) (fun _ => rfl)

def testEquiv (Ω : Opens (Space d)) :
    TestSpace 𝕜 Ω ≃L[𝕜] Tests 𝕜 (coordOpen Ω) :=
  ContinuousLinearEquiv.equivOfInverse
    (pullTest 𝕜 (coordinates d).symm (U := Ω) (V := coordOpen Ω) fun _ hx => hx)
    (pullTest 𝕜 (coordinates d) fun _ hx => hx)
    (fun _ => rfl) (fun _ => rfl)

theorem wordComparison {k : ℕ} (K : Compacts (Space d)) (a : Fin k → Fin d)
    (f : FixedSupport d 𝕜 K) :
    P102.U4.coordinateWordSeminorm 𝕜 K a f =
      coordinateSeminorm 𝕜 (coordCompact K) a (stepEquiv 𝕜 K f) := by
  change ‖(P102.U4.coordinateEvaluation 𝕜 a).compLeftContinuousBounded (Space d)
    (structureMapCLM 𝕜 ⊤ k f)‖ =
    ‖coordinateDerivative 𝕜 (coordCompact K) a (stepEquiv 𝕜 K f)‖
  rw [BoundedContinuousFunction.norm_eq_iSup_norm, BoundedContinuousFunction.norm_eq_iSup_norm,
    ← (coordinates d).symm.toEquiv.iSup_comp]
  apply iSup_congr
  intro x
  let e := (coordinates d).symm.toContinuousLinearMap
  change ‖iteratedFDeriv ℝ k f (e x) (fun j => P102.U4.coordinateVector d (a j))‖ =
    ‖iteratedFDeriv ℝ k (f ∘ e) x (fun j => coordinateVector (a j))‖
  rw [e.iteratedFDeriv_comp_right f.contDiff x (by simp)]
  have hv (i : Fin d) : e (coordinateVector i) = P102.U4.coordinateVector d i := by
    rw [P102.U4.coordinateVector, EuclideanSpace.basisFun_apply]
    rfl
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hv]

theorem seminormComparison (K : Compacts (Space d)) (f : FixedSupport d 𝕜 K) (m : ℕ) :
    coordinateSupSeminorm 𝕜 K m f = stepSeminorm 𝕜 (coordCompact K) m (stepEquiv 𝕜 K f) := by
  unfold coordinateSupSeminorm P102.U4.coordinateSupSeminorm stepSeminorm
  rw [Seminorm.finset_sup_apply, Seminorm.finset_sup_apply]
  congr 2
  funext k
  apply Subtype.ext
  change P102.U4.coordinateOrderSeminorm 𝕜 K k f = (Finset.univ.sup (coordinateSeminorm (k := k) 𝕜 (coordCompact K))) (stepEquiv 𝕜 K f)
  unfold P102.U4.coordinateOrderSeminorm
  rw [Seminorm.finset_sup_apply, Seminorm.finset_sup_apply]
  congr 2
  funext a
  exact Subtype.ext (wordComparison 𝕜 K a f)

def distributionEquiv (Ω : Opens (Space d)) :
    DistributionSpace 𝕜 Ω ≃L[𝕜] ScalarDistribution 𝕜 (coordOpen Ω) :=
  (testEquiv 𝕜 Ω).arrowCongr (ContinuousLinearEquiv.refl 𝕜 𝕜)

theorem transposeComparison (Ω : Opens (Space d)) (u : DistributionSpace 𝕜 Ω)
    (f : TestSpace 𝕜 Ω) :
    distributionEquiv 𝕜 Ω u (testEquiv 𝕜 Ω f) = u f := rfl

theorem supportComparison (Ω : Opens (Space d)) (u : DistributionSpace 𝕜 Ω) :
    distributionSupport (distributionEquiv 𝕜 Ω u) =
      (coordinates d).symm ⁻¹' relativeSupport u := by
  have hv : vanishingRegion (distributionEquiv 𝕜 Ω u) =
      (coordinates d).symm ⁻¹' P102.U4.vanishingRegion u := by
    ext x
    constructor
    · rintro ⟨V, ⟨ho, hs, hz⟩, hx⟩
      refine Set.mem_sUnion.mpr ⟨coordinates d ⁻¹' V,
        ⟨ho.preimage (coordinates d).continuous, fun y hy => hs hy, ?_⟩, hx⟩
      intro f hf
      apply hz (testEquiv 𝕜 Ω f)
      change tsupport (f ∘ (coordinates d).symm.toHomeomorph) ⊆ V
      rw [tsupport_comp_eq_preimage]
      exact fun y hy => hf hy
    · rintro ⟨V, ⟨ho, hs, hz⟩, hx⟩
      refine Set.mem_sUnion.mpr ⟨(coordinates d).symm ⁻¹' V,
        ⟨ho.preimage (coordinates d).symm.continuous, fun y hy => hs hy, ?_⟩, hx⟩
      intro f hf
      apply hz ((testEquiv 𝕜 Ω).symm f)
      change tsupport (f ∘ (coordinates d).toHomeomorph) ⊆ V
      rw [tsupport_comp_eq_preimage]
      exact fun y hy => hf hy
  unfold distributionSupport
  rw [hv]
  rfl

theorem testComparison : Expected.testComparison := by
  intro d 𝕜 inst
  refine ⟨stepEquiv 𝕜, testEquiv 𝕜, fun Ω => (distributionEquiv 𝕜 Ω).toLinearEquiv,
    fun K f => ⟨rfl, tsupport_comp_eq_preimage f (coordinates d).symm.toHomeomorph,
      seminormComparison 𝕜 K f⟩,
    fun Ω f => ⟨rfl, tsupport_comp_eq_preimage f (coordinates d).symm.toHomeomorph⟩,
    fun Ω K h f => rfl, fun Ω u => ⟨transposeComparison 𝕜 Ω u, supportComparison 𝕜 Ω u⟩⟩

theorem stepEquiv_mono {K L : Compacts (Space d)} (h : K ≤ L) (f : FixedSupport d 𝕜 K) :
    stepEquiv 𝕜 L (ContDiffMapSupportedIn.monoCLM 𝕜 f) =
      ContDiffMapSupportedIn.monoCLM 𝕜 (stepEquiv 𝕜 K f) := by
  have h' : coordCompact K ≤ coordCompact L := fun _ hx => h hx
  apply DFunLike.coe_injective
  change (⇑(ContDiffMapSupportedIn.monoCLM 𝕜 f : FixedSupport d 𝕜 L)) ∘
    (coordinates d).symm = _
  rw [ContDiffMapSupportedIn.monoCLM_apply, ite_eq_left ⟨le_rfl, h⟩,
    ContDiffMapSupportedIn.monoCLM_apply, ite_eq_left ⟨le_rfl, h'⟩]
  rfl

theorem testEquiv_zeroExtension {U V : Opens (Space d)} (h : U ≤ V) (f : TestSpace 𝕜 U) :
    testEquiv 𝕜 V (zeroExtension 𝕜 h f) =
      TestFunction.monoCLM 𝕜 (testEquiv 𝕜 U f) := by
  have h' : coordOpen U ≤ coordOpen V := fun _ hx => h hx
  apply DFunLike.coe_injective
  change (⇑(TestFunction.monoCLM 𝕜 f : TestSpace 𝕜 V)) ∘ (coordinates d).symm = _
  rw [TestFunction.monoCLM_apply, ite_eq_left ⟨le_rfl, h⟩,
    TestFunction.monoCLM_apply, ite_eq_left ⟨le_rfl, h'⟩]
  rfl

end JointAnalysis.AN07
