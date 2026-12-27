import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.SmoothComparison
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestComparison
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Distributions.CompactDistributionsAndSmoothDual

noncomputable section
namespace JointAnalysis.AN07
open TopologicalSpace ExpandedFA.Distributions
variable {d : ℕ} (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d))

def smoothLinearEquiv :
    SmoothFunctions 𝕜 Ω ≃ₗ[𝕜] ExpandedFA.Distributions.SmoothFunctions 𝕜 (coordOpen Ω) where
  toFun f := ⟨f.val ∘ (coordinates d).symm,
    f.property.1.comp (coordinates d).symm.contDiff.contDiffOn (fun _ hx => hx),
    fun _ hx => f.property.2 _ hx⟩
  invFun f := ⟨f.val ∘ coordinates d,
    f.property.1.comp (coordinates d).contDiff.contDiffOn (fun _ hx => hx),
    fun _ hx => f.property.2 hx⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem smoothWordComparison (K : Compacts (Space d)) (h : (K : Set (Space d)) ⊆ Ω)
    {k : ℕ} (a : Fin k → Fin d) (f : SmoothFunctions 𝕜 Ω) :
    P102.U4.smoothWordSeminorm 𝕜 K h a f =
    smoothCoordinateSeminorm 𝕜 (coordOpen Ω) ⟨(⟨coordCompact K, coordSubset h⟩, k), a⟩
      (smoothLinearEquiv 𝕜 Ω f) := by
  let e := (coordinates d).symm
  let u : ↥(coordCompact K) ≃ ↥K :=
    ⟨fun x => ⟨e x, x.property⟩, fun x => ⟨coordinates d x, x.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let q : SmoothJetIndex (coordOpen Ω) := (⟨coordCompact K, coordSubset h⟩, k)
  change ‖P102.U4.smoothWordJet 𝕜 K h a f‖ =
    ‖((coordinateEvaluation 𝕜 a).compLeftContinuous 𝕜 q.1.val)
      (smoothJetLM 𝕜 (coordOpen Ω) q (smoothLinearEquiv 𝕜 Ω f))‖
  rw [ContinuousMap.norm_eq_iSup_norm, ContinuousMap.norm_eq_iSup_norm, ← u.iSup_comp]
  apply iSup_congr
  intro x
  change ‖iteratedFDeriv ℝ k f.val (e x) (fun j => P102.U4.coordinateVector d (a j))‖ =
    ‖iteratedFDeriv ℝ k (f.val ∘ e) x (fun j => coordinateVector (a j))‖
  have he := e.iteratedFDerivWithin_comp_right f.val uniqueDiffOn_univ
    (Set.mem_univ (e x)) k
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at he
  have hv (i : Fin d) : e.toContinuousLinearMap (coordinateVector i) =
      P102.U4.coordinateVector d i := by
    rw [P102.U4.coordinateVector, EuclideanSpace.basisFun_apply]
    rfl
  rw [he]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hv]

def smoothEquiv :
    SmoothFunctions 𝕜 Ω ≃L[𝕜] ExpandedFA.Distributions.SmoothFunctions 𝕜 (coordOpen Ω) := by
  have hp : WithSeminorms (P102.U4.smoothSeminormFamily 𝕜 Ω) := ⟨rfl⟩
  letI := hp.isTopologicalAddGroup
  have hq := smooth_coordinate_topology 𝕜 d (coordOpen Ω)
  refine { smoothLinearEquiv 𝕜 Ω with continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply WithSeminorms.continuous_of_continuous_comp hq (smoothLinearEquiv 𝕜 Ω).toLinearMap
    rintro ⟨⟨⟨L, hL⟩, k⟩, a⟩
    let K : Compacts (Space d) := ⟨coordinates d ⁻¹' (L : Set (Domain d)),
      (coordinates d).toHomeomorph.isCompact_preimage.mpr L.isCompact⟩
    have h : (K : Set (Space d)) ⊆ Ω := fun x hx => hL (show coordinates d x ∈ L from hx)
    apply Seminorm.continuous_of_le (hp.continuous_seminorm (⟨K,h⟩,k))
    intro f
    refine (smoothWordComparison 𝕜 Ω K h a f).symm.le.trans ?_
    unfold P102.U4.smoothSeminormFamily P102.U4.smoothSeminorm
    exact (Seminorm.le_finset_sup_apply (Finset.mem_univ a)).trans
      (Seminorm.le_finset_sup_apply (p := fun n => Finset.univ.sup (P102.U4.smoothWordSeminorm (k := n) 𝕜 K h))
        (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  · apply WithSeminorms.continuous_of_continuous_comp hp (smoothLinearEquiv 𝕜 Ω).symm.toLinearMap
    rintro ⟨⟨K,h⟩,m⟩
    unfold P102.U4.smoothSeminormFamily P102.U4.smoothSeminorm
    rw [SeminormFamily.finset_sup_comp]
    apply Seminorm.continuous_finsetSup
    intro k _
    rw [SeminormFamily.comp_apply, SeminormFamily.finset_sup_comp]
    apply Seminorm.continuous_finsetSup
    intro a _
    apply Seminorm.continuous_of_le
      (hq.continuous_seminorm ⟨(⟨coordCompact K, coordSubset h⟩, k), a⟩)
    intro f
    exact (smoothWordComparison 𝕜 Ω K h a ((smoothLinearEquiv 𝕜 Ω).symm f)).le

theorem smoothComparison : Expected.smoothComparison := by
  intro d 𝕜 inst Ω
  refine ⟨smoothEquiv 𝕜 Ω, fun _ => rfl, ?_⟩
  intro φ ψ h
  exact Subtype.ext h.symm

theorem smoothEquiv_testToSmooth (φ : TestSpace 𝕜 Ω) :
    smoothEquiv 𝕜 Ω (P102.U4.testToSmooth 𝕜 φ) =
      testToSmoothLM 𝕜 (coordOpen Ω) (testEquiv 𝕜 Ω φ) := rfl

end JointAnalysis.AN07
