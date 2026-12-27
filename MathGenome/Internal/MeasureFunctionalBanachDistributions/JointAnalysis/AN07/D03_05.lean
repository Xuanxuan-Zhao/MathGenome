import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TensorEvaluation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.EquicontinuousTests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.FiniteRadonDual
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C06_04
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.FunctionSpaces.ScalarRieszMarkov

open MeasureTheory D11.Ch18 ExpandedFA.P1
open scoped ZeroAtInfty TensorProduct
namespace JointAnalysis.AN07.D03_05
open TensorEvaluationSpec TensorTopologySpec TensorEvaluation TensorTopology D03_05Spec
open JointAnalysis.AN03.FiniteRadonDual

theorem uniformConvergence.{a,b,c,d} : D03_05Spec.uniformConvergence.{a,b,c,d} :=
  EquicontinuousTests.uniformConvergence

private theorem extendAlong {𝕜 U V : Type*} [RCLike 𝕜] [AddCommGroup U] [Module 𝕜 U]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] (T : U →ₗ[𝕜] V) (L : U →ₗ[𝕜] 𝕜)
    (c : ℝ) (h : ∀ u, ‖L u‖ ≤ c * ‖T u‖) :
    ∃ B : V →L[𝕜] 𝕜, ∀ u, L u = B (T u) := by
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have he (v : LinearMap.range T) : T (s v) = v :=
    congrArg Subtype.val (LinearMap.congr_fun hs v)
  let f := (L.comp s).mkContinuous c (fun v => by
    change ‖L (s v)‖ ≤ c * ‖v.val‖
    exact (h _).trans_eq (by rw [he]))
  obtain ⟨B, hb, _⟩ := C04_01.normExtension 𝕜 V _ f
  refine ⟨B, fun u => ?_⟩
  rw [show B (T u) = L (s (T.rangeRestrict u)) from hb (T.rangeRestrict u)]
  apply sub_eq_zero.mp
  rw [← map_sub, ← norm_le_zero_iff]
  refine (h _).trans ?_
  rw [map_sub, he, show (T.rangeRestrict u).val = T u from rfl, sub_self, norm_zero, mul_zero]

section
variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
  [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]
  (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) [CompactSpace (Disk p × Disk q)]

private noncomputable def testMap :
    Space false 𝕜 E F →ₗ[𝕜] C₀(Disk p × Disk q, 𝕜) where
  toFun u := ZeroAtInftyContinuousMap.ContinuousMap.liftZeroAtInfty (evaluation p q u)
  map_add' u v := by
    ext z
    exact map_add (D03_01.productEval z.1.val.toStrongDual z.2.val.toStrongDual) u v
  map_smul' a u := by
    ext z
    exact map_smul (D03_01.productEval z.1.val.toStrongDual z.2.val.toStrongDual) a u

private theorem norm_testMap (u : Space false 𝕜 E F) :
    ‖testMap p q u‖ = D03_01Spec.injectiveValue p q u := by
  obtain ⟨e, he, _⟩ :=
    ExpandedFA.FunctionSpaces.ScalarRieszMarkov.compact_identification (Disk p × Disk q) 𝕜
  have H : testMap p q u = e (evaluation p q u) := by
    ext z
    exact (he _ z).symm
  rw [H, e.norm_map]
  exact norm_evaluation p q u

private theorem continuous_testMap (hp : Continuous p) (hq : Continuous q) :
    Continuous (testMap p q) := by
  let i : Pair 𝕜 E F := (⟨p,hp⟩,⟨q,hq⟩)
  refine WithSeminorms.continuous_normedSpace_rng _ (withFamily false 𝕜 E F)
    (testMap p q) ⟨{i}, 1, ?_⟩
  rw [Finset.sup_singleton, one_smul]
  intro u
  rw [family_apply]
  exact (norm_testMap p q u).le

end

private theorem factor {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [Module ℝ E] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace E] [TopologicalSpace F] [T2Space E] [T2Space F]
    (hE : LCS 𝕜 E) (hF : LCS 𝕜 F) (A : Space false 𝕜 E F →L[𝕜] 𝕜) :
    ∃ (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F), Continuous p ∧ Continuous q ∧
      ∃ _hc : CompactSpace (Disk p × Disk q),
        ∃ B : C₀(Disk p × Disk q, 𝕜) →L[𝕜] 𝕜, ∀ u, A u = B (testMap p q u) := by
  obtain ⟨p,q,c,hp,hq,_,hb⟩ := EquicontinuousTests.singleBound A
  let := compactDisk hE p hp
  let := compactDisk hF q hq
  refine ⟨p,q,hp,hq,inferInstance,extendAlong (testMap p q) A.toLinearMap c ?_⟩
  intro u
  rw [norm_testMap]
  exact hb u

theorem realDual : D03_05Spec.realDual := by
  intro E F _ _ _ _ _ _ _ _ hE hF L
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨p,q,hp,hq,hc,B,hB⟩ := factor hE hF A
    obtain ⟨T,ht,_,hr⟩ := real_duality (Disk p × Disk q)
    obtain ⟨ν,⟨hν,rfl⟩,_⟩ := hr B
    refine ⟨p,q,hp,hq,hc,ν,hν.1 _ isCompact_univ,
      ⟨hν,(AN03.C06_04.sigmaCompactRadon _ hν).2⟩,fun u => ?_⟩
    obtain ⟨hi,he⟩ := ht ν (testMap p q u)
    exact ⟨hi,(hA u).trans ((hB u).trans he)⟩
  · rintro ⟨p,q,hp,hq,hc,ν,_,_,hL⟩
    obtain ⟨T,ht,_,_⟩ := real_duality (Disk p × Disk q)
    let S : Space false ℝ E F →L[ℝ] C₀(Disk p × Disk q, ℝ) :=
      ⟨testMap p q, continuous_testMap p q hp hq⟩
    refine ⟨(T ν).comp S,fun u => ?_⟩
    obtain ⟨_,he⟩ := ht ν (testMap p q u)
    exact (hL u).choose_spec.trans he.symm

theorem complexDual : D03_05Spec.complexDual := by
  intro E F _ _ _ _ _ _ _ _ _ _ _ _ hE hF L
  constructor
  · rintro ⟨A, hA⟩
    obtain ⟨p,q,hp,hq,hc,B,hB⟩ := factor hE hF A
    obtain ⟨T,ht,_,hr⟩ := complex_duality (Disk p × Disk q)
    obtain ⟨ν,⟨hν,rfl⟩,_⟩ := hr B
    refine ⟨p,q,hp,hq,hc,ν,hν.1 _ isCompact_univ,
      ⟨hν,(AN03.C06_04.sigmaCompactRadon _ hν).2⟩,fun u => ?_⟩
    obtain ⟨hi,he⟩ := ht ν (testMap p q u)
    exact ⟨hi,(hA u).trans ((hB u).trans he)⟩
  · rintro ⟨p,q,hp,hq,hc,ν,_,_,hL⟩
    obtain ⟨T,ht,_,_⟩ := complex_duality (Disk p × Disk q)
    let S : Space false ℂ E F →L[ℂ] C₀(Disk p × Disk q, ℂ) :=
      ⟨testMap p q, continuous_testMap p q hp hq⟩
    refine ⟨(T ν).comp S,fun u => ?_⟩
    obtain ⟨_,he⟩ := ht ν (testMap p q u)
    exact (hL u).choose_spec.trans he.symm

end JointAnalysis.AN07.D03_05
