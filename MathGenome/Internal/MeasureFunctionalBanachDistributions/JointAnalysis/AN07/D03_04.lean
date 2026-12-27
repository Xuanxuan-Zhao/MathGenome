import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.DualCompletion
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TensorKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BilinearCompletion
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D03_03

open scoped TensorProduct
namespace JointAnalysis.AN07.D03_04
open NullQuotient Links D03_01Spec TensorEstimatesSpec
open ExpandedFA.P1.SeminormNullQuotient

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
  [Module 𝕜 E] [Module 𝕜 F] (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)

private theorem map_costs {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] (f : E →ₗ[𝕜] X) (g : F →ₗ[𝕜] Y)
    (hf : ∀ x, ‖f x‖ = p x) (hg : ∀ y, ‖g y‖ = q y) (u : E ⊗[𝕜] F) :
    costs p q u ⊆ costs (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y) (TensorProduct.map f g u) := by
  rintro _ ⟨n,x,y,rfl,rfl⟩
  refine ⟨n,fun k => f (x k),fun k => g (y k), by simp, ?_⟩
  change (∑ k, ‖f (x k)‖ * ‖g (y k)‖) = _
  simp only [hf, hg]

private theorem kernel_cost (u : E ⊗[𝕜] F)
    (h : TensorProduct.map (proj p) (proj q) u = 0) : 0 ∈ costs p q u := by
  let M := nullSubspace p
  let N := nullSubspace q
  have hu : u ∈ LinearMap.ker (TensorProduct.map M.mkQ N.mkQ) := h
  rw [(tensorQuotient_surjective_ker M N).2] at hu
  obtain ⟨_, ⟨v,rfl⟩, _, ⟨w,rfl⟩, rfl⟩ := Submodule.mem_sup.mp hu
  have ha {a b : E ⊗[𝕜] F} (h₁ : 0 ∈ costs p q a) (h₂ : 0 ∈ costs p q b) :
      0 ∈ costs p q (a + b) := by
    simpa only [add_zero] using TensorEstimates.add_cost p q h₁ h₂
  clear h hu
  refine ha ?_ ?_
  · induction v with
    | tmul x y =>
      change 0 ∈ costs p q ((x : E) ⊗ₜ[𝕜] y)
      simpa only [show p x.val = 0 from x.property, zero_mul] using
        TensorEstimates.single_cost p q x.val y
    | add a b h₁ h₂ => rw [map_add]; exact ha h₁ h₂
  · induction w with
    | tmul x y =>
      change 0 ∈ costs p q (x ⊗ₜ[𝕜] (y : F))
      simpa only [show q y.val = 0 from y.property, mul_zero] using
        TensorEstimates.single_cost p q x y.val
    | add a b h₁ h₂ => rw [map_add]; exact ha h₁ h₂

theorem quotient_costs (u : E ⊗[𝕜] F) :
    costs p q u = costs (normSeminorm 𝕜 (V p)) (normSeminorm 𝕜 (V q))
      (TensorProduct.map (proj p) (proj q) u) := by
  apply Set.Subset.antisymm (map_costs p q _ _ (norm_proj p) (norm_proj q) u)
  rintro _ ⟨n,x,y,h,rfl⟩
  choose a ha using fun k => proj_surjective p (x k)
  choose b hb using fun k => proj_surjective q (y k)
  let v := ∑ k, a k ⊗ₜ[𝕜] b k
  have hv : TensorProduct.map (proj p) (proj q) (u - v) = 0 := by
    rw [map_sub, sub_eq_zero, ← h]
    simp [v,ha,hb]
  have hc : (∑ k, ‖x k‖ * ‖y k‖) ∈ costs p q v := by
    refine ⟨n,a,b,rfl,?_⟩
    simp only [← ha, ← hb, norm_proj]
  change (∑ k, ‖x k‖ * ‖y k‖) ∈ costs p q u
  simpa only [sub_add_cancel, zero_add] using
    TensorEstimates.add_cost p q (kernel_cost p q _ hv) hc

theorem projective_completion (u : E ⊗[𝕜] F) :
    projectiveValue p q u = projectiveValue (normSeminorm 𝕜 (B p))
      (normSeminorm 𝕜 (B q)) (TensorProduct.map (j p) (j q) u) := by
  apply le_antisymm
  · change sInf (costs p q u) ≤ _
    rw [quotient_costs]
    refine (D03_03.normFormula 𝕜 (V p) (V q) (TensorProduct.map (proj p) (proj q) u)).le.trans ?_
    apply csSup_le
    · exact ⟨_, 0, fun x y => by simp [mul_nonneg (norm_nonneg x) (norm_nonneg y)], rfl⟩
    rintro _ ⟨b,hb,rfl⟩
    obtain ⟨A,he,hA⟩ := BilinearCompletion.extension 𝕜 _ _ _ _ (i p) (i q)
      (dense_i p) (dense_i q) b hb
    have eq : TensorProduct.lift b (TensorProduct.map (proj p) (proj q) u) =
        TensorProduct.lift A.toLinearMap₁₂ (TensorProduct.map (j p) (j q) u) := by
      induction u with
      | tmul x y => exact (he (proj p x) (proj q y)).symm
      | add a c ha hc => simp only [map_add, ha, hc]
    rw [eq]
    exact D03_03.lift_bound A.toLinearMap₁₂ (normSeminorm 𝕜 (B p))
      (normSeminorm 𝕜 (B q)) (normSeminorm 𝕜 𝕜) hA _
  · exact le_csInf (TensorEstimates.costBounds p q u).1 fun _ h =>
      TensorEstimates.projective_le_cost _ _ (map_costs p q _ _ (norm_j p) (norm_j q) u h)

private theorem norm_disk {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : X →L[𝕜] 𝕜) : T ∈ dualDisk (normSeminorm 𝕜 X) ↔ ‖T‖ ≤ 1 := by
  constructor
  · intro h
    exact T.opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact h x
  · intro h x
    exact (T.le_of_opNorm_le h x).trans_eq (one_mul _)

variable [TopologicalSpace E] [TopologicalSpace F]

private theorem eval_completion (u : E ⊗[𝕜] F) {f : E →L[𝕜] 𝕜} {g : F →L[𝕜] 𝕜}
    {T : B p →L[𝕜] 𝕜} {S : B q →L[𝕜] 𝕜}
    (hf : ∀ x, T (j p x) = f x) (hg : ∀ y, S (j q y) = g y) :
    productEvalValue T S (TensorProduct.map (j p) (j q) u) = productEvalValue f g u := by
  induction u with
  | tmul x y => exact congrArg₂ (· * ·) (hf x) (hg y)
  | add a b ha hb => simp only [map_add, ha, hb]

variable [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]

theorem injective_completion (hp : Continuous p) (hq : Continuous q) (u : E ⊗[𝕜] F) :
    injectiveValue p q u = injectiveValue (normSeminorm 𝕜 (B p))
      (normSeminorm 𝕜 (B q)) (TensorProduct.map (j p) (j q) u) := by
  change sSup (tests p q u) = sSup (tests (normSeminorm 𝕜 (B p))
    (normSeminorm 𝕜 (B q)) (TensorProduct.map (j p) (j q) u))
  apply congrArg sSup
  apply Set.Subset.antisymm
  · rintro _ ⟨f,hf,g,hg,rfl⟩
    obtain ⟨T,⟨ht,he⟩,_⟩ := DualCompletion.extend_test hf
    obtain ⟨S,⟨hs,hd⟩,_⟩ := DualCompletion.extend_test hg
    exact ⟨T,(norm_disk T).mpr ht,S,(norm_disk S).mpr hs,
      congrArg norm (eval_completion p q u he hd)⟩
  · rintro _ ⟨T,ht,S,hs,rfl⟩
    obtain ⟨f,hf,he⟩ := DualCompletion.pullback_test hp T ((norm_disk T).mp ht)
    obtain ⟨g,hg,hd⟩ := DualCompletion.pullback_test hq S ((norm_disk S).mp hs)
    exact ⟨f,hf,g,hg,congrArg norm (eval_completion p q u he hd).symm⟩

theorem reduction : D03_04Spec.Reduction := by
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ p q hp hq
  exact ⟨existsNormedCopy p, existsNormedCopy q, fun u =>
    ⟨projective_completion p q u, injective_completion p q hp hq u⟩⟩

end JointAnalysis.AN07.D03_04
