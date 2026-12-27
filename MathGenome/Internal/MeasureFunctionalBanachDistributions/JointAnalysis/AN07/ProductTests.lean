import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.ProductTests
import MathGenome.Internal.FourierSobolev.P102.U4.TestSpace

noncomputable section
open TopologicalSpace P102.U4
open scoped ContDiff
namespace JointAnalysis.AN07

variable {a b : ℕ} {𝕜 : Type} [RCLike 𝕜]

def outerFun (f : Space a → 𝕜) (g : Space b → 𝕜) (z : Space (a+b)) : 𝕜 :=
  f (splitCoords a b z).1 * g (splitCoords a b z).2

variable {f : Space a → 𝕜} {g : Space b → 𝕜}

theorem outerFun_smooth (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (outerFun f g) :=
  (hf.comp (splitCoords a b).contDiff.fst).mul (hg.comp (splitCoords a b).contDiff.snd)

theorem outerFun_support (f : Space a → 𝕜) (g : Space b → 𝕜) :
    tsupport (outerFun f g) ⊆ splitCoords a b ⁻¹' (tsupport f ×ˢ tsupport g) := by
  apply closure_minimal _ (((isClosed_tsupport f).prod (isClosed_tsupport g)).preimage
    (splitCoords a b).continuous)
  intro z hz
  exact ⟨subset_tsupport f (left_ne_zero_of_mul hz), subset_tsupport g (right_ne_zero_of_mul hz)⟩

private lemma coordL (i : Fin a) :
    splitCoords a b (coordinateVector (a+b) (i.castAdd b)) = (coordinateVector a i, 0) := by
  apply Prod.ext
  · ext j
    change coordinateVector (a+b) (i.castAdd b) (j.castAdd b) = coordinateVector a i j
    simp [coordinateVector]
  · ext j
    change coordinateVector (a+b) (i.castAdd b) (Fin.natAdd a j) = 0
    have h : Fin.natAdd a j ≠ i.castAdd b := by intro e; have := congrArg Fin.val e; simp at this; omega
    simp [coordinateVector, h]

private lemma coordR (j : Fin b) :
    splitCoords a b (coordinateVector (a+b) (Fin.natAdd a j)) = (0, coordinateVector b j) := by
  apply Prod.ext
  · ext i
    change coordinateVector (a+b) (Fin.natAdd a j) (i.castAdd b) = 0
    have h : Fin.natAdd a j ≠ i.castAdd b := by intro e; have := congrArg Fin.val e; simp at this; omega
    simp [coordinateVector, Ne.symm h]
  · ext i
    change coordinateVector (a+b) (Fin.natAdd a j) (Fin.natAdd a i) = coordinateVector b j i
    simp [coordinateVector]

private lemma outer_deriv (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (z v : Space (a+b)) :
    fderiv ℝ (outerFun f g) z v =
      f (splitCoords a b z).1 * fderiv ℝ g (splitCoords a b z).2 (splitCoords a b v).2 +
      g (splitCoords a b z).2 * fderiv ℝ f (splitCoords a b z).1 (splitCoords a b v).1 := by
  have h := (splitCoords a b).toContinuousLinearMap.hasFDerivAt (x := z)
  have h₁ := ((hf.differentiable (by simp) _).hasFDerivAt.comp z h.fst)
  have h₂ := ((hg.differentiable (by simp) _).hasFDerivAt.comp z h.snd)
  exact congrArg (fun D : Space (a+b) →L[ℝ] 𝕜 => D v) (h₁.mul h₂).fderiv

private lemma partial_cons (hf : ContDiff ℝ ∞ f) (i : Fin a) (α : MultiIndex a) :
    multiPartial f (i ::ₘ α) = fun x => fderiv ℝ (multiPartial f α) x (coordinateVector a i) := by
  apply partialWord_perm hf (l' := i :: α.sort (· ≤ ·))
  apply Multiset.coe_eq_coe.mp
  rw [Multiset.sort_eq]
  change i ::ₘ α = i ::ₘ (↑(α.sort (· ≤ ·)) : Multiset (Fin a))
  rw [Multiset.sort_eq]

private lemma smooth_partial (hf : ContDiff ℝ ∞ f) (α : MultiIndex a) :
    ContDiff ℝ ∞ (multiPartial f α) := partialWord_contDiff hf _

theorem outerFun_partial (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (α : MultiIndex a) (β : MultiIndex b) :
    multiPartial (outerFun f g) (productIndex α β) =
      outerFun (multiPartial f α) (multiPartial g β) := by
  induction α using Multiset.induction_on with
  | empty =>
    induction β using Multiset.induction_on with
    | empty => simp [productIndex, multiPartial, partialWord]
    | cons j β ih =>
      rw [show productIndex (0 : MultiIndex a) (j ::ₘ β) =
        Fin.natAdd a j ::ₘ productIndex (0 : MultiIndex a) β by simp [productIndex],
        partial_cons (outerFun_smooth hf hg), ih, partial_cons hg]
      funext z
      rw [outer_deriv (smooth_partial hf _) (smooth_partial hg _), coordR]
      simp [outerFun]
  | cons i α ih =>
    rw [show productIndex (i ::ₘ α) β = i.castAdd b ::ₘ productIndex α β by
          simp [productIndex], partial_cons (outerFun_smooth hf hg), ih, partial_cons hf]
    funext z
    rw [outer_deriv (smooth_partial hf _) (smooth_partial hg _), coordL]
    simp [outerFun, mul_comm]

theorem productIndex_surjective (γ : MultiIndex (a+b)) :
    ∃ α : MultiIndex a, ∃ β : MultiIndex b, γ = productIndex α β := by
  induction γ using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp [productIndex]⟩
  | cons i γ ih =>
    obtain ⟨α, β, rfl⟩ := ih
    cases i using Fin.addCases with
    | left i => exact ⟨i ::ₘ α, β, by simp [productIndex]⟩
    | right j => exact ⟨α, j ::ₘ β, by simp [productIndex]⟩

variable {U : Opens (Space a)} {V : Opens (Space b)}
  {K : Compacts (Space a)} {L : Compacts (Space b)}

def productTest (φ : TestSpace 𝕜 U) (ψ : TestSpace 𝕜 V) :
    TestSpace 𝕜 (productOpen U V) :=
  ⟨outerFun φ ψ, outerFun_smooth φ.contDiff ψ.contDiff,
   ((splitCoords a b).toHomeomorph.isCompact_preimage.mpr
     (IsCompact.prod φ.hasCompactSupport ψ.hasCompactSupport)).of_isClosed_subset
       (isClosed_tsupport _) (outerFun_support φ ψ),
   fun _ hz => ⟨φ.tsupport_subset (outerFun_support φ ψ hz).1,
                ψ.tsupport_subset (outerFun_support φ ψ hz).2⟩⟩

def productStage (φ : FixedSupport a 𝕜 K) (ψ : FixedSupport b 𝕜 L) :
    FixedSupport (a+b) 𝕜 (productCompact K L) :=
  ⟨outerFun φ ψ, outerFun_smooth φ.contDiff ψ.contDiff,
   fun _ hz => image_eq_zero_of_notMem_tsupport (fun h => hz
     ⟨φ.tsupport_subset (outerFun_support φ ψ h).1,
      ψ.tsupport_subset (outerFun_support φ ψ h).2⟩)⟩

def productTestLinear (𝕜 : Type) [RCLike 𝕜] (U : Opens (Space a)) (V : Opens (Space b)) :
    TestSpace 𝕜 U →ₗ[𝕜] TestSpace 𝕜 V →ₗ[𝕜] TestSpace 𝕜 (productOpen U V) :=
  LinearMap.mk₂ 𝕜 productTest
    (fun _ _ _ => TestFunction.ext fun _ => add_mul _ _ _)
    (fun _ _ _ => TestFunction.ext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => TestFunction.ext fun _ => mul_add _ _ _)
    (fun _ _ _ => TestFunction.ext fun _ => mul_left_comm _ _ _)

def productStageLinear (𝕜 : Type) [RCLike 𝕜] (K : Compacts (Space a)) (L : Compacts (Space b)) :
    FixedSupport a 𝕜 K →ₗ[𝕜] FixedSupport b 𝕜 L →ₗ[𝕜]
      FixedSupport (a+b) 𝕜 (productCompact K L) :=
  LinearMap.mk₂ 𝕜 productStage
    (fun _ _ _ => ContDiffMapSupportedIn.ext fun _ => add_mul _ _ _)
    (fun _ _ _ => ContDiffMapSupportedIn.ext fun _ => mul_assoc _ _ _)
    (fun _ _ _ => ContDiffMapSupportedIn.ext fun _ => mul_add _ _ _)
    (fun _ _ _ => ContDiffMapSupportedIn.ext fun _ => mul_left_comm _ _ _)

theorem productStage_bound (φ : FixedSupport a 𝕜 K) (ψ : FixedSupport b 𝕜 L) (m : ℕ) :
    coordinateSupSeminorm 𝕜 (productCompact K L) m (productStage φ ψ) ≤
      coordinateSupSeminorm 𝕜 K m φ * coordinateSupSeminorm 𝕜 L m ψ := by
  have hf := apply_nonneg (coordinateSupSeminorm 𝕜 K m) φ
  have hg := apply_nonneg (coordinateSupSeminorm 𝕜 L m) ψ
  apply (multiIndexSeminormFormula _ 𝕜 _ m _ _ (mul_nonneg hf hg)).mpr
  intro γ hγ z hz
  obtain ⟨α, β, rfl⟩ := productIndex_surjective (a := a) (b := b) γ
  simp only [productIndex, Multiset.card_add, Multiset.card_map] at hγ
  have h₁ := (multiIndexSeminormFormula a 𝕜 K m φ _ hf).mp le_rfl α
    (by omega) (splitCoords a b z).1 hz.1
  have h₂ := (multiIndexSeminormFormula b 𝕜 L m ψ _ hg).mp le_rfl β
    (by omega) (splitCoords a b z).2 hz.2
  change ‖multiPartial (outerFun φ ψ) (productIndex α β) z‖ ≤ _
  rw [outerFun_partial φ.contDiff ψ.contDiff, outerFun, norm_mul]
  exact mul_le_mul h₁ h₂ (norm_nonneg _) hf

theorem existsProductTests : Expected.ProductTests := by
  intro a b 𝕜 _ U V
  refine ⟨productTestLinear 𝕜 U V, fun φ ψ => ⟨fun _ => rfl, outerFun_support φ ψ, ?_⟩⟩
  intro α β z
  exact congrFun (outerFun_partial φ.contDiff ψ.contDiff α β) z

theorem existsProductStages : Expected.ProductStages := by
  intro a b 𝕜 _ K L
  exact ⟨productStageLinear 𝕜 K L, fun φ ψ => ⟨fun _ => rfl, productStage_bound φ ψ⟩⟩

end JointAnalysis.AN07
