import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.SummingLinks
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.L1Tensors
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.DualCompletion
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TensorTopology
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_02

open scoped lp TensorProduct NNReal
noncomputable section
namespace JointAnalysis.AN07.SummingLinks
open Links TensorTopologySpec TensorTopology D03_01Spec TensorEstimates

open D03_01
variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

private lemma scale_second {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {p q : Seminorm 𝕜 E} {t : Seminorm 𝕜 F} (hp : p ≤ q)
    {A : ℝ} (ha : 0 < A) (ht : ∀ y, t y ≤ A * ‖y‖) (u : E ⊗[𝕜] F) :
    injectiveValue p t u ≤ A * injectiveValue q (normSeminorm 𝕜 F) u := by
  refine csSup_le (s := TensorEstimatesSpec.tests p t u) ⟨0, (testBounds p t u).1⟩ ?_
  rintro _ ⟨φ,hφ,ψ,hψ,rfl⟩
  have hn : (A : 𝕜)⁻¹ • ψ ∈ dualDisk (normSeminorm 𝕜 F) := by
    intro y
    change ‖(A : 𝕜)⁻¹ * ψ y‖ ≤ ‖y‖
    rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos ha, inv_mul_le_iff₀ ha]
    exact (hψ y).trans (ht y)
  have hφ' : φ ∈ dualDisk q := fun x => (hφ x).trans (hp x)
  have h := eval_le_injective _ _ hφ' hn u
  have he (v : E ⊗[𝕜] F) :
      productEval φ ((A : 𝕜)⁻¹ • ψ) v = (A : 𝕜)⁻¹ * productEval φ ψ v := by
    induction v with
    | tmul x y =>
      simp only [productEval_tmul, smul_apply, smul_eq_mul]
      exact mul_left_comm _ _ _
    | add v w hv hw => rw [map_add, hv, hw, map_add, mul_add]
  rw [he, norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos ha, inv_mul_le_iff₀ ha] at h
  exact h

theorem tensor_domination [IsTopologicalAddGroup E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (he : topology true 𝕜 E F = topology false 𝕜 E F)
    (p : Seminorm 𝕜 E) (hp : Continuous p) :
    ∃ q : Seminorm 𝕜 E, Continuous q ∧ p ≤ q ∧ ∃ C : ℝ, 0 < C ∧
      ∀ u, projectiveValue p (normSeminorm 𝕜 F) u ≤
        C * injectiveValue q (normSeminorm 𝕜 F) u := by
  let k : Pair 𝕜 E F := (⟨p,hp⟩, ⟨normSeminorm 𝕜 F, continuous_norm⟩)
  have hc := (withFamily true 𝕜 E F).continuous_seminorm k
  rw [he] at hc
  obtain ⟨s,D,hD,h⟩ := (C02_02.seminormCriterion (withFamily false 𝕜 E F)
    (family true 𝕜 E F k)).mp hc
  let a := fun i : Pair 𝕜 E F => i.1.val
  let b := fun i : Pair 𝕜 E F => i.2.val
  have ha : Continuous (s.sup a : Seminorm 𝕜 E) := Seminorm.continuous_finsetSup fun i _ => i.1.property
  have hb : Continuous (s.sup b : Seminorm 𝕜 F) := Seminorm.continuous_finsetSup fun i _ => i.2.property
  obtain ⟨A,hA,hb'⟩ := (s.sup b).bound_of_continuous_normedSpace hb
  let q := p ⊔ s.sup a
  refine ⟨q, hp.sup ha, le_sup_left, D * A, mul_pos hD hA, fun u => ?_⟩
  have hu := h u
  have hu' := (family_apply true 𝕜 E F k u).symm.trans_le hu
  rw [mul_assoc]
  refine hu'.trans (mul_le_mul_of_nonneg_left ?_ hD.le)
  have h0 : 0 ≤ injectiveValue q (normSeminorm 𝕜 F) u :=
    test_le_injective _ _ (testBounds _ _ u).1
  refine Seminorm.finset_sup_apply_le (mul_nonneg hA.le h0) fun i hi => ?_
  refine (family_apply false 𝕜 E F i u).trans_le ?_
  have hiq : a i ≤ q := (Finset.le_sup (f := a) hi).trans le_sup_right
  exact scale_second (t := b i) hiq hA
    (fun y => (Seminorm.le_finset_sup_apply (p := b) hi).trans (hb' y)) u

section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] {n : ℕ}

private def weakSum (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] (z : Fin n → X) :=
  sSup {a : ℝ | ∃ φ : X →L[𝕜] 𝕜, ‖φ‖ ≤ 1 ∧ (∑ i, ‖φ (z i)‖) = a}

private lemma test_le (z : Fin n → X) (φ : X →L[𝕜] 𝕜) (hφ : ‖φ‖ ≤ 1) :
    ∑ i, ‖φ (z i)‖ ≤ weakSum 𝕜 z := by
  unfold weakSum
  refine le_csSup ?_ ⟨φ,hφ,rfl⟩
  refine ⟨∑ i, ‖z i‖, ?_⟩
  rintro _ ⟨ψ,hψ,rfl⟩
  exact Finset.sum_le_sum fun i _ => by simpa using ψ.le_of_opNorm_le hψ (z i)

private lemma weakSum_error (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] (w z : Fin n → X) :
    weakSum 𝕜 w ≤ weakSum 𝕜 z + ∑ i, ‖w i - z i‖ := by
  unfold weakSum
  refine csSup_le ⟨_, 0, by simp, rfl⟩ ?_
  rintro _ ⟨φ,hφ,rfl⟩
  refine le_trans ?_ (add_le_add_left (test_le z φ hφ) _)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : ‖φ (w i) - φ (z i)‖ ≤ ‖w i - z i‖ := by
    simpa only [map_sub, one_mul] using φ.le_of_opNorm_le hφ (w i - z i)
  exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right h _)

private lemma extend_estimate {A : Type*} {f : A → X} (hf : DenseRange f)
    (T : X →L[𝕜] Y) {C : ℝ} (hC : 0 < C)
    (h : ∀ x : Fin n → A, ∑ i, ‖T (f (x i))‖ ≤ C * weakSum 𝕜 (f ∘ x))
    (z : Fin n → X) : ∑ i, ‖T (z i)‖ ≤ C * weakSum 𝕜 z := by
  have hd : DenseRange (fun x : Fin n → A => f ∘ x) :=
    DenseRange.piMap (X := fun _ : Fin n => A) (Y := fun _ => X)
      (f := fun _ => f) fun _ => hf
  have hh (w : Fin n → X) : ∑ i, ‖T (w i)‖ ≤ C * (weakSum 𝕜 z + ∑ i, ‖w i - z i‖) := by
    refine hd.induction_on w (isClosed_le ?_ ?_) fun x =>
      (h x).trans (mul_le_mul_of_nonneg_left (weakSum_error 𝕜 _ z) hC.le)
    · exact continuous_finsetSum _ fun i _ => (T.continuous.comp (continuous_apply i)).norm
    · exact continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).sub continuous_const).norm))
  simpa using hh z

end

private lemma on_image {p q r : Seminorm 𝕜 E} (hpq : p ≤ q) (hqr : q ≤ r)
    {C : ℝ} (hc : 0 < C)
    (h : ∀ u, projectiveValue p (normSeminorm 𝕜 ℓ¹(ℕ, 𝕜)) u ≤
      C * injectiveValue q (normSeminorm 𝕜 ℓ¹(ℕ, 𝕜)) u)
    {n : ℕ} (x : Fin n → E) :
    ∑ i, ‖J (hpq.trans hqr) (j r (x i))‖ ≤ C * weakSum 𝕜 (j r ∘ x) := by
  let t := normSeminorm 𝕜 ℓ¹(ℕ, 𝕜)
  let u := ∑ i, x i ⊗ₜ[𝕜] (lp.single 1 (i : ℕ) (1 : 𝕜) : ℓ¹(ℕ, 𝕜))
  have hπ : projectiveValue p t u = ∑ i, p (x i) :=
    (L1Tensors.formulas p x Fin.valEmbedding).1
  have hε : injectiveValue r t u =
      sSup {a : ℝ | ∃ φ ∈ dualDisk r, (∑ i, ‖φ (x i)‖) = a} :=
    (L1Tensors.formulas r x Fin.valEmbedding).2
  simp only [J_j, norm_j]
  refine hπ.symm.trans_le ((h u).trans (mul_le_mul_of_nonneg_left ?_ hc.le))
  refine (injectiveMono q t r t hqr le_rfl u).trans (hε.trans_le ?_)
  have hz : (0 : E →L[𝕜] 𝕜) ∈ dualDisk r := fun y => by
    simp
  refine csSup_le ⟨_, 0, hz, rfl⟩ ?_
  rintro _ ⟨φ,hφ,rfl⟩
  obtain ⟨T,⟨hT,he⟩,_⟩ := DualCompletion.extend_test hφ
  simpa only [Function.comp_apply, he] using test_le (j r ∘ x) T hT

theorem estimate : Spec.Estimate := by
  intro 𝕜 E _ _ _ _ _ he
  refine ⟨fun p => NullQuotient.existsNormedCopy p, @J 𝕜 E _ _ _, @J_j 𝕜 E _ _ _, ?_⟩
  intro p hp
  obtain ⟨q,hq,hpq,C,hC,h⟩ := tensor_domination he p hp
  refine ⟨q,hq,hpq,C,hC,?_⟩
  intro r _ hqr n z
  exact extend_estimate (dense_j r) (J (hpq.trans hqr)) hC (on_image hpq hqr hC h) z

end JointAnalysis.AN07.SummingLinks
