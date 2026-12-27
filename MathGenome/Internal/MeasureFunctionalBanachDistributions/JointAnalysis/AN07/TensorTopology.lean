import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorTopology
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TensorEstimates

open scoped TensorProduct Topology
noncomputable section
namespace JointAnalysis.AN07.TensorTopology
open TensorTopologySpec D03_01Spec TensorEstimates TensorEstimatesSpec D03_01

section
variable (b : Bool) (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
  [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]

private theorem exists_seminorm (i : Pair 𝕜 E F) :
    ∃ S : Seminorm 𝕜 (Space b 𝕜 E F), ∀ u, S u = value b 𝕜 E F i.1.val i.2.val u := by
  cases b
  · exact TensorEstimates.injectiveSeminorm i.1.val i.2.val
  · exact TensorEstimates.projectiveSeminorm i.1.val i.2.val

def family (i : Pair 𝕜 E F) := (exists_seminorm b 𝕜 E F i).choose

theorem family_apply (i : Pair 𝕜 E F) (u : Space b 𝕜 E F) :
    family b 𝕜 E F i u = value b 𝕜 E F i.1.val i.2.val u :=
  (exists_seminorm b 𝕜 E F i).choose_spec u

private theorem open_iff [t : TopologicalSpace (Space b 𝕜 E F)]
    (h : WithSeminorms (family b 𝕜 E F)) (U : Set (Space b 𝕜 E F)) :
    IsOpen U ↔ finiteTestOpen (value b 𝕜 E F) U := by
  classical
  constructor
  · intro ho u₀ hu
    let u : Space b 𝕜 E F := u₀
    obtain ⟨s, r, hr, hs⟩ := (h.isOpen_iff_mem_balls U).mp ho u hu
    let e := (Fintype.equivFin s).symm
    refine ⟨_, fun j => (e j).val.1.val, fun j => (e j).val.2.val, fun _ => r,
      fun j => ⟨(e j).val.1.property, (e j).val.2.property, hr⟩, ?_⟩
    intro v hv
    let w : Space b 𝕜 E F := v
    apply @hs w
    rw [Seminorm.ball_finset_sup_eq_iInter _ _ _ hr, Set.mem_iInter₂]
    intro i hi
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hi⟩
    rw [Seminorm.mem_ball, family_apply]
    specialize hv j
    simp only [hj] at hv
    exact hv
  · intro H
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    obtain ⟨n,p,q,r,hc,hs⟩ := H u hu
    let a : Fin n → Pair 𝕜 E F := fun i => (⟨p i,(hc i).1⟩,⟨q i,(hc i).2.1⟩)
    refine Filter.mem_of_superset (x := ⋂ i, (family b 𝕜 E F (a i)).ball u (r i))
      (Filter.iInter_mem.mpr fun i => ?_) ?_
    · apply (h.mem_nhds_iff _ _).mpr
      exact ⟨{a i}, r i, (hc i).2.2, by rw [Finset.sup_singleton]⟩
    · intro v hv
      apply hs v
      intro i
      have hi := Set.mem_iInter.mp hv i
      rw [Seminorm.mem_ball, family_apply] at hi
      exact hi

theorem withFamily : WithSeminorms (family b 𝕜 E F) := by
  refine ⟨?_⟩
  let t := (SeminormFamily.moduleFilterBasis (family b 𝕜 E F)).topology
  have H := open_iff b 𝕜 E F (t := t) ⟨rfl⟩
  change TopologicalSpace.generateFrom {U : Set (Space b 𝕜 E F) |
    finiteTestOpen (value b 𝕜 E F) U} = t
  simp_rw [← H]
  exact TopologicalSpace.generateFrom_setOfPred_isOpen t
end

theorem familyTopology : TensorTopologySpec.familyTopology := by
  intro b 𝕜 E F _ _ _ _ _ _ _
  have h := withFamily b 𝕜 E F
  refine ⟨open_iff b 𝕜 E F h, ⟨_, family_apply b 𝕜 E F, h⟩,
    h.isTopologicalAddGroup, h.continuousSMul, ?_⟩
  intro _ _
  exact h.toLocallyConvexSpace

section
variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

private theorem normalize {p : Seminorm 𝕜 E} {A : ℝ} (ha : 0 < A)
    (hp : ∀ x, p x ≤ A * ‖x‖) {φ : E →L[𝕜] 𝕜} (hφ : φ ∈ dualDisk p) :
    (A : 𝕜)⁻¹ • φ ∈ dualDisk (normSeminorm 𝕜 E) := by
  intro x
  change ‖(A : 𝕜)⁻¹ * φ x‖ ≤ ‖x‖
  rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos ha, inv_mul_le_iff₀ ha]
  exact (hφ x).trans (hp x)

theorem tensor_bound (b : Bool) (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F)
    {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hp : ∀ x, p x ≤ A * ‖x‖) (hq : ∀ y, q y ≤ B * ‖y‖) (u : E ⊗[𝕜] F) :
    value b 𝕜 E F p q u ≤ A * B *
      value b 𝕜 E F (normSeminorm 𝕜 E) (normSeminorm 𝕜 F) u := by
  have hab := mul_pos ha hb
  cases b
  · refine csSup_le (s := tests p q u) ⟨0, (TensorEstimates.testBounds p q u).1⟩ ?_
    rintro _ ⟨φ,hφ,ψ,hψ,rfl⟩
    have h := eval_le_injective _ _ (normalize ha hp hφ) (normalize hb hq hψ) u
    have he (v : E ⊗[𝕜] F) :
        productEval ((A : 𝕜)⁻¹ • φ) ((B : 𝕜)⁻¹ • ψ) v =
          ((A : 𝕜) * (B : 𝕜))⁻¹ * productEval φ ψ v := by
      induction v with
      | tmul x y =>
        simp only [productEval_tmul, smul_apply, smul_eq_mul, mul_inv_rev]
        ac_rfl
      | add v w hv hw => rw [map_add, hv, hw, map_add, mul_add]
    rw [he, norm_mul, norm_inv, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal,
      abs_of_pos ha, abs_of_pos hb, inv_mul_le_iff₀ hab] at h
    exact h
  · rw [← inv_mul_le_iff₀ hab]
    refine le_csInf (TensorEstimates.costBounds (normSeminorm 𝕜 E) (normSeminorm 𝕜 F) u).1 ?_
    rintro _ ⟨n,x,y,rfl,rfl⟩
    rw [inv_mul_le_iff₀ hab, Finset.mul_sum]
    refine (projective_le_cost p q ⟨n,x,y,rfl,rfl⟩).trans (Finset.sum_le_sum fun i _ => ?_)
    change p (x i) * q (y i) ≤ A * B * (‖x i‖ * ‖y i‖)
    rw [mul_mul_mul_comm]
    exact mul_le_mul (hp _) (hq _) (by simp) (mul_nonneg ha.le (norm_nonneg _))
end

theorem normTopology : TensorTopologySpec.normTopology := by
  intro b 𝕜 E F _ _ _ _ _
  classical
  let j : Pair 𝕜 E F :=
    (⟨normSeminorm 𝕜 E, continuous_norm⟩, ⟨normSeminorm 𝕜 F, continuous_norm⟩)
  refine ⟨family b 𝕜 E F j, family_apply b 𝕜 E F j, (withFamily b 𝕜 E F).congr ?_ ?_⟩
  · apply Seminorm.IsBounded.of_real
    intro _
    refine ⟨{j}, 1, fun u => ?_⟩
    rw [Finset.sup_singleton, one_mul]
    exact le_rfl
  · apply Seminorm.IsBounded.of_real
    intro i
    obtain ⟨A, ha, hp⟩ := i.1.val.bound_of_continuous_normedSpace i.1.property
    obtain ⟨B, hb, hq⟩ := i.2.val.bound_of_continuous_normedSpace i.2.property
    refine ⟨{()}, A * B, fun u => ?_⟩
    rw [Finset.sup_singleton, LinearMap.id_apply, family_apply, family_apply]
    exact tensor_bound b i.1.val i.2.val ha hb hp hq u

end JointAnalysis.AN07.TensorTopology
