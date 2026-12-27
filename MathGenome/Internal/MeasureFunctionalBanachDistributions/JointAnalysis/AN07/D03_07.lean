import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_07
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.PiQuotientNorm
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C02_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D03_02

open scoped TensorProduct Topology
noncomputable section
namespace JointAnalysis.AN07.D03_07
open TensorTopologySpec TensorTopology D03_01 TensorEstimates QuotientSeminorm ExpandedFA.P1

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
  [Module 𝕜 E] [Module 𝕜 F] (M : Submodule 𝕜 E) (N : Submodule 𝕜 F)

private abbrev projection :
    Space true 𝕜 E F →ₗ[𝕜] Space true 𝕜 (E ⧸ M) (F ⧸ N) :=
  TensorProduct.map M.mkQ N.mkQ

private theorem mono_pi {p P : Seminorm 𝕜 E} {q R : Seminorm 𝕜 F}
    (hp : p ≤ P) (hq : q ≤ R) (u : E ⊗[𝕜] F) :
    projective p q u ≤ projective P R u := by
  refine le_csInf (costBounds P R u).1 ?_
  rintro _ ⟨n,x,y,rfl,rfl⟩
  exact (projective_le_cost p q ⟨n,x,y,rfl,rfl⟩).trans
    (Finset.sum_le_sum fun i _ => mul_le_mul (hp _) (hq _) (by simp) (by simp))

variable [TopologicalSpace E] [TopologicalSpace F]
  [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]

private theorem continuous_quot {p : Seminorm 𝕜 E} (hp : Continuous p) :
    Continuous (quotient M p) := by
  apply (C02_04.outgoing M _).mpr
  change Continuous ((quotient M p).comp M.mkQ)
  apply Seminorm.continuous_of_le hp
  intro x
  let := p.toAddGroupSeminorm.toSeminormedAddCommGroup
  exact Submodule.Quotient.norm_mk_le M x

omit [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] in
private theorem continuous_proj : Continuous (projection M N) := by
  have h := withFamily true 𝕜 E F
  let := h.isTopologicalAddGroup
  apply (withFamily true 𝕜 (E ⧸ M) (F ⧸ N)).continuous_of_continuous_comp
  rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
  apply Seminorm.continuous_of_le (h.continuous_seminorm
    (⟨p.comp M.mkQ, hp.comp M.continuous_mkQ⟩, ⟨q.comp N.mkQ, hq.comp N.continuous_mkQ⟩))
  intro u
  rw [Seminorm.comp_apply, family_apply, family_apply]
  change projective p q (TensorProduct.map M.mkQ N.mkQ u) ≤
    projective (p.comp M.mkQ) (q.comp N.mkQ) u
  refine le_csInf (costBounds _ _ u).1 ?_
  rintro _ ⟨n,x,y,hu,rfl⟩
  rw [← hu]
  exact projective_le_cost p q ⟨n,fun i => M.mkQ (x i),fun i => N.mkQ (y i),
    by simp [map_sum],rfl⟩

private theorem quotient_lcs [Module ℝ E] [IsScalarTower ℝ 𝕜 E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] :
    LCS 𝕜 (E ⧸ M) := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  have h := C02_04.quotientFamily (M.restrictScalars ℝ) _
    (PolynormableSpace.withSeminorms ℝ E)
  exact ⟨⟨inferInstance,inferInstance⟩,h.toLocallyConvexSpace⟩

private theorem open_proj : IsOpenMap (projection M N) := by
  intro U hU
  apply ((withFamily true 𝕜 (E ⧸ M) (F ⧸ N)).isOpen_iff_mem_balls _).mpr
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨s,r,hr,hs⟩ := ((withFamily true 𝕜 E F).isOpen_iff_mem_balls U).mp hU u hu
  let p := s.sup fun i => i.1.val
  let q := s.sup fun i => i.2.val
  have hp : Continuous p := Seminorm.continuous_finsetSup fun i _ => i.1.property
  have hq : Continuous q := Seminorm.continuous_finsetSup fun i _ => i.2.property
  let j : Pair 𝕜 (E ⧸ M) (F ⧸ N) :=
    (⟨quotient M p, continuous_quot M hp⟩, ⟨quotient N q, continuous_quot N hq⟩)
  refine ⟨{j},r,hr,?_⟩
  intro v hv
  rw [Finset.sup_singleton, Seminorm.mem_ball, family_apply] at hv
  let z : (E ⧸ M) ⊗[𝕜] (F ⧸ N) := v - projection M N u
  change projective (quotient M p) (quotient N q) z < r at hv
  rw [PiQuotientNorm.formula] at hv
  obtain ⟨w,hw⟩ := (tensorQuotient_surjective_ker M N).1 z
  obtain ⟨_,⟨a,ha,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt
    (s := projective p q '' {a | TensorProduct.map M.mkQ N.mkQ a = z}) ⟨_,w,hw,rfl⟩ hv
  let x : Space true 𝕜 E F := a
  change projection M N x = v - projection M N u at ha
  refine ⟨x + u,hs ?_,by rw [map_add,ha,sub_add_cancel]⟩
  rw [Seminorm.mem_ball, add_sub_cancel_right]
  have bound : s.sup (family true 𝕜 E F) ≤ family true 𝕜 E F (⟨p,hp⟩,⟨q,hq⟩) := by
    refine Finset.sup_le fun i hi => ?_
    intro y
    rw [family_apply, family_apply]
    exact mono_pi (Finset.le_sup (f := fun i : Pair 𝕜 E F => i.1.val) hi)
      (Finset.le_sup (f := fun i : Pair 𝕜 E F => i.2.val) hi) y
  apply (bound x).trans_lt
  rw [family_apply]
  exact hlt

private theorem descend {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module 𝕜 X] [Module 𝕜 Y] [TopologicalSpace X] [TopologicalSpace Y]
    [IsTopologicalAddGroup X] (Q : X →ₗ[𝕜] Y) (hs : Function.Surjective Q)
    (hc : Continuous Q) (ho : IsOpenMap Q) :
    ∃ e : (X ⧸ LinearMap.ker Q) ≃L[𝕜] Y, ∀ u, e ((LinearMap.ker Q).mkQ u) = Q u := by
  let e := Q.quotKerEquivOfSurjective hs
  have he (x : X) : e ((LinearMap.ker Q).mkQ x) = Q x :=
    Q.quotKerEquivOfSurjective_apply_mk hs x
  have h₁ : Continuous e := by
    apply (C02_04.outgoing _ _).mpr
    rwa [show e ∘ (LinearMap.ker Q).mkQ = Q from funext he]
  have h₂ : Continuous e.symm := by
    apply (ho.isQuotientMap hc hs).continuous_iff.mpr
    rw [show e.symm ∘ Q = (LinearMap.ker Q).mkQ from
      funext fun x => (e.symm_apply_eq.mpr (he x).symm)]
    exact (LinearMap.ker Q).continuous_mkQ
  exact ⟨⟨e,h₁,h₂⟩,he⟩

theorem closedQuotients : D03_07Spec.closedQuotients := by
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ _ _ _ _ hE hF M N hM hN
  have := hE.1.1
  have := hE.1.2
  have := hE.2
  have := hF.1.1
  have := hF.1.2
  have := hF.2
  have := (C02_04.hausdorff M).mpr hM
  have := (C02_04.hausdorff N).mpr hN
  have := D03_02.hausdorff true 𝕜 (E ⧸ M) (F ⧸ N) (quotient_lcs M) (quotient_lcs N)
  have := (withFamily true 𝕜 E F).isTopologicalAddGroup
  obtain ⟨hs,hk⟩ := tensorQuotient_surjective_ker M N
  exact ⟨hk,isClosed_singleton.preimage (continuous_proj M N),
    descend (projection M N) hs (continuous_proj M N) (open_proj M N)⟩

end JointAnalysis.AN07.D03_07
