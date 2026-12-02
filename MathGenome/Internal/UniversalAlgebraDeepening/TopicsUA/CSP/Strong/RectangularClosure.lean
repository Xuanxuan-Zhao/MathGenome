import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.RectangularClosure
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.MinimalObstructions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.MultipleRestrictions

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.RectangularClosureBlocks
/-! The reduction of SA08 to its mixed case for two single dividing blocks. -/

namespace TopicsUA.CSP.Strong

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open RectangularClosureBlocksSpec (rectangularClosure)

open private chainPrefix bottom_subset_domain from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.ChainIntersection
open private prodAmbient from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Strong.RetainedColumns

section Chains

universe u v

variable {n : ℕ} {A : Type u} {B : Type v} [Finite A] [Finite B]
    {M : Algebra (signature n) A} {N : Algebra (signature n) B}
    {R : Set (A × B)} {E C : Set A} {F D : Set B}

/-- A pair of incompatible coordinate restrictions is a pair of incompatible
restrictions in the algebra carried by the original subdirect relation. -/
private theorem incompatibleStepIsDividing (hR : IsCompatibleRelation M N R)
    (hsub : IsSubdirect R) (hE : IsStrong M () E) (hF : IsStrong N () F)
    {σ : Congruence M} (hC : IsDividingStep () .D σ C E)
    {T : StepType N} (ht : StepType.IsChainType T) (hD : IsStep () T D F)
    (hmix₁ : (R ∩ (C ×ˢ F)).Nonempty) (hmix₂ : (R ∩ (E ×ˢ D)).Nonempty)
    (hmiss : ¬ (R ∩ (C ×ˢ D)).Nonempty) :
    ∃ τ : Congruence N, IsDividingStep () .D τ D F := by
  by_cases hdiv : ∃ τ, T = StepType.D τ
  · obtain ⟨τ, rfl⟩ := hdiv
    exact ⟨τ, hD⟩
  have hRa : IsStrongAmbient hR.algebra () :=
    (prodAmbient hE.some.ambient hF.some.ambient).subuniverse hR
  let f := (Hom.prodFst M N).comp hR.inclusion
  let g := (Hom.prodSnd M N).comp hR.inclusion
  have hf : Function.Surjective f := hsub.1
  have hg : Function.Surjective g := hsub.2
  have hparent₁ := hE.preimage f hf hRa
  have hparent₂ := hF.preimage g hg hRa
  have hleft := hC.preimage f hf hRa
  have hright := hD.preimage g hg hRa
  let U := stepTypeComap g T
  have hU : U = .BA ∨ U = .C ∨ U = .S := by
    cases T with
    | BA => exact Or.inl rfl
    | C => exact Or.inr (Or.inl rfl)
    | S => exact Or.inr (Or.inr rfl)
    | D τ => exact (hdiv ⟨τ, rfl⟩).elim
    | L | PC | multiple => exact ht.elim
  let δ := Congruence.comap f σ
  obtain ⟨L, hLi, hLs, hnBA, hnC⟩ :
      ∃ L : StepType hR.algebra, MinimalObstructionsSpec.individual L ∧
        IsStep () L (f ⁻¹' C) (f ⁻¹' E) ∧ L ≠ .BA ∧ L ≠ .C := by
    rcases isLinear_or_isPolynomialType hleft.2.1 with hl | hp
    · exact ⟨.L δ, trivial, ⟨hleft.1, hl, hleft.2.2⟩, by simp, by simp⟩
    · exact ⟨.PC δ, trivial, ⟨hleft.1, hp, hleft.2.2⟩, by simp, by simp⟩
  have hUi : MinimalObstructionsSpec.individual U := by
    rcases hU with h | h | h <;> rw [h] <;> trivial
  have hnone : (f ⁻¹' C) ∩ (g ⁻¹' D) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro r hr
    exact hmiss ⟨r.val, r.property, hr⟩
  have h₁ : ((f ⁻¹' C) ∩ (g ⁻¹' F)).Nonempty := by
    obtain ⟨r, hr, hmem⟩ := hmix₁
    exact ⟨⟨r, hr⟩, hmem⟩
  have h₂ : ((f ⁻¹' E) ∩ (g ⁻¹' D)).Nonempty := by
    obtain ⟨r, hr, hmem⟩ := hmix₂
    exact ⟨⟨r, hr⟩, hmem⟩
  rcases strongPairObstruction hLi hUi hparent₁ hparent₂ hLs hright hnone h₁ h₂ with
    h | h | ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩
  · exact (hnBA h.1).elim
  · exact (hnC h.1).elim
  all_goals
    exfalso
    rcases hU with hU | hU | hU <;> rw [hU] at h <;> cases h

/-- Follow the strong chain on the right while requiring the selected
single dividing block on the left. -/
private theorem meetsSingleDividingBlock
    (mixed : RectangularClosureBlocksSpec.rectangularClosureSingleBlocks.{u, v})
    (hR : IsCompatibleRelation M N R) (hsub : IsSubdirect R)
    (hE : IsStrong M () E) (hF : IsStrong N () F)
    {σ : Congruence M} (hC : IsDividingStep () .D σ C E)
    (hparent : (R ∩ (E ×ˢ F)).Nonempty)
    (hclosure : (rectangularClosure R ∩ (C ×ˢ F)).Nonempty) :
    (R ∩ (C ×ˢ F)).Nonempty := by
  obtain ⟨c⟩ := hF
  have hstage (j : Fin (c.length + 1)) : (R ∩ (C ×ˢ c.domain j)).Nonempty := by
    induction j using Fin.induction with
    | zero =>
      rw [c.first]
      obtain ⟨a, ha⟩ := hC.2.2.1
      obtain ⟨r, hr⟩ := hsub.1 a
      change r.val.1 = a at hr
      exact ⟨r.val, r.property, hr.symm ▸ ha, Set.mem_univ _⟩
    | succ j ih =>
      by_contra hmiss
      have hmix := hparent.mono
        (Set.inter_subset_inter_right R (Set.prod_mono_right (bottom_subset_domain c j.succ)))
      have hj : IsStrong N () (c.domain j.castSucc) := ⟨chainPrefix c j.castSucc⟩
      obtain ⟨τ, hstep⟩ :=
        incompatibleStepIsDividing hR hsub hE hj hC (c.chainType j) (c.step j) ih hmix hmiss
      have hclose := hclosure.mono
        (Set.inter_subset_inter_right _ (Set.prod_mono_right (bottom_subset_domain c j.succ)))
      exact hmiss (mixed hR hsub hE hj hC hstep ih hmix hclose)
  simpa only [c.last] using hstage (Fin.last c.length)

/-- Split a weak multiple step into individual steps, retaining the fixed
strong restriction on the right. -/
private theorem meetsMultipleDividingBlock
    (mixed : RectangularClosureBlocksSpec.rectangularClosureSingleBlocks.{u, v})
    (hR : IsCompatibleRelation M N R) (hsub : IsSubdirect R)
    (hE : IsStrong M () E) (hF : IsStrong N () F)
    (hC : IsWeakStep (M := M) () (.multiple .D) C E)
    (hparent : (R ∩ (E ×ˢ F)).Nonempty)
    (hclosure : (rectangularClosure R ∩ (C ×ˢ F)).Nonempty) :
    IsStrong M () C ∧ (R ∩ (C ×ˢ F)).Nonempty := by
  obtain ⟨c, hc⟩ := multiple_step_chain (C := C) (t := .D) hE hC
  refine ⟨IsStrongIn.trans ⟨c⟩ hE, ?_⟩
  have hstage (j : Fin (c.length + 1)) : (R ∩ (c.domain j ×ˢ F)).Nonempty := by
    induction j using Fin.induction with
    | zero => simpa only [c.first] using hparent
    | succ j ih =>
      obtain ⟨σ, _, hstep⟩ := hc j
      have hj : IsStrong M () (c.domain j.castSucc) :=
        IsStrongIn.trans ⟨chainPrefix c j.castSucc⟩ hE
      have hclose := hclosure.mono
        (Set.inter_subset_inter_right _ (Set.prod_mono_left (bottom_subset_domain c j.succ)))
      exact meetsSingleDividingBlock mixed hR hsub hj hF hstep ih hclose
  simpa only [c.last] using hstage (Fin.last c.length)

end Chains

section Swap

universe u v

variable {A : Type u} {B : Type v} {R : Set (A × B)} {C : Set A} {D : Set B}

private theorem swapCompatible {n : ℕ} {M : Algebra (signature n) A}
    {N : Algebra (signature n) B} (hR : IsCompatibleRelation M N R) :
    IsCompatibleRelation N M (Prod.swap ⁻¹' R) := by
  intro k a ha
  exact hR k (fun j => (a j).swap) ha

private theorem swapSubdirect (hsub : IsSubdirect R) : IsSubdirect (Prod.swap ⁻¹' R) := by
  obtain ⟨h₁, h₂⟩ := (isSubdirect_iff R).mp hsub
  exact (isSubdirect_iff _).mpr ⟨h₂, h₁⟩

private theorem swapProductNonempty {Q : Set (A × B)}
    (h : (Q ∩ (C ×ˢ D)).Nonempty) :
    ((Prod.swap ⁻¹' Q) ∩ (D ×ˢ C)).Nonempty := by
  obtain ⟨p, hp, ha, hb⟩ := h
  exact ⟨p.swap, hp, hb, ha⟩

private theorem swapRectangularClosure
    (h : (rectangularClosure R ∩ (C ×ˢ D)).Nonempty) :
    (rectangularClosure (Prod.swap ⁻¹' R) ∩ (D ×ˢ C)).Nonempty := by
  let f : AbsorptionSpec.bipartiteGraph R →g
      AbsorptionSpec.bipartiteGraph (Prod.swap ⁻¹' R) :=
    ⟨Sum.swap, by
      intro a b hab
      cases a <;> cases b <;> exact hab⟩
  obtain ⟨p, hp, ha, hb⟩ := h
  have hpath : (AbsorptionSpec.bipartiteGraph R).Reachable (.inl p.1) (.inr p.2) := hp
  exact ⟨p.swap, (hpath.map f).symm, hb, ha⟩

private theorem swapSingleBlockPremise
    (mixed : RectangularClosureBlocksSpec.rectangularClosureSingleBlocks.{u, v}) :
    RectangularClosureBlocksSpec.rectangularClosureSingleBlocks.{v, u} := by
  intro n A B _ _ M N R E C F D σ τ hR hsub hE hF hC hD h₁ h₂ hclosure
  obtain ⟨p, hp, hd, hc⟩ :=
    mixed (swapCompatible hR) (swapSubdirect hsub) hF hE hD hC
      (swapProductNonempty h₂) (swapProductNonempty h₁) (swapRectangularClosure hclosure)
  exact ⟨p.swap, hp, hc, hd⟩

end Swap

/-- SA08, conditional on the mixed-witness result for individual dividing
steps. The same polymorphic premise is needed with the coordinates exchanged. -/
theorem rectangularClosureMultipleDividingRestrictions_conditional.{u, v}
    (mixed : RectangularClosureBlocksSpec.rectangularClosureSingleBlocks.{u, v}) :
    RectangularClosureSpec.rectangularClosureMultipleDividingRestrictions.{u, v} := by
  intro n A B _ _ M N R E C F D hR hsub hE hF hC hD hparent hclosure
  obtain ⟨d, _⟩ := multiple_step_chain (C := D) (t := .D) hF hD
  have hDF : D ⊆ F := IsStrongIn.subset ⟨d⟩
  have hclosureLeft := hclosure.mono (Set.inter_subset_inter_right _ (Set.prod_mono_right hDF))
  obtain ⟨hCs, hleft⟩ := meetsMultipleDividingBlock mixed hR hsub hE hF hC hparent hclosureLeft
  obtain ⟨_, p, hp, hpd, hpc⟩ :=
    meetsMultipleDividingBlock (swapSingleBlockPremise mixed) (swapCompatible hR)
      (swapSubdirect hsub) hF hCs hD (swapProductNonempty hleft) (swapRectangularClosure hclosure)
  exact ⟨p.swap, hp, hpc, hpd⟩

end TopicsUA.CSP.Strong

universe v8_closure_9da50dc5f48ac1ce_u0 v8_closure_9da50dc5f48ac1ce_u1
theorem _root_.«TopicsUA».«CSP».«Strong».«rectangularClosureMultipleDividingRestrictions» : _root_.«TopicsUA».«CSP».«Strong».«RectangularClosureSpec».«rectangularClosureMultipleDividingRestrictions».{v8_closure_9da50dc5f48ac1ce_u0, v8_closure_9da50dc5f48ac1ce_u1} :=
  @_root_.«TopicsUA».«CSP».«Strong».«rectangularClosureMultipleDividingRestrictions_conditional».{v8_closure_9da50dc5f48ac1ce_u0, v8_closure_9da50dc5f48ac1ce_u1} (@_root_.«TopicsUA».«CSP».«Strong».«rectangularClosureSingleBlocks».{v8_closure_9da50dc5f48ac1ce_u0, v8_closure_9da50dc5f48ac1ce_u1})
