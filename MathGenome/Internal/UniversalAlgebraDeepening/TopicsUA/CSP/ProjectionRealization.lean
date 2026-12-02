import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.ProjectionRealization
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PinStructure
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.OperationIdentities
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.ProjectionInterpretation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.Birkhoff
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP

open UniversalAlgebra Tame

universe u v s w x

open private finite_of_satisfiesIdentities from
  MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.LocalFiniteness

private def identityTheory {S : UniversalAlgebra.Signature.{s}} {A : Type u}
    (M : Algebra S A) : Set (ContextualIdentity S) :=
  {e | M.SatisfiesContextualIdentity e}

private theorem satisfiesIdentity_of_mem_models {S : UniversalAlgebra.Signature.{s}}
    {A : Type u} [Nonempty A] {M : Algebra S A} {B : SetAlg.{s, w} S}
    (hB : SetAlgClass.Mod (identityTheory M) B)
    {X : Type x} {p q : Term S X} (h : M.SatisfiesIdentity p q) :
    B.algebra.SatisfiesIdentity p q := by
  let : Nonempty B.Carrier := B.nonempty
  let : Finite (p.identitySupport q) := p.identitySupport_finite q
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (p.identitySupport q)
  have hM := M.satisfiesIdentity_renameOn_iff p q (p.identitySupport q)
    Set.subset_union_left Set.subset_union_right e e.injective
  have hQ := B.algebra.satisfiesIdentity_renameOn_iff p q (p.identitySupport q)
    Set.subset_union_left Set.subset_union_right e e.injective
  exact hQ.mp (hB ⟨n, (_, _)⟩ (hM.mpr h))

private theorem models_isLocallyFinite {S : UniversalAlgebra.Signature.{s}}
    {A : Type u} [Nonempty A] [Finite A] (M : Algebra S A) :
    (SetAlgClass.Mod.{s, w} (identityTheory M)).IsLocallyFinite := by
  intro B hB hgen
  -- Evaluation on a finite generating set factors through the finite set of tables on M.
  refine finite_of_satisfiesIdentities (fun _ : Unit => M) (fun _ => inferInstance)
    B.algebra hgen (fun p q h => ?_)
  exact satisfiesIdentity_of_mem_models hB (h ())

section

variable {S : UniversalAlgebra.Signature.{s}} {K : SetAlgClass.{s, w} S}

/-- Send each basic symbol to the class of a term with the same arity. -/
private def idempotentSymbol (representative : ∀ σ : S.Symbol, IdempotentTerm K (S.arity σ))
    (σ : S.Symbol) : (idempotentTermSignature K).Symbol :=
  ⟨S.arity σ, Quotient.mk (idempotentTermSetoid K _) (representative σ)⟩

private def translateTerm (representative : ∀ σ : S.Symbol, IdempotentTerm K (S.arity σ))
    {X : Type x} (t : Term S X) : Term (idempotentTermSignature K) X :=
  t.eval ⟨fun σ children => .app (idempotentSymbol representative σ) children⟩ Term.var

private theorem eval_translateTerm (representative : ∀ σ : S.Symbol, IdempotentTerm K (S.arity σ))
    {A : Type u} (M : Algebra S A) (N : Algebra (idempotentTermSignature K) A)
    (hop : ∀ σ (a : Fin (S.arity σ) → A), N.op (idempotentSymbol representative σ) a = M.op σ a)
    {X : Type x} (t : Term S X) (a : X → A) :
    (translateTerm representative t).eval N a = t.eval M a := by
  induction t with
  | var => rfl
  | app σ children ih =>
      change N.op (idempotentSymbol representative σ)
        (fun i => (translateTerm representative (children i)).eval N a) =
        M.op σ (fun i => (children i).eval M a)
      exact (hop σ _).trans (congrArg (M.op σ) (funext ih))

end

namespace Template

/-- The identities of the actual clone of the singleton expansion admit a
simultaneous realization by projections on Bool. -/
theorem projectionRealization {L : CSP.Signature.{u}} (D : Template.{u, v} L)
    (noTaylor : ¬ ∃ (n : Nat) (f : (Fin n → D.pinExpansion.Carrier) → D.pinExpansion.Carrier),
      D.pinExpansion.IsPolymorphism f ∧ IsTaylor f) :
    ∃ pick : (σ : D.pinExpansion.polymorphismSignature.Symbol) →
        Fin (D.pinExpansion.polymorphismSignature.arity σ),
      ∀ e : ContextualIdentity D.pinExpansion.polymorphismSignature,
        D.pinExpansion.polymorphismAlgebra.SatisfiesContextualIdentity e →
        (show Algebra D.pinExpansion.polymorphismSignature Bool from
          { op := fun σ a => a (pick σ) }).SatisfiesContextualIdentity e := by
  let A := D.pinExpansion
  let S := A.polymorphismSignature
  let M := A.polymorphismAlgebra
  let K : SetAlgClass.{v, v} S := SetAlgClass.Mod (identityTheory M)
  let B : SetAlg.{v, v} S := SetAlg.ofAlgebra M A.nonemptyCarrier
  let iso : AlgIso M B.algebra := SetAlg.ofAlgebraIso M A.nonemptyCarrier
  have hB : K B := by
    intro e he
    exact (Algebra.satisfiesIdentity_iff_of_iso iso).mp he
  have hNoTerm : ¬ ∃ (n : Nat) (t : Term S (Fin n)), IsTaylorTermIn K t := by
    intro hex
    obtain ⟨n, t, ht⟩ := (exists_taylorTermIn_arity_ge_two_iff K).mpr hex
    have htB := ht.2.isTaylorTerm hB
    have htM : IsTaylorTerm M t := by
      refine ⟨⟨htB.1.1, (Algebra.satisfiesIdentity_iff_of_iso iso).mpr htB.1.2⟩, fun i => ?_⟩
      obtain ⟨left, right, hne, h⟩ := htB.2 i
      exact ⟨left, right, hne, (Algebra.satisfiesIdentity_iff_of_iso iso).mpr h⟩
    exact noTaylor ⟨n, fun a => t.eval M a, A.term_isPolymorphism htM.1.1 t,
      ht.1, (isTaylorTerm_iff_eval M t).mp htM⟩

  obtain ⟨pick, _, valid⟩ := Tame.projectionInterpretation K
    (SetAlgClass.mod_isVariety _) (models_isLocallyFinite M) hNoTerm

  let representative (σ : S.Symbol) : IdempotentTerm K (S.arity σ) :=
    ⟨.app σ Term.var, by
      have h : IsIdempotentTerm M (.app σ Term.var) :=
        (isIdempotentTerm_iff_eval M _).mpr (D.pinExpansion_basicOperation_idempotent σ)
      exact ⟨h.1, fun _ hB' => satisfiesIdentity_of_mem_models hB' h.2⟩⟩
  let chooseCoordinate (σ : S.Symbol) : Fin (S.arity σ) :=
    pick (S.arity σ) (idempotentSymbol representative σ).2
  let P : Algebra S Bool := ⟨fun σ a => a (chooseCoordinate σ)⟩
  refine ⟨chooseCoordinate, fun e he => ?_⟩
  let e' : ContextualIdentity (idempotentTermSignature K) :=
    ⟨e.1, (translateTerm representative e.2.1, translateTerm representative e.2.2)⟩
  have he' : ValidIdempotentIdentity K e' := by
    intro Q hQ a
    have hop (σ : S.Symbol) (inputs : Fin (S.arity σ) → Q.Carrier) :
        (idempotentTermAlgebra K Q.algebra).op (idempotentSymbol representative σ) inputs =
          Q.algebra.op σ inputs :=
      idempotentTermAlgebra_op_mk (representative σ) hQ inputs
    change (translateTerm representative e.2.1).eval _ a =
      (translateTerm representative e.2.2).eval _ a
    rw [eval_translateTerm _ _ _ hop, eval_translateTerm _ _ _ hop]
    exact satisfiesIdentity_of_mem_models hQ he a
  have hP := valid e' he'
  have hop (σ : S.Symbol) (a : Fin (S.arity σ) → Bool) :
      (projectionAlgebra K pick).op (idempotentSymbol representative σ) a = P.op σ a := rfl
  intro a
  have h := hP a
  change (translateTerm representative e.2.1).eval _ a =
    (translateTerm representative e.2.2).eval _ a at h
  rw [eval_translateTerm _ _ _ hop, eval_translateTerm _ _ _ hop] at h
  exact h

end Template
end TopicsUA.CSP
