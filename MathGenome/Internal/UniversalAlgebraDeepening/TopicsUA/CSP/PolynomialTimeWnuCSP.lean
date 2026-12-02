import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.PolynomialTimeWnuCSP
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FiniteCSPDecisionTime
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.FiniteCSPDecisionCorrectness
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

namespace TopicsUA.CSP.PolynomialTimeWnuCSP

section NumberedSignature

universe u v

private def numberedSignature {L : Signature.{v}} (e : TimeModelSpec.SymbolEnumeration L) :
    Signature.{0} where
  Symbol := Fin (Fintype.card L.Symbol)
  arity i := L.arity (e.symm i)
  fintypeSymbol := inferInstance

private def numberedTemplate {L : Signature.{v}} (e : TimeModelSpec.SymbolEnumeration L)
    (B : Template.{v,u} L) : Template.{0,u} (numberedSignature e) where
  Carrier := B.Carrier
  Rel i := B.Rel (e.symm i)
  fintypeCarrier := B.fintypeCarrier
  nonemptyCarrier := B.nonemptyCarrier

private def numberedEnumeration {L : Signature.{v}} (e : TimeModelSpec.SymbolEnumeration L) :
    TimeModelSpec.SymbolEnumeration (numberedSignature e) :=
  finCongr (Fintype.card_fin (Fintype.card L.Symbol)).symm

private theorem preserves_numbered {L : Signature.{v}} (e : TimeModelSpec.SymbolEnumeration L)
    (B : Template.{v,u} L) {n : ℕ} {f : (Fin n → B.Carrier) → B.Carrier}
    (hf : ExplicitCSPTablesSpec.preserves B f) :
    ExplicitCSPTablesSpec.preserves (numberedTemplate e B) f := by
  intro s a ha
  exact hf (e.symm s) a ha

private def restoreConstraint {L : Signature.{v}} (e : TimeModelSpec.SymbolEnumeration L)
    {n : ℕ} (c : Constraint (numberedSignature e) n) : Constraint L n :=
  ⟨e.symm c.1, c.2⟩

private def restoreInstance {L : Signature.{v}} (e : TimeModelSpec.SymbolEnumeration L)
    (I : Instance (numberedSignature e)) : Instance L :=
  ⟨I.numVars, I.constraints.map (restoreConstraint e)⟩

private theorem restoreInstance_surjective {L : Signature.{v}}
    (e : TimeModelSpec.SymbolEnumeration L) : Function.Surjective (restoreInstance e) := by
  rintro ⟨n, cs⟩
  have hConstraint : Function.Surjective (@restoreConstraint L e n) := by
    rintro ⟨s, scope⟩
    obtain ⟨i, rfl⟩ := e.symm.surjective s
    exact ⟨⟨i, scope⟩, rfl⟩
  obtain ⟨ds, rfl⟩ := (List.map_surjective_iff.mpr hConstraint) cs
  exact ⟨⟨n, ds⟩, rfl⟩

private theorem encode_restoreInstance {L : Signature.{v}} (e : TimeModelSpec.SymbolEnumeration L)
    (I : Instance (numberedSignature e)) :
    TimeModelSpec.encodeInstance e (restoreInstance e I) =
      TimeModelSpec.encodeInstance (numberedEnumeration e) I := by
  have hConstraint (c : Constraint (numberedSignature e) I.numVars) :
      TimeModelSpec.encodeConstraint e (restoreConstraint e c) =
        TimeModelSpec.encodeConstraint (numberedEnumeration e) c := by
    rcases c with ⟨s, scope⟩
    change TimeModelSpec.unary (e (e.symm s)).val ++ _ = TimeModelSpec.unary s.val ++ _
    exact congrArg (fun i : Fin (Fintype.card L.Symbol) =>
      TimeModelSpec.unary i.val ++ (List.ofFn scope).flatMap (fun j => TimeModelSpec.unary j.val))
      (e.apply_symm_apply s)
  simp [TimeModelSpec.encodeInstance, restoreInstance, List.flatMap_map, hConstraint]

private theorem satisfiable_restoreInstance {L : Signature.{v}}
    (e : TimeModelSpec.SymbolEnumeration L) (B : Template.{v,u} L)
    (I : Instance (numberedSignature e)) :
    Specs.satisfiable (restoreInstance e I) B ↔ Specs.satisfiable I (numberedTemplate e B) := by
  change (∃ a : Fin I.numVars → B.Carrier,
      ∀ c ∈ I.constraints.map (restoreConstraint e), (fun j => a (c.2 j)) ∈ B.Rel c.1) ↔
    (∃ a : Fin I.numVars → B.Carrier,
      ∀ c ∈ I.constraints, (fun j => a (c.2 j)) ∈ B.Rel (e.symm c.1))
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, fun c hc => ha (restoreConstraint e c) (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, ?_⟩
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact ha d hd

private theorem cspLanguage_numbered {L : Signature.{v}} (e : TimeModelSpec.SymbolEnumeration L)
    (B : Template.{v,u} L) :
    TimeModelSpec.cspLanguage (numberedEnumeration e) (numberedTemplate e B) =
      TimeModelSpec.cspLanguage e B := by
  funext w
  apply propext
  simp only [TimeModelSpec.cspLanguage, decodeInstance_exact]
  constructor
  · rintro ⟨I, hI, hSat⟩
    exact ⟨restoreInstance e I, (encode_restoreInstance e I).trans hI,
      (satisfiable_restoreInstance e B I).mpr hSat⟩
  · rintro ⟨I, hI, hSat⟩
    obtain ⟨J, rfl⟩ := restoreInstance_surjective e I
    exact ⟨J, (encode_restoreInstance e J).symm.trans hI,
      (satisfiable_restoreInstance e B J).mp hSat⟩

end NumberedSignature

/-- A fixed finite template with a WNU polymorphism of arity at least three
has a polynomial-time decision machine for its encoded CSP. -/
theorem polynomialTime.{u, v} : PolynomialTimeWnuCSPSpec.PolynomialTime.{u, v} := by
  intro L B n f hn hf hPres e
  rw [← cspLanguage_numbered e B]
  obtain ⟨order, rel, m, t, hRel, hSpecial, hPresSpecial, data, hArity, hCorrect⟩ :=
    FiniteDecisionCorrectness.wnuEncodedCorrect.{u, 0}
      (numberedTemplate e B) f hn hf (preserves_numbered e B hPres)
  let _ : LinearOrder (numberedTemplate e B).Carrier := order
  let w := t.eval (OperationIdentitiesSpec.algebra f)
  let terminate : Affine.LearningSpec.ExplicitTermination.{u, 0} :=
    Affine.explicitWeakeningTerminates
  let decideWord := FiniteDecisionTimeSpec.decideWord (numberedEnumeration e)
    (numberedTemplate e B) rel data terminate
  refine ⟨decideWord, ?_, fun word => (hCorrect terminate (numberedEnumeration e) word).symm⟩
  exact FiniteDecisionTime.polyTime_of_decisionTime FiniteDecisionTime.decisionTime
    (numberedEnumeration e) (numberedTemplate e B) w
    hSpecial hPresSpecial rel hRel data hArity.ge terminate

end TopicsUA.CSP.PolynomialTimeWnuCSP
