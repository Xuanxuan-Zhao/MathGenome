import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.PrimitivePositive
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.EqualityElimination

namespace TopicsUA.CSP.PrimitivePositiveReductionSpec

universe u v w x

open TimeModelSpec (Word SymbolEnumeration cspLanguage decodeInstance encodeInstance polyTime)
open EqualityEliminationSpec (eliminate)

structure Gadgets (L : Signature.{u}) (M : Signature.{w}) (d : Nat) where
  domain : PPFormula L d
  relation : (s : M.Symbol) → PPFormula L (M.arity s * d)

namespace Gadgets

variable {L : Signature.{u}} {M : Signature.{w}} {d : Nat}

noncomputable def width (G : Gadgets L M d) : Nat :=
  max (d + G.domain.numExists)
    (Finset.univ.sup fun s => M.arity s * d + (G.relation s).numExists)

theorem domain_le (G : Gadgets L M d) : d + G.domain.numExists ≤ G.width :=
  le_max_left _ _

theorem relation_le (G : Gadgets L M d) (s : M.Symbol) :
    M.arity s * d + (G.relation s).numExists ≤ G.width :=
  (Finset.le_sup (f := fun s => M.arity s * d + (G.relation s).numExists)
    (Finset.mem_univ s)).trans (le_max_right _ _)

variable (G : Gadgets L M d) (I : Instance M)

noncomputable abbrev numVars := (I.numVars + I.constraints.length) * G.width

noncomputable def domainSlot (i : Fin I.numVars) (j : Fin (d + G.domain.numExists)) :
    Fin (G.numVars I) :=
  finProdFinEquiv (Fin.castAdd I.constraints.length i, Fin.castLE G.domain_le j)

noncomputable def relationSlot (k : Fin I.constraints.length)
    (j : Fin (M.arity I.constraints[k].1 * d + (G.relation I.constraints[k].1).numExists)) :
    Fin (G.numVars I) :=
  finProdFinEquiv (Fin.natAdd I.numVars k, Fin.castLE (G.relation_le _) j)

noncomputable def repSlot (i : Fin I.numVars) (j : Fin d) : Fin (G.numVars I) :=
  G.domainSlot I i (Fin.castAdd _ j)

noncomputable def glue (k : Fin I.constraints.length)
    (p : Fin (M.arity I.constraints[k].1) × Fin d) :
    Fin (G.numVars I) × Fin (G.numVars I) :=
  (G.relationSlot I k (Fin.castAdd _ (finProdFinEquiv p)),
    G.repSlot I (I.constraints[k].2 p.1) p.2)

def relations {r n : Nat} (φ : PPFormula L r) (put : Fin (r + φ.numExists) → Fin n) :
    List (Constraint L n) :=
  φ.atoms.filterMap fun a => match a with
    | .relation c => some ⟨c.1, put ∘ c.2⟩
    | .equal _ _ => none

def equalities {r n : Nat} (φ : PPFormula L r) (put : Fin (r + φ.numExists) → Fin n) :
    List (Fin n × Fin n) :=
  φ.atoms.filterMap fun a => match a with
    | .relation _ => none
    | .equal i j => some (put i, put j)

noncomputable def assemble : InstanceWithEqualities L where
  base := ⟨G.numVars I,
    ((List.finRange I.numVars).flatMap fun i => relations G.domain (G.domainSlot I i)) ++
    ((List.finRange I.constraints.length).flatMap fun k =>
      relations (G.relation I.constraints[k].1) (G.relationSlot I k))⟩
  equalities :=
    ((List.finRange I.numVars).flatMap fun i => equalities G.domain (G.domainSlot I i)) ++
    ((List.finRange I.constraints.length).flatMap fun k =>
      equalities (G.relation I.constraints[k].1) (G.relationSlot I k) ++
      List.ofFn (G.glue I k ∘ finProdFinEquiv.symm))

end Gadgets

/-- The same-domain interpretation uses the entire one-dimensional power. -/
def sameDomainData {L : Signature.{u}} {M : Signature.{w}}
    (D : Template.{u, v} L) (E : Template.{w, v} M)
    (h : E.Carrier = D.Carrier) : InterpretationData D E :=
  ⟨1, Set.univ, fun t => cast h.symm (t.val 0)⟩

/-- A single machine computes the specified gadget expansion and preserves membership.
The fixed rejected word is used exactly on decode failure. -/
def HasGadgetReduction {L : Signature.{u}} {M : Signature.{w}}
    {D : Template.{u, v} L} {E : Template.{w, x} M}
    (eD : SymbolEnumeration L) (eE : SymbolEnumeration M) (P : InterpretationData D E) : Prop :=
  ∃ G : Gadgets L M P.dimension,
    (∀ t, Specs.ppFormulaSatisfies G.domain D t ↔ t ∈ P.domain) ∧
    (∀ s t, Specs.ppFormulaSatisfies (G.relation s) D t ↔
      t ∈ Specs.interpretationPullback P (E.Rel s)) ∧
    ∃ f : Word → Word, polyTime id id f ∧
      (∀ I, f (encodeInstance eE I) = encodeInstance eD (eliminate (G.assemble I))) ∧
      (∀ w, decodeInstance eE w = none → f w = []) ∧
      (∀ w, cspLanguage eE E w ↔ cspLanguage eD D (f w))

/-- A pp interpretation of the source template in the target template induces
a polynomial-time many-one reduction of their encoded instance languages. -/
def InterpretationReduction : Prop :=
  ∀ {L : Signature.{u}} {M : Signature.{w}}
    (D : Template.{u, v} L) (E : Template.{w, x} M)
    (eD : SymbolEnumeration L) (eE : SymbolEnumeration M)
    (P : Specs.ppInterpretation D E),
    HasGadgetReduction eD eE P.val

/-- The corresponding reduction using one coordinate for templates on the same domain. -/
def SameDomainReduction : Prop :=
  ∀ {L : Signature.{u}} {M : Signature.{w}}
    (D : Template.{u, v} L) (E : Template.{w, v} M)
    (eD : SymbolEnumeration L) (eE : SymbolEnumeration M)
    (h : E.Carrier = D.Carrier),
    (∀ s : M.Symbol, Specs.ppDefinable D
      {t : Fin (M.arity s) → D.Carrier | (fun i => cast h.symm (t i)) ∈ E.Rel s}) →
    HasGadgetReduction eD eE (sameDomainData D E h)

end TopicsUA.CSP.PrimitivePositiveReductionSpec
