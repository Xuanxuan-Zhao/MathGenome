import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.SafetyOfNonlinearRestrictions
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CrucialStructureAndPreservation
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.SafetyOfPolynomialRestriction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialInstanceDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PropagateSingleCap

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialStructureAndPreservation
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.SafetyOfPolynomialRestriction
namespace TopicsUA.CSP

open CrucialInstanceSpec (strongCaps)
open WalksSpec (domainAlgebras)
open Strong.StepsSpec (StepType isStep)
open CrucialStructureAndPreservationSpec (UniformAbsorption)

open private TableInstance.mem_omitNullary from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialInstanceDefinitions
open private arcConsistent_iff_support from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.ArcPruningTrees

/-- Supported nonlinear safety from the crucial-instance and polynomial safety assertions. -/
theorem safetyOfNonlinearRestrictionsSupported_conditional.{u, v}
    (_ : CrucialStructureAndPreservationSpec.crucialStructureAndPreservation.{u, v})
    (preservation : CrucialStructureAndPreservationSpec.crucialStructureAndPreservationSupported.{u, v})
    (_ : SafetyOfPolynomialRestrictionSpec.safetyOfPolynomialRestriction.{u, v})
    (polynomialSafety : SafetyOfPolynomialRestrictionSpec.safetyOfPolynomialRestrictionSupported.{u, v}) :
    SafetyOfNonlinearRestrictionsSpec.safetyOfNonlinearRestrictionsSupported.{u, v} := by
  intro X D n I
  let _ := I.finiteVariables
  let _ := I.finiteDomain
  intro f y G hWNU hcompat hcycle hirr hstep
  refine ⟨?_, fun ⟨a, ha, _⟩ => ⟨a, ha⟩⟩
  intro hsol
  have absorptionSafety (T : StepType (domainAlgebras f y))
      (hT : T = .BA ∨ T = .C) (hG : isStep () T G Set.univ) :
      ∃ a ∈ I.toTableInstance.solutionsSpec, a y ∈ G := by
    obtain ⟨a, ha⟩ := hsol
    let J : AmbientTableInstance D := { I with toTableInstance := I.toTableInstance.omitNullary }
    have hrows (k : I.toTableInstance.Index) : (I.table k).rows.Nonempty := ⟨_, ha k⟩
    have hsolutions : J.toTableInstance.solutionsSpec = I.toTableInstance.solutionsSpec :=
      I.toTableInstance.omitNullary_solutions (fun k _ => hrows k)
    have hkept (k : J.toTableInstance.Index) :
        J.table k ∈ I.toTableInstance.constraints ∧ (J.table k).scope.Nonempty :=
      (TableInstance.mem_omitNullary (I := I.toTableInstance)).mp
        (List.mem_iff_get.mpr ⟨k, rfl⟩)
    have hparent (k : J.toTableInstance.Index) :
        ∃ l : I.toTableInstance.Index, I.table l = J.table k :=
      List.mem_iff_get.mp (hkept k).1
    have hsub (T₁ T₂ : Table D) (h : T₁ = T₂) :
        ∃ hs : T₂.scope ⊆ T₁.scope, ∀ r ∈ T₁.rows, Table.restrictTupleSpec hs r ∈ T₂.rows := by
      cases h
      exact ⟨fun _ hx => hx, fun _ hr => hr⟩
    obtain ⟨hcycleJ, hirrJ⟩ := TableInstance.weakening_preserves_supported_incidence_consistency
      I J (fun k => let ⟨l, hl⟩ := hparent k; ⟨l, hsub _ _ hl⟩) hcycle hirr hrows
    have hcompatJ : J.toTableInstance.CompatibleSpec (domainAlgebras f) := by
      intro k
      obtain ⟨l, hl⟩ := hparent k
      exact hl ▸ hcompat l
    let U : ∀ x, Set (D x) := fun _ => Set.univ
    have hstrong : strongCaps (domainAlgebras f) () U := by
      intro x
      exact Strong.IsStrongIn.refl
        ⟨fun _ => (hWNU.2 x).1.2.1, hWNU.2 x⟩
        ⟨fun _ _ _ => Set.mem_univ _, (I.nonemptyDomain x).some, Set.mem_univ _⟩
    have harc : J.toTableInstance.ArcConsistentCapSpec U := by
      apply (arcConsistent_iff_support J.toTableInstance U).mpr
      intro k i b _
      obtain ⟨r, hr, he⟩ := (J.table k).subdirect_iff.mp (hcycleJ.1 k) i b
      exact ⟨r, hr, fun _ => Set.mem_univ _, he⟩
    have hsolU : (J.toTableInstance.capSpec U).SolvableSpec := by
      refine (J.toTableInstance.cap_solvable_iff U).mpr ⟨a, ?_, fun _ => Set.mem_univ _⟩
      change a ∈ J.toTableInstance.solutionsSpec
      rwa [hsolutions]
    obtain ⟨L, hLarc, _, _, hLy, hBA, hC, _⟩ :=
      propagateSingleCap (domainAlgebras f) J.toTableInstance U y G T
        hcompatJ hcycleJ hstrong harc (hT.imp id Or.inl) hG
    have huniform : UniformAbsorption f U L := by
      rcases hT with h | h
      · exact Or.inl (hBA h).1
      · exact Or.inr (hC h)
    have hsolL := (preservation J f U hWNU hcompatJ hcycleJ hirrJ (fun k => (hkept k).2)
      hstrong harc).2 hsolU L huniform hLarc
    obtain ⟨b, hb, hbL⟩ := (J.toTableInstance.cap_solvable_iff L).mp hsolL
    refine ⟨b, ?_, hLy (hbL y)⟩
    rw [← hsolutions]
    exact hb
  rcases hstep with hBA | hC | ⟨σ, hPC⟩
  · exact absorptionSafety .BA (Or.inl rfl) hBA
  · exact absorptionSafety .C (Or.inr rfl) hC
  · exact polynomialSafety I f y σ G hWNU hcompat hcycle hirr hsol hPC

/-- Nonlinear safety for the incidence test on every retained variable. -/
theorem safetyOfNonlinearRestrictions_conditional.{u, v}
    (originalPreservation : CrucialStructureAndPreservationSpec.crucialStructureAndPreservation.{u, v})
    (preservation : CrucialStructureAndPreservationSpec.crucialStructureAndPreservationSupported.{u, v})
    (polynomial : SafetyOfPolynomialRestrictionSpec.safetyOfPolynomialRestriction.{u, v})
    (polynomialSafety : SafetyOfPolynomialRestrictionSpec.safetyOfPolynomialRestrictionSupported.{u, v}) :
    SafetyOfNonlinearRestrictionsSpec.safetyOfNonlinearRestrictions.{u, v} := by
  intro X D n I f y G hWNU hcompat hcycle hirr hstep
  exact safetyOfNonlinearRestrictionsSupported_conditional originalPreservation preservation polynomial
    polynomialSafety I f y G hWNU hcompat hcycle
    (TableInstance.IncidenceIrreducible.supported hirr) hstep

end TopicsUA.CSP

universe v8_closure_7b1b75e2515f2511_u0 v8_closure_7b1b75e2515f2511_u1
theorem _root_.«TopicsUA».«CSP».«safetyOfNonlinearRestrictions» : _root_.«TopicsUA».«CSP».«SafetyOfNonlinearRestrictionsSpec».«safetyOfNonlinearRestrictions».{v8_closure_7b1b75e2515f2511_u0, v8_closure_7b1b75e2515f2511_u1} :=
  @_root_.«TopicsUA».«CSP».«safetyOfNonlinearRestrictions_conditional».{v8_closure_7b1b75e2515f2511_u0, v8_closure_7b1b75e2515f2511_u1} (@_root_.«TopicsUA».«CSP».«crucialStructureAndPreservation».{v8_closure_7b1b75e2515f2511_u0, v8_closure_7b1b75e2515f2511_u1}) (@_root_.«TopicsUA».«CSP».«crucialStructureAndPreservationSupported».{v8_closure_7b1b75e2515f2511_u0, v8_closure_7b1b75e2515f2511_u1}) (@_root_.«TopicsUA».«CSP».«safetyOfPolynomialRestriction».{v8_closure_7b1b75e2515f2511_u0, v8_closure_7b1b75e2515f2511_u1}) (@_root_.«TopicsUA».«CSP».«safetyOfPolynomialRestrictionSupported».{v8_closure_7b1b75e2515f2511_u0, v8_closure_7b1b75e2515f2511_u1})
theorem _root_.«TopicsUA».«CSP».«safetyOfNonlinearRestrictionsSupported» : _root_.«TopicsUA».«CSP».«SafetyOfNonlinearRestrictionsSpec».«safetyOfNonlinearRestrictionsSupported».{v8_closure_7b1b75e2515f2511_u0, v8_closure_7b1b75e2515f2511_u1} :=
  @_root_.«TopicsUA».«CSP».«safetyOfNonlinearRestrictionsSupported_conditional».{v8_closure_7b1b75e2515f2511_u0, v8_closure_7b1b75e2515f2511_u1} (@_root_.«TopicsUA».«CSP».«crucialStructureAndPreservation».{v8_closure_7b1b75e2515f2511_u0, v8_closure_7b1b75e2515f2511_u1}) (@_root_.«TopicsUA».«CSP».«crucialStructureAndPreservationSupported».{v8_closure_7b1b75e2515f2511_u0, v8_closure_7b1b75e2515f2511_u1}) (@_root_.«TopicsUA».«CSP».«safetyOfPolynomialRestriction».{v8_closure_7b1b75e2515f2511_u0, v8_closure_7b1b75e2515f2511_u1}) (@_root_.«TopicsUA».«CSP».«safetyOfPolynomialRestrictionSupported».{v8_closure_7b1b75e2515f2511_u0, v8_closure_7b1b75e2515f2511_u1})
