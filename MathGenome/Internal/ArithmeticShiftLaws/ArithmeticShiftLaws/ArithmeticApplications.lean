import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ArithmeticApplications
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Prescription
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ClassificationD
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.FixedApplication

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ReductionC
namespace ArithmeticShiftLaws.ArithmeticApplications

open ArithmeticApplicationsSpec

/-- Assertion (P) from Corollaries A.2 and A.3, with their signed endpoint
conventions. The inverse uses NT-LU Corollary 13.2 and Theorem 1.2. The
factorization uses NT-LU Theorem 11.1 and (11.11). The manuscript records
the analytic dependence on NT-LU Theorem M.2 in Appendix E.1. -/
theorem fixedPhaseProduct_conditional : fixedPhaseProductStatement :=
  FixedApplication.fixedPhaseProduct

theorem finiteFibre_conditional : finiteFibreStatement := by
  intro s N f d
  obtain ⟨marked, ordinary⟩ :=
    Prescription.finitePrescription A2Inverse.phaseInverse residualFactorization N f d
  refine ⟨marked, ?_⟩
  intro η hη
  obtain ⟨μ, φ, hmap, hφ, hprescription⟩ := ordinary η hη
  exact ⟨μ, hmap, φ, hφ, hprescription⟩

theorem commonFibre_conditional : commonFibreStatement :=
  Prescription.commonFibre A2Inverse.phaseInverse residualFactorization

theorem fibreUniqueness_conditional : fibreUniquenessStatement :=
  Prescription.fibreUniqueness A2Inverse.phaseInverse residualFactorization

theorem correctedPrescription_conditional : correctedPrescriptionStatement :=
  Prescription.correctedPrescription A2Inverse.phaseInverse residualFactorization

theorem ordinaryCorrectedPrescription_conditional : ordinaryCorrectedPrescriptionStatement :=
  Prescription.ordinaryCorrectedPrescription A2Inverse.phaseInverse residualFactorization

theorem algebraicPrescription_conditional.{u} : algebraicPrescriptionStatement.{u} :=
  Prescription.algebraicPrescription.{u} A2Inverse.phaseInverse residualFactorization

theorem finiteProduct_conditional : finiteProductStatement :=
  Prescription.finiteProduct A2Inverse.phaseInverse residualFactorization

theorem classification_conditional : classificationStatement :=
  ⟨classificationD.1 A2Inverse.phaseInverse residualFactorization,
    classificationD.2.1 A2Inverse.phaseInverse residualFactorization, classificationD.2.2⟩

theorem ordinaryProduct_conditional.{u}
    (reduce : ReductionCSpec.ordinaryStatement.{u}) : ordinaryProductStatement.{u} :=
  reduce.mp fixedPhaseProduct_conditional

theorem liftedProduct_conditional.{u}
    (reduce : ReductionCSpec.liftedStatement.{u}) : liftedProductStatement.{u} :=
  reduce.mp fixedPhaseProduct_conditional

theorem markedLiftedProduct_conditional.{u}
    (reduce : ReductionCSpec.markedStatement.{u}) : markedLiftedProductStatement.{u} :=
  reduce.mp fixedPhaseProduct_conditional

theorem affineProduct_conditional.{u}
    (reduce : ReductionCSpec.affineStatement.{u}) : affineProductStatement.{u} :=
  ⟨reduce.1 fixedPhaseProduct_conditional, reduce.2⟩

end ArithmeticShiftLaws.ArithmeticApplications

universe v8_closure_847db06d96cc53fa_u0
theorem _root_.«ArithmeticShiftLaws».«ArithmeticApplications».«affineProduct» : _root_.«ArithmeticShiftLaws».«ArithmeticApplicationsSpec».«affineProductStatement».{v8_closure_847db06d96cc53fa_u0} :=
  @_root_.«ArithmeticShiftLaws».«ArithmeticApplications».«affineProduct_conditional».{v8_closure_847db06d96cc53fa_u0} (@_root_.«ArithmeticShiftLaws».«ReductionC».«affine».{v8_closure_847db06d96cc53fa_u0})
theorem _root_.«ArithmeticShiftLaws».«ArithmeticApplications».«algebraicPrescription» : _root_.«ArithmeticShiftLaws».«ArithmeticApplicationsSpec».«algebraicPrescriptionStatement».{v8_closure_847db06d96cc53fa_u0} :=
  @_root_.«ArithmeticShiftLaws».«ArithmeticApplications».«algebraicPrescription_conditional».{v8_closure_847db06d96cc53fa_u0}
theorem _root_.«ArithmeticShiftLaws».«ArithmeticApplications».«classification» : _root_.«ArithmeticShiftLaws».«ArithmeticApplicationsSpec».«classificationStatement» :=
  @_root_.«ArithmeticShiftLaws».«ArithmeticApplications».«classification_conditional»
theorem _root_.«ArithmeticShiftLaws».«ArithmeticApplications».«commonFibre» : _root_.«ArithmeticShiftLaws».«ArithmeticApplicationsSpec».«commonFibreStatement» :=
  @_root_.«ArithmeticShiftLaws».«ArithmeticApplications».«commonFibre_conditional»
theorem _root_.«ArithmeticShiftLaws».«ArithmeticApplications».«correctedPrescription» : _root_.«ArithmeticShiftLaws».«ArithmeticApplicationsSpec».«correctedPrescriptionStatement» :=
  @_root_.«ArithmeticShiftLaws».«ArithmeticApplications».«correctedPrescription_conditional»
theorem _root_.«ArithmeticShiftLaws».«ArithmeticApplications».«fibreUniqueness» : _root_.«ArithmeticShiftLaws».«ArithmeticApplicationsSpec».«fibreUniquenessStatement» :=
  @_root_.«ArithmeticShiftLaws».«ArithmeticApplications».«fibreUniqueness_conditional»
theorem _root_.«ArithmeticShiftLaws».«ArithmeticApplications».«finiteFibre» : _root_.«ArithmeticShiftLaws».«ArithmeticApplicationsSpec».«finiteFibreStatement» :=
  @_root_.«ArithmeticShiftLaws».«ArithmeticApplications».«finiteFibre_conditional»
theorem _root_.«ArithmeticShiftLaws».«ArithmeticApplications».«finiteProduct» : _root_.«ArithmeticShiftLaws».«ArithmeticApplicationsSpec».«finiteProductStatement» :=
  @_root_.«ArithmeticShiftLaws».«ArithmeticApplications».«finiteProduct_conditional»
theorem _root_.«ArithmeticShiftLaws».«ArithmeticApplications».«fixedPhaseProduct» : _root_.«ArithmeticShiftLaws».«ArithmeticApplicationsSpec».«fixedPhaseProductStatement» :=
  @_root_.«ArithmeticShiftLaws».«ArithmeticApplications».«fixedPhaseProduct_conditional»
theorem _root_.«ArithmeticShiftLaws».«ArithmeticApplications».«liftedProduct» : _root_.«ArithmeticShiftLaws».«ArithmeticApplicationsSpec».«liftedProductStatement».{v8_closure_847db06d96cc53fa_u0} :=
  @_root_.«ArithmeticShiftLaws».«ArithmeticApplications».«liftedProduct_conditional».{v8_closure_847db06d96cc53fa_u0} (@_root_.«ArithmeticShiftLaws».«ReductionC».«lifted».{v8_closure_847db06d96cc53fa_u0})
theorem _root_.«ArithmeticShiftLaws».«ArithmeticApplications».«markedLiftedProduct» : _root_.«ArithmeticShiftLaws».«ArithmeticApplicationsSpec».«markedLiftedProductStatement».{v8_closure_847db06d96cc53fa_u0} :=
  @_root_.«ArithmeticShiftLaws».«ArithmeticApplications».«markedLiftedProduct_conditional».{v8_closure_847db06d96cc53fa_u0} (@_root_.«ArithmeticShiftLaws».«ReductionC».«marked».{v8_closure_847db06d96cc53fa_u0})
theorem _root_.«ArithmeticShiftLaws».«ArithmeticApplications».«ordinaryCorrectedPrescription» : _root_.«ArithmeticShiftLaws».«ArithmeticApplicationsSpec».«ordinaryCorrectedPrescriptionStatement» :=
  @_root_.«ArithmeticShiftLaws».«ArithmeticApplications».«ordinaryCorrectedPrescription_conditional»
theorem _root_.«ArithmeticShiftLaws».«ArithmeticApplications».«ordinaryProduct» : _root_.«ArithmeticShiftLaws».«ArithmeticApplicationsSpec».«ordinaryProductStatement».{v8_closure_847db06d96cc53fa_u0} :=
  @_root_.«ArithmeticShiftLaws».«ArithmeticApplications».«ordinaryProduct_conditional».{v8_closure_847db06d96cc53fa_u0} (@_root_.«ArithmeticShiftLaws».«ReductionC».«ordinary».{v8_closure_847db06d96cc53fa_u0})
