import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D01_A06
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_LeadingSq
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses

noncomputable section

namespace JointGeometry.ThomAction.Specs

open CategoryTheory Opposite
open JointGeometry.Spectra.Specs
open JointGeometry.EM.Specs
open JointGeometry.MO.Specs
open JointGeometry.MOClasses.Specs (stableThomSpectrum stageCohomology IsStageComparison
  IsThomComparison IsZeroSection evaluate base)
open JointGeometry.BO.Specs (cohomology homogeneous projectiveProduct productGenerator
  IsProjectiveGenerator)
open JointGeometry.Homology.Specs (HC reducedCohomologyFunctor)
open JointGeometry.StableExact.Specs (Cohomology)
open JointGeometry.StableBasis.Specs
open JointGeometry.Telescope.Specs (approximation approximationMap)
open JointGeometry.HigherDiagonals.Specs (Operation Coherent IsAlexanderWhitney)
open JointGeometry.Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)
open JointGeometry.EMSpaces.Specs (F₂)
open _root_.Specs.JointGeometry.GEO13 (AdmissibleSequence weight SqPolynomial squareOnProduct)

open scoped JointGeometry.BO.Specs

/-- The inclusion of the rank-`n` stage, expressed as a map of degree `n`
from its suspension spectrum to the stable Thom spectrum. -/
def stageArrow (S : ShiftModel.{0}) (E : ConvenientSpectrum.{0}) (n : ℕ)
    (X : BasedCW.{0}) (h : approximation E n =
      convenientShift (-(n : ℤ)) (convenientSuspensionSpectrum X)) :
    letI := S.shift
    ShiftedHom (stableLocalization.obj (convenientSuspensionSpectrum X))
      (stableLocalization.obj E) (n : ℤ) :=
  letI := S.shift
  let L := stableLocalization.obj (convenientSuspensionSpectrum X)
  (shiftFunctorZero' (stableCategory.{0}) (-(n : ℤ) + n) (by omega)).inv.app L ≫
    (shiftFunctorAdd (stableCategory.{0}) (-(n : ℤ)) (n : ℤ)).hom.app L ≫
    (shiftFunctor (stableCategory.{0}) (n : ℤ)).map
      ((S.comparison (-(n : ℤ)) (convenientSuspensionSpectrum X)).inv ≫
        eqToHom (congrArg stableLocalization.obj h.symm) ≫
        stableLocalization.map (approximationMap E n))

/-- Comparison from absolute to reduced cohomology via the augmentation. -/
def toReduced (X : TopCat) (k : ℤ) :=
  HomologicalComplex.homologyMap (P202.AlexanderDuality.ordinaryToReducedCochains F₂ X) k

/-- The stable action on the Thom class is injective in every degree. On the
sum-of-lines pullback the admissible monomials act by the polynomial squares. -/
def thomActionInjective : Prop :=
  ∀ (T : ∀ j, Operation.{0} j) (A : AbsoluteFamily.{0})
    (R : RelativeFamily.{0}) (U : ReducedFamily.{0}),
    Coherent T → IsAlexanderWhitney (T 0) → Laws T A R U →
    ∃ (D : Family.{0}) (S S₀ : ShiftModel.{0})
      (c : ShiftedComparison S D) (c₀ : Comparison D)
      (sq : ∀ j : ℕ, HClass S D j) (maps : StructureMaps)
      (hc : convenientStages (thomSpectrum maps)),
      let E := stableThomSpectrum maps hc
      ∃ (u : Cohomology E (spectrum D) 0)
        (b : ∀ n q, Cohomology (approximation E n) (spectrum D) q ≃ stageCohomology n q)
        (iso : ∀ n d, P202Specs.CupProduct.H F₂ (base n) d ≃ₗ[F₂] stageCohomology n d)
        (z : ∀ n, base n ⟶ (thomStage n).space)
        (v : P202Specs.CupProduct.H F₂ RPInfinite.Specs.space 1),
        UsesLineStabilization maps ∧ Normalized c ∧
        (∀ (X : BasedCW.{0}) (n : ℕ) (I : List ℕ)
          (x : ShiftedClass S D (convenientSuspensionSpectrum X) n),
          c X ((n + I.sum : ℕ) : ℤ)
            (cast (congrArg (ShiftedClass S D (convenientSuspensionSpectrum X))
              (by simp [Nat.cast_add, add_comm]))
              (operationAction S D (stableMonomial sq I) x)) =
            iterate U X.space n (c X n x) I) ∧
        IsStageComparison E D S₀ c₀ b ∧
        (∀ n, IsThomComparison n (iso n) ∧ IsZeroSection n (z n)) ∧
        (∀ n, b n 0 (evaluate E (spectrum D) n 0 u) =
          iso n 0 (Flags.Specs.cohomologyUnit (base n))) ∧
        IsProjectiveGenerator v ∧
        (∀ q : ℤ, Function.Injective (fun a : HClass S D q =>
          operationAction S D a (shiftedClassEquiv S D E 0 u))) ∧
        ∀ n : ℕ,
          ∃ (X : BasedCW.{0}) (hx : X.toBasedSpace = thomStage n)
            (ha : approximation E n = convenientShift (-(n : ℤ))
              (convenientSuspensionSpectrum X))
            (f : projectiveProduct n ⟶ base n)
            (p : C(UniversalClassifying.OrderedFlags n, UniversalBundle.BO n))
            (e : RPInfinite.Specs.Projective ≃ₜ UniversalBundle.BO 1)
            (l : ContinuousMap.HomotopyEquiv (UniversalClassifying.OrderedFlags n)
              (Fin n → RPInfinite.Specs.Projective))
            (P : SqPolynomial n ≃ₐ[F₂] cohomology (projectiveProduct n)),
            BO.Specs.IsFlagProjection p ∧
            (∀ L i, l.toFun L i = e.symm (L.val i)) ∧
            f = TopCat.ofHom (p.comp l.invFun) ∧
            (∀ i, P (MvPolynomial.X i) = homogeneous 1 (productGenerator v i)) ∧
            ∀ i : AdmissibleSequence, weight i ≤ n →
              let k := n + weight i
              letI := S.shift
              let a := operationAction S D (stableMonomial sq i.val)
                (shiftedClassEquiv S D E 0 u)
              ∃ y : HC F₂ (projectiveProduct n) k,
                homogeneous k y = P (squareOnProduct n i) ∧
                toReduced (projectiveProduct n) k y =
                  (reducedCohomologyFunctor F₂ k).map
                    (f ≫ z n ≫ eqToHom (congrArg BasedSpace.space hx.symm)).op
                    (c X k ((stageArrow S E n X ha).comp a (by
                      change ((i.val.sum : ℕ) : ℤ) + 0 + n = (k : ℤ)
                      simp [k, weight, add_comm])))

end JointGeometry.ThomAction.Specs
