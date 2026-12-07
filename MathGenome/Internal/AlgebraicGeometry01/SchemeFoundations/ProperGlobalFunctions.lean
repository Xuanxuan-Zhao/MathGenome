import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperGlobalFunctions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalProjectiveComparison
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.Topology.Connected.TotallyDisconnected

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeFoundations.ProperGlobalFunctions

open Specs.SchemeFoundations.ProperGlobalFunctions

universe u

/-- A Noetherian prime spectrum of dimension zero is discrete. -/
private theorem discretePrimeSpectrum (A : Type u) [CommRing A]
    [NoetherianSpace (PrimeSpectrum A)] [Ring.KrullDimLE 0 A] :
    DiscreteTopology (PrimeSpectrum A) := by
  have : T1Space (PrimeSpectrum A) :=
    ⟨fun p => (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mpr inferInstance⟩
  have hfinite : (genericPoints (PrimeSpectrum A)).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  have huniv : genericPoints (PrimeSpectrum A) = Set.univ :=
    hfinite.isClosed.closure_eq.symm.trans genericPoints.closure
  have : Finite (PrimeSpectrum A) := Set.finite_univ_iff.mp (huniv ▸ hfinite)
  exact PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mpr
    ⟨inferInstance, inferInstance⟩

private theorem scalarMapIsIntegral {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [UniversallyClosed f] :
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop).hom.IsIntegral := by
  apply RingHom.isIntegral_respectsIso.2 (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
  exact isIntegral_appTop_of_universallyClosed f

private theorem globalSectionsIsField {k : Type u} [Field k] (X : Scheme.{u})
    [ConnectedSpace X] [AlgebraicGeometry.IsReduced X]
    (f : X ⟶ Spec (CommRingCat.of k)) [IsProper f] :
    IsField Γ(X, ⊤) := by
  let A := Γ(X, ⊤)
  let F := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop
  have hF : F.hom.IsIntegral := scalarMapIsIntegral f
  have : Ring.KrullDimLE 0 A := .mk₀ fun I hI => by
    have : I.IsPrime := hI
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap F.hom hF
    have hproper := (Ideal.comap_isPrime F.hom I).ne_top
    have hbot : I.comap F.hom = ⊥ := (Ideal.eq_bot_or_top _).resolve_right hproper
    rw [hbot]
    exact Ideal.bot_isMaximal
  have : CompactSpace X := (quasiCompact_iff_compactSpace f).mp inferInstance
  have : IsNoetherian X := { __ := LocallyOfFiniteType.isLocallyNoetherian f }
  -- Affinization is dominant by quasi-compactness and closed by properness.
  have : UniversallyClosed (X.toSpecΓ ≫ Spec.map f.appTop) := by
    rw [← Scheme.toSpecΓ_naturality]
    infer_instance
  have : UniversallyClosed X.toSpecΓ := .of_comp_of_isSeparated _ (Spec.map f.appTop)
  have hs : Function.Surjective (X.toSpecΓ : X → PrimeSpectrum A) :=
    X.toSpecΓ.surjective
  have : NoetherianSpace (PrimeSpectrum A) :=
    noetherianSpace_of_surjective _ X.toSpecΓ.continuous hs
  have : ConnectedSpace (PrimeSpectrum A) := hs.connectedSpace X.toSpecΓ.continuous
  have : DiscreteTopology (PrimeSpectrum A) := discretePrimeSpectrum A
  have : Subsingleton (PrimeSpectrum A) := subsingleton_of_preconnected_totallyDisconnected
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Nonempty.some inferInstance, trivial⟩⟩
  exact PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp inferInstance

/-- The structural map of a connected reduced proper scheme over an algebraically
closed field is bijective on global sections. -/
theorem schemeConstants : SchemeConstants.{u} := by
  intro k _ _ X _ _ f _
  let := (globalSectionsIsField X f).toField
  exact IsAlgClosed.ringHom_bijective_of_isIntegral _ (scalarMapIsIntegral f)

open Specs.SchemeFoundations.ClassicalProjectiveSets (Point zariskiTopology vanishingIdeal)
open Specs.SchemeFoundations.ClassicalProjectiveCharts (Points regularFunctions)
open Specs.SchemeFoundations.ClassicalProjectiveComparison
open private ambientStructure scalarToDegreeZero quotientStructure from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalProjectiveComparison
open MvPolynomial

local instance {k : Type u} [Field k] {n : ℕ} : TopologicalSpace (Point k n) :=
  zariskiTopology k n

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem ambientIsProper (k : Type u) [Field k] (n : ℕ) :
    IsProper (ambientStructure k n) := by
  let c := scalarToDegreeZero k n
  have hc : Function.Surjective c := by
    intro q
    have hq : (q : MvPolynomial (Fin (n + 1)) k).IsHomogeneous 0 := q.property
    exact ⟨(q : MvPolynomial (Fin (n + 1)) k).coeff 0, Subtype.ext
      ((totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous _).mpr hq)).symm)⟩
  have : IsFinite (Spec.map (CommRingCat.ofHom c)) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.Finite.of_surjective c hc)
  have : Algebra.FiniteType (grading k n 0) (MvPolynomial (Fin (n + 1)) k) := by
    apply RingHom.finiteType_algebraMap.mp
    apply RingHom.FiniteType.of_comp_finiteType (f := c)
    exact RingHom.finiteType_algebraMap.mpr (inferInstanceAs
      (Algebra.FiniteType k (MvPolynomial (Fin (n + 1)) k)))
  change IsProper (Proj.toSpecZero (grading k n) ≫ Spec.map (CommRingCat.ofHom c))
  infer_instance

/-- On a connected nonempty classical projective closed set, all global regular
functions come from the constant functions. -/
theorem classicalConstants : ClassicalConstants.{u} := by
  intro k _ _ n W hW hconn
  let J := vanishingIdeal W
  let X := projectiveSubscheme W
  obtain ⟨hzero, himm, hred⟩ := ClassicalProjectiveComparison.subschemeProperties W hW
  have : IsClosedImmersion (inclusion W) := himm
  have : AlgebraicGeometry.IsReduced X := hred
  let f : X ⟶ Spec (CommRingCat.of k) := quotientStructure J
  have : IsProper (ambientStructure k n) := ambientIsProper k n
  have : IsProper f := by
    change IsProper (inclusion W ≫ ambientStructure k n)
    infer_instance
  obtain ⟨E, hE⟩ := ClassicalProjectiveComparison.ambientComparison k n
  obtain ⟨e, _, ⟨C⟩⟩ := ClassicalProjectiveComparison.classicalComparison E hE W hW
  have : ConnectedSpace W := isConnected_iff_connectedSpace.mp hconn
  have : ConnectedSpace (Points J) := (Homeomorph.setCongr hzero).connectedSpace_iff.mpr inferInstance
  have : ConnectedSpace (closedPoints X) := e.connectedSpace_iff.mp inferInstance
  have : Nonempty X := Nonempty.map Subtype.val (inferInstance : Nonempty (closedPoints X))
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have hd : DenseRange ((↑) : closedPoints X → X) := by
    rw [DenseRange, Subtype.range_coe]
    exact dense_iff_closure_eq.mpr closure_closedPoints
  have : ConnectedSpace X :=
    { __ := hd.preconnectedSpace continuous_subtype_val, toNonempty := ‹Nonempty X› }
  have ht : classicalOpen e (⊤ : X.Opens) = ⊤ := rfl
  let eΓ : Γ(X, ⊤) ≃+* regularFunctions (⊤ : Opens (Points J)) :=
    ht ▸ C.sections ⊤
  let eK := RingEquiv.ofBijective _ (schemeConstants k X f)
  let := ((eΓ.symm.trans eK.symm).toMulEquiv.isField (Field.toIsField k)).toField
  -- Evaluation is injective because the ring of classical sections is a field.
  let p : (⊤ : Opens (Points J)) := ⟨Nonempty.some inferInstance, trivial⟩
  let ev : regularFunctions (⊤ : Opens (Points J)) →+* k :=
    (Pi.evalRingHom (fun _ => k) p).comp
      (Subalgebra.val (regularFunctions (⊤ : Opens (Points J)))).toRingHom
  refine ⟨RingHom.injective _, fun s => ⟨ev s, (RingHom.injective ev) ?_⟩⟩
  rfl

end SchemeFoundations.ProperGlobalFunctions
