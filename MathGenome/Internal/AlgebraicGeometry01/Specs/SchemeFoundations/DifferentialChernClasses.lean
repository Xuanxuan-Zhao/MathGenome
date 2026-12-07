import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineCoverCohomology
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ConormalDifferentialSequence
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.QuasiCoherentDifferentials
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Quotient.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
open LinearAlgebraicGroups.Specs.OrderedCechComparison (tupleOpen)
open _root_.SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.RelativeDifferentialSheaf
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open Specs.SchemeFoundations.ConormalDifferentialSequence (pullSection)

universe u

namespace Specs.SchemeFoundations.DifferentialChernClasses

noncomputable section

variable {X Y S : Scheme.{u}} {J : Type u}

/-- The logarithmic differential of a unit in the structure ring of an open. -/
def dlogType := ∀ {X S : Scheme.{u}} (p : X ⟶ S) (U : X.Opens),
  Γ(X, U)ˣ → Γ(relativeDifferentials p, U)

def dlog : dlogType.{u} := fun {X _} p U g =>
  let dg : Γ(relativeDifferentials p, U) := (relativeDifferential p).d (X := op U) (g : Γ(X, U))
  (↑(g⁻¹) : Γ(X, U)) • dg

/-- The expressions defining logarithmic differentiation commute with
restriction and turn products and inverses of units into sums and negatives. -/
def DlogRules : Prop :=
  ∀ {X S : Scheme.{u}} (p : X ⟶ S),
    (∀ (U : X.Opens) (a b : Γ(X, U)ˣ),
      dlog p U (a * b) = dlog p U a + dlog p U b) ∧
    (∀ U, dlog p U 1 = 0) ∧
    (∀ (U : X.Opens) (a : Γ(X, U)ˣ),
      dlog p U a⁻¹ = -dlog p U a) ∧
    (∀ {U V : X.Opens} (h : V ≤ U) (a : Γ(X, U)ˣ),
      (relativeDifferentials p).presheaf.map (homOfLE h).op (dlog p U a) =
        dlog p V (Units.map (X.presheaf.map (homOfLE h).op).hom a))

/-- Units are oriented so that the second frame is the transition unit times
the first frame on their intersection. -/
structure AffineFrames (M : X.Modules) (J : Type u) where
  opens : J → X.Opens
  isAffine (j : J) : IsAffineOpen (opens j)
  cover : (⨆ j, opens j) = ⊤
  frame (j : J) : Γ(M, opens j)
  isFrame (j : J) : IsIso (sectionMap (frame j))
  transition (i j : J) : Γ(X, opens i ⊓ opens j)ˣ
  transition_eq (i j : J) :
    restrictSection (homOfLE inf_le_right) (frame j) =
      (transition i j : Γ(X, opens i ⊓ opens j)) •
        restrictSection (homOfLE inf_le_left) (frame i)

abbrev HOne {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k)) : ModuleCat.{u} k :=
  (baseCohomologyValue p ⊤ 1).obj (relativeDifferentials p)

abbrev differentialCech {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    [LinearOrder J] (U : J → X.Opens) :=
  (orderedCechValue p U).obj (relativeDifferentials p)

private theorem pairTuple_le [LinearOrder J] {U : J → X.Opens} (e : Fin 2 ↪o J) :
    tupleOpen U e ≤ U (e 0) ⊓ U (e 1) :=
  le_inf (iInf_le _ 0) (iInf_le _ 1)

def orderedTransition {M : X.Modules} [LinearOrder J] (F : AffineFrames M J)
    (e : Fin 2 ↪o J) : Γ(X, tupleOpen F.opens e)ˣ :=
  Units.map (X.presheaf.map (homOfLE (pairTuple_le (U := F.opens) e)).op).hom (F.transition (e 0) (e 1))

abbrev DifferentialComparison {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    [LinearOrder J] (U : J → X.Opens) :=
  ∀ q : ℕ, (baseCohomologyValue p ⊤ q).obj (relativeDifferentials p) ≅
    (differentialCech p U).homology q

def IsDifferentialComparison {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    [LinearOrder J] (U : J → X.Opens) (e : DifferentialComparison p U) : Prop :=
  ∀ I : InjectiveResolution (relativeDifferentials p), IsResolutionComparison p U I e

/-- Representation under every normalized ordered Čech comparison, with
the cocycle components given by the logarithmic differentials of the units. -/
def Represents {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    {M : X.Modules} [LinearOrder J] (F : AffineFrames M J) (c : HOne p) : Prop :=
  let K := differentialCech p F.opens
  ∃ z : K.cycles 1,
    (∀ e : Fin 2 ↪o J, K.iCycles 1 z e = dlog p _ (orderedTransition F e)) ∧
    ∀ e : DifferentialComparison p F.opens, IsDifferentialComparison p F.opens e →
      (e 1).hom c = K.homologyπ 1 z

/-- The family takes its values on the shared Picard quotients. -/
def ChernFamily :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p], Pic X → HOne p

/-- One value on each Picard class is represented for every choice of finite
ordered affine trivialization. Tensor product and the unit are expressed
using the shared operations on the underlying sheaves. -/
def IsChernFamily (c : ChernFamily.{u}) : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p],
    (∀ (M : LineBundle X) {J : Type u} [LinearOrder J] [Fintype J]
      (F : AffineFrames M.val J), Represents p F (c p (picClass M))) ∧
    (∀ (M N : LineBundle X) (h : IsLineBundle (tensor M.val N.val)),
      c p (picClass ⟨tensor M.val N.val, h⟩) = c p (picClass M) + c p (picClass N)) ∧
    (∀ h : IsLineBundle (unit X), c p (picClass ⟨unit X, h⟩) = 0)

/-- The characterizing normalization of the LOC09 differential coefficient map. -/
def IsClosedCoefficient {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (i : Y ⟶ X)
    (β : (Scheme.Modules.pullback i).obj (relativeDifferentials p) ⟶
      relativeDifferentials (i ≫ p)) : Prop :=
  ∀ (U : X.Opens) (b : Γ(X, U)),
    β.app (i ⁻¹ᵁ U) (pullSection i _ U ((relativeDifferential p).d b)) =
      (relativeDifferential (i ≫ p)).d (i.app U b)

section ClosedRestriction

open LinearAlgebraicGroups.Specs.OrderedCechComparison
  (pullbackToIntersection)

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the linear restriction with all normalized affine
Čech comparisons and the induced maps on degree-one representatives. -/
def IsClosedCohomologyRestriction {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (i : Y ⟶ X)
    (β : (Scheme.Modules.pullback i).obj (relativeDifferentials p) ⟶
      relativeDifferentials (i ≫ p)) (r : HOne p ⟶ HOne (i ≫ p)) : Prop :=
  ∀ {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.Opens),
    (⨆ j, U j) = ⊤ → AffineIntersections U →
    let V : J → Y.Opens := fun j => i ⁻¹ᵁ U j
    let K := differentialCech p U
    let L := differentialCech (i ≫ p) V
    let α := (Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv _ _ β
    ∀ (a : DifferentialComparison p U) (b : DifferentialComparison (i ≫ p) V),
      IsDifferentialComparison p U a → IsDifferentialComparison (i ≫ p) V b →
      ∀ z : K.cycles 1,
        ∃ w : L.cycles 1,
          (∀ e : Fin 2 ↪o J, L.iCycles 1 w e =
            (relativeDifferentials (i ≫ p)).presheaf.map (pullbackToIntersection (X := Over.mk p) (Y := Over.mk (i ≫ p)) i U e).op
              (α.app (tupleOpen U e) (K.iCycles 1 z e))) ∧
          (b 1).hom (r ((a 1).inv (K.homologyπ 1 z))) = L.homologyπ 1 w

/-- The cohomological pullback along a closed immersion takes the class of an
actual line bundle to the class of its sheaf-theoretic pullback. -/
def ClosedCompatibility (c : ChernFamily.{u}) : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k))
    [IsSeparated p] [LocallyOfFiniteType p] [QuasiCompact p]
    (i : Y ⟶ X) [IsClosedImmersion i],
    ∃ (β : (Scheme.Modules.pullback i).obj (relativeDifferentials p) ⟶
          relativeDifferentials (i ≫ p))
      (r : HOne p ⟶ HOne (i ≫ p)),
      IsClosedCoefficient p i β ∧ IsClosedCohomologyRestriction p i β r ∧
      ∀ M : LineBundle X,
        ∃ h : IsLineBundle ((Scheme.Modules.pullback i).obj M.val),
          r (c p (picClass M)) = c (i ≫ p) (picClass ⟨_, h⟩)

end ClosedRestriction

/-- Ground-field scheme used by the differential Chern class. -/
abbrev base (k : Type u) [Field k] : Scheme.{u} := Spec (CommRingCat.of k)

/-- The projective line is the actual relative projective space of P06. -/
abbrev projectiveLine (k : Type u) [Field k] : Scheme.{u} :=
  (RelativeProjectiveSpace.projectiveSpace (base k) 1).left

abbrev lineStructure (k : Type u) [Field k] : projectiveLine k ⟶ base k :=
  (RelativeProjectiveSpace.projectiveSpace (base k) 1).hom

abbrev lineOpens {k : Type u} [Field k] (C : RelativeProjectiveSpace.StandardCharts (base k) 1) :
    ULift.{u} (Fin 2) → (projectiveLine k).Opens :=
  fun i => C.opens i.down

abbrev lineOverlap {k : Type u} [Field k] (C : RelativeProjectiveSpace.StandardCharts (base k) 1) :
    (projectiveLine k).Opens :=
  C.opens 0 ⊓ C.opens 1

/-- The restrictions from the two standard charts to their common open. -/
theorem lineOverlap_le {k : Type u} [Field k]
    (C : RelativeProjectiveSpace.StandardCharts (base k) 1) (i : Fin 2) :
    lineOverlap C ≤ C.opens i :=
  (Fin.forall_fin_two (p := fun j => lineOverlap C ≤ C.opens j)).mpr
    ⟨inf_le_left, inf_le_right⟩ i

/-- The chart variables are the ratios X₁/X₀ and X₀/X₁. -/
abbrev lineCoordinate {k : Type u} [Field k]
    (C : RelativeProjectiveSpace.StandardCharts (base k) 1) (i : Fin 2) :
    Γ(projectiveLine k, C.opens i) :=
  C.coord i (1 - i)

abbrev overlapCoordinate {k : Type u} [Field k]
    (C : RelativeProjectiveSpace.StandardCharts (base k) 1) :
    Γ(projectiveLine k, lineOverlap C) :=
  (projectiveLine k).presheaf.map (homOfLE (lineOverlap_le C 0)).op (C.coord 0 1)

open LinearAlgebraicGroups.Specs.OrderedCechComparison in
abbrev lineLocalSections {k : Type u} [Field k] (U : (projectiveLine k).Opens) : ModuleCat.{u} k :=
  localSections (X := Over.mk (lineStructure k)) (relativeDifferentials (lineStructure k)) U

/-- The increasing pair of indices on the two-chart cover. -/
def linePair : Fin 2 ↪o ULift.{u} (Fin 2) :=
  (ULift.orderIso.symm : Fin 2 ≃o ULift.{u} (Fin 2)).toOrderEmbedding

open LinearAlgebraicGroups.Specs.OrderedCechComparison in
theorem linePair_open {k : Type u} [Field k]
    (C : RelativeProjectiveSpace.StandardCharts (base k) 1) :
    tupleOpen (lineOpens C) (linePair.{u}) = lineOverlap C := by
  change (⨅ j : Fin 2, C.opens j) = C.opens 0 ⊓ C.opens 1
  exact le_antisymm (le_inf (iInf_le _ 0) (iInf_le _ 1))
    (le_iInf (lineOverlap_le C))

abbrev lineCech {k : Type u} [Field k]
    (C : RelativeProjectiveSpace.StandardCharts (base k) 1) :
    CochainComplex (ModuleCat.{u} k) ℕ :=
  (Specs.SchemeFoundations.AffineCoverCohomology.orderedCechValue (lineStructure k)
    (lineOpens C)).obj (relativeDifferentials (lineStructure k))

open LinearAlgebraicGroups.Specs.OrderedCechComparison in
/-- The restriction identifying the unique ordered degree-one component with the overlap. -/
def lineOverlapComponent {k : Type u} [Field k]
    (C : RelativeProjectiveSpace.StandardCharts (base k) 1)
    (z : (lineCech C).X 1) : lineLocalSections (lineOverlap C) :=
  localRestriction (X := Over.mk (lineStructure k)) (relativeDifferentials (lineStructure k))
    (homOfLE (linePair_open C).ge) (z linePair)

/-- Restriction of polynomial functions, substituting T on chart 0 and T⁻¹ on chart 1. -/
def lineFunctionRestriction (k : Type u) [Field k] (i : Fin 2) :
    Polynomial k →ₐ[k] LaurentPolynomial k :=
  if i = 0 then Polynomial.toLaurentAlg else
    LaurentPolynomial.invert.toAlgHom.comp Polynomial.toLaurentAlg

/-- Restriction of differential coefficients, in the bases dt and d(t⁻¹). -/
def lineFormRestriction (k : Type u) [Field k] (i : Fin 2) :
    Polynomial k →ₗ[k] LaurentPolynomial k :=
  if i = 0 then Polynomial.toLaurentAlg.toLinearMap else
    (LinearMap.mulLeft k (-LaurentPolynomial.T (-2))).comp
      (LaurentPolynomial.invert.toAlgHom.comp Polynomial.toLaurentAlg).toLinearMap

/-- Residue in the frame dt is the coefficient of T⁻¹. -/
def laurentResidue (k : Type u) [Field k] : LaurentPolynomial k →ₗ[k] k where
  toFun f := f.coeff (-1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The two polynomial restriction images are exactly the kernel of residue.
The induced isomorphism on the quotient sends the class of T⁻¹dt to 1. -/
def LaurentResidueStatement : Prop :=
  ∀ (k : Type u) [Field k],
    let B := LinearMap.range (lineFormRestriction k 0) ⊔
      LinearMap.range (lineFormRestriction k 1)
    B = LinearMap.ker (laurentResidue k) ∧
      ∃ e : (LaurentPolynomial k ⧸ B) ≃ₗ[k] k,
        ∀ f : LaurentPolynomial k, e (Submodule.Quotient.mk f) = laurentResidue k f

open LinearAlgebraicGroups.Specs.OrderedCechComparison in
/-- The actual local and ordered Čech differential calculation on the two P06 charts. -/
structure ProjectiveLineCalculation (k : Type u) [Field k]
    (C : RelativeProjectiveSpace.StandardCharts (base k) 1) where
  cover : (⨆ i, lineOpens C i) = ⊤
  affineIntersections : Specs.SchemeFoundations.AffineCoverCohomology.AffineIntersections (lineOpens C)
  chartRing (i : Fin 2) : Γ(projectiveLine k, C.opens i) ≃+* Polynomial k
  overlapRing : Γ(projectiveLine k, lineOverlap C) ≃+* LaurentPolynomial k
  ringScalars (i : Fin 2) (r : k) :
    chartRing i (groundRingHomOpen (Over.mk (lineStructure k)) (C.opens i) r) = Polynomial.C r
  overlapScalars (r : k) :
    overlapRing (groundRingHomOpen (Over.mk (lineStructure k)) (lineOverlap C) r) =
      LaurentPolynomial.C r
  chartVariable (i : Fin 2) : chartRing i (lineCoordinate C i) = Polynomial.X
  overlapVariable : overlapRing (overlapCoordinate C) = LaurentPolynomial.T 1
  restrictFunctions (i : Fin 2) (f : Γ(projectiveLine k, C.opens i)) :
    overlapRing ((projectiveLine k).presheaf.map (homOfLE (lineOverlap_le C i)).op f) =
      lineFunctionRestriction k i (chartRing i f)
  aChart (i : Fin 2) : lineLocalSections (C.opens i) ≃ₗ[k] Polynomial k
  aW : lineLocalSections (lineOverlap C) ≃ₗ[k] LaurentPolynomial k
  chartAction (i : Fin 2) (f : Γ(projectiveLine k, C.opens i))
      (η : Γ(relativeDifferentials (lineStructure k), C.opens i)) :
    aChart i (f • η) = chartRing i f * aChart i η
  overlapAction (f : Γ(projectiveLine k, lineOverlap C))
      (η : Γ(relativeDifferentials (lineStructure k), lineOverlap C)) :
    aW (f • η) = overlapRing f * aW η
  chartDerivative (i : Fin 2) :
    aChart i ((relativeDifferential (lineStructure k)).d (lineCoordinate C i)) = 1
  overlapDerivative :
    aW ((relativeDifferential (lineStructure k)).d (overlapCoordinate C)) = 1
  restrictForms (i : Fin 2) (η : lineLocalSections (C.opens i)) :
    aW (localRestriction (X := Over.mk (lineStructure k))
      (relativeDifferentials (lineStructure k)) (homOfLE (lineOverlap_le C i)) η) =
      lineFormRestriction k i (aChart i η)
  cechResidue : (lineCech C).homology 1 ≃ₗ[k] k
  cechResidue_apply (z : (lineCech C).cycles 1) :
    cechResidue ((lineCech C).homologyπ 1 z) =
      laurentResidue k (aW (lineOverlapComponent C ((lineCech C).iCycles 1 z)))

/-- The projective line definition uses exactly the polynomial relative Proj
from the standard-chart witness. -/
theorem line_eq_proj {k : Type u} [Field k]
    (C : RelativeProjectiveSpace.StandardCharts (base k) 1) :
    RelativeProj.relativeProj (base k) (Classical.choice C.pieces).algebra =
      RelativeProjectiveSpace.projectiveSpace (base k) 1 := by
  unfold RelativeProjectiveSpace.projectiveSpace
  rw [dite_eq_left C.pieces]

/-- The dual of the P07 twist, transported to the actual P06 projective line. -/
def negativeTwist (k : Type u) [Field k]
    (C : RelativeProjectiveSpace.StandardCharts (base k) 1) : (projectiveLine k).Modules :=
  cast (congrArg (fun Z : Over (base k) => Z.left.Modules) (line_eq_proj C))
    (dual (ProjTwistingLine.twisting (base k) (Classical.choice C.pieces).algebra))

/-- Coordinate frames dual to the P07 frames yield the inverse transition
on the ordered overlap. -/
def ProjectiveLineDualFrames : Prop :=
  ∀ (k : Type u) [Field k],
    IsSeparated (lineStructure k) ∧ LocallyOfFiniteType (lineStructure k) ∧
    QuasiCompact (lineStructure k) ∧
    ∃ (C : RelativeProjectiveSpace.StandardCharts (base k) 1)
      (M : LineBundle (projectiveLine k)) (_ : M.val = negativeTwist k C)
      (F : AffineFrames M.val (ULift.{u} (Fin 2))) (h : F.opens = lineOpens C)
      (g : Γ(projectiveLine k, lineOverlap C)ˣ),
      (g : Γ(projectiveLine k, lineOverlap C)) = overlapCoordinate C ∧
      Units.map ((projectiveLine k).presheaf.map (eqToHom (by
        rw [h] : lineOverlap C = F.opens (ULift.up 0) ⊓ F.opens (ULift.up 1))).op).hom
          (F.transition (ULift.up 0) (ULift.up 1)) = g⁻¹


end

end Specs.SchemeFoundations.DifferentialChernClasses
