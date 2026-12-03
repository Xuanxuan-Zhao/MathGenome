import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveKZero
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.Topology.LocallyConstant.Algebra

/-! Fiber rank on finite projective modules and their Grothendieck group. -/

noncomputable section

universe u v w

namespace KTheoryFoundations.Specs.FiberRank

open MulOpposite

variable {R : Type u} [CommRing R]

/-- A right module over a commutative ring is a left module via `r • x = x • r`. -/
abbrev leftModule (P : Specs.FiniteProjective.{u,v} R) : Module R P.obj :=
  Module.compHom P.obj (RingEquiv.toOpposite R).toRingHom

attribute [local instance] leftModule

local instance : RingHomInvPair (RingEquiv.toOpposite R).toRingHom
    (RingEquiv.toOpposite R).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite R)

local instance : RingHomInvPair (RingEquiv.toOpposite R).symm.toRingHom
    (RingEquiv.toOpposite R).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite R)

private def leftModuleEquiv (P : Specs.FiniteProjective.{u,v} R) :
    P.obj ≃ₛₗ[(RingEquiv.toOpposite R).symm.toRingHom] P.obj :=
  { Equiv.refl _ with
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem leftModule_finite (P : Specs.FiniteProjective.{u,v} R) : Module.Finite R P.obj := by
  let := P.property.1
  exact Module.Finite.of_surjective (leftModuleEquiv P).toLinearMap (leftModuleEquiv P).surjective

theorem leftModule_projective (P : Specs.FiniteProjective.{u,v} R) :
    Module.Projective R P.obj := by
  let := P.property.2
  exact Module.Projective.of_equiv (leftModuleEquiv P)

/-- The actual dimension of the residue-field base change. -/
def fiberDimension (P : Specs.FiniteProjective.{u,v} R) (p : PrimeSpectrum R) : ℕ :=
  Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber P.obj)

/-- The integer-valued rank of a finite projective, computed on stalks. -/
def fiberRank (P : Specs.FiniteProjective.{u,v} R) :
    LocallyConstant (PrimeSpectrum R) ℤ := by
  letI := leftModule_finite P
  letI := leftModule_projective P
  letI := Module.finitePresentation_of_projective (R := R) (M := P.obj)
  exact ⟨fun p => Module.rankAtStalk (R := R) P.obj p,
    (Module.isLocallyConstant_rankAtStalk (R := R) (M := P.obj)).comp (fun n : ℕ => (n : ℤ))⟩

private theorem fiberRank_congr (P : Specs.FiniteProjective.{u,v} R)
    (Q : Specs.FiniteProjective.{u,w} R) (e : P.obj ≃ₗ[Rᵐᵒᵖ] Q.obj) : fiberRank P = fiberRank Q := by
  let e' : P.obj ≃ₗ[R] Q.obj :=
    { e.toAddEquiv with map_smul' := fun r x => e.map_smul (op r) x }
  ext p
  exact congrArg (fun f : PrimeSpectrum R → ℕ => (f p : ℤ))
    (Module.rankAtStalk_eq_of_equiv e')

private theorem fiberRank_zero : fiberRank (Specs.zero.{u,u} R) = 0 := by
  ext p
  change (Module.rankAtStalk (R := R) PUnit p : ℤ) = 0
  simp

private theorem fiberRank_directSum (P Q : Specs.FiniteProjective.{u,u} R) :
    fiberRank (Specs.directSum P Q) = fiberRank P + fiberRank Q := by
  let := leftModule_finite P
  let := leftModule_finite Q
  let := leftModule_projective P
  let := leftModule_projective Q
  ext p
  change (Module.rankAtStalk (R := R) (P.obj × Q.obj) p : ℤ) =
    (Module.rankAtStalk (R := R) P.obj p : ℤ) + (Module.rankAtStalk (R := R) Q.obj p : ℤ)
  rw [Module.rankAtStalk_prod]
  exact Int.natCast_add _ _

private def representative (a : ProjectiveClass R) : Specs.FiniteProjective.{u,u} R :=
  (ProjectiveClass.of_surjective a).choose

private theorem representative_spec (a : ProjectiveClass R) :
    ProjectiveClass.of (representative a) = a :=
  (ProjectiveClass.of_surjective a).choose_spec

private def rankOnClasses : ProjectiveClass R →+ LocallyConstant (PrimeSpectrum R) ℤ where
  toFun a := fiberRank (representative a)
  map_zero' := by
    rw [← fiberRank_zero (R := R)]
    exact fiberRank_congr _ _ ((ProjectiveClass.of_eq_iff _ _).mp
      ((representative_spec 0).trans (ProjectiveClass.of_zero R).symm)).some
  map_add' a b := by
    rw [← fiberRank_directSum]
    apply fiberRank_congr
    apply Nonempty.some
    apply (ProjectiveClass.of_eq_iff _ _).mp
    rw [representative_spec, ProjectiveClass.of_directSum, representative_spec, representative_spec]

/-- The additive extension of fiber rank to the projective Grothendieck group. -/
def rank (R : Type u) [CommRing R] : KZero R →+ LocallyConstant (PrimeSpectrum R) ℤ :=
  _root_.Specs.KTheoryFoundations.MonoidCompletion.lift rankOnClasses

theorem rankOnClasses_of (P : Specs.FiniteProjective.{u,v} R) :
    rankOnClasses (ProjectiveClass.of P) = fiberRank P := by
  change fiberRank (representative (ProjectiveClass.of P)) = fiberRank P
  apply fiberRank_congr
  exact ((ProjectiveClass.of_eq_iff _ _).mp (representative_spec (ProjectiveClass.of P))).some

/-- The integer rank at the specified prime. -/
def rankAt (p : PrimeSpectrum R) : KZero R →+ ℤ :=
  (LocallyConstant.evalAddMonoidHom p).comp (rank R)

/-- Over a nonzero ring with connected spectrum, the common integer rank. -/
def connectedRank (R : Type u) [CommRing R] [Nontrivial R]
    [PreconnectedSpace (PrimeSpectrum R)] : KZero R →+ ℤ :=
  rankAt (Classical.arbitrary (PrimeSpectrum R))

set_option linter.checkUnivs false in
def FiberDimensionType := ∀ {R : Type u} [CommRing R],
  Specs.FiniteProjective.{u,v} R → PrimeSpectrum R → ℕ

set_option linter.checkUnivs false in
def FiberRankType := ∀ {R : Type u} [CommRing R],
  Specs.FiniteProjective.{u,v} R → LocallyConstant (PrimeSpectrum R) ℤ

def RankType := ∀ (R : Type u) [CommRing R], KZero R →+ LocallyConstant (PrimeSpectrum R) ℤ

def RankAtType := ∀ {R : Type u} [CommRing R], PrimeSpectrum R → (KZero R →+ ℤ)

def ConnectedRankType := ∀ (R : Type u) [CommRing R] [Nontrivial R]
  [PreconnectedSpace (PrimeSpectrum R)], KZero R →+ ℤ

def FiberDimensionLocallyConstant : Prop :=
  ∀ {R : Type u} [CommRing R] (P : Specs.FiniteProjective.{u,v} R),
    IsLocallyConstant (fiberDimension P)

def FiberRankApply : Prop :=
  ∀ {R : Type u} [CommRing R] (P : Specs.FiniteProjective.{u,v} R) (p : PrimeSpectrum R),
    fiberRank P p = (fiberDimension P p : ℤ)

def RankOf : Prop :=
  ∀ {R : Type u} [CommRing R] (P : Specs.FiniteProjective.{u,v} R),
    rank R (KZero.of P) = fiberRank P

def ConnectedRankAt : Prop :=
  ∀ {R : Type u} [CommRing R] [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]
    (p : PrimeSpectrum R), connectedRank R = rankAt p

def ConnectedRankSplit : Prop :=
  ∀ (R : Type u) [CommRing R] [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)],
    (connectedRank R).comp (KZero.freeClassHom R) = AddMonoidHom.id ℤ

def LocalRankIsomorphism : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R],
    ∃ e : KZero R ≃+ ℤ,
      e.toAddMonoidHom = rankAt (IsLocalRing.closedPoint R) ∧
      e.symm.toAddMonoidHom = KZero.freeClassHom R

end KTheoryFoundations.Specs.FiberRank
