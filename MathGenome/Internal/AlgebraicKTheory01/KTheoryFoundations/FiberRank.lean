import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveKZero
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.FiberRank

/-! The rank map, its splitting for connected spectra, and the local calculation. -/

noncomputable section

universe u v

namespace KTheoryFoundations.FiberRank

open MulOpposite
open Specs.FiberRank (leftModule leftModule_finite leftModule_projective)

variable {R : Type u} [CommRing R]

attribute [local instance] leftModule

/-- The dimension of the base change of a finite projective module to the residue field. -/
abbrev fiberDimension (P : FiniteProjective.{u,v} R) (p : PrimeSpectrum R) : ℕ :=
  Specs.FiberRank.fiberDimension P p

theorem fiberDimension_locallyConstant (P : FiniteProjective.{u,v} R) :
    IsLocallyConstant (fiberDimension P) := by
  let := leftModule_finite P
  let := leftModule_projective P
  let := Module.finitePresentation_of_projective (R := R) (M := P.obj)
  have h : fiberDimension P = Module.rankAtStalk (R := R) P.obj :=
    funext fun p => (Module.rankAtStalk_eq (M := P.obj) p).symm
  rw [h]
  exact Module.isLocallyConstant_rankAtStalk

/-- The fiber rank of a finite projective, viewed as a locally constant integer function. -/
abbrev fiberRank (P : FiniteProjective.{u,v} R) : LocallyConstant (PrimeSpectrum R) ℤ :=
  Specs.FiberRank.fiberRank P

@[simp] theorem fiberRank_apply (P : FiniteProjective.{u,v} R) (p : PrimeSpectrum R) :
    fiberRank P p = (fiberDimension P p : ℤ) := by
  let := leftModule_finite P
  let := leftModule_projective P
  exact congrArg Int.ofNat (Module.rankAtStalk_eq (M := P.obj) p)

/-- The additive rank map on the Grothendieck group. -/
abbrev rank (R : Type u) [CommRing R] : KZero R →+ LocallyConstant (PrimeSpectrum R) ℤ :=
  Specs.FiberRank.rank R

@[simp] theorem rank_of (P : FiniteProjective.{u,v} R) :
    rank R (KZero.of P) = fiberRank P := by
  unfold rank Specs.FiberRank.rank KZero.of KZero.ofClass
  exact (DFunLike.congr_fun (MonoidCompletion.lift_comp_of _) (ProjectiveClass.of P)).trans
    (Specs.FiberRank.rankOnClasses_of P)

/-- The additive rank at a chosen prime. -/
abbrev rankAt (p : PrimeSpectrum R) : KZero R →+ ℤ :=
  Specs.FiberRank.rankAt p

theorem rankAt_apply (p : PrimeSpectrum R) (x : KZero R) : rankAt p x = rank R x p :=
  rfl

@[simp] theorem rankAt_of (p : PrimeSpectrum R) (P : FiniteProjective.{u,v} R) :
    rankAt p (KZero.of P) = (fiberDimension P p : ℤ) := by
  rw [rankAt_apply, rank_of, fiberRank_apply]

/-- The common integer rank over a nonzero ring with connected spectrum. -/
abbrev connectedRank (R : Type u) [CommRing R] [Nontrivial R]
    [PreconnectedSpace (PrimeSpectrum R)] : KZero R →+ ℤ :=
  Specs.FiberRank.connectedRank R

theorem connectedRank_eq_rankAt [Nontrivial R] [PreconnectedSpace (PrimeSpectrum R)]
    (p : PrimeSpectrum R) : connectedRank R = rankAt p := by
  ext x
  exact (rank R x).apply_eq_of_preconnectedSpace _ _

@[simp] theorem rankAt_freeClass (p : PrimeSpectrum R) : rankAt p (KZero.freeClass R) = 1 := by
  let := p.nontrivial
  rw [KZero.freeClass_eq_regular, rankAt_apply, rank_of]
  let e : (KZero.regularModule R).obj ≃ₗ[R] R :=
    { AddEquiv.refl R with
      map_smul' := fun r x => by
        change @Mul.mul R _ x r = @Mul.mul R _ r x
        exact mul_comm _ _ }
  change (Module.rankAtStalk (R := R) (KZero.regularModule R).obj p : ℤ) = 1
  rw [Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_self]
  rfl

theorem rankAt_split (p : PrimeSpectrum R) :
    (rankAt p).comp (KZero.freeClassHom R) = AddMonoidHom.id ℤ := by
  apply AddMonoidHom.ext_int
  simp

theorem connectedRank_split (R : Type u) [CommRing R] [Nontrivial R]
    [PreconnectedSpace (PrimeSpectrum R)] :
    (connectedRank R).comp (KZero.freeClassHom R) = AddMonoidHom.id ℤ := by
  let p := Classical.arbitrary (PrimeSpectrum R)
  rw [connectedRank_eq_rankAt p]
  exact rankAt_split p

private theorem class_eq_of_rankAt_eq [IsLocalRing R] (p : PrimeSpectrum R)
    (P Q : FiniteProjective.{u,u} R)
    (h : rankAt p (KZero.of P) = rankAt p (KZero.of Q)) :
    ProjectiveClass.of P = ProjectiveClass.of Q := by
  let := leftModule_finite P
  let := leftModule_finite Q
  let := leftModule_projective P
  let := leftModule_projective Q
  let : Module.Free R P.obj := Module.free_of_flat_of_isLocalRing
  let : Module.Free R Q.obj := Module.free_of_flat_of_isLocalRing
  rw [rankAt_apply, rankAt_apply, rank_of, rank_of] at h
  change (Module.rankAtStalk (R := R) P.obj p : ℤ) =
    (Module.rankAtStalk (R := R) Q.obj p : ℤ) at h
  rw [Module.rankAtStalk_eq_finrank_of_free, Module.rankAtStalk_eq_finrank_of_free] at h
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (Int.ofNat.inj h)
  exact (ProjectiveClass.of_eq_iff P Q).mpr
    ⟨{ e.toAddEquiv with map_smul' := fun r x => e.map_smul r.unop x }⟩

theorem rankAt_bijective_of_isLocalRing [IsLocalRing R] (p : PrimeSpectrum R) :
    Function.Bijective (rankAt p) := by
  constructor
  · apply (injective_iff_map_eq_zero (rankAt p)).mpr
    intro x hx
    obtain ⟨a, b, rfl⟩ := MonoidCompletion.exists_mk x
    obtain ⟨P, rfl⟩ := ProjectiveClass.of_surjective a
    obtain ⟨Q, rfl⟩ := ProjectiveClass.of_surjective b
    rw [MonoidCompletion.mk_eq_sub] at hx ⊢
    change rankAt p (KZero.of P - KZero.of Q) = 0 at hx
    rw [map_sub, sub_eq_zero] at hx
    rw [class_eq_of_rankAt_eq p P Q hx, sub_self]
  · intro n
    exact ⟨KZero.freeClassHom R n, DFunLike.congr_fun (rankAt_split p) n⟩

/-- Over a local ring, rank at the closed point identifies the Grothendieck group with ℤ. -/
def localRankEquiv (R : Type u) [CommRing R] [IsLocalRing R] : KZero R ≃+ ℤ :=
  AddEquiv.ofBijective (rankAt (IsLocalRing.closedPoint R))
    (rankAt_bijective_of_isLocalRing (IsLocalRing.closedPoint R))

@[simp] theorem localRankEquiv_apply [IsLocalRing R] (x : KZero R) :
    localRankEquiv R x = rankAt (IsLocalRing.closedPoint R) x :=
  rfl

theorem localRankEquiv_symm_eq_freeClassHom (R : Type u) [CommRing R] [IsLocalRing R] :
    (localRankEquiv R).symm.toAddMonoidHom = KZero.freeClassHom R := by
  apply DFunLike.ext
  intro n
  apply (localRankEquiv R).injective
  change localRankEquiv R ((localRankEquiv R).symm n) = localRankEquiv R (KZero.freeClassHom R n)
  rw [AddEquiv.apply_symm_apply, localRankEquiv_apply]
  exact (DFunLike.congr_fun (rankAt_split (IsLocalRing.closedPoint R)) n).symm

theorem localRank_isomorphism (R : Type u) [CommRing R] [IsLocalRing R] :
    ∃ e : KZero R ≃+ ℤ,
      e.toAddMonoidHom = rankAt (IsLocalRing.closedPoint R) ∧
      e.symm.toAddMonoidHom = KZero.freeClassHom R :=
  ⟨localRankEquiv R, rfl, localRankEquiv_symm_eq_freeClassHom R⟩

end KTheoryFoundations.FiberRank
