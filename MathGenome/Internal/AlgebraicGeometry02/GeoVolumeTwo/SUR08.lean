import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SUR08
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CompletedProjection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CompletedResolution
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DescendResolution
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GlobalSteps
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (IsRegularScheme)
open Specs.GeoVolumeTwo.CanonicalImprovement (singular)
open Specs.CommutativeAlgebraNotes.FiniteAlgebraCompletion
open private isIso_stalkMap_of_restrict from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private off from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.GlobalSteps
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace GeoVolumeTwo.SUR08
open CanonicalImprovement CompletedResolution

variable {X Y : Scheme.{u}}

/-- Changing the base by an isomorphism preserves the actual sequence of centers. -/
lemma changeBase [IsIntegral X] [IsIntegral Y] (e : X ≅ Y) {x : X} {y : Y}
    (he : e.hom x = y) {b : Bool} {T : Scheme.{u}} {t : T ⟶ X} {n C}
    (c : PointChain X {x} b T t n C) :
    PointSequence Y {y} b T (t ≫ e.hom) n := by
  induction c with
  | nil b =>
    refine ⟨∅, ?_⟩
    simpa using (PointChain.nil (X := Y) (S := {y}) b).transport e
  | ordinary prev p hc hp ih =>
    obtain ⟨D,d⟩ := ih
    rw [Category.assoc]
    exact ⟨_,d.ordinary p hc ((congrArg e.hom (Set.mem_singleton_iff.mp hp)).trans he)⟩
  | normalized prev p hc hp ih =>
    obtain ⟨D,d⟩ := ih
    simp only [Category.assoc]
    exact ⟨_,d.normalized p hc ((congrArg e.hom (Set.mem_singleton_iff.mp hp)).trans he)⟩
  | transport prev i ih =>
    obtain ⟨D,d⟩ := ih
    rw [Category.assoc]
    exact ⟨D,d.transport i⟩

/-- Use the fraction field of the completed plane itself as the fraction field
of the power series ring, via the supplied coordinate isomorphism. -/
lemma resolveComplete (k R A : Type u) [Field k] [IsAlgClosed k]
    [CommRing R] [IsDomain R] [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] [IsAdicComplete (maximalIdeal A) A]
    [IsAlgClosed (ResidueField A)] (e : MvPowerSeries (Fin 2) k ≃+* R)
    (F : R →+* A) (hi : Function.Injective F) (hf : F.Finite) (hd : ringKrullDim A = 2)
    [Algebra (FractionRing R) (FractionRing A)]
    (compat : ∀ r : R, algebraMap (FractionRing R) (FractionRing A) (algebraMap R _ r) =
      algebraMap A _ (F r)) [Algebra.IsSeparable (FractionRing R) (FractionRing A)] :
    ∃ (T : Scheme.{u}) (t : T ⟶ Spec (.of A)) (n : ℕ),
      PointSequence (Spec (.of A)) {closedPoint A} true T t n ∧ IsRegularScheme T := by
  let S := MvPowerSeries (Fin 2) k
  let K := FractionRing R
  let L := FractionRing A
  let := (F.comp e.toRingHom).toAlgebra
  have : Module.Finite S A := hf.comp (.of_surjective _ e.surjective)
  let := ((algebraMap R K).comp e.toRingHom).toAlgebra
  have : IsFractionRing S K :=
    (IsFractionRing.isFractionRing_iff_of_base_ringEquiv K e.symm).mp inferInstance
  have : IsScalarTower S K L := .of_algebraMap_eq fun s => (compat (e s)).symm
  exact CompletedResolution.existence k (.of A) (hi.comp e.injective) hd K L

lemma resolveAffine (k B : Type u) [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] [IsIntegrallyClosed B]
    (hd : ringKrullDim B = 2) (m : Ideal B) [m.IsMaximal] :
    let D := Localization.AtPrime m
    ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec (.of D)) (n : ℕ),
      PointSequence (Spec (.of D)) {closedPoint D} true Y f n ∧ IsRegularScheme Y := by
  let D := Localization.AtPrime m
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing k B
  have : IsIntegrallyClosed D :=
    isIntegrallyClosed_of_isLocalization _ _ m.primeCompl_le_nonZeroDivisors
  have dd : ringKrullDim D ≤ 2 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height m D, ← hd]
    exact Ideal.height_le_ringKrullDim_of_isPrime
  obtain ⟨g,gi,gf,gs⟩ := SeparatingProjection.affine_projection k B hd
  have cp := CompletedProjection.completedProjection k B hd g gi gf gs m
  let := g.toAlgebra
  let p := m.comap g
  let q : PrimesOver p B := ⟨⟨m, inferInstance⟩, rfl⟩
  let R := LocalCompletion (Localization.AtPrime p)
  let A := Factor p q
  let : q.1.asIdeal.LiesOver p := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver p q.1.asIdeal
  let F := (fromBaseCompletion p q).toRingHom
  obtain ⟨⟨e⟩,ha,no,ac,hr,_,hi,hf,_,dr,da,ic,alg,compat,_,sep⟩ := cp
  have : IsAlgClosed (ResidueField A) := IsAlgClosed.of_ringEquiv k _
    (RingEquiv.ofBijective ((residue A).comp ((algebraMap B A).comp (algebraMap k B))) hr)
  obtain ⟨T,t,n,seq,reg⟩ := resolveComplete k R A e.toRingEquiv F hi hf ha compat
  obtain ⟨Y,f,_,c,_,h⟩ := DescendResolution.descend k D dd T t n seq reg
  exact ⟨Y,f,n,c,h⟩

lemma resolveStalk (k : Type u) [Field k] [IsAlgClosed k] [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (hn : isNormal X) (hd : schemeDimension X = 2) (x : X) (hc : IsClosed ({x} : Set X)) :
    let A := X.presheaf.stalk x
    ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec A) (n : ℕ),
      PointSequence (Spec A) {closedPoint A} true Y f n ∧ IsRegularScheme Y := by
  obtain ⟨_,⟨U,hu,rfl⟩,hx,_⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty U := ⟨⟨x,hx⟩⟩
  let : Algebra k Γ(X,U) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appLE ⊤ U le_top).hom.toAlgebra
  have : Algebra.FiniteType k Γ(X,U) :=
    (s.finiteType_appLE (isAffineOpen_top (Spec (.of k))) hu le_top).comp
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm.surjective)
  have dim : ringKrullDim Γ(X,U) = 2 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact (IsHomeomorph.topologicalKrullDim_eq _ hu.isoSpec.hom.homeomorph.isHomeomorph).symm.trans
      ((Dimension.openDimension_conditional k X s U).trans hd)
  have : IsIntegrallyClosed Γ(X,U) := by
    apply IsIntegrallyClosed.of_localization_maximal
    intro P _ hp
    let q : PrimeSpectrum Γ(X,U) := ⟨P,hp.isPrime⟩
    let e := (asIso (hu.fromSpec.stalkMap q) ≪≫ Spec.stalkIso Γ(X,U) q).commRingCatIsoToRingEquiv
    have := (hn (hu.fromSpec q)).2
    exact IsIntegrallyClosed.of_equiv e
  let m := (hu.primeIdealOf ⟨x,hx⟩).asIdeal
  have : m.IsMaximal := hu.primeIdealOf_isMaximal_of_isClosed ⟨x,hx⟩ hc
  obtain ⟨Y,f,n,⟨C,c⟩,h⟩ := resolveAffine k Γ(X,U) dim m
  let := X.presheaf.algebra_section_stalk (⟨x,hx⟩ : U)
  have : IsLocalization.AtPrime (X.presheaf.stalk x) m := hu.isLocalization_stalk ⟨x,hx⟩
  let e := (IsLocalization.algEquiv m.primeCompl (X.presheaf.stalk x)
    (Localization.AtPrime m)).toRingEquiv
  have : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
  let i : Spec (.of (Localization.AtPrime m)) ≅ Spec (X.presheaf.stalk x) := Scheme.Spec.mapIso e.toCommRingCatIso.op
  exact ⟨Y,f ≫ i.hom,n,changeBase i (comap_closedPoint e.toRingHom) c,h⟩

/-- Perform the local resolutions one at a time. Each new sequence leaves
the pullbacks at all previously treated points unchanged. -/
lemma assemble (k : Type u) [Field k] [IsAlgClosed k] [IsIntegral X]
    (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s]
    (hn : isNormal X) (hd : schemeDimension X = 2)
    (hc : ∀ x ∈ singular X, IsClosed ({x} : Set X))
    {D : Set X} (fin : D.Finite) (sub : D ⊆ singular X) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (n : ℕ) (C : Set X),
      PointChain X (singular X) true Y f n C ∧ C ⊆ D ∧ IsClosed C ∧
      (∀ x ∈ D, ResolvedAt f x) ∧ (D = ∅ → n = 0) := by
  induction D,fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨X,𝟙 _,0,∅,.nil _,Set.Subset.rfl,isClosed_empty,fun _ h => h.elim,fun _ => rfl⟩
  | @insert z D hz _ ih =>
    obtain ⟨Y,f,m,C,c,sc,cl,old,_⟩ := ih ((Set.subset_insert _ _).trans sub)
    have bad := sub (Set.mem_insert z D)
    have closed := hc z bad
    obtain ⟨T,t,n,seq,reg⟩ := resolveStalk k s hn hd z closed
    obtain ⟨Z,g,E,d,_,bound,hE,⟨j,pb⟩,keep⟩ :=
      GlobalSteps.concatenate hn z closed bad c cl (fun h => hz (sc h)) seq
    refine ⟨Z,g,m+n,E,d,bound.trans (Set.insert_subset_insert sc),hE,?_,
      fun h => (show z ∈ (∅ : Set X) from h ▸ Set.mem_insert z D).elim⟩
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact (pullRegular pb).mpr fun a _ => reg a
    have sq := IsPullback.of_hasPullback f (X.fromSpecStalk w)
    obtain ⟨_,sq'⟩ := keep w (by rintro rfl; contradiction) _ _ sq
    exact (pullRegular sq').mpr ((pullRegular sq).mp (old w hw))

theorem resolution : Specs.GeoVolumeTwo.SUR08.resolution.{u} := by
  intro k _ _ X _ s _ _ hn hd
  have := LocallyOfFiniteType.isLocallyNoetherian s
  have := QuasiCompact.compactSpace_of_compactSpace s
  have : IsNoetherian X := ⟨⟩
  obtain ⟨ps,models⟩ := SurfaceModels.algebraic k X s hd.le
  obtain ⟨fin,cl,hc⟩ := singularFinite hn hd ps
  obtain ⟨Y,f,n,C,c,sub,_,good,zero⟩ := assemble k s hn hd hc fin Set.Subset.rfl
  let U : X.Opens := ⟨_,cl.isOpen_compl⟩
  have iso := off hn c U (disjoint_compl_left.mono_right sub)
  have avoid : genericPoint X ∉ singular X :=
    fun h => h (inferInstanceAs (IsRegularLocalRing X.functionField))
  refine ⟨fin,hc,U,rfl,Y,f,n,⟨C,c⟩,supportedModification models avoid c rfl,?_,iso,zero⟩
  intro y
  by_cases h : f y ∈ singular X
  · exact good _ h y rfl
  have := isIso_stalkMap_of_restrict f U y h
  have : IsRegularLocalRing (X.presheaf.stalk (f y)) := not_not.mp h
  exact IsRegularLocalRing.of_ringEquiv (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv

end GeoVolumeTwo.SUR08
