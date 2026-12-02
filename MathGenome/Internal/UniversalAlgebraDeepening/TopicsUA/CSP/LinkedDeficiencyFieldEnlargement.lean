import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.LinkedDeficiencyFieldEnlargement
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.LeastLinearQuotient
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BridgePaths
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Bridges.PrimeWeakening
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialStructureAndPreservation
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP

open UniversalAlgebra
open Affine Affine.BasicSpec WalksSpec
open LinkedDeficiencyFieldEnlargementSpec (allWeakened)
open scoped BigOperators

open private compatible_copyRows exactCopy_of_copyRows_eq from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialWeakening
open private projection_table_origin from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.ExpandedCover
open private no_binary_fullDiagonal from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CoverObstructionUnderAbsorption

section

universe s u v w z

/-- A bijective scope renaming induces a surjective map on dependent tuples. -/
private theorem copyRow_surjective {X : Type v} {Y : Type w} {D : X → Type u}
    {parent : Y → X} {T : Table D} {Q : Table (fun y => D (parent y))}
    (h : ∀ i : Q.scope, parent i.val ∈ T.scope)
    (hb : Function.Bijective (fun i : Q.scope => (⟨parent i.val, h i⟩ : T.scope))) :
    Function.Surjective (ExpandedCoverSpec.copyRow parent h (T := T) (Q := Q)) := by
  let e := Equiv.ofBijective _ hb
  let E := Equiv.piCongrLeft (fun i : T.scope => D i.val) e
  have he (r : ScopeTuple D T.scope) :
      E.symm r = ExpandedCoverSpec.copyRow parent h r := by
    funext i
    exact Equiv.piCongrLeft_symm_apply _ _ _ _
  intro q
  exact ⟨E q, (he _).symm.trans (E.symm_apply_apply q)⟩

/-- The cylinder of a strict weakening of the copy pulls back to a strict
weakening of the original table under a bijective scope renaming. -/
private theorem exactCopy_pullback_strict {X : Type v} {Y : Type w} {D : X → Type u}
    {S : UniversalAlgebra.Signature.{s}} {parent : Y → X} {T : Table D}
    {Q : Table (fun y => D (parent y))} (A : ∀ x, Algebra S (D x))
    (h : ∀ i : Q.scope, parent i.val ∈ T.scope)
    (hb : Function.Bijective (fun i : Q.scope => (⟨parent i.val, h i⟩ : T.scope)))
    (he : ∀ r, r ∈ T.rows ↔ ExpandedCoverSpec.copyRow parent h r ∈ Q.rows)
    {R : Set (ScopeTuple (fun y => D (parent y)) Q.scope)}
    (hR : Q.StrictWeakening (fun y => A (parent y)) R) :
    T.StrictWeakening A (ExpandedCoverSpec.copyRow parent h ⁻¹' R) := by
  refine ⟨?_, compatible_copyRows (Q := ⟨Q.scope, R⟩) A h hR.2⟩
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨fun r hr => hR.1.le ((he r).mp hr), fun hEq => hR.1.ne ?_⟩
  ext q
  obtain ⟨r, rfl⟩ := copyRow_surjective h hb q
  exact (he r).symm.trans (Set.ext_iff.mp hEq r)

/-- A whole-table copy is critical whenever the original table is critical and
the copy is compatible. -/
private theorem exactCopy_critical {X : Type v} {Y : Type w} {D : X → Type u}
    {S : UniversalAlgebra.Signature.{s}} {parent : Y → X} {T : Table D}
    {Q : Table (fun y => D (parent y))} (A : ∀ x, Algebra S (D x))
    (hc : T.Critical A) (hq : Q.Compatible (fun y => A (parent y)))
    (hcopy : T.ExactCopy parent Q) :
    Q.Critical (fun y => A (parent y)) := by
  obtain ⟨h, hb, he⟩ := hcopy
  have hsub : T.rows ⊆ T.weakeningRows A := fun _ hr _ hR => hR.1.le hr
  obtain ⟨r, hr, hn⟩ := Set.not_subset.mp
    (fun hle => hc.2.2 (Set.Subset.antisymm hsub hle))
  have hmiss : ExpandedCoverSpec.copyRow parent h r ∉ Q.rows := fun hm => hn ((he r).mpr hm)
  refine ⟨hq, fun hfull => hmiss (hfull ▸ Set.mem_univ _), fun hEq => hmiss ?_⟩
  rw [hEq]
  exact fun R hR => hr _ (exactCopy_pullback_strict A h hb he hR)

private theorem wholeProjection_exactCopy {Y : Type v} {E : Y → Type u}
    {J : TableInstance E} (P : J.ProjectionInstance)
    (c : J.ProjectedOccurrence P.retained)
    (hwhole : ∀ y ∈ (J.table c.parent).scope, ∃ i : c.scope, i.val.val = y) :
    (J.table c.parent).ExactCopy (fun y : P.retained => y.val) c.table := by
  refine ⟨c.included, ⟨?_, ?_⟩, ?_⟩
  · intro i j h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : (J.table c.parent).scope => z.val) h))
  · intro i
    obtain ⟨j, hj⟩ := hwhole i.val i.property
    exact ⟨j, Subtype.ext hj⟩
  · intro r
    constructor
    · exact fun hr => ⟨r, hr, fun _ => rfl⟩
    · rintro ⟨t, ht, he⟩
      have htr : t = r := by
        funext i
        obtain ⟨j, hj⟩ := hwhole i.val i.property
        have e : (⟨j.val.val, c.included j⟩ : (J.table c.parent).scope) = i :=
          Subtype.ext hj
        exact e ▸ he j
      exact htr ▸ ht

/-- Every projected occurrence is a covering occurrence, with the retained
variable inclusion as parent map. -/
private theorem projection_expandedCover {Y : Type v} {E : Y → Type u}
    {J : TableInstance E} (P : J.ProjectionInstance) :
    IsExpandedCover J (fun y : P.retained => y.val) P.toInstance := by
  intro k
  obtain ⟨c, _, hc⟩ := projection_table_origin P k
  rw [← hc]
  exact Or.inl ⟨fun _ _ e => Subtype.ext (Subtype.ext e),
    c.parent, c.included, fun r hr => ⟨r, hr, fun _ => rfl⟩⟩

/-- A nonsubdirect expanded cover has an unchanged table when the simultaneous
weakening of all original tables has subdirect solutions. -/
private theorem exactCopy_of_allWeakened_subdirect {X : Type v} {Y : Type w} {D : X → Type u}
    [∀ x, Finite (D x)] {n : ℕ} (I : TableInstance D) (f : DomainOperations D n)
    {parent : Y → X} {J : TableInstance (fun y => D (parent y))}
    (hc : IsExpandedCover I parent J)
    (hcomp : J.Compatible (domainAlgebras fun y => f (parent y)))
    (hnd : ∀ (k : I.Index) (i : (I.table k).scope), ¬ (I.table k).Dummy i)
    (hsub : (allWeakened I f).SubdirectSolutions)
    (hns : ¬ J.SubdirectSolutions) :
    ∃ (k : I.Index) (l : J.Index), (I.table k).ExactCopy parent (J.table l) := by
  classical
  by_contra hnone
  apply hns
  intro y a
  obtain ⟨t, ht, hta⟩ := hsub (parent y) a
  refine ⟨fun z => t (parent z), ?_, hta⟩
  intro l
  rcases hc l with ⟨hinj, k, h, hrows⟩ | ⟨_, hdiag⟩
  · let R := {r | ExpandedCoverSpec.copyRow parent h r ∈ (J.table l).rows}
    have hle : (I.table k).rows ⊆ R := hrows
    have hne : (I.table k).rows ≠ R := by
      intro e
      apply hnone
      exact ⟨k, l, exactCopy_of_copyRows_eq (hnd k) h hinj
        (fun r => Set.ext_iff.mp e r)⟩
    have hstrict : (I.table k).StrictWeakening (domainAlgebras f) R :=
      ⟨lt_of_le_of_ne hle hne, compatible_copyRows (domainAlgebras f) h (hcomp l)⟩
    have hweak := ((I.table k).holds_all_weakeningTables (domainAlgebras f) t).mp
      (fun Q hQ => ((allWeakened I f).mem_solutions_iff t).mp ht Q
        (List.mem_flatMap.mpr ⟨I.table k, List.get_mem I.constraints k, hQ⟩))
    exact hweak R hstrict
  · exact hdiag t

private theorem primeWeakening_of_linkedBridgeConnected {X : Type v} {D : X → Type u}
    [Finite X] [∀ x, Finite (D x)] [∀ x, Nonempty (D x)]
    {n : ℕ} (I : TableInstance D) (f : DomainOperations D n)
    (hw : specialWNUFamily f) (hcycle : I.CycleConsistent) (hlinked : I.Linked)
    (hbridge : I.BridgeConnected (domainAlgebras f))
    (hcrit : ∀ k, (I.table k).Critical (domainAlgebras f))
    (k : I.Index) (i : (I.table k).scope) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (n - 1) ∧
      let K := OperationIdentitiesSpec.algebra (fun z : Fin n → ZMod p => ∑ j, z j)
      ∃ R : Set (ScopeTuple D (I.table k).scope × ZMod p),
        AbsorptionSpec.compatible (Algebra.pi (fun j : (I.table k).scope =>
          domainAlgebras f j.val)) K R ∧
        (I.table k).StrictWeakening (domainAlgebras f) (Bridges.Spec.leftProjection R) ∧
        ∀ r, (r, 0) ∈ R ↔ r ∈ (I.table k).rows := by
  obtain ⟨σ, R, hσ, hR, hdiag⟩ :=
    TableInstance.exists_fullDiagonal_rowSelfBridge_of_bridgeConnected f I hw
      hcycle hbridge hcrit hlinked k i
  have hm : 3 ≤ n := by
    by_contra! hlo
    have he : n = 2 := by have := hw.1; omega
    subst n
    exact no_binary_fullDiagonal (f i.val) (hw.2 i.val) σ R hR hdiag
  obtain ⟨τ, hτ, hirr⟩ := (hbridge.1 k).2 i
  have he : τ = σ := by
    apply Congruence.ext
    intro a b
    exact (hτ a b).trans (hσ a b).symm
  exact Bridges.primeWeakening (I.table k) i f σ R hm (fun j => hw.2 j.val)
    (hcrit k).1 (hcycle.1 k i) (Table.Rectangular.rectangularAt (hbridge.1 k).1 i) hσ (he ▸ hirr) hR hdiag

private theorem exactCopy_pullback_enlargement {X : Type v} {Y : Type w}
    {D : X → Type u} {S : UniversalAlgebra.Signature.{s}} {parent : Y → X}
    {T : Table D} {Q : Table (fun y => D (parent y))} (A : ∀ x, Algebra S (D x))
    (hcopy : T.ExactCopy parent Q) {B : Type z} (K : Algebra S B) (zero : B)
    (R : Set (ScopeTuple (fun y => D (parent y)) Q.scope × B))
    (hc : AbsorptionSpec.compatible (Algebra.pi (fun i : Q.scope => A (parent i.val))) K R)
    (hs : Q.StrictWeakening (fun y => A (parent y)) (Bridges.Spec.leftProjection R))
    (hz : ∀ q, (q, zero) ∈ R ↔ q ∈ Q.rows) :
    ∃ R' : Set (ScopeTuple D T.scope × B),
      AbsorptionSpec.compatible (Algebra.pi (fun i : T.scope => A i.val)) K R' ∧
      T.StrictWeakening A (Bridges.Spec.leftProjection R') ∧
      ∀ r, (r, zero) ∈ R' ↔ r ∈ T.rows := by
  obtain ⟨h, hb, he⟩ := hcopy
  let R' : Set (ScopeTuple D T.scope × B) :=
    {rz | (ExpandedCoverSpec.copyRow parent h rz.1, rz.2) ∈ R}
  have hproj : Bridges.Spec.leftProjection R' =
      ExpandedCoverSpec.copyRow parent h ⁻¹' (Bridges.Spec.leftProjection R) := by
    ext r
    constructor
    · rintro ⟨⟨a, z⟩, ha, rfl⟩
      exact ⟨(_, z), ha, rfl⟩
    · rintro ⟨⟨a, z⟩, ha, heq⟩
      change a = ExpandedCoverSpec.copyRow parent h r at heq
      subst a
      exact ⟨(r, z), ha, rfl⟩
  refine ⟨R', ?_, ?_, fun r => (hz _).trans (he r).symm⟩
  · intro op a ha
    exact hc op (fun j => (ExpandedCoverSpec.copyRow parent h (a j).1, (a j).2)) ha
  · rw [hproj]
    exact exactCopy_pullback_strict A h hb he hs

end

private theorem fieldEnlargement_of_failedLeastLinearCaps.{u, v}
    (hV214 : CrucialStructureAndPreservationSpec.crucialStructureAndPreservationSupported.{u, v})
    {X : Type v} {D : X → Type u} {n : ℕ} (I : AmbientTableInstance D)
    (f : DomainOperations D n) (U : ∀ x, Set (D x)) :
    letI := I.finiteDomain
    let A := domainAlgebras f
    specialWNUFamily f →
    I.toTableInstance.CompatibleSpec A →
    I.toTableInstance.LinkedSpec →
    I.toTableInstance.CycleConsistentSpec →
    CrucialInstanceSpec.supportedIncidenceIrreducible I.toTableInstance →
    (∀ k : I.toTableInstance.Index, (I.table k).scope.Nonempty) →
    (∀ (k : I.toTableInstance.Index) (i : (I.table k).scope), ¬ (I.table k).DummySpec i) →
    (∀ x, ∃ a, U x = {d | LeastLinearQuotientSpec.leastLinearCongruence (f x) a d}) →
    (allWeakened I.toTableInstance f).SubdirectSolutionsSpec →
    (∀ k : I.toTableInstance.Index,
      ((I.toTableInstance.replaceByWeakeningsSpec A k).capSpec U).SolvableSpec) →
    ¬ (I.toTableInstance.capSpec U).SolvableSpec →
    I.toTableInstance.ArcConsistentCapSpec U →
    ∃ (k : I.toTableInstance.Index) (p : ℕ), p.Prime ∧ p ∣ (n - 1) ∧
      let T := I.table k
      let K := OperationIdentitiesSpec.algebra (fun z : Fin n → ZMod p => ∑ j, z j)
      ∃ R : Set (ScopeTuple D T.scope × ZMod p),
        AbsorptionSpec.compatible (Algebra.pi (fun i : T.scope => A i.val)) K R ∧
        T.StrictWeakeningSpec A (Bridges.Spec.leftProjection R) ∧
        ∀ r, (r, 0) ∈ R ↔ r ∈ T.rows := by
  classical
  let := I.finiteVariables
  let := I.finiteDomain
  let := I.nonemptyDomain
  intro A hw hc hlinked hcycle hirr hscope hnd hclass hall hrest hf harc
  let M := I.toTableInstance
  have hU (x : X) : (U x).Nonempty := by
    obtain ⟨a, ha⟩ := hclass x
    rw [ha]
    exact ⟨a, (LeastLinearQuotientSpec.leastLinearCongruence (f x)).toSetoid.refl' a⟩
  have hstrong : StrongCaps A () U := by
    intro x
    obtain ⟨a, ha⟩ := hclass x
    have hweak := ((minimalMLClass (w := f x) a (hw.2 x))).1
    rw [← ha] at hweak
    have hamb : Strong.IsStrongAmbient (A x) () := ⟨fun _ => (hw.2 x).1.2.1, hw.2 x⟩
    have htop : Strong.IsStrong (A x) () Set.univ :=
      Strong.IsStrongIn.refl hamb ⟨fun _ _ _ => Set.mem_univ _, Set.univ_nonempty⟩
    obtain ⟨c, _⟩ := Strong.multiple_step_chain htop hweak
    exact ⟨c⟩
  have hcruc : M.Crucial A U := by
    refine ⟨?_, fun k => ⟨hf, hrest k, hnd k⟩⟩
    by_contra h
    apply hf
    exact (M.cap_solvable_iff U).mpr
      ⟨fun x => (hU x).choose, fun k => (h ⟨k⟩).elim, fun x => (hU x).choose_spec⟩
  have hstructure := (hV214 I f U hw hc hcycle hirr hscope hstrong harc).1 hcruc
  rcases hstructure.2 with ⟨hbridge, _, _⟩ | ⟨Y, parent, J, labels, hcov, hJcomp, hJcruc, hP⟩
  · obtain ⟨k⟩ := hcruc.1
    obtain ⟨x, hx⟩ := hscope k
    obtain ⟨p, hp, hdiv, R, hR, hs, hz⟩ :=
      primeWeakening_of_linkedBridgeConnected M f hw hcycle hlinked hbridge
        (fun l => TableInstance.CrucialTable.critical M A U l (hc l) (hcruc.2 l)) k ⟨x, hx⟩
    exact ⟨k, p, hp, hdiv, R, hR, hs, hz⟩
  · obtain ⟨P, _, hwhole, hPlinked, hPbridge, hPnsub⟩ := hP
    let C := P.toInstance
    let q : P.retained → Y := Subtype.val
    let g : DomainOperations (fun y : P.retained => D (parent (q y))) n := fun y => f (parent (q y))
    let := J.finiteDomain
    let := J.nonemptyDomain
    have hpcov : IsExpandedCover J.toTableInstance q C := projection_expandedCover P
    have hCcov : IsExpandedCover M (parent ∘ q) C :=
      expandedCover_trans (IsLabelledExpandedCover.isAlgebraExpandedCover hcov).2 hpcov
    have hCcycle : C.CycleConsistent := expandedCover_cycleConsistent I.nonemptyDomain hCcov hcycle
    have hCcomp (l : C.Index) : (C.table l).Compatible (domainAlgebras g) := by
      obtain ⟨c, _, he⟩ := projection_table_origin P l
      change c.table = C.table l at he
      rw [← he]
      intro op a ha
      choose r hr he using ha
      exact ⟨_, hJcomp c.parent op r hr, fun i =>
        congrArg ((A (parent i.val.val)).op op) (funext fun j => he j i)⟩
    have hCcrit (l : C.Index) : (C.table l).Critical (domainAlgebras g) := by
      obtain ⟨c, hm, he⟩ := projection_table_origin P l
      change c.table = C.table l at he
      have hcrit := TableInstance.CrucialTable.critical J.toTableInstance
        (domainAlgebras fun y => f (parent y)) (fun y => U (parent y)) c.parent
        (hJcomp c.parent) (hJcruc.2 c.parent)
      rw [← he]
      exact exactCopy_critical _ hcrit (he.symm ▸ hCcomp l)
        (wholeProjection_exactCopy P c (hwhole c hm))
    obtain ⟨k, l, hcopy⟩ := exactCopy_of_allWeakened_subdirect M f hCcov hCcomp hnd hall hPnsub
    obtain ⟨h, hbij, he⟩ := hcopy
    obtain ⟨x, hx⟩ := hscope k
    obtain ⟨i, _⟩ := hbij.2 ⟨x, hx⟩
    obtain ⟨p, hp, hdiv, R, hR, hs, hz⟩ :=
      primeWeakening_of_linkedBridgeConnected C g ⟨hw.1, fun y => hw.2 (parent (q y))⟩
        hCcycle hPlinked hPbridge hCcrit l i
    refine ⟨k, p, hp, hdiv, ?_⟩
    exact exactCopy_pullback_enlargement A ⟨h, hbij, he⟩ _ 0 R hR hs hz

/-- Field enlargement for the affine-family interface. -/
theorem linkedDeficiencyFieldEnlargement_conditional.{u, v}
    (_ : CrucialStructureAndPreservationSpec.crucialStructureAndPreservation.{u, v})
    (hV214 : CrucialStructureAndPreservationSpec.crucialStructureAndPreservationSupported.{u, v}) :
    LinkedDeficiencyFieldEnlargementSpec.linkedDeficiencyFieldEnlargement.{u, v} := by
  classical
  intro X D n I
  let := I.finiteDomain
  intro f F b hw hc hlinked hcycle hirr _hsfree hscope hnd hleast hall hrest hfail harc
  let M := I.toTableInstance
  let A := domainAlgebras f
  let U : ∀ x, Set (D x) := fun x => {a | quotientMap (F.quotients x) a = F.parametrization b x}
  refine fieldEnlargement_of_failedLeastLinearCaps hV214 I f U
    hw hc hlinked hcycle hirr hscope hnd ?_ hall ?_ ?_ harc
  · intro x
    obtain ⟨a, ha⟩ := (F.quotients x).map_surjective (F.parametrization b x)
    refine ⟨a, ?_⟩
    ext d
    change quotientMap (F.quotients x) d = F.parametrization b x ↔ _
    rw [← ha]
    exact ⟨fun hd => hleast x ▸ ((F.quotients x).map_eq_iff a d).mp hd.symm,
      fun hd => (((F.quotients x).map_eq_iff a d).mpr ((hleast x).symm ▸ hd)).symm⟩
  · intro k
    apply (F.mem_liftingSet_iff_fiber_solvable (M.replaceByWeakenings A k) b).mp
    exact (Set.ext_iff.mp (hrest.2 k) b).mpr (Set.mem_univ b)
  · exact fun h => hfail ((F.mem_liftingSet_iff_fiber_solvable M b).mpr h)

/-- Field enlargement at every special WNU arity, using the actual least linear
quotients as the codomain of the parameter homomorphism. -/
theorem linkedDeficiencyFieldEnlargementForPrimeSpace.{u, v} :
    LinkedDeficiencyFieldEnlargementSpec.linkedDeficiencyFieldEnlargementForPrimeSpace.{u, v} := by
  classical
  intro X D n I
  let := I.finiteDomain
  intro f P A θ φ b fiber hw _hdiv hc hlinked hcycle hirr _hsfree hscope hnd hall hrest hfail harc
  let U := fiber b
  refine fieldEnlargement_of_failedLeastLinearCaps crucialStructureAndPreservationSupported
    I f U hw hc hlinked hcycle hirr hscope hnd ?_ hall (fun k => hrest k b) hfail harc
  intro x
  obtain ⟨a, ha⟩ := (θ x).quotientMap_surjective (φ b x)
  refine ⟨a, ?_⟩
  ext d
  change (θ x).quotientMap d = φ b x ↔ θ x a d
  rw [← ha, eq_comm]
  exact (θ x).quotientMap_eq_iff a d

theorem linkedDeficiencyFieldEnlargement.{u, v} :
    LinkedDeficiencyFieldEnlargementSpec.linkedDeficiencyFieldEnlargement.{u, v} :=
  linkedDeficiencyFieldEnlargement_conditional
    crucialStructureAndPreservation crucialStructureAndPreservationSupported

end TopicsUA.CSP
