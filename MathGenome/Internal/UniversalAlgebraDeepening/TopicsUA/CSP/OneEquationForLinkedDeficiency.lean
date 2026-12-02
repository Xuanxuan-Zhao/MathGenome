import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.OneEquationForLinkedDeficiency
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.ExtraCoordinateLifting
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Affine.SingleTableLifting
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialInstanceDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.LeastLinearQuotient
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.MinimumDividingArcConsistency
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.LinkedDeficiencyFieldEnlargement
namespace TopicsUA.CSP

open UniversalAlgebra Affine Affine.BasicSpec WalksSpec
open LinkedDeficiencyFieldEnlargementSpec (allWeakened)

open private strongAmbient_of_specialWNU from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.LeastLinearQuotient
open private arcConsistentCap_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.MinimumDividingArcConsistency
open private holds_of_nullary from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CrucialInstanceDefinitions

section

universe u v

private theorem arcConsistent_full_caps {X : Type v} {D : X → Type u}
    {I : TableInstance D} (hI : I.ArcConsistentSpec) :
    I.ArcConsistentCapSpec (fun x => (Set.univ : Set (D x))) := by
  apply (arcConsistentCap_iff _).mpr
  intro k
  apply ((I.table k).cap _).subdirect_iff.mpr
  intro i a
  obtain ⟨r, hr, he⟩ := ((I.table k).subdirect_iff.mp (hI k)) i a.val
  exact ⟨fun j => ⟨r j, Set.mem_univ _⟩, hr, Subtype.ext he⟩

private theorem fiber_minimalML {X : Type v} {D : X → Type u} {n : ℕ}
    [∀ x, Finite (D x)] {f : DomainOperations D n}
    (F : ParameterFamily (WalksSpec.domainAlgebras f)) (b : F.space.Point)
    (hf : specialWNUFamily f)
    (hleast : ∀ x, (F.quotients x).congruence =
      LeastLinearQuotientSpec.leastLinearCongruence (f x)) (x : X) :
    let C : Set (D x) := {a | (quotientMap (F.quotients x)).toFun a = F.parametrization.toFun b x}
    C.Nonempty ∧
      Strong.StepsSpec.isWeakStep (M := WalksSpec.domainAlgebras f x) () (.multiple .L) C Set.univ ∧
      ∀ W : Set (D x), W.Nonempty →
        Strong.StepsSpec.isWeakStep (M := WalksSpec.domainAlgebras f x) () (.multiple .L) W Set.univ →
        W ⊆ C → W = C := by
  dsimp only
  obtain ⟨a, ha⟩ := (F.quotients x).map_surjective (F.parametrization.toFun b x)
  have hclass : {z | (quotientMap (F.quotients x)).toFun z = F.parametrization.toFun b x} =
      {z | LeastLinearQuotientSpec.leastLinearCongruence (f x) a z} := by
    ext z
    change (F.quotients x).map.toFun z = F.parametrization.toFun b x ↔
      LeastLinearQuotientSpec.leastLinearCongruence (f x) a z
    rw [← ha]
    exact (eq_comm.trans (LinearQuotient.map_eq_iff (F.quotients x) a z)).trans
      (by rw [hleast x])
  refine ⟨⟨a, ha⟩, ?_⟩
  rw [hclass]
  obtain ⟨hstep, hmin⟩ := minimalMLClass (w := f x) a (hf.2 x)
  exact ⟨hstep, fun W _ => hmin W⟩

end

/-- The supported irreducibility version of ZF05, conditional on the field enlargement. -/
theorem oneEquationForLinkedDeficiencySupported_conditional.{u, v}
    (enlarge : LinkedDeficiencyFieldEnlargementSpec.linkedDeficiencyFieldEnlargement.{u, v}) :
    OneEquationForLinkedDeficiencySpec.oneEquationForLinkedDeficiencySupported.{u, v} := by
  classical
  intro X D n I
  let _ := I.finiteDomain
  intro f F hf hcomp hlinked hcycle hirr hfree hdummy hleast hall hrestore
  let J := I.toTableInstance
  change F.liftingSet J = Set.univ ∨ F.liftingSet J = ∅ ∨
    IsAffineOfCodimension (F.liftingSet J) 1
  by_cases hfull : F.liftingSet J = Set.univ
  · exact Or.inl hfull
  right
  have hmin : F.MinimallyDeficient J := ⟨hfull, hrestore⟩
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).mp hfull
  have hrestored (k : J.Index) :
      b ∈ F.liftingSet (J.replaceByWeakenings (WalksSpec.domainAlgebras f) k) := by
    rw [hmin.2 k]
    exact Set.mem_univ b
  -- An empty original table rules out all lifts, including on a nullary scope.
  by_cases hempty : ∃ k : J.Index, (J.table k).rows = ∅
  · obtain ⟨k, hk⟩ := hempty
    left
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro c ⟨a, ha, _⟩
    have hrow := ha k
    change (fun i : (J.table k).scope => a i.val) ∈ (J.table k).rows at hrow
    rw [hk] at hrow
    exact hrow
  -- A full nullary table is redundant, so it cannot occur in this proper branch:
  -- the restored lift for its occurrence would already be an original lift.
  have hscope (k : J.Index) : (J.table k).scope.Nonempty := by
    by_contra hn
    have hnull := Finset.not_nonempty_iff_eq_empty.mp hn
    have hrows := Set.nonempty_iff_ne_empty.mpr (fun h => hempty ⟨k, h⟩)
    obtain ⟨a, ha, haq⟩ := hrestored k
    have hother := ((J.replaceByWeakenings_solutions_iff (WalksSpec.domainAlgebras f) k a).mp ha).1
    apply hb
    refine ⟨a, fun j => ?_, haq⟩
    by_cases h : j = k
    · subst j
      exact holds_of_nullary J hnull hrows a
    · exact hother j h
  let C (x : X) : Set (D x) := {a | (quotientMap (F.quotients x)).toFun a = F.parametrization.toFun b x}
  have hstrong : StrongCaps (WalksSpec.domainAlgebras f) () (fun x => (Set.univ : Set (D x))) := by
    intro x
    obtain ⟨a⟩ := I.nonemptyDomain x
    exact Strong.IsStrongIn.refl (strongAmbient_of_specialWNU (hf.2 x))
      ⟨fun _ _ _ => Set.mem_univ _, ⟨a, Set.mem_univ _⟩⟩
  rcases TableInstance.minimumDividingArcConsistency I (WalksSpec.domainAlgebras f)
    (fun x => Set.univ) C .L hcomp hcycle.1 hstrong (arcConsistent_full_caps hcycle.1)
    hfree (fiber_minimalML F b hf hleast) with ⟨k, hk⟩ | hArc
  · have honly (j : J.Index) : j = k := by
      by_contra hj
      obtain ⟨a, ha, haq⟩ := hrestored j
      have hholds := ((J.replaceByWeakenings_solutions_iff (WalksSpec.domainAlgebras f) j a).mp ha).1 k
        (Ne.symm hj)
      have hrow : (fun i : (J.table k).scope => (⟨a i.val, haq i.val⟩ : C i.val)) ∈
          ((J.table k).cap C).rows := hholds
      rw [hk] at hrow
      exact hrow
    rcases singleTableLifting F J k honly hcomp hmin with h | ⟨_, _, h⟩
    · exact Or.inl h
    · exact Or.inr h
  · obtain ⟨k, p, hp, _, R, hR, hweak, hzero⟩ :=
      enlarge I f F b hf hcomp hlinked hcycle hirr hfree hscope hdummy hleast hall hmin hb hArc
    let _ : Fact p.Prime := ⟨hp⟩
    rcases F.liftingSet_empty_or_codimension_one J k R hlinked hcomp hmin hR hweak.1 hzero with
      h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h

/-- The all-retained-variable version of ZF05, conditional on the field enlargement. -/
theorem oneEquationForLinkedDeficiency_conditional.{u, v}
    (enlarge : LinkedDeficiencyFieldEnlargementSpec.linkedDeficiencyFieldEnlargement.{u, v}) :
    OneEquationForLinkedDeficiencySpec.oneEquationForLinkedDeficiency.{u, v} := by
  intro X D n I
  let _ := I.finiteDomain
  intro f F hf hcomp hlinked hcycle hirr
  exact oneEquationForLinkedDeficiencySupported_conditional enlarge I f F hf hcomp hlinked hcycle
    (TableInstance.IncidenceIrreducible.supported hirr)

theorem oneEquationForLinkedDeficiency.{u, v} :
    OneEquationForLinkedDeficiencySpec.oneEquationForLinkedDeficiency.{u, v} :=
  oneEquationForLinkedDeficiency_conditional linkedDeficiencyFieldEnlargement

theorem oneEquationForLinkedDeficiencySupported.{u, v} :
    OneEquationForLinkedDeficiencySpec.oneEquationForLinkedDeficiencySupported.{u, v} :=
  oneEquationForLinkedDeficiencySupported_conditional linkedDeficiencyFieldEnlargement

/-- ZF05 for actual quotient maps, under supported incidence irreducibility. -/
theorem oneEquationForLinkedDeficiencySupportedForPrimeSpace.{u, v} :
    OneEquationForLinkedDeficiencySpec.oneEquationForLinkedDeficiencySupportedForPrimeSpace.{u, v} := by
  classical
  intro X D n I
  let := I.finiteDomain
  let := I.nonemptyDomain
  intro f P A θ φ lifts hf hdiv hcomp hlinked hcycle hirr hfree hdummy hall hrestore
  let J := I.toTableInstance
  change lifts J = Set.univ ∨ lifts J = ∅ ∨ isAffineOfCodimension (lifts J) 1
  by_cases hn : 3 ≤ n
  · have hlinear (x : X) : isPrimeLinear (θ x).quotientAlgebra := by
      have hsum : LeastLinearQuotientSpec.primeProductSum (θ x).quotientAlgebra :=
        (isLeastPrimeLinearQuotient (f x) (hf.2 x)).1
      have hidem (q : Quotient (θ x).toSetoid) :
          (θ x).quotientAlgebra.op () (fun _ => q) = q := by
        obtain ⟨a, rfl⟩ := (θ x).quotientMap_surjective q
        rw [← (θ x).quotientMap.map_op () (fun _ => a)]
        change (θ x).quotientMap (f x (fun _ => a)) = (θ x).quotientMap a
        rw [(hf.2 x).1.2.1.2]
      exact (primeProductSumIffIsPrimeLinear (θ x).quotientAlgebra hn hidem).mp hsum
    choose Q e using hlinear
    let F : ParameterFamily A :=
      { space := ⟨P, ⟨hn, hdiv⟩⟩
        quotients := fun x => ⟨θ x, Q x, (e x).some⟩
        parametrization :=
          { toFun := fun b x => (e x).some (φ b x)
            map_op' := fun s a => by
              funext x
              have hφ := congrFun (φ.map_op s a) x
              change φ ((OperationIdentitiesSpec.algebra (sumInputs P (m := n))).op s a) x =
                (θ x).quotientAlgebra.op s (fun j => φ (a j) x) at hφ
              change (e x).some (φ ((OperationIdentitiesSpec.algebra (sumInputs P (m := n))).op s a) x) =
                (Q x).algebraSpec.op s (fun j => (e x).some (φ (a j) x))
              rw [hφ]
              exact (e x).some.toHom.map_op s (fun j => φ (a j) x) } }
    have hlifts (K : TableInstance D) : liftingSet F K = lifts K := by
      ext b
      change (∃ a ∈ K.solutionsSpec, ∀ x,
        (e x).some ((θ x).quotientMap (a x)) = (e x).some (φ b x)) ↔
        ∃ a ∈ K.solutionsSpec, ∀ x, (θ x).quotientMap (a x) = φ b x
      constructor
      · rintro ⟨a, ha, h⟩
        refine ⟨a, ha, ?_⟩
        intro x
        exact (e x).some.toEquiv.injective (h x)
      · rintro ⟨a, ha, h⟩
        refine ⟨a, ha, ?_⟩
        intro x
        exact congrArg (fun q => (e x).some q) (h x)
    have h :=
      oneEquationForLinkedDeficiencySupported I f F hf hcomp hlinked hcycle hirr hfree hdummy
        (fun _ => rfl) hall (fun k => (hlifts _).trans (hrestore k))
    change liftingSet F J = Set.univ ∨ liftingSet F J = ∅ ∨
      isAffineOfCodimension (liftingSet F J) 1 at h
    rwa [hlifts] at h
  · have hn₂ : n = 2 := by have := hf.1; omega
    have hs : Subsingleton P.Point := (PrimeSpace.subsingleton_point_iff P).mpr (by
      intro p
      by_contra hdim
      have hd := hdiv p hdim
      rw [hn₂] at hd
      exact (P.isPrime p.val p.property).ne_one (Nat.dvd_one.mp hd))
    rcases (lifts J).eq_empty_or_nonempty with he | ⟨b, hb⟩
    · exact Or.inr (Or.inl he)
    · left
      apply Set.eq_univ_of_forall
      intro c
      exact (hs.elim b c) ▸ hb

/-- ZF05 with all-retained-variable incidence irreducibility and the actual least
linear quotient maps, including the binary special WNU case. -/
theorem oneEquationForLinkedDeficiencyForPrimeSpace.{u, v} :
    OneEquationForLinkedDeficiencySpec.oneEquationForLinkedDeficiencyForPrimeSpace.{u, v} := by
  intro X D n I
  let := I.finiteDomain
  intro f P A θ φ lifts hf hdiv hcomp hlinked hcycle hirr
  exact oneEquationForLinkedDeficiencySupportedForPrimeSpace I f P φ hf hdiv hcomp hlinked hcycle
    (TableInstance.IncidenceIrreducible.supported hirr)

end TopicsUA.CSP
