import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Fintype.Option
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismImages
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.CenterIntersection
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.Projections
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Restrictions.ChangeOfDomain

/-! Binary absorbing and central restrictions under changes of domain (SA02). -/

namespace TopicsUA.CSP

open UniversalAlgebra
open Restrictions.ChangeOfDomainSpec (ppSolutions restrictedTables)

universe s u v

private theorem specialWNU_of_injective
    {S : Signature.{s}} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} {w : S.Symbol}
    (f : Hom M N) (hf : Function.Injective f) (h : IsSpecialWNU (N.op w)) :
    IsSpecialWNU (M.op w) := by
  have he (i : Fin (S.arity w)) (x y : A) :
      (fun k => f (oneException i x y k)) = oneException i (f x) (f y) := by
    funext k
    by_cases hk : k = i <;> simp [oneException, hk]
  have hop (a : Fin (S.arity w) → A) := f.map_op w a
  refine ⟨⟨h.1.1, ⟨h.1.2.1.1, ?_⟩, ?_⟩, ?_⟩
  · intro a
    apply hf
    rw [hop, h.1.2.1.2]
  · intro x y i j
    apply hf
    rw [hop, hop, he, he, h.1.2.2]
  · intro i x y
    apply hf
    simp only [hop, he, h.2]

theorem binaryAbsorption_preimage : Restrictions.ChangeOfDomainSpec.binaryPreimage := by
  intro S A B M N f U t hU ht hne
  refine ⟨f.isSubuniverse_preimage hU, hne, ht.1, ?_⟩
  intro i a ha
  change f (t.eval M a) ∈ U
  rw [f.map_eval]
  exact ht.2 i _ ha

theorem binaryAbsorption_preimage_of_surjective :
    Restrictions.ChangeOfDomainSpec.binarySurjectivePreimage := by
  intro S A B M N f U t hf hU hne ht
  exact binaryAbsorption_preimage f hU ht (f.preimage_nonempty hf hne)

theorem binaryAbsorption_restrict : Restrictions.ChangeOfDomainSpec.binaryRestriction := by
  intro S A M D U hD t hU ht hne
  obtain ⟨a, haD, haU⟩ := hne
  exact binaryAbsorption_preimage hD.inclusion hU ht ⟨⟨a, haD⟩, haU⟩

/-- The whole carrier is a center, witnessed by the relation with a singleton. -/
theorem isCenter_univ : Restrictions.ChangeOfDomainSpec.centerUniv := by
  intro S A _ _ M w hM hw
  let L : Algebra S Unit := ⟨fun _ _ => ()⟩
  have hL : IsSpecialWNU (L.op w) :=
    ⟨⟨hw.1.1, ⟨hw.1.2.1.1, fun _ => Subsingleton.elim _ _⟩,
      fun _ _ _ _ => Subsingleton.elim _ _⟩, fun _ _ _ => Subsingleton.elim _ _⟩
  have hBA : HasNoProperBinaryAbsorber L := by
    rintro U ⟨_, ⟨a, ha⟩, _⟩
    exact Set.eq_univ_of_forall (fun b => (Subsingleton.elim a b) ▸ ha)
  have hR : IsCompatibleRelation M L (Set.univ : Set (A × Unit)) :=
    fun _ _ _ => Set.mem_univ _
  have hsub : IsSubdirect (Set.univ : Set (A × Unit)) :=
    (isSubdirect_iff _).mpr ⟨fun a => ⟨(), Set.mem_univ _⟩,
      fun b => ⟨Classical.choice ‹Nonempty A›, Set.mem_univ _⟩⟩
  have hrows : fullRows (Set.univ : Set (A × Unit)) = Set.univ :=
    Set.eq_univ_of_forall (fun _ _ => Set.mem_univ _)
  rw [← hrows]
  exact isCenter_of_witness hM hw hL hBA hR hsub

theorem isCenter_preimage : Restrictions.ChangeOfDomainSpec.centerPreimage := by
  intro S A B _ _ M N w f C hM hw hC honto
  obtain ⟨_, _, D, hfin, hne, L, R, hLw, hL, hR, hsub, hrows⟩ := hC
  let : Finite D := hfin
  let : Nonempty D := hne
  let P : Set (A × D) := {z | (f z.1, z.2) ∈ R}
  have hP : IsCompatibleRelation M L P := by
    intro σ a ha
    change (f (M.op σ (fun i => (a i).1)), L.op σ (fun i => (a i).2)) ∈ R
    rw [f.map_op]
    exact hR σ (fun i => (f (a i).1, (a i).2)) ha
  obtain ⟨hleft, hright⟩ := (isSubdirect_iff R).mp hsub
  have hPs : IsSubdirect P := by
    refine (isSubdirect_iff P).mpr ⟨fun a => hleft (f a), ?_⟩
    intro d
    rcases honto with hneC | hs
    · obtain ⟨a, ha⟩ := hneC
      change f a ∈ C at ha
      rw [hrows] at ha
      exact ⟨a, ha d⟩
    · obtain ⟨b, hb⟩ := hright d
      obtain ⟨a, rfl⟩ := hs b
      exact ⟨a, hb⟩
  rw [hrows]
  change IsCenter M w (fullRows P)
  exact isCenter_of_witness hM hw hLw hL hP hPs

theorem isCenter_restrict : Restrictions.ChangeOfDomainSpec.centerRestriction := by
  intro S A _ M w D C hD hC hne
  obtain ⟨a, haD, haC⟩ := hne
  refine isCenter_preimage hD.inclusion ?_ ?_ hC (Or.inl ⟨⟨a, haD⟩, haC⟩)
  · intro σ a
    exact Subtype.ext (hC.1 σ a)
  · exact specialWNU_of_injective hD.inclusion Subtype.val_injective hC.2.1

theorem binaryAbsorption_image : Restrictions.ChangeOfDomainSpec.binaryImage := by
  classical
  intro S A B M N f U t hf hU hne ht
  refine ⟨f.isSubuniverse_image hU, hne.image f, ht.1, ?_⟩
  intro i b hb
  have hLift (k : Fin 2) : ∃ a, f a = b k ∧ (k ≠ i → a ∈ U) := by
    by_cases hk : k = i
    · obtain ⟨a, ha⟩ := hf (b k)
      exact ⟨a, ha, fun h => (h hk).elim⟩
    · obtain ⟨a, ha, he⟩ := hb k hk
      exact ⟨a, he, fun _ => ha⟩
  choose a he ha using hLift
  refine ⟨t.eval M a, ht.2 i a ha, ?_⟩
  rw [f.map_eval]
  exact congrArg (fun x => t.eval N x) (funext he)

/-- Transfer simultaneous restrictions along a family of observation maps from a
common assignment algebra, keeping the whole original output as ambient. -/
private theorem homRestrictions
    {J : Type v} [Finite J] {X Y : Type u} {D : J → Type u}
    [Finite Y] [∀ j, Finite (D j)] {n : Nat}
    {M : Algebra (oneOperationSignature n) X}
    {N : Algebra (oneOperationSignature n) Y}
    {L : ∀ j, Algebra (oneOperationSignature n) (D j)}
    (p : Hom M N) (q : ∀ j, Hom M (L j)) (hp : Function.Surjective p)
    (hN : IsSpecialWNU (N.op ())) (hL : ∀ j, IsSpecialWNU ((L j).op ()))
    (K : Set J) (U : ∀ j, Set (D j)) :
    let P : Set Y := {y | ∃ x, p x = y ∧ ∀ j ∈ K, q j x ∈ U j}
    P.Nonempty →
      (∀ t : Term (oneOperationSignature n) (Fin 2),
        (∀ j ∈ K, IsSubuniverse (L j) (U j)) →
        (∀ j ∈ K, AbsorbsWith (L j) (U j) t) →
        IsSubuniverse N P ∧ P.Nonempty ∧ AbsorbsWith N P t) ∧
      ((∀ j ∈ K, IsCenter (L j) () (U j)) → IsCenter N () P) := by
  classical
  let A : Option J → Type u
    | none => Y
    | some j => D j
  let B : (i : Option J) → Algebra (oneOperationSignature n) (A i)
    | none => N
    | some j => L j
  let : ∀ i, Finite (A i) := fun i => by cases i <;> exact inferInstance
  let w (i : Option J) : (Fin n → A i) → A i := (B i).op ()
  let maps : ∀ i, Hom M (B i)
    | none => p
    | some j => q j
  let K' : Set (Option J) := Option.some '' K
  let U' : ∀ i, Set (A i)
    | none => Set.univ
    | some j => U j
  let R : Set (∀ i, A i) := Set.range (Hom.piLift maps)
  have hR : IsSubuniverse (Algebra.pi (fun i => oneOperationAlgebra (w i))) R := by
    exact (Hom.piLift maps).isSubuniverse_range
  have hw (i : Option J) : IsSpecialWNU (w i) := by
    cases i with
    | none => exact hN
    | some j => exact hL j
  have honto (y : A none) : ∃ r ∈ R, r none = y := by
    obtain ⟨x, hx⟩ := hp y
    exact ⟨Hom.piLift maps x, ⟨x, rfl⟩, hx⟩
  have hmem (x : X) : Hom.piLift maps x ∈ K'.pi U' ↔ ∀ j ∈ K, q j x ∈ U j := by
    constructor
    · intro hx j hj
      exact hx (some j) ⟨j, hj, rfl⟩
    · rintro hx i ⟨j, hj, rfl⟩
      exact hx j hj
  let P : Set Y := {y | ∃ x, p x = y ∧ ∀ j ∈ K, q j x ∈ U j}
  have heq : (fun r : ∀ i, A i => r none) '' (R ∩ K'.pi U') = P := by
    ext y
    constructor
    · rintro ⟨r, ⟨⟨x, rfl⟩, hr⟩, hy⟩
      exact ⟨x, hy, (hmem x).mp hr⟩
    · rintro ⟨x, hx, hu⟩
      exact ⟨Hom.piLift maps x, ⟨⟨x, rfl⟩, (hmem x).mpr hu⟩, hx⟩
  change P.Nonempty → _
  intro hne
  have hne' : (R ∩ K'.pi U').Nonempty := by
    obtain ⟨y, hy⟩ := hne
    rw [← heq] at hy
    obtain ⟨r, hr, _⟩ := hy
    exact ⟨r, hr⟩
  constructor
  · intro t hU ht
    have hU' : ∀ i ∈ K', IsSubuniverse (oneOperationAlgebra (w i)) (U' i) := by
      rintro i ⟨j, hj, rfl⟩
      exact hU j hj
    have ht' : ∀ i ∈ K', AbsorbsWith (oneOperationAlgebra (w i)) (U' i) t := by
      rintro i ⟨j, hj, rfl⟩
      exact ht j hj
    have h := restrictedProjection_absorbsWith w R K' U' none t
      (fun i => (hw i).1.2.1) hR honto hne' hU' ht'
    dsimp only at h
    rw [heq] at h
    exact h
  · intro hU
    have hU' : ∀ i ∈ K', IsOneOperationCenter (w i) (U' i) := by
      rintro i ⟨j, hj, rfl⟩
      change IsCenter (oneOperationAlgebra (w (some j))) () _
      exact hU j hj
    have h := restrictedProjection_isCenter w R K' U' none hw hR honto hne' hU'
    change IsCenter (oneOperationAlgebra (w none)) ()
      ((fun r : ∀ i, A i => r none) '' (R ∩ K'.pi U')) at h
    rw [heq] at h
    exact h

private theorem center_image_same_universe
    {A B : Type u} [Finite A] [Finite B] {n : Nat}
    {w : (Fin n → A) → A} {v : (Fin n → B) → B}
    (f : Hom (oneOperationAlgebra w) (oneOperationAlgebra v)) {C : Set A}
    (hf : Function.Surjective f) (hv : IsSpecialWNU v)
    (hC : IsOneOperationCenter w C) (hne : C.Nonempty) :
    IsOneOperationCenter v (f '' C) := by
  let q (_ : Unit) := Hom.id (oneOperationAlgebra w)
  let U (_ : Unit) := C
  have heq : {y | ∃ x, f x = y ∧ ∀ j ∈ (Set.univ : Set Unit), q j x ∈ U j} =
      f '' C := by
    ext y
    constructor
    · rintro ⟨x, rfl, hx⟩
      exact ⟨x, hx () (Set.mem_univ ()), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, rfl, fun _ _ => hx⟩
  have h := homRestrictions f q hf hv (fun _ => hC.2.1) Set.univ U
  dsimp only at h
  rw [heq] at h
  exact (h (hne.image f)).2 (fun _ _ => hC)

theorem isOneOperationCenter_image : Restrictions.ChangeOfDomainSpec.centerImage.{u, v} := by
  intro A B _ _ n w vOp f C hf hv hC hne
  change Hom (oneOperationAlgebra w) (oneOperationAlgebra vOp) at f
  change IsOneOperationCenter vOp (f '' C)
  change CentersSpec.center (oneOperationAlgebra w) () C at hC
  -- BR02 uses a common carrier universe. Present the finite source there.
  obtain ⟨k, ⟨enumerate⟩⟩ := Finite.exists_equiv_fin A
  let D := ULift.{v} (Fin k)
  let e : D ≃ A := Equiv.ulift.trans enumerate.symm
  let z (a : Fin n → D) := e.symm (w (e ∘ a))
  let g : Hom (oneOperationAlgebra z) (oneOperationAlgebra w) :=
    ⟨e, fun _ a => e.apply_symm_apply (w (e ∘ a))⟩
  have hz : IsSpecialWNU z := specialWNU_of_injective (w := ()) g e.injective hC.2.1
  have hpre : CentersSpec.center (oneOperationAlgebra z) () (g ⁻¹' C) :=
    @isCenter_preimage (oneOperationSignature n) D A _ _
      (oneOperationAlgebra z) (oneOperationAlgebra w) () g C
      (fun _ => hz.1.2.1.2) hz hC (Or.inr e.surjective)
  have hC' : IsOneOperationCenter z (g ⁻¹' C) := hpre
  have hne' := g.preimage_nonempty e.surjective hne
  have h := center_image_same_universe (f.comp g) (hf.comp e.surjective) hv hC' hne'
  have heq : (f.comp g) '' (g ⁻¹' C) = f '' C := by
    ext b
    constructor
    · rintro ⟨d, hd, rfl⟩
      exact ⟨g d, hd, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨d, hd⟩ := e.surjective a
      refine ⟨d, ?_, congrArg f hd⟩
      change e d ∈ C
      rwa [hd]
  rwa [heq] at h

theorem ppSolutions_restricted_subset :
    Restrictions.ChangeOfDomainSpec.ppRestrictedSolutionsSubset := by
  intro V J F A arity scope output tables K U y
  rintro ⟨x, hx, he⟩
  exact ⟨x, fun j => (hx j).choose, he⟩

theorem ppSolutions_isSubuniverse : Restrictions.ChangeOfDomainSpec.ppSolutionsClosed := by
  classical
  intro S V J F A arity M scope output tables hR σ a ha
  change ∀ k, ∃ x : ∀ i, A i,
    (∀ j, (fun l => x (scope j l)) ∈ tables j) ∧ (fun i => x (output i)) = a k at ha
  choose x hx hproj using ha
  refine ⟨(Algebra.pi M).op σ x, ?_, ?_⟩
  · intro j
    exact hR j σ (fun k l => x k (scope j l)) (fun k => hx k j)
  · funext i
    exact congrArg ((M (output i)).op σ) (funext fun k => congrFun (hproj k) i)

open private isSpecialWNU_pi from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Restrictions.Projections

private theorem ppRestrictions
    {V J F : Type u} [Finite V] [Finite J] [Finite F]
    {A : V → Type u} [∀ i, Finite (A i)] {n : Nat} {arity : J → Nat}
    (w : ∀ i, (Fin n → A i) → A i) (scope : ∀ j, Fin (arity j) → V) (output : F → V)
    (tables : ∀ j, Set (∀ k, A (scope j k))) (K : Set J) (U : ∀ j, Set (tables j))
    (hR : ∀ j, IsSubuniverse (Algebra.pi fun k => oneOperationAlgebra (w (scope j k))) (tables j))
    (hP : IsSubuniverse (Algebra.pi fun i => oneOperationAlgebra (w (output i)))
      (ppSolutions scope output tables))
    (hn : 2 ≤ n) (hw : ∀ i, IsSpecialWNU (w i)) :
    let Q : Set (ppSolutions scope output tables) :=
      Subtype.val ⁻¹' ppSolutions scope output (restrictedTables tables K U)
    Q.Nonempty →
      (∀ t : Term (oneOperationSignature n) (Fin 2),
        (∀ j ∈ K, IsSubuniverse (hR j).algebra (U j)) →
        (∀ j ∈ K, AbsorbsWith (hR j).algebra (U j) t) →
        IsSubuniverse hP.algebra Q ∧ Q.Nonempty ∧ AbsorbsWith hP.algebra Q t) ∧
      ((∀ j ∈ K, IsCenter (hR j).algebra () (U j)) → IsCenter hP.algebra () Q) := by
  let M (i : V) := oneOperationAlgebra (w i)
  let X : Set (∀ i, A i) := {x | ∀ j, (fun k => x (scope j k)) ∈ tables j}
  have hX : IsSubuniverse (Algebra.pi M) X := by
    intro σ a ha j
    exact hR j σ (fun k l => a k (scope j l)) (fun k => ha k j)
  let p : Hom hX.algebra hP.algebra :=
    ⟨fun x => ⟨fun i => x.val (output i), ⟨x.val, x.property, rfl⟩⟩, fun _ _ => rfl⟩
  let q (j : J) : Hom hX.algebra (hR j).algebra :=
    ⟨fun x => ⟨fun k => x.val (scope j k), x.property j⟩, fun _ _ => rfl⟩
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨x, hx, he⟩ := y.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  have hWOut : IsSpecialWNU (hP.algebra.op ()) :=
    specialWNU_of_injective hP.inclusion Subtype.val_injective
      (isSpecialWNU_pi (fun i => w (output i)) hn (fun i => hw (output i)))
  have hWTable (j : J) : IsSpecialWNU ((hR j).algebra.op ()) :=
    specialWNU_of_injective (hR j).inclusion Subtype.val_injective
      (isSpecialWNU_pi (fun k => w (scope j k)) hn (fun k => hw (scope j k)))
  let Q : Set (ppSolutions scope output tables) :=
    Subtype.val ⁻¹' ppSolutions scope output (restrictedTables tables K U)
  have heq : {y | ∃ x, p x = y ∧ ∀ j ∈ K, q j x ∈ U j} = Q := by
    ext y
    constructor
    · rintro ⟨x, he, hx⟩
      refine ⟨x.val, fun j => ⟨x.property j, hx j⟩, ?_⟩
      exact congrArg Subtype.val he
    · rintro ⟨x, hx, he⟩
      let a : X := ⟨x, fun j => (hx j).choose⟩
      exact ⟨a, Subtype.ext he, fun j => (hx j).choose_spec⟩
  have h := homRestrictions p q hp hWOut hWTable K U
  dsimp only at h
  rw [heq] at h
  exact h

theorem ppSolutions_binaryReplacement :
    Restrictions.ChangeOfDomainSpec.ppBinaryReplacement := by
  intro V J F _ _ _ A _ n arity w scope output tables K U t hR hP hn hw hU ht
  dsimp only
  intro hne
  exact (ppRestrictions w scope output tables K U hR hP hn hw hne).1 t hU ht

theorem ppSolutions_centerReplacement :
    Restrictions.ChangeOfDomainSpec.ppCenterReplacement := by
  intro V J F _ _ _ A _ n arity w scope output tables K U hR hP hn hw hU
  dsimp only
  intro hne
  exact (ppRestrictions w scope output tables K U hR hP hn hw hne).2 hU

theorem noProperBinaryAbsorber_and_noProperCenter_pi :
    Restrictions.ChangeOfDomainSpec.productFree := by
  classical
  intro S I _ A _ _ M w hM hw hfree
  refine ⟨noProperBinaryAbsorberPi M w hM hw (fun i => (hfree i).1), ?_⟩
  intro C hC hne
  obtain ⟨a₀, ha₀⟩ := hne
  -- A coordinate line through a point of C has a nonempty central preimage.
  have update_mem (a : ∀ i, A i) (ha : a ∈ C) (i : I) (b : A i) :
      Function.update a i b ∈ C := by
    let f : Hom (M i) (Algebra.pi M) :=
      ⟨Function.update a i, by
        intro σ x
        funext j
        by_cases hj : j = i
        · subst j
          simp only [Algebra.pi, Function.update_self]
        · simp only [Algebra.pi, Function.update_of_ne hj]
          exact (hM j σ (a j)).symm⟩
    have hne : (f ⁻¹' C).Nonempty := by
      refine ⟨a i, ?_⟩
      change Function.update a i (a i) ∈ C
      simpa only [Function.update_eq_self] using ha
    have hpre := isCenter_preimage f (hM i) (hw i) hC (Or.inl hne)
    have hall := (hfree i).2 _ hpre hne
    have hb : b ∈ f ⁻¹' C := by rw [hall]; exact Set.mem_univ _
    exact hb
  let _ := Fintype.ofFinite I
  apply Set.eq_univ_of_forall
  intro b
  have mem_on (J : Finset I) : (fun i => if i ∈ J then b i else a₀ i) ∈ C := by
    induction J using Finset.induction_on with
    | empty => simpa using ha₀
    | insert i J _ ih =>
      have h := update_mem _ ih i (b i)
      have he : (fun j => if j ∈ insert i J then b j else a₀ j) =
          Function.update (fun j => if j ∈ J then b j else a₀ j) i (b i) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp
        · simp [Finset.mem_insert, hj]
      rwa [he]
  simpa using mem_on Finset.univ

theorem binaryAbsorber_inter_center_nonempty :
    Restrictions.ChangeOfDomainSpec.centerMeetsBinaryAbsorber.{s, u} :=
  IsBinaryAbsorber.inter_nonempty_of_isCenter

end TopicsUA.CSP
