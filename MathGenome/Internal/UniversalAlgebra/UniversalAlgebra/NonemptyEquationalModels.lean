import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.NonemptyEquationalModels
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EquationalSetAlgebra
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Preservation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Renaming
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EquationalFreeModelUniverses
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismKernel
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.Operators
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.IdentityModelOperators

universe s u x i w f t y k

namespace UniversalAlgebra

open CategoryTheory

/-- The full subcategory of contextual models with nonempty carrier. -/
abbrev NonemptyEquationalModel (S : Signature.{s}) (E : Set (ContextualIdentity S)) :=
  {A : EquationalSetAlgebra.{s, u} S E // Nonempty A.Carrier}

namespace NonemptyEquationalModel

variable {S : Signature.{s}} {E : Set (ContextualIdentity S)}

abbrev toModel (A : NonemptyEquationalModel.{s, u} S E) : EquationalSetAlgebra.{s, u} S E :=
  A.val

abbrev Carrier (A : NonemptyEquationalModel.{s, u} S E) : Type u := A.toModel.Carrier

instance : CoeSort (NonemptyEquationalModel.{s, u} S E) (Type u) where
  coe := Carrier

abbrev algebra (A : NonemptyEquationalModel.{s, u} S E) : Algebra S A.Carrier :=
  A.toModel.algebra

instance (A : NonemptyEquationalModel.{s, u} S E) : Nonempty A.Carrier := A.property

theorem satisfies (A : NonemptyEquationalModel.{s, u} S E) : A.algebra.SatisfiesIdentities E :=
  A.toModel.satisfies

/-- Bundle a nonempty interpretation of the equations. -/
def ofAlgebra {A : Type u} (M : Algebra S A) (hA : Nonempty A) (hM : M.SatisfiesIdentities E) :
    NonemptyEquationalModel.{s, u} S E :=
  ⟨EquationalSetAlgebra.ofAlgebra M hM, hA⟩

instance category (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    Category.{u} (NonemptyEquationalModel.{s, u} S E) where
  Hom A B := Hom A.algebra B.algebra
  id A := Hom.id A.algebra
  comp f g := Hom.comp g f
  id_comp _ := Hom.ext fun _ => rfl
  comp_id _ := Hom.ext fun _ => rfl
  assoc _ _ _ := Hom.ext fun _ => rfl

instance concreteCategory (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    ConcreteCategory (NonemptyEquationalModel.{s, u} S E) (fun A B => Hom A.algebra B.algebra)
      (CC := Carrier) where
  hom f := f
  ofHom f := f
  hom_ofHom _ := rfl
  ofHom_hom _ := rfl
  id_apply _ := rfl
  comp_apply _ _ _ := rfl

/-- The inclusion among all contextual models keeps every homomorphism. -/
def inclusion (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    NonemptyEquationalModel.{s, u} S E ⥤ EquationalSetAlgebra.{s, u} S E where
  obj := toModel
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance inclusion_full (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    (inclusion.{s, u} S E).Full where
  map_surjective f := ⟨f, rfl⟩

instance inclusion_faithful (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    (inclusion.{s, u} S E).Faithful where
  map_injective h := h

/-- The carrier functor is the restriction of the all-carrier model functor. -/
def forget (S : Signature.{s}) (E : Set (ContextualIdentity S)) :
    NonemptyEquationalModel.{s, u} S E ⥤ Type u :=
  inclusion S E ⋙ EquationalSetAlgebra.forget S E

/-- The underlying nonempty algebra, with the model condition suppressed. -/
abbrev toNonemptyAlg (A : NonemptyEquationalModel.{s, u} S E) : NonemptyAlg.{s, u} S :=
  ⟨A.toModel.toAlg, A.property⟩

/-- The objects are exactly the members of the class of models. -/
def equivMod (E : Set (ContextualIdentity S)) :
    NonemptyEquationalModel.{s, u} S E ≃ {A : NonemptyAlg.{s, u} S // A ∈ Varieties.Mod E} where
  toFun A := ⟨A.toNonemptyAlg, A.satisfies⟩
  invFun A := ⟨⟨A.val.val, A.property⟩, A.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Enumerate the actual variables of the named identities in finite contexts. -/
def contextualTheory {I : Type i} {X : I → Type x} (p q : ∀ j, Term S (X j)) :
    Set (ContextualIdentity S) :=
  {eq | ∃ (j : I) (n : ℕ) (e : (p j).identitySupport (q j) ≃ Fin n),
    eq = ⟨n, ((p j).renameOn _ Set.subset_union_left e,
              (q j).renameOn _ Set.subset_union_right e)⟩}

theorem satisfies_contextualTheory_iff {I : Type i} {X : I → Type x}
    (p q : ∀ j, Term S (X j)) {A : Type u} [Nonempty A] (M : Algebra S A) :
    M.SatisfiesIdentities (contextualTheory p q) ↔ ∀ j, M.SatisfiesIdentity (p j) (q j) := by
  constructor
  · intro h j
    obtain ⟨n, e, he⟩ := exists_contextualIdentity_iff (p j) (q j)
    exact (he M).mp (h _ ⟨j, n, e, rfl⟩)
  · intro h eq he
    obtain ⟨j, n, e, rfl⟩ := he
    exact (M.satisfiesIdentity_renameOn_iff (p j) (q j) _
      Set.subset_union_left Set.subset_union_right e e.injective).mpr (h j)

/-- Coding a native nonempty algebra preserves and reflects membership in Mod(E). -/
theorem setModel_iff (E : Set (ContextualIdentity S)) {A : Type u} [Small.{w} A]
    (M : Algebra S A) (hA : Nonempty A) :
    SetAlgClass.Mod.{s, w} E (SetAlg.ofAlgebra M hA) ↔ M.SatisfiesIdentities E := by
  constructor
  · intro h eq he
    exact (Algebra.satisfiesIdentity_iff_of_iso (SetAlg.ofAlgebraIso M hA)).mpr (h eq he)
  · intro h eq he
    exact (Algebra.satisfiesIdentity_iff_of_iso (SetAlg.ofAlgebraIso M hA)).mp (h eq he)

/-- Read an original set-coded model as an object using its represented carrier. -/
def fromSetModel (B : SetAlg.{s, w} S) (hB : SetAlgClass.Mod E B) :
    NonemptyEquationalModel.{s, w} S E :=
  ofAlgebra B.algebra B.nonempty hB

/-- The coordinatewise interpretation is a model for every index type. -/
theorem pi_satisfies {I : Type w} (A : I → NonemptyEquationalModel.{s, u} S E) :
    (Algebra.pi (fun j => (A j).algebra)).SatisfiesIdentities E := by
  intro e he
  exact Algebra.satisfiesIdentity_pi _ (fun j => (A j).satisfies e he)

/-- The original model class is closed under I, H, S and all set-indexed products. -/
theorem mod_isVariety (E : Set (ContextualIdentity S)) :
    SetAlgClass.IsVariety (SetAlgClass.Mod.{s, w} E) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro A ⟨B, hB, ⟨e⟩⟩ eq he
    exact (Algebra.satisfiesIdentity_iff_of_iso e).mp (hB eq he)
  · rintro A ⟨B, hB, g, hg⟩ eq he
    exact Algebra.satisfiesIdentity_of_surjective g hg (hB eq he)
  · rintro A ⟨B, hB, ⟨g⟩⟩ eq he
    exact Algebra.satisfiesIdentity_of_embedding g (hB eq he)
  · rintro A ⟨I, B, hB, ⟨e⟩⟩ eq he
    exact (Algebra.satisfiesIdentity_iff_of_iso e).mp
      (Algebra.satisfiesIdentity_pi _ (fun j => hB j eq he))

theorem quotient_satisfies (A : NonemptyEquationalModel.{s, u} S E)
    (θ : Congruence A.algebra) : θ.quotientAlgebra.SatisfiesIdentities E := by
  intro e he
  exact Algebra.satisfiesIdentity_of_surjective θ.quotientMap θ.quotientMap_surjective
    (A.satisfies e he)

/-- The congruence quotient lies in the same category of nonempty models. -/
def quotient (A : NonemptyEquationalModel.{s, u} S E) (θ : Congruence A.algebra) :
    NonemptyEquationalModel.{s, u} S E :=
  ofAlgebra θ.quotientAlgebra (θ.quotient_nonempty A.property) (quotient_satisfies A θ)

/-- A free nonempty model on the specified names, with its marking. -/
abbrev Free (S : Signature.{s}) (E : Set (ContextualIdentity S)) (X : Type x) :=
  NonemptyEquationalModelSpec.FreeData.{s, x, f} S E X

theorem Free.existsUnique_extension {X : Type x} (F : Free.{s, x, f} S E X)
    (A : NonemptyEquationalModel.{s, t} S E) (v : X → A.Carrier) :
    ∃! h : Hom F.model.val.val.algebra A.algebra, ∀ j, h (F.generator j) = v j :=
  IsNonemptyFree.isFreeAt F.isFree A.Carrier A.algebra A.satisfies v

theorem relativeFree_spec (E : Set (ContextualIdentity S)) (X : Type x)
    (hX : Nonempty (Term S X)) :
    IsNonemptyFree E (contextualFreeAlgebra S E X) (contextualFreeGenerator S E X) :=
  ⟨(contextualFree_nonempty_iff S E X).2 hX, contextualFree_satisfies S E X,
    fun _ _ N hN v => existsUnique_contextualFreeHom N hN v⟩

/-- The contextual term quotient with its canonical variable marking. -/
def relativeFree (E : Set (ContextualIdentity S)) (X : Type x) (hX : Nonempty (Term S X)) :
    Free.{s, x, max s x} S E X :=
  let h := relativeFree_spec E X hX
  ⟨ofAlgebra (contextualFreeAlgebra S E X) h.1 h.2.1, contextualFreeGenerator S E X, h⟩

/-- Every nonempty type of names has a canonical free model. -/
def relativeFreeOn (E : Set (ContextualIdentity S)) (X : Type x) [Nonempty X] :
    Free.{s, x, max s x} S E X :=
  relativeFree E X (Term.nonempty_iff.mpr (Or.inl inferInstance))

theorem relativeExtension_existsUnique {X : Type x} (_hX : Nonempty (Term S X))
    (A : NonemptyEquationalModel.{s, t} S E) (v : X → A.Carrier) :
    ∃! h : Hom (contextualFreeAlgebra S E X) A.algebra,
      (∀ j, h (contextualFreeGenerator S E X j) = v j) ∧
      ∀ p : Term S X, h (contextualFreeMk S E X p) = p.eval A.algebra v := by
  obtain ⟨h, hv, hu⟩ := existsUnique_contextualFreeHom A.algebra A.satisfies v
  exact ⟨h, ⟨hv, contextualFreeHom_mk v h hv⟩, fun g hg => hu g hg.1⟩

theorem relativeExtension_surjective {X : Type x} (_hX : Nonempty (Term S X))
    (A : NonemptyEquationalModel.{s, t} S E) (v : X → A.Carrier)
    (h : Hom (contextualFreeAlgebra S E X) A.algebra)
    (hh : ∀ j, h (contextualFreeGenerator S E X j) = v j)
    (hv : generatedSubuniverse A.algebra (Set.range v) = Set.univ) :
    Function.Surjective h := by
  have hle := generatedSubuniverse_least h.isSubuniverse_range
    (U := Set.range v) (by
      rintro _ ⟨j, rfl⟩
      exact ⟨contextualFreeGenerator S E X j, hh j⟩)
  rw [hv] at hle
  exact fun a => hle (Set.mem_univ a)

/-- Relations are pairs in the free model. -/
def presentationCongruence {X : Type x} (F : Free.{s, x, f} S E X)
    (R : Set (F.model.val.val.Carrier × F.model.val.val.Carrier)) : Congruence F.model.val.val.algebra :=
  Congruence.generated F.model.val.val.algebra (fun a b => (a, b) ∈ R)

/-- The quotient is identified with the target by an isomorphism respecting the marking. -/
def Presents {X : Type x} (F : Free.{s, x, f} S E X)
    (R : Set (F.model.val.val.Carrier × F.model.val.val.Carrier))
    (A : NonemptyEquationalModel.{s, u} S E) (v : X → A.Carrier) : Prop :=
  ∃ e : AlgIso (presentationCongruence F R).quotientAlgebra A.algebra,
    ∀ j, e ((presentationCongruence F R).quotientMap (F.generator j)) = v j

/-- Finite names can be enumerated by Fin n and the free witness chosen at the
signature level. The names can be empty if a nonempty free model exists. -/
def HasFinitePresentation (A : NonemptyEquationalModel.{s, u} S E) : Prop :=
  ∃ (n : ℕ) (F : Free.{s, 0, s} S E (Fin n))
    (R : Set (F.model.val.val.Carrier × F.model.val.val.Carrier)),
    R.Finite ∧ ∃ v, Presents F R A v

private def composeIso {A : Type f} {B : Type t} {C : Type u}
    {M : Algebra S A} {N : Algebra S B} {P : Algebra S C}
    (j : AlgIso M N) (l : AlgIso N P) : AlgIso M P where
  toEquiv := j.toEquiv.trans l.toEquiv
  map_op' σ a := by
    change l (j (M.op σ a)) = P.op σ (fun i => l (j (a i)))
    rw [j.map_op', l.map_op']

/-- Transport a presentation along an isomorphism of marked free models. -/
theorem presents_transport {X : Type x} {Y : Type y}
    (F : Free.{s, x, f} S E X) (G : Free.{s, y, t} S E Y)
    (e : X ≃ Y) (j : AlgIso F.model.val.val.algebra G.model.val.val.algebra)
    (hj : ∀ z, j (F.generator z) = G.generator (e z))
    (R : Set (F.model.val.val.Carrier × F.model.val.val.Carrier))
    (A : NonemptyEquationalModel.{s, u} S E) (v : X → A.Carrier) :
    Presents F R A v → Presents G ((fun p => (j p.1, j p.2)) '' R) A (v ∘ e.symm) := by
  rintro ⟨p, hp⟩
  let R' := (fun a : F.model.val.val.Carrier × F.model.val.val.Carrier => (j a.1, j a.2)) '' R
  let θ := presentationCongruence F R
  let φ := presentationCongruence G R'
  let h := θ.quotientMap.comp j.symm.toHom
  let k := φ.quotientMap.comp j.toHom
  have hle : φ ≤ h.ker := by
    apply (Congruence.generated_le_iff _ _ _).2
    rintro _ _ ⟨⟨a, b⟩, hab, hpair⟩
    rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
    change θ.quotientMap (j.toEquiv.symm (j a)) = θ.quotientMap (j.toEquiv.symm (j b))
    rw [j.toEquiv.symm_apply_apply, j.toEquiv.symm_apply_apply]
    exact (θ.quotientMap_eq_iff a b).2 (Congruence.rel_le_generated _ _ hab)
  have kle : θ ≤ k.ker := by
    apply (Congruence.generated_le_iff _ _ _).2
    intro a b hab
    change φ.quotientMap (j a) = φ.quotientMap (j b)
    exact (φ.quotientMap_eq_iff (j a) (j b)).2
      (Congruence.rel_le_generated _ _ (show (j a, j b) ∈ R' from ⟨(a, b), hab, rfl⟩))
  have hker : h.ker = φ := by
    apply Congruence.ext
    intro a b
    refine ⟨fun hab => ?_, fun hab => hle hab⟩
    have hθ := (θ.quotientMap_eq_iff (j.symm a) (j.symm b)).1 hab
    have heq : φ.quotientMap (j (j.toEquiv.symm a)) =
        φ.quotientMap (j (j.toEquiv.symm b)) := kle hθ
    rw [j.toEquiv.apply_symm_apply, j.toEquiv.apply_symm_apply] at heq
    exact (φ.quotientMap_eq_iff a b).1 heq
  have hs : Function.Surjective h := θ.quotientMap_surjective.comp j.toEquiv.symm.surjective
  have hex : ∃ l : AlgIso φ.quotientAlgebra θ.quotientAlgebra,
      ∀ b, l (φ.quotientMap b) = h b := by
    rw [← hker]
    exact ⟨h.quotientKerIsoOfSurjective hs, h.quotientKerIsoOfSurjective_apply hs⟩
  obtain ⟨l, hl⟩ := hex
  refine ⟨composeIso l p, fun z => ?_⟩
  have hmark : j (F.generator (e.symm z)) = G.generator z := by
    rw [hj, e.apply_symm_apply]
  change p (l (φ.quotientMap (G.generator z))) = v (e.symm z)
  rw [← hmark, hl]
  change p (θ.quotientMap (j.toEquiv.symm (j (F.generator (e.symm z))))) = v (e.symm z)
  rw [j.toEquiv.symm_apply_apply]
  exact hp (e.symm z)

private theorem free_hom_eq {X : Type x} (F : Free.{s, x, f} S E X)
    (A : NonemptyEquationalModel.{s, t} S E) (h g : Hom F.model.val.val.algebra A.algebra)
    (he : ∀ z, h (F.generator z) = g (F.generator z)) : h = g := by
  obtain ⟨k, _, hk⟩ := F.existsUnique_extension A (g ∘ F.generator)
  exact (hk h he).trans (hk g (fun _ => rfl)).symm

private theorem exists_marked_free_iso {X : Type x} {Y : Type y}
    (F : Free.{s, x, f} S E X) (G : Free.{s, y, t} S E Y) (e : X ≃ Y) :
    ∃ j : AlgIso F.model.val.val.algebra G.model.val.val.algebra,
      ∀ z, j (F.generator z) = G.generator (e z) := by
  obtain ⟨h, hh, _⟩ := F.existsUnique_extension G.model (G.generator ∘ e)
  obtain ⟨g, hg, _⟩ := G.existsUnique_extension F.model (F.generator ∘ e.symm)
  have h₁ : g.comp h = Hom.id F.model.val.val.algebra := free_hom_eq F F.model _ _ (fun z => by
    rw [Hom.comp_apply, hh, Function.comp_apply, hg, Function.comp_apply,
      e.symm_apply_apply, Hom.id_apply])
  have h₂ : h.comp g = Hom.id G.model.val.val.algebra := free_hom_eq G G.model _ _ (fun z => by
    rw [Hom.comp_apply, hg, Function.comp_apply, hh, Function.comp_apply,
      e.apply_symm_apply, Hom.id_apply])
  exact ⟨⟨⟨h, g, DFunLike.congr_fun h₁, DFunLike.congr_fun h₂⟩, h.map_op'⟩, hh⟩

private def Free.transport {X : Type x} {Y : Type y}
    (F : Free.{s, x, f} S E X) (B : NonemptyEquationalModel.{s, t} S E)
    (e : X ≃ Y) (j : AlgIso F.model.val.val.algebra B.algebra) : Free.{s, y, t} S E Y where
  model := B
  generator z := j (F.generator (e.symm z))
  isFree := by
    refine ⟨B.property, B.satisfies, ?_⟩
    intro C hC M hM v
    let D := ofAlgebra M hC hM
    obtain ⟨h, hh, hu⟩ := F.existsUnique_extension D (v ∘ e)
    refine ⟨h.comp j.symm.toHom, fun z => ?_, fun g hg => ?_⟩
    · change h (j.toEquiv.symm (j (F.generator (e.symm z)))) = v z
      rw [j.toEquiv.symm_apply_apply, hh]
      exact congrArg v (e.apply_symm_apply z)
    · have hgh : g.comp j.toHom = h := hu _ (fun z => by
        have hz := hg (e z)
        change g (j (F.generator (e.symm (e z)))) = v (e z) at hz
        rw [e.symm_apply_apply] at hz
        exact hz)
      apply Hom.ext
      intro b
      have heq := DFunLike.congr_fun hgh (j.toEquiv.symm b)
      change g (j (j.toEquiv.symm b)) = h (j.toEquiv.symm b) at heq
      rw [j.toEquiv.apply_symm_apply] at heq
      exact heq

open private transportAlgebra transportIso from MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.EquationalFreeModelUniverses

private theorem exists_small_empty_free {X : Type x} [IsEmpty X]
    (F : Free.{s, x, f} S E X) : Nonempty (Free.{s, 0, s} S E (Fin 0)) := by
  let P := relativeFreeOn E (Fin 1)
  obtain ⟨r, _, _⟩ := P.existsUnique_extension F.model (fun _ => F.model.property.some)
  obtain ⟨j, _, _⟩ := F.existsUnique_extension P.model isEmptyElim
  have hj : r.comp j = Hom.id F.model.val.val.algebra :=
    free_hom_eq F F.model _ _ (fun z => isEmptyElim z)
  have hji : Function.Injective j :=
    (show Function.LeftInverse r j from DFunLike.congr_fun hj).injective
  let _ : Small.{s} F.model.val.val.Carrier := small_of_injective hji
  let e := equivShrink F.model.val.val.Carrier
  let iso := transportIso F.model.val.val.algebra e
  let B := ofAlgebra (transportAlgebra F.model.val.val.algebra e) (F.model.property.map e)
    (fun eq he => (Algebra.satisfiesIdentity_iff_of_iso iso).mp (satisfies F.model eq he))
  exact ⟨F.transport B (Equiv.equivOfIsEmpty X (Fin 0)) iso⟩

/-- An arbitrary finite marked presentation has a signature-sized free witness. -/
theorem hasFinitePresentation_of_source {X : Type x} (F : Free.{s, x, f} S E X)
    (R : Set (F.model.val.val.Carrier × F.model.val.val.Carrier)) (A : NonemptyEquationalModel.{s, u} S E)
    (v : X → A.Carrier) (hX : Finite X) (hR : R.Finite) (h : Presents F R A v) :
    HasFinitePresentation A := by
  let := hX
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  have hG : Nonempty (Free.{s, 0, s} S E (Fin n)) := by
    cases n with
    | zero =>
        let : IsEmpty X := ⟨fun z => Fin.elim0 (e z)⟩
        exact exists_small_empty_free F
    | succ n => exact ⟨relativeFreeOn E (Fin (n + 1))⟩
  obtain ⟨G⟩ := hG
  obtain ⟨j, hj⟩ := exists_marked_free_iso F G e
  exact ⟨n, G, _, hR.image _, v ∘ e.symm, presents_transport F G e j hj R A v h⟩

/-- Move the carrier to a larger ambient universe using its ULift equivalence. -/
def lift (A : NonemptyEquationalModel.{s, u} S E) :
    NonemptyEquationalModel.{s, max u t} S E :=
  let e : A.Carrier ≃ ULift.{t} A.Carrier := Equiv.ulift.symm
  ofAlgebra (transportAlgebra A.algebra e) (A.property.map e)
    (fun eq he => (Algebra.satisfiesIdentity_iff_of_iso (transportIso A.algebra e)).mp
      (A.satisfies eq he))

/-- The enlarged carrier is isomorphic to the original model. -/
def liftIso (A : NonemptyEquationalModel.{s, u} S E) :
    AlgIso A.algebra (lift.{s, u, t} A).algebra :=
  transportIso A.algebra Equiv.ulift.symm

theorem hasFinitePresentation_iff (A : NonemptyEquationalModel.{s, u} S E) :
    HasFinitePresentation A ↔
      ∃ (X : Type x) (F : Free.{s, x, max s f} S E X)
        (R : Set (F.model.val.val.Carrier × F.model.val.val.Carrier)),
        Finite X ∧ R.Finite ∧ ∃ v, Presents F R A v := by
  constructor
  · rintro ⟨n, F, R, hR, v, h⟩
    let e : Fin n ≃ ULift.{x} (Fin n) := Equiv.ulift.symm
    let j := liftIso.{s, s, f} F.model
    let G := F.transport (lift.{s, s, f} F.model) e j
    have hj (z : Fin n) : j (F.generator z) = G.generator (e z) := by
      change j (F.generator z) = j (F.generator (e.symm (e z)))
      rw [e.symm_apply_apply]
    exact ⟨ULift.{x} (Fin n), G, _, inferInstance, hR.image _, v ∘ e.symm,
      presents_transport F G e j hj R A v h⟩
  · rintro ⟨X, F, R, hX, hR, v, h⟩
    exact hasFinitePresentation_of_source F R A v hX hR h

private theorem hasFinitePresentation_of_iso {A : NonemptyEquationalModel.{s, u} S E}
    {B : NonemptyEquationalModel.{s, t} S E} (e : AlgIso A.algebra B.algebra)
    (h : HasFinitePresentation A) : HasFinitePresentation B := by
  obtain ⟨n, F, R, hR, v, p, hp⟩ := h
  exact ⟨n, F, R, hR, e ∘ v, composeIso p e, fun z => congrArg e (hp z)⟩

theorem hasFinitePresentation_iff_of_iso {A : NonemptyEquationalModel.{s, u} S E}
    {B : NonemptyEquationalModel.{s, t} S E} (e : AlgIso A.algebra B.algebra) :
    HasFinitePresentation A ↔ HasFinitePresentation B :=
  ⟨hasFinitePresentation_of_iso e, hasFinitePresentation_of_iso e.symm⟩

theorem lift_hasFinitePresentation_iff (A : NonemptyEquationalModel.{s, u} S E) :
    HasFinitePresentation (lift.{s, u, t} A) ↔ HasFinitePresentation A :=
  (hasFinitePresentation_iff_of_iso (liftIso A)).symm

/-- With no symbols, the equation x = y forces a singleton carrier. Its
singleton model is free on the empty type. -/
theorem exists_free_on_empty_without_nullary :
    let S : Signature.{s} := ⟨PEmpty, PEmpty.elim⟩
    let E : Set (ContextualIdentity S) := {⟨2, (Term.var 0, Term.var 1)⟩}
    (∀ σ : S.Symbol, 0 < S.arity σ) ∧ Nonempty (Free.{s, 0, s} S E (Fin 0)) := by
  let S : Signature.{s} := ⟨PEmpty, PEmpty.elim⟩
  let e : ContextualIdentity S := ⟨2, (Term.var 0, Term.var 1)⟩
  let E : Set (ContextualIdentity S) := {e}
  let M : Algebra S PUnit.{s + 1} := ⟨fun σ => PEmpty.elim σ⟩
  have hM : M.SatisfiesIdentities E := fun _ _ _ => Subsingleton.elim _ _
  refine ⟨(fun σ => nomatch σ), ⟨⟨ofAlgebra M inferInstance hM, Fin.elim0, ?_⟩⟩⟩
  refine ⟨inferInstance, hM, ?_⟩
  intro A hA N hN _
  have eq_all (a b : A) : a = b := by
    have he := hN e (Set.mem_singleton e) (fun i : Fin 2 => if i = 0 then a else b)
    change (if (0 : Fin 2) = 0 then a else b) = (if (1 : Fin 2) = 0 then a else b) at he
    simpa using he
  let g : Hom M N := ⟨fun _ => hA.some, fun σ => PEmpty.elim σ⟩
  exact ⟨g, fun z => Fin.elim0 z, fun h _ => Hom.ext fun a => eq_all (h a) (g a)⟩

end NonemptyEquationalModel
end UniversalAlgebra
