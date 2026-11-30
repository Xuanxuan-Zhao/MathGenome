import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.AbsoluteTermFreeProperty
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GeneratedCongruences
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GeneratedSubuniverseValues
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismKernel
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.Operators

universe s x u v

namespace UniversalAlgebra

namespace IsFreeOn

variable {S : Signature.{s}} {X : Type x} {B : Type u}
  {K : AlgClass.{s, v} S} {M : Algebra S B} {i : X → B}
  (free : IsFreeOn K M i) {A : NonemptyAlg.{s, v} S}

/-- The homomorphism extending a marking into a member of the class. -/
noncomputable def extension (inA : A ∈ K) (assignment : X → A.val.Carrier) :
    Hom M A.val.algebra :=
  Classical.choose (free A inA assignment)

@[simp]
theorem extension_on_generators (inA : A ∈ K) (assignment : X → A.val.Carrier) (x : X) :
    free.extension inA assignment (i x) = assignment x :=
  (Classical.choose_spec (free A inA assignment)).1 x

private theorem eq_extension (inA : A ∈ K) (assignment : X → A.val.Carrier)
    (h : Hom M A.val.algebra) (hh : ∀ x, h (i x) = assignment x) :
    h = free.extension inA assignment :=
  (Classical.choose_spec (free A inA assignment)).2 h hh

end IsFreeOn

private theorem generated_le_kernel {S : Signature.{s}} {B : Type u} {C : Type v}
    {M : Algebra S B} {N : Algebra S C} (R : B → B → Prop) (h : Hom M N)
    (identifies : ∀ a b, R a b → h a = h b) :
    Congruence.generated M R ≤ h.ker :=
  (Congruence.generated_le_iff M R h.ker).2 fun a b hab => (h.ker_iff a b).2 (identifies a b hab)

private theorem surjective_of_generates {S : Signature.{s}} {X : Type x}
    {B : Type u} {C : Type v} {M : Algebra S B} {N : Algebra S C}
    {i : X → B} {assignment : X → C} (h : Hom M N)
    (hh : ∀ x, h (i x) = assignment x)
    (generates : generatedSubuniverse N (Set.range assignment) = Set.univ) :
    Function.Surjective h := by
  have hrange : Set.range assignment ⊆ Set.range h := by
    rintro _ ⟨x, rfl⟩
    exact ⟨i x, hh x⟩
  have hgen := generatedSubuniverse_least h.isSubuniverse_range hrange
  rw [generates] at hgen
  exact fun a => hgen (Set.mem_univ a)

private theorem exists_generated_kernel_iso {S : Signature.{s}} {B : Type u} {C : Type v}
    {M : Algebra S B} {N : Algebra S C} (h : Hom M N) (hs : Function.Surjective h) :
    let θ := Congruence.generated M h.ker
    ∃ e : AlgIso θ.quotientAlgebra N, ∀ a, e (θ.quotientMap a) = h a := by
  have hθ : Congruence.generated M h.ker = h.ker := le_antisymm
    ((Congruence.generated_le_iff M h.ker h.ker).2 (fun _ _ hab => hab))
    (Congruence.rel_le_generated M h.ker)
  dsimp only
  rw [hθ]
  exact ⟨h.quotientKerIsoOfSurjective hs, h.quotientKerIsoOfSurjective_apply hs⟩

namespace Presentation

section

variable {S : Signature.{s}} {X : Type x} {K : AlgClass.{s, u} S}
  {F : NonemptyAlg.{s, u} S} {i : X → F.val.Carrier}

/-- The algebra obtained by imposing the pairs in `R` on `F`. -/
def quotient (F : NonemptyAlg.{s, u} S) (R : F.val.Carrier → F.val.Carrier → Prop) :
    NonemptyAlg.{s, u} S :=
  let θ := Congruence.generated F.val.algebra R
  ⟨⟨Quotient θ.toSetoid, θ.quotientAlgebra⟩, θ.quotient_nonempty F.property⟩

/-- Each generator is marked by the class of its original marked element. -/
def marking (i : X → F.val.Carrier) (R : F.val.Carrier → F.val.Carrier → Prop) :
    X → (quotient F R).val.Carrier :=
  fun x => (Congruence.generated F.val.algebra R).quotientMap (i x)

theorem quotient_mem (closed : K.ClosedUnderHomomorphicImages) (inF : F ∈ K)
    (R : F.val.Carrier → F.val.Carrier → Prop) : quotient F R ∈ K := by
  let θ := Congruence.generated F.val.algebra R
  exact closed (show quotient F R ∈ K.H from
    ⟨F, inF, θ.quotientMap, θ.quotientMap_surjective⟩)

private theorem quotientMap_identifies (R : F.val.Carrier → F.val.Carrier → Prop)
    (a b : F.val.Carrier) (hab : R a b) :
    (Congruence.generated F.val.algebra R).quotientMap a =
      (Congruence.generated F.val.algebra R).quotientMap b :=
  ((Congruence.generated F.val.algebra R).quotientMap_eq_iff a b).2
    (Congruence.rel_le_generated F.val.algebra R hab)

theorem quotient_satisfies_relations (free : IsFreeOn K F.val.algebra i)
    (R : F.val.Carrier → F.val.Carrier → Prop) (inQ : quotient F R ∈ K) :
    ∀ a b, R a b → free.extension inQ (marking i R) a = free.extension inQ (marking i R) b := by
  have hq : (Congruence.generated F.val.algebra R).quotientMap =
      free.extension inQ (marking i R) :=
    free.eq_extension inQ (marking i R) _ (fun _ => rfl)
  rw [← hq]
  exact quotientMap_identifies (F := F) R

end

section

variable {S : Signature.{s}} {X : Type x} {K : AlgClass.{s, v} S}
  {F : NonemptyAlg.{s, u} S} {A : NonemptyAlg.{s, v} S} {i : X → F.val.Carrier}

/-- A homomorphism identifying every defining pair descends to the quotient,
with independent universes for the source and target carriers. -/
def factorTo (R : F.val.Carrier → F.val.Carrier → Prop) (h : Hom F.val.algebra A.val.algebra)
    (identifies : ∀ a b, R a b → h a = h b) : Hom (quotient F R).val.algebra A.val.algebra :=
  (Congruence.generated F.val.algebra R).quotientLift h
    (fun a b hab => (h.ker_iff a b).1 (generated_le_kernel R h identifies hab))

@[simp]
theorem factorTo_on_classes (R : F.val.Carrier → F.val.Carrier → Prop)
    (h : Hom F.val.algebra A.val.algebra) (identifies : ∀ a b, R a b → h a = h b)
    (a : F.val.Carrier) :
    factorTo (F := F) (A := A) R h identifies
      ((Congruence.generated F.val.algebra R).quotientMap a) = h a :=
  rfl

/-- The assignments extending to the quotient are exactly those satisfying the relations
at their marked generators. The extension to the quotient is unique. -/
theorem marked_universal_property_to (free : IsFreeOn K F.val.algebra i) (inA : A ∈ K)
    (R : F.val.Carrier → F.val.Carrier → Prop) (assignment : X → A.val.Carrier) :
    (∀ a b, R a b → free.extension inA assignment a = free.extension inA assignment b) ↔
      ∃! g : Hom (quotient F R).val.algebra A.val.algebra,
        ∀ x, g (marking i R x) = assignment x := by
  let θ := Congruence.generated F.val.algebra R
  let h := free.extension inA assignment
  have comp_eq (g : Hom (quotient F R).val.algebra A.val.algebra)
      (hg : ∀ x, g (marking i R x) = assignment x) : g.comp θ.quotientMap = h :=
    free.eq_extension inA assignment _ hg
  constructor
  · intro identifies
    refine ⟨factorTo (F := F) (A := A) R h identifies, ?_, ?_⟩
    · intro x
      change factorTo (F := F) (A := A) R h identifies (θ.quotientMap (i x)) = assignment x
      exact (factorTo_on_classes (F := F) (A := A) R h identifies (i x)).trans
        (free.extension_on_generators inA assignment x)
    · intro g hg
      apply Hom.ext
      intro q
      obtain ⟨a, rfl⟩ := θ.quotientMap_surjective q
      exact (DFunLike.congr_fun (comp_eq g hg) a).trans
        (factorTo_on_classes (F := F) (A := A) R h identifies a).symm
  · rintro ⟨g, hg, _⟩ a b hab
    calc
      h a = g (θ.quotientMap a) := (DFunLike.congr_fun (comp_eq g hg) a).symm
      _ = g (θ.quotientMap b) := congrArg g (quotientMap_identifies (F := F) R a b hab)
      _ = h b := DFunLike.congr_fun (comp_eq g hg) b

/-- The range of the extension contains the subuniverse generated by the marking. -/
theorem extension_surjective_to (free : IsFreeOn K F.val.algebra i) (inA : A ∈ K)
    (assignment : X → A.val.Carrier)
    (generates : generatedSubuniverse A.val.algebra (Set.range assignment) = Set.univ) :
    Function.Surjective (free.extension inA assignment) :=
  surjective_of_generates _ (free.extension_on_generators inA assignment) generates

/-- The kernel of the extension of a generating assignment presents the target,
with the induced classes of the generators corresponding to the given marking. -/
theorem kernel_presentation_to (free : IsFreeOn K F.val.algebra i) (inA : A ∈ K)
    (assignment : X → A.val.Carrier)
    (generates : generatedSubuniverse A.val.algebra (Set.range assignment) = Set.univ) :
    let h := free.extension inA assignment
    let R := (h.ker : F.val.Carrier → F.val.Carrier → Prop)
    ∃ e : AlgIso (quotient F R).val.algebra A.val.algebra,
      (∀ a, e ((Congruence.generated F.val.algebra R).quotientMap a) = h a) ∧
      (∀ x, e (marking i R x) = assignment x) := by
  obtain ⟨e, he⟩ := exists_generated_kernel_iso _ (extension_surjective_to free inA assignment generates)
  exact ⟨e, he, fun x => (he (i x)).trans (free.extension_on_generators inA assignment x)⟩

end

section

variable {S : Signature.{s}} {X : Type x} {K : AlgClass.{s, u} S}
  {F A : NonemptyAlg.{s, u} S} {i : X → F.val.Carrier}

def factor (R : F.val.Carrier → F.val.Carrier → Prop) (h : Hom F.val.algebra A.val.algebra)
    (identifies : ∀ a b, R a b → h a = h b) : Hom (quotient F R).val.algebra A.val.algebra :=
  factorTo (F := F) (A := A) R h identifies

@[simp]
theorem factor_on_classes (R : F.val.Carrier → F.val.Carrier → Prop)
    (h : Hom F.val.algebra A.val.algebra) (identifies : ∀ a b, R a b → h a = h b)
    (a : F.val.Carrier) :
    factor (F := F) (A := A) R h identifies
      ((Congruence.generated F.val.algebra R).quotientMap a) = h a :=
  factorTo_on_classes R h identifies a

theorem marked_universal_property (free : IsFreeOn K F.val.algebra i) (inA : A ∈ K)
    (R : F.val.Carrier → F.val.Carrier → Prop) (assignment : X → A.val.Carrier) :
    (∀ a b, R a b → free.extension inA assignment a = free.extension inA assignment b) ↔
      ∃! g : Hom (quotient F R).val.algebra A.val.algebra,
        ∀ x, g (marking i R x) = assignment x :=
  marked_universal_property_to free inA R assignment

theorem extension_surjective (free : IsFreeOn K F.val.algebra i) (inA : A ∈ K)
    (assignment : X → A.val.Carrier)
    (generates : generatedSubuniverse A.val.algebra (Set.range assignment) = Set.univ) :
    Function.Surjective (free.extension inA assignment) :=
  extension_surjective_to free inA assignment generates

theorem kernel_presentation (free : IsFreeOn K F.val.algebra i) (inA : A ∈ K)
    (assignment : X → A.val.Carrier)
    (generates : generatedSubuniverse A.val.algebra (Set.range assignment) = Set.univ) :
    let h := free.extension inA assignment
    let R := (h.ker : F.val.Carrier → F.val.Carrier → Prop)
    ∃ e : AlgIso (quotient F R).val.algebra A.val.algebra,
      (∀ a, e ((Congruence.generated F.val.algebra R).quotientMap a) = h a) ∧
      (∀ x, e (marking i R x) = assignment x) :=
  kernel_presentation_to free inA assignment generates

end

end Presentation

namespace SetPresentation

variable {S : Signature.{s}} {X : Type x} {K : SetAlgClass.{s, u} S}
  {F A : SetAlg.{s, u} S}

/-- The generated-congruence quotient represented by a set in the class's set model. -/
noncomputable def quotient (F : SetAlg.{s, u} S) (R : F.Carrier → F.Carrier → Prop) :
    SetAlg.{s, u} S :=
  let θ := Congruence.generated F.algebra R
  SetAlg.ofAlgebra θ.quotientAlgebra (θ.quotient_nonempty F.nonempty)

private noncomputable def quotientIso (F : SetAlg.{s, u} S) (R : F.Carrier → F.Carrier → Prop) :
    AlgIso (Congruence.generated F.algebra R).quotientAlgebra (quotient F R).algebra :=
  let θ := Congruence.generated F.algebra R
  SetAlg.ofAlgebraIso θ.quotientAlgebra (θ.quotient_nonempty F.nonempty)

/-- The class map into the set representative of the quotient. -/
noncomputable def quotientProjection (F : SetAlg.{s, u} S)
    (R : F.Carrier → F.Carrier → Prop) : Hom F.algebra (quotient F R).algebra :=
  (quotientIso F R).toHom.comp (Congruence.generated F.algebra R).quotientMap

/-- The marked quotient is universal for assignments whose free extensions identify the relations. -/
theorem quotient_universal
    (closed : K.ClosedUnderHomomorphicImages) {F : SetAlg.{s, u} S} (inF : K F)
    (ι : X → F.Carrier) (free : K.freeOn F.algebra ι) (R : F.Carrier → F.Carrier → Prop) :
    let q := quotientProjection F R
    K (quotient F R) ∧ (∀ a b, R a b → q a = q b) ∧
      ∀ {A : SetAlg.{s, u} S} (_inA : K A) (assignment : X → A.Carrier)
        (h : Hom F.algebra A.algebra), (∀ x, h (ι x) = assignment x) →
        let extendsMarking := fun g : Hom (quotient F R).algebra A.algebra =>
          ∀ x, g (q (ι x)) = assignment x
        ((∀ a b, R a b → h a = h b) ↔ ∃! g, extendsMarking g) ∧
          ∀ g, extendsMarking g → g.comp q = h := by
  let θ := Congruence.generated F.algebra R
  let e := quotientIso F R
  let q := quotientProjection F R
  have surj : Function.Surjective q := e.toEquiv.surjective.comp θ.quotientMap_surjective
  have realizes (a b : F.Carrier) (hab : R a b) : q a = q b :=
    congrArg e ((θ.quotientMap_eq_iff a b).2 (Congruence.rel_le_generated F.algebra R hab))
  refine ⟨closed ⟨F, inF, q, surj⟩, realizes, ?_⟩
  intro A inA assignment h hh
  have comp_eq (g : Hom (quotient F R).algebra A.algebra)
      (hg : ∀ x, g (q (ι x)) = assignment x) : g.comp q = h :=
    (free A inA assignment).unique hg hh
  refine ⟨?_, comp_eq⟩
  constructor
  · intro identifies
    let lift := θ.quotientLift h
      (fun a b hab => (h.ker_iff a b).1 (generated_le_kernel R h identifies hab))
    let factor := lift.comp e.symm.toHom
    have on_classes (a : F.Carrier) : factor (q a) = h a :=
      congrArg lift (e.toEquiv.symm_apply_apply (θ.quotientMap a))
    refine ⟨factor, fun x => (on_classes (ι x)).trans (hh x), ?_⟩
    intro g hg
    apply Hom.ext
    intro c
    obtain ⟨a, rfl⟩ := surj c
    exact (DFunLike.congr_fun (comp_eq g hg) a).trans (on_classes a).symm
  · rintro ⟨g, hg, _⟩ a b hab
    calc
      h a = g (q a) := (DFunLike.congr_fun (comp_eq g hg) a).symm
      _ = g (q b) := congrArg g (realizes a b hab)
      _ = h b := DFunLike.congr_fun (comp_eq g hg) b

/-- The free extension of a generating marking is surjective and induces the
marked isomorphism from the coded quotient by its kernel. -/
theorem kernel_presentation
    (_inA : K A) (ι : X → F.Carrier) (_free : K.freeOn F.algebra ι)
    (assignment : X → A.Carrier) (h : Hom F.algebra A.algebra)
    (hh : ∀ x, h (ι x) = assignment x)
    (generates : generatedSubuniverse A.algebra (Set.range assignment) = Set.univ) :
    Function.Surjective h ∧
      let R := (h.ker : F.Carrier → F.Carrier → Prop)
      ∃ e : AlgIso (quotient F R).algebra A.algebra,
        (∀ a, e (quotientProjection F R a) = h a) ∧
        (∀ x, e (quotientProjection F R (ι x)) = assignment x) := by
  have surj := surjective_of_generates h hh generates
  obtain ⟨e, he⟩ := exists_generated_kernel_iso h surj
  let c := quotientIso F h.ker
  let iso := (e.toHom.comp c.symm.toHom).toAlgIso
    (e.toEquiv.bijective.comp c.toEquiv.symm.bijective)
  have on_classes (a : F.Carrier) : iso (quotientProjection F h.ker a) = h a := by
    change e (c.toEquiv.symm (c.toEquiv ((Congruence.generated F.algebra h.ker).quotientMap a))) =
      h a
    rw [Equiv.symm_apply_apply]
    exact he a
  exact ⟨surj, iso, on_classes, fun x => (on_classes (ι x)).trans (hh x)⟩

end SetPresentation
end UniversalAlgebra
