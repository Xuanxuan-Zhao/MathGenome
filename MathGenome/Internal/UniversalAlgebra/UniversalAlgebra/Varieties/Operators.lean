import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.SetAlgebras

universe s u v w i

namespace UniversalAlgebra

/-- A class of nonempty algebras of a fixed signature and carrier universe. -/
abbrev AlgClass (sig : Signature.{s}) := Set (NonemptyAlg.{s, u} sig)

namespace AlgClass

variable {sig : Signature.{s}}

/-- All isomorphic copies of members of the class. -/
def I (K : AlgClass.{s, u} sig) : AlgClass.{s, u} sig :=
  {A | ∃ B ∈ K, Nonempty (AlgIso B.val.algebra A.val.algebra)}

/-- All surjective homomorphic images of members of the class. -/
def H (K : AlgClass.{s, u} sig) : AlgClass.{s, u} sig :=
  {A | ∃ B ∈ K, ∃ f : Hom B.val.algebra A.val.algebra, Function.Surjective f}

/-- All nonempty algebras that embed into a member of the class. -/
def S (K : AlgClass.{s, u} sig) : AlgClass.{s, u} sig :=
  {A | ∃ B ∈ K, Nonempty (Embedding A.val.algebra B.val.algebra)}

/-- All isomorphic copies of small products of members, including the empty product. -/
def P (K : AlgClass.{s, u} sig) : AlgClass.{s, u} sig :=
  {A | ∃ (J : Type u) (B : J → NonemptyAlg.{s, u} sig),
    (∀ j, B j ∈ K) ∧ Nonempty (AlgIso (NonemptyAlg.pi B).val.algebra A.val.algebra)}

/-- Take products, then subalgebras up to isomorphism, then homomorphic images. -/
def HSP (K : AlgClass.{s, u} sig) : AlgClass.{s, u} sig :=
  H (S (P K))

def ClosedUnderIsomorphisms (K : AlgClass.{s, u} sig) : Prop :=
  I K ⊆ K

def ClosedUnderHomomorphicImages (K : AlgClass.{s, u} sig) : Prop :=
  H K ⊆ K

def ClosedUnderSubalgebras (K : AlgClass.{s, u} sig) : Prop :=
  S K ⊆ K

def ClosedUnderProducts (K : AlgClass.{s, u} sig) : Prop :=
  P K ⊆ K

/-- The closure conditions characterizing varieties in Birkhoff's theorem. -/
def IsVariety (K : AlgClass.{s, u} sig) : Prop :=
  K.ClosedUnderIsomorphisms ∧ K.ClosedUnderHomomorphicImages ∧
    K.ClosedUnderSubalgebras ∧ K.ClosedUnderProducts

end AlgClass

namespace SetAlgClass

variable {sig : Signature.{s}}

/-- All coded algebras isomorphic to a member of the class. -/
def I (K : SetAlgClass.{s, w} sig) : SetAlgClass.{s, w} sig :=
  fun A => ∃ B, K B ∧ Nonempty (AlgIso B.algebra A.algebra)

/-- All coded surjective homomorphic images of members of the class. -/
def H (K : SetAlgClass.{s, w} sig) : SetAlgClass.{s, w} sig :=
  fun A => ∃ B, K B ∧ ∃ f : Hom B.algebra A.algebra, Function.Surjective f

/-- All coded nonempty algebras that embed into a member of the class. -/
def S (K : SetAlgClass.{s, w} sig) : SetAlgClass.{s, w} sig :=
  fun A => ∃ B, K B ∧ Nonempty (Embedding A.algebra B.algebra)

/-- All coded algebras isomorphic to a set-indexed product of members, including
the empty product. The index type represents the elements of a set. -/
def P (K : SetAlgClass.{s, w} sig) : SetAlgClass.{s, w} sig :=
  fun A => ∃ (J : Type w) (B : J → SetAlg.{s, w} sig),
    (∀ j, K (B j)) ∧ Nonempty (AlgIso (Algebra.pi (fun j => (B j).algebra)) A.algebra)

/-- Take products, then subalgebras up to isomorphism, then homomorphic images. -/
def HSP (K : SetAlgClass.{s, w} sig) : SetAlgClass.{s, w} sig :=
  H (S (P K))

def ClosedUnderIsomorphisms (K : SetAlgClass.{s, w} sig) : Prop :=
  ∀ ⦃A⦄, I K A → K A

def ClosedUnderHomomorphicImages (K : SetAlgClass.{s, w} sig) : Prop :=
  ∀ ⦃A⦄, H K A → K A

def ClosedUnderSubalgebras (K : SetAlgClass.{s, w} sig) : Prop :=
  ∀ ⦃A⦄, S K A → K A

def ClosedUnderProducts (K : SetAlgClass.{s, w} sig) : Prop :=
  ∀ ⦃A⦄, P K A → K A

def IsVariety (K : SetAlgClass.{s, w} sig) : Prop :=
  K.ClosedUnderIsomorphisms ∧ K.ClosedUnderHomomorphicImages ∧
    K.ClosedUnderSubalgebras ∧ K.ClosedUnderProducts

private def reindexProductIso {X : Type i} {Y : Type v} (e : Y ≃ X)
    {C : X → Type w} (M : ∀ x, Algebra sig (C x)) {D : Type u} {N : Algebra sig D}
    (h : AlgIso (Algebra.pi M) N) :
    AlgIso (Algebra.pi (fun y => M (e y))) N := by
  let restrict : AlgIso (Algebra.pi M) (Algebra.pi (fun y => M (e y))) :=
    ⟨(Equiv.piCongrLeft C e).symm, fun _ _ => rfl⟩
  refine ⟨restrict.symm.toEquiv.trans h.toEquiv, fun σ a => ?_⟩
  change h (restrict.symm ((Algebra.pi (fun y => M (e y))).op σ a)) =
    N.op σ (fun j => h (restrict.symm (a j)))
  rw [restrict.symm.map_op', h.map_op']

/-- An index presented at any universe level is admissible if it is small in
the set model. Reindexing retains the original factors. -/
theorem mem_P_of_small_family {I : Type i} [Small.{w} I]
    {K : SetAlgClass.{s, w} sig} {A : SetAlg.{s, w} sig} (B : I → SetAlg.{s, w} sig)
    (hB : ∀ i, K (B i)) (h : AlgIso (Algebra.pi (fun i => (B i).algebra)) A.algebra) :
    P K A :=
  let e : Shrink.{w} I ≃ I := (equivShrink I).symm
  ⟨Shrink.{w} I, B ∘ e, fun j => hB (e j),
    ⟨reindexProductIso e (fun i => (B i).algebra) h⟩⟩

/-- The typed presentation of product membership is equivalent to indexing
by the actual elements of a set of the ZFC universe. -/
theorem mem_P_iff_exists_set_family (K : SetAlgClass.{s, w} sig) (A : SetAlg.{s, w} sig) :
    P K A ↔ ∃ (J : ZFSet.{w}) (B : ↥J → SetAlg.{s, w} sig),
      (∀ j, K (B j)) ∧ Nonempty (AlgIso (Algebra.pi (fun j => (B j).algebra)) A.algebra) := by
  constructor
  · rintro ⟨I, B, hB, ⟨h⟩⟩
    let J := SetAlgebraSpec.setOfType.{w} I
    let e : I ≃ ↥J :=
      (SetAlgebraSpec.equivElements.{w} I).trans (SetAlgebraSpec.elementsEquiv J)
    exact ⟨J, B ∘ e.symm, fun j => hB (e.symm j),
      ⟨reindexProductIso e.symm (fun i => (B i).algebra) h⟩⟩
  · rintro ⟨J, B, hB, ⟨h⟩⟩
    exact mem_P_of_small_family B hB h

end SetAlgClass
end UniversalAlgebra
