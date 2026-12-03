import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenKSpace
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ExactRelationGroup

/-! The degree-zero comparison, with its specified orientation and exact-functor action. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped unitInterval ZeroObject

universe u v

namespace KTheoryFoundations.Specs.C04

attribute [local instance] C03.categoryValue

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

local instance smallForKZero : EssentiallySmall.{max u v} E :=
  essentiallySmallSelf.{0} E

abbrev qZero (A : ExactStructureData E) : QuillenObject A :=
  ⟨C01.zeroObjectValue A⟩

private theorem zeroInflation (A : ExactStructureData E) (X : E) :
    C03.inflations A (0 : C01.zeroObjectValue A ⟶ X) := by
  obtain ⟨K, k, w, hk⟩ := A.admissibleEpi_id X
  let S := ShortComplex.mk k (𝟙 X) w
  let : Mono k := mono_of_isLimit_fork (A.isKernel (S := S) hk).some
  have hz : IsZero K := IsZero.of_mono_eq_zero k (by simpa using w)
  refine ⟨X, 𝟙 X, by simp, A.conflation_of_iso (S := S) ?_ hk⟩
  exact ShortComplex.isoMk (hz.iso (isZero_zero E)) (Iso.refl X) (Iso.refl X)
    (by simp [S, hz.eq_zero_of_src k]) (by simp [S])

private theorem zeroDeflation (A : ExactStructureData E) (X : E) :
    C03.deflations A (0 : X ⟶ C01.zeroObjectValue A) := by
  obtain ⟨Q, p, w, hp⟩ := A.admissibleMono_id X
  let S := ShortComplex.mk (𝟙 X) p w
  let : Epi p := epi_of_isColimit_cofork (A.isCokernel (S := S) hp).some
  have hz : IsZero Q := IsZero.of_epi_eq_zero p (by simpa using w)
  refine ⟨X, 𝟙 X, by simp, A.conflation_of_iso (S := S) ?_ hp⟩
  exact ShortComplex.isoMk (Iso.refl X) (Iso.refl X) (hz.iso (isZero_zero E))
    (by simp [S]) (by simp [S, hz.eq_zero_of_tgt p])

/-- The edge with zero middle object. -/
def treeSpan (A : ExactStructureData E) (X : E) :
    C03.AdmissibleSpan A (C01.zeroObjectValue A) X :=
  ⟨_, 𝟙 _, 0, A.admissibleEpi_id _, zeroInflation A X⟩

/-- The edge whose right leg is the identity of the given object. -/
def objectSpan (A : ExactStructureData E) (X : E) :
    C03.AdmissibleSpan A (C01.zeroObjectValue A) X :=
  ⟨X, 0, 𝟙 X, zeroDeflation A X, A.admissibleMono_id X⟩

abbrev treeArrow (A : ExactStructureData E) (X : QuillenObject A) : qZero A ⟶ X :=
  C03.spanClass (treeSpan A X.obj)

abbrev objectArrow (A : ExactStructureData E) (X : QuillenObject A) : qZero A ⟶ X :=
  C03.spanClass (objectSpan A X.obj)

/-- The Grothendieck group maps to the actual degree-zero homotopy group.
An object gives its edge followed by the reverse of the zero-middle edge.
The isomorphisms commute with the based degree-zero maps of exact functors. -/
def KZeroComparison : Prop :=
  ∃ e : ∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
      (A : ExactStructureData E), Multiplicative (A06Def.exactKZeroValue.{max u v} A) ≃*
        KGroup A 0,
    (∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
      (A : ExactStructureData E) (X : E),
      ∃ p q : Path (zeroVertex A) (TopologyModelSpec.classifyingVertex (⟨X⟩ : QuillenObject A)),
        (∀ t : I, p t = TopologyModelSpec.edgePathMap
          (nerve.edgeMk (objectArrow A ⟨X⟩)) (ULift.up t)) ∧
        (∀ t : I, q t = TopologyModelSpec.edgePathMap
          (nerve.edgeMk (treeArrow A ⟨X⟩)) (ULift.up t)) ∧
        TopologyModelSpec.piOneIso (zeroVertex A)
          (e A (Multiplicative.ofAdd (A06Def.ofObjValue.{max u v} A X))) =
            FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans q.symm))) ∧
    ∀ {E D : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
      [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D]
      {A : ExactStructureData E} {B : ExactStructureData D} {F : E ⥤ D}
      (hF : C01.isExactFunctorValue A B F) (M : ExactMaps hF)
      (x : Multiplicative (A06Def.exactKZeroValue.{max u v} A)),
      M.group 0 (e A x) = e B (Multiplicative.ofAdd
        (A06Def.mapValue.{max u v, max u v} A B F hF x.toAdd))

end KTheoryFoundations.Specs.C04
