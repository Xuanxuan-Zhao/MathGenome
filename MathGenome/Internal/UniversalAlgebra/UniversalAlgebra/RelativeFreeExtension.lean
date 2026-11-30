import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.AbsoluteTermFreeProperty
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.QuotientFactorization
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.RelativeFreeKernel

universe u

namespace UniversalAlgebra.RelativeFree

variable {S : Signature.{u}} {X : Type u} (K : NonemptyAlg.{u, u} S → Prop)
  (A : NonemptyAlg.{u, u} S) (hA : K A) (v : X → A.val.Carrier)

/-- Evaluation descends to the relative free quotient for a member of the class. -/
def extension : Hom (algebra K X) A.val.algebra :=
  (relativeIdentityCongruence K X).quotientLift (Term.evalHom A.val.algebra v)
    (fun p q h => (relativeIdentityCongruence_rel K p q).mp h A hA v)

theorem extension_comp_quotientMap :
    (extension K A hA v).comp (quotientMap K X) = Term.evalHom A.val.algebra v :=
  Hom.ext (fun _ => rfl)

@[simp]
theorem extension_generator (x : X) : extension K A hA v (generator K x) = v x :=
  DFunLike.congr_fun (extension_comp_quotientMap K A hA v) (Term.variable x)

/-- If the term algebra is nonempty, the relative free algebra extends each
assignment into a member of the class uniquely. -/
theorem isFreeOn (_hX : Nonempty (Term S X)) : IsFreeOn K (algebra K X) (generator K) := by
  intro A hA v
  refine ⟨extension K A hA v, extension_generator K A hA v, ?_⟩
  intro f hf
  have comp_eq : f.comp (quotientMap K X) = Term.evalHom A.val.algebra v :=
    (Term.evalHom_unique A.val.algebra v).2 _ hf
  apply Hom.ext
  intro q
  obtain ⟨p, rfl⟩ := quotientMap_surjective K X q
  exact DFunLike.congr_fun (comp_eq.trans (extension_comp_quotientMap K A hA v).symm) p

end UniversalAlgebra.RelativeFree

universe s w x

namespace UniversalAlgebra.SetRelativeFree

variable {S : Signature.{s}} {X : Type x} (K : SetAlgClass.{s, w} S)
  (A : SetAlg.{s, w} S) (hA : K A) (v : X → A.Carrier)

/-- The evaluation in a member of the class descends to the original term quotient. -/
def extension : Hom (algebra K X) A.algebra :=
  (setRelativeIdentityCongruence K X).quotientLift (Term.evalHom A.algebra v)
    (fun p q h => (setRelativeIdentityCongruence_rel K p q).mp h A hA v)

theorem extension_comp_quotientMap :
    (extension K A hA v).comp (quotientMap K X) = Term.evalHom A.algebra v :=
  Hom.ext (fun _ => rfl)

@[simp]
theorem extension_generator (a : X) : extension K A hA v (generator K a) = v a :=
  DFunLike.congr_fun (extension_comp_quotientMap K A hA v) (Term.variable a)

/-- The relative free quotient extends each assignment into the class uniquely. -/
theorem isFreeOn (_hX : Nonempty (Term S X)) :
    SetAlgClass.freeOn K (algebra K X) (generator K) := by
  intro A hA v
  refine ⟨extension K A hA v, extension_generator K A hA v, ?_⟩
  intro f hf
  have comp_eq : f.comp (quotientMap K X) = Term.evalHom A.algebra v :=
    (Term.evalHom_unique A.algebra v).2 _ hf
  apply Hom.ext
  intro q
  obtain ⟨p, rfl⟩ := quotientMap_surjective K X q
  exact DFunLike.congr_fun (comp_eq.trans (extension_comp_quotientMap K A hA v).symm) p

end UniversalAlgebra.SetRelativeFree
