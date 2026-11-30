import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompleteLattice
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.HomomorphismImages
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Kernels
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products

universe s w u v

namespace UniversalAlgebra

variable {S : Signature.{s}} {I : Type w} {A : Type u} {B : I → Type v}
  {M : Algebra S A} {N : ∀ i, Algebra S (B i)}

/-- A homomorphism into a product is a subdirect embedding if it is injective
and its composite with each coordinate projection is surjective. -/
def Hom.IsSubdirectEmbedding (f : Hom M (Algebra.pi N)) : Prop :=
  Function.Injective f ∧ ∀ i, Function.Surjective ((piProj N i).comp f)

/-- A subalgebra of a product is a subdirect product if each projection
is surjective on its carrier. -/
def Subalgebra.IsSubdirectProduct (U : Subalgebra (Algebra.pi N)) : Prop :=
  ∀ i, Function.Surjective ((Hom.piProj N i).comp
    (IsSubuniverse.inclusion U.val.property))

namespace Hom

/-- The coordinate family determines a unique homomorphism. Its injectivity
is equivalent to separation of distinct elements by the coordinates. -/
theorem piLift_coordinates (f : ∀ i, Hom M (N i)) :
    (∀ a i, piLift f a i = f i a) ∧
    (∃! g : Hom M (Algebra.pi N), ∀ i, (piProj N i).comp g = f i) ∧
    (Function.Injective (piLift f) ↔ ∀ ⦃a b : A⦄, a ≠ b → ∃ i, f i a ≠ f i b) :=
  ⟨piLift_apply f, ⟨piLift f, piProj_comp_piLift f, piLift_unique f⟩, piLift_injective_iff f⟩

/-- The kernel of the product homomorphism is the intersection of the coordinate kernels. -/
theorem ker_piLift (f : ∀ i, Hom M (N i)) :
    (piLift f).ker = ⨅ i, (f i).ker := by
  apply Congruence.ext
  intro a b
  rw [Congruence.iInf_rel_iff]
  change ((fun i => f i a) = (fun i => f i b)) ↔ ∀ i, f i a = f i b
  exact ⟨fun h i => congrFun h i, funext⟩

theorem piLift_isSubdirectEmbedding_iff (f : ∀ i, Hom M (N i)) :
    (piLift f).IsSubdirectEmbedding ↔
      (∀ ⦃a b : A⦄, a ≠ b → ∃ i, f i a ≠ f i b) ∧
      (∀ i, Function.Surjective (f i)) := by
  unfold IsSubdirectEmbedding
  rw [piLift_injective_iff]
  simp only [piProj_comp_piLift]

/-- Restricting the projections to the range gives the same coordinate images. -/
theorem range_isSubdirectProduct_iff [Nonempty A] (f : Hom M (Algebra.pi N)) :
    Subalgebra.IsSubdirectProduct f.rangeSubalgebra ↔
      ∀ i, Function.Surjective ((piProj N i).comp f) := by
  change (∀ i, Function.Surjective (fun x : Set.range f => x.val i)) ↔
    ∀ i, Function.Surjective (fun a => f a i)
  constructor
  · intro h i b
    obtain ⟨⟨_, ⟨a, rfl⟩⟩, ha⟩ := h i b
    exact ⟨a, ha⟩
  · intro h i b
    obtain ⟨a, ha⟩ := h i b
    exact ⟨⟨f a, ⟨a, rfl⟩⟩, ha⟩

/-- A subdirect embedding corestricts to an isomorphism onto its subdirect image. -/
theorem subdirectRange [Nonempty A] (f : Hom M (Algebra.pi N))
    (hf : f.IsSubdirectEmbedding) :
    Subalgebra.IsSubdirectProduct f.rangeSubalgebra ∧
      ∃ e : AlgIso M f.rangeAlgebra, e.toHom = f.toRange := by
  refine ⟨(f.range_isSubdirectProduct_iff).2 hf.2, ?_⟩
  have hinj : Function.Injective f.toRange := fun _ _ h => hf.1 (congrArg Subtype.val h)
  exact ⟨f.toRange.toAlgIso ⟨hinj, f.toRange_surjective⟩, rfl⟩

/-- The empty product has one element and admits exactly one homomorphism
from any algebra. Surjectivity of every coordinate map is vacuous. -/
theorem emptyProduct_coordinates [IsEmpty I] (N : ∀ i, Algebra S (B i)) :
    (Nonempty (∀ i, B i) ∧ Subsingleton (∀ i, B i)) ∧
    (∃! _ : Hom M (Algebra.pi N), True) ∧
    (∀ f : Hom M (Algebra.pi N), ∀ i, Function.Surjective ((piProj N i).comp f)) := by
  refine ⟨Algebra.pi_empty_carrier B, ?_, fun _ i => isEmptyElim i⟩
  refine ⟨piLift (fun i => isEmptyElim i), trivial, ?_⟩
  intro g _
  exact piLift_unique _ g (fun i => isEmptyElim i)

end Hom

end UniversalAlgebra
