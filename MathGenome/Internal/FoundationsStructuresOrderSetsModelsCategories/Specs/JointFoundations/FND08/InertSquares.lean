import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.InfinityOperads

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Opposite
open scoped Simplicial
noncomputable section
namespace Specs.JointFoundations.FND08.Operadic
universe u
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
attribute [local instance] uliftCategory
variable {E : SSet.{u}} (p : E ⟶ Base) {m n : FinStar} (a : m ⟶ n)

def liftTests : Tests E where
  shape := stdSimplex ⋙ tensorRight Δ[1]
  holds i d := d ≫ p = snd _ _ ≫ line a ∧
    ∀ t : Δ[0] ⟶ Std i, ∃ (x y : E _⦋0⦌) (e : Edge x y),
      t ▷ Δ[1] ≫ d = snd _ _ ≫ yonedaEquiv.symm e.edge ∧ CoCartesian p e
  stable := by
    rintro i j h d ⟨hd,hv⟩
    constructor
    · change (stdSimplex.map h ▷ Δ[1] ≫ d) ≫ p = _
      rw [Category.assoc,hd]
      simp
    · intro t
      have w := hv (t ≫ stdSimplex.map h)
      rw [comp_whiskerRight,Category.assoc] at w
      exact w

abbrev L := (liftTests p a).space

lemma line_zero : ι₀ (X := (Δ[0] : SSet.{u})) ≫ snd _ Δ[1] ≫ line a = SSet.const (pt m) := by
  rfl

def sourceEval : L p a ⟶ (fiber p m).toSSet where
  app i := TypeCat.ofHom fun d => ⟨yonedaEquiv (ι₀ ≫ d.val), by
    change p.app _ _ ∈ (Subcomplex.ofSimplex (pt m)).obj _
    rw [← yonedaEquiv_comp,Category.assoc,d.property.1]
    apply (Subcomplex.mem_ofSimplex_obj_iff _ _).mpr
    exact ⟨SimplexCategory.const _ _ 0,rfl⟩⟩
  naturality i j h := by
    apply ConcreteCategory.hom_ext
    intro d
    apply Subtype.ext
    change yonedaEquiv (ι₀ ≫ stdSimplex.map h.unop ▷ Δ[1] ≫ d.val) =
      E.map h (yonedaEquiv (ι₀ ≫ d.val))
    rw [ι₀_comp_assoc,← yonedaEquiv_naturality]
    rfl

def inertSquares : Prop :=
  ∀ {E : SSet.{u}} [Quasicategory E] (p : E ⟶ Base) {m n : FinStar}
    (a : m ⟶ n), IsInert a → ∀ u v : L p a _⦋0⦌,
      IsTrivialKanFibration (WideMapPost u v (sourceEval p a))

end Specs.JointFoundations.FND08.Operadic
