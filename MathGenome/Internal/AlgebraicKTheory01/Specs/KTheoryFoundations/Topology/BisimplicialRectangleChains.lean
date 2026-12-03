import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.BisimplicialRealization
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.AlgebraicTopology.ExtraDegeneracy

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial

universe u v w

namespace KTheoryFoundations.BisimplicialRectangleChainsSpec

open TopologyModelSpec (BisimplicialSet bisimplicialDiagonal)
open TopologyBisimplicialSpec (rows)

variable {V : Type v} [Category.{w} V] [Abelian V] [HasFiniteCoproducts V]

local notation "down" => ComplexShape.down ℕ

/-- The fibers of addition in the first quadrant are finite. -/
instance firstQuadrantHasTotal (K : HomologicalComplex₂ V down down) : K.HasTotal down :=
  fun n => by
    let : Finite ((ComplexShape.π down down down) ⁻¹' {n}) :=
      Finite.of_injective
        (fun pq => (⟨pq.1.1, by
          have h : pq.1.1 + pq.1.2 = n := pq.2
          omega⟩ : Fin (n + 1)))
        (fun a b h => by
          have ha : a.1.1 + a.1.2 = n := a.2
          have hb : b.1.1 + b.1.2 = n := b.2
          have hab : a.1.1 = b.1.1 := congrArg Fin.val h
          exact Subtype.ext (Prod.ext hab (by omega)))
    exact (hasColimitsOfShape_discrete V _).has_colimit _

/-- Apply the coefficient functor and take the raw alternating chains. -/
abbrev rawChains (L : Type u ⥤ V) : SSet.{u} ⥤ ChainComplex V ℕ :=
  (SimplicialObject.whiskering _ _).obj L ⋙ alternatingFaceMapComplex V

/-- The raw chains of the accepted diagonal. -/
abbrev rawDiagonal (L : Type u ⥤ V) : BisimplicialSet.{u} ⥤ ChainComplex V ℕ :=
  bisimplicialDiagonal ⋙ rawChains L

/-- The rows give the inner chains. The outer differential uses the first simplex direction. -/
abbrev rawDouble (L : Type u ⥤ V) :
    BisimplicialSet.{u} ⥤ HomologicalComplex₂ V down down :=
  rows ⋙ (SimplicialObject.whiskering _ _).obj (rawChains L) ⋙
    alternatingFaceMapComplex (ChainComplex V ℕ)

/-- The first-quadrant sum total with differential (d_1 + (-1)^p d_2). -/
abbrev rawTotal (L : Type u ⥤ V) : BisimplicialSet.{u} ⥤ ChainComplex V ℕ :=
  rawDouble L ⋙ HomologicalComplex₂.totalFunctor V down down down

/-- The simplicial augmentation to the singleton. -/
def collapse (X : SSet.{u}) : SimplicialObject.Augmented (Type u) where
  left := X
  right := PUnit.{u+1}
  hom := { app := fun _ => ↾fun _ => PUnit.unit }

/-- The augmentation of the raw diagonal. -/
def diagonalAugmentation (L : Type u ⥤ V) (X : BisimplicialSet.{u}) :
    (rawDiagonal L).obj X ⟶ (ChainComplex.single₀ V).obj (L.obj PUnit.{u+1}) :=
  AlternatingFaceMapComplex.ε.app
    ((SimplicialObject.Augmented.whiskering _ _).obj L |>.obj
      (collapse (bisimplicialDiagonal.obj X)))

private def totalDegreeZero (L : Type u ⥤ V) (X : BisimplicialSet.{u}) :
    (((rawDouble L).obj X).total down).X 0 ⟶ L.obj PUnit.{u+1} :=
  ((rawDouble L).obj X).totalDesc (c₁₂ := down)
    (fun p q hpq => by
      change p + q = 0 at hpq
      obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hpq
      exact L.map (↾fun _ => PUnit.unit))

@[reassoc (attr := simp)]
private lemma ι_totalDegreeZero (L : Type u ⥤ V) (X : BisimplicialSet.{u}) :
    ((rawDouble L).obj X).ιTotal down 0 0 0 rfl ≫ totalDegreeZero L X =
      L.map (↾fun _ => PUnit.unit) := by
  simp only [totalDegreeZero, HomologicalComplex₂.ι_totalDesc]
  rfl

omit [HasFiniteCoproducts V] in
private lemma collapse_d (L : Type u ⥤ V) {S T : Type u} (f g : S ⟶ T) :
    (L.map f + -L.map g) ≫ L.map (↾fun _ => PUnit.unit) = 0 := by
  rw [← sub_eq_add_neg, Preadditive.sub_comp, ← L.map_comp, ← L.map_comp, sub_eq_zero]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The augmentation of the signed total, prescribed on its unique degree-zero summand. -/
def totalAugmentation (L : Type u ⥤ V) (X : BisimplicialSet.{u}) :
    (rawTotal L).obj X ⟶ (ChainComplex.single₀ V).obj (L.obj PUnit.{u+1}) :=
  (ChainComplex.toSingle₀Equiv _ _).symm
    ⟨totalDegreeZero L X, by
      change (((rawDouble L).obj X).total down).d 1 0 ≫ totalDegreeZero L X = 0
      apply HomologicalComplex₂.total.hom_ext down
      intro p q hpq
      change p + q = 1 at hpq
      obtain (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) : (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) := by omega
      · change _ ≫ (((rawDouble L).obj X).D₁ down 1 0 +
          ((rawDouble L).obj X).D₂ down 1 0) ≫ totalDegreeZero L X = _
        rw [Preadditive.add_comp, Preadditive.comp_add, HomologicalComplex₂.ι_D₁_assoc,
          HomologicalComplex₂.ι_D₂_assoc,
          HomologicalComplex₂.d₁_eq _ _ (show (down).Rel 1 0 from rfl) 0 0 rfl,
          HomologicalComplex₂.d₂_eq_zero _ _ _ _ _ (by decide)]
        rw [show ComplexShape.ε₁ down down down (1, 0) = 1 from rfl, one_smul,
          Category.assoc, ι_totalDegreeZero, Limits.zero_comp, add_zero, Limits.comp_zero]
        let A := (((SimplicialObject.whiskering _ _).obj (rawChains L)).obj (rows.obj X))
        have h := AlternatingFaceMapComplex.obj_d_eq A 0
        change ((AlternatingFaceMapComplex.obj A).d 1 0).f 0 ≫ _ = 0
        rw [h, Fin.sum_univ_two]
        simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
          HomologicalComplex.add_f_apply, HomologicalComplex.neg_f_apply]
        exact collapse_d L _ _
      · change _ ≫ (((rawDouble L).obj X).D₁ down 1 0 +
          ((rawDouble L).obj X).D₂ down 1 0) ≫ totalDegreeZero L X = _
        rw [Preadditive.add_comp, Preadditive.comp_add, HomologicalComplex₂.ι_D₁_assoc,
          HomologicalComplex₂.ι_D₂_assoc,
          HomologicalComplex₂.d₁_eq_zero _ _ _ _ _ (by decide),
          HomologicalComplex₂.d₂_eq _ _ 0 (show (down).Rel 1 0 from rfl) 0 rfl]
        rw [show ComplexShape.ε₂ down down down (0, 1) = 1 from rfl, one_smul,
          Category.assoc, ι_totalDegreeZero, Limits.zero_comp, zero_add, Limits.comp_zero]
        let A := ((SimplicialObject.whiskering _ _).obj L).obj ((rows.obj X).obj (op ⦋0⦌))
        have h := AlternatingFaceMapComplex.obj_d_eq A 0
        change (AlternatingFaceMapComplex.obj A).d 1 0 ≫ _ = 0
        rw [h, Fin.sum_univ_two]
        simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
        exact collapse_d L _ _⟩

/-- The lifted representable on the two chosen simplex degrees. -/
abbrev rectangle (j : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) : BisimplicialSet.{u} :=
  uliftCoyoneda.{u}.obj (op j)

/-- Homotopy equivalence of the canonical diagonal augmentation on every rectangle. -/
def diagonalContraction : Prop :=
  ∀ {V : Type v} [Category.{w} V] [Abelian V] [HasFiniteCoproducts V]
    (L : Type u ⥤ V) (j : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ),
      ∃ e : HomotopyEquiv ((rawDiagonal L).obj (rectangle j))
          ((ChainComplex.single₀ V).obj (L.obj PUnit.{u+1})),
        e.hom = diagonalAugmentation L (rectangle j)

/-- Homotopy equivalence of the canonical total augmentation on every rectangle. -/
def totalContraction : Prop :=
  ∀ {V : Type v} [Category.{w} V] [Abelian V] [HasFiniteCoproducts V]
    (L : Type u ⥤ V) (j : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ),
      ∃ e : HomotopyEquiv ((rawTotal L).obj (rectangle j))
          ((ChainComplex.single₀ V).obj (L.obj PUnit.{u+1})),
        e.hom = totalAugmentation L (rectangle j)

set_option linter.checkUnivs false

def rawDiagonalType := type_of% (@rawDiagonal)
def rawDoubleType := type_of% (@rawDouble)
def rawTotalType := type_of% (@rawTotal)
def diagonalAugmentationType := type_of% (@diagonalAugmentation)
def totalAugmentationType := type_of% (@totalAugmentation)

end KTheoryFoundations.BisimplicialRectangleChainsSpec
