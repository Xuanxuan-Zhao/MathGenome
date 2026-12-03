import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.SmallModuleModels
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenKSpace

/-! Model independence for Quillen's based loop space. -/

open CategoryTheory CategoryTheory.Limits Opposite Convexity
open scoped unitInterval Simplicial

noncomputable section

universe u v u' v' w z

namespace KTheoryFoundations.Specs.C02Size
attribute [local instance] C03.categoryValue

abbrev Classifying (C : Type u) [Category.{v} C] :=
  TopologyModelSpec.classifyingSpace.obj (Cat.of C)

abbrev qZero {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    (A : ExactStructureData C) : QuillenObject A :=
  ⟨C01.zeroObjectValue A⟩

/-- The actual realized map sends each simplex to the image of its chain,
with the same barycentric coordinates. The two categories may have different
object and morphism universes. -/
def Realizes {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : C ⥤ D) (f : C(Classifying C, Classifying D)) : Prop :=
  ∀ (n : SimplexCategory) (a : (nerve C).obj (op n))
    (t : StdSimplex ℝ (Fin (n.len + 1))),
    f (TopologyModelSpec.simplexMap a (ULift.up t)) =
      TopologyModelSpec.simplexMap (a ⋙ F) (ULift.up t)

section Equivalences

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
  {A : ExactStructureData C} {B : ExactStructureData D}

/-- A strictly pointed representative of an induced Q-functor, with the
realized homotopy tracing the isomorphism of chosen zero objects. -/
structure PointedComparison (F : C ⥤ D) (QF : QuillenObject A ⥤ QuillenObject B) where
  pointed : QuillenObject A ⥤ QuillenObject B
  point_eq : pointed.obj (qZero A) = qZero B
  correction : QF ≅ pointed
  zeroIso : F.obj (C01.zeroObjectValue A) ≅ C01.zeroObjectValue B
  zero_unique : ∀ e : F.obj (C01.zeroObjectValue A) ≅ C01.zeroObjectValue B, e = zeroIso
  correction_at_zero : HEq (correction.hom.app (qZero A))
    (C03.spanClass (C03.isoSpanValue B zeroIso))
  map : TopologyModelSpec.BasedMap (C04.zeroVertex A) (C04.zeroVertex B)
  realizes : Realizes pointed map.map
  pointing :
    ∃ (f : C(C04.BQ A, C04.BQ B)), Realizes QF f ∧
      ∃ H : f.Homotopy map.map, ∀ t : I,
        H (t, C04.zeroVertex A) =
          TopologyModelSpec.edgePathMap
            (nerve.edgeMk (correction.hom.app (qZero A))) (ULift.up t)

/-- The equivalence at all three stages, with maps determined by the exact
equivalence on spans, by realization, and by postcomposition on based loops. -/
structure Comparison (e : C ≌ D) (hF : C01.isExactFunctorValue A B e.functor)
    (hG : C01.isExactFunctorValue B A e.inverse) where
  q : QuillenObject A ≌ QuillenObject B
  functor_induced : C03.IsInduced hF q.functor
  inverse_induced : C03.IsInduced hG q.inverse
  forward : PointedComparison e.functor q.functor
  backward : PointedComparison e.inverse q.inverse
  bq : TopologyModelSpec.BasedHomotopyEquiv (C04.zeroVertex A) (C04.zeroVertex B)
  bq_forward : bq.forward = forward.map
  bq_backward : bq.backward = backward.map
  space : TopologyModelSpec.BasedHomotopyEquiv (C04.KBasepoint A) (C04.KBasepoint B)
  space_forward : space.forward = TopologyModelSpec.loopMap bq.forward
  space_backward : space.backward = TopologyModelSpec.loopMap bq.backward

end Equivalences

def ExactEquivalenceInvariance : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
    {A : ExactStructureData C} {B : ExactStructureData D}
    (e : C ≌ D) (hF : C01.isExactFunctorValue A B e.functor)
    (hG : C01.isExactFunctorValue B A e.inverse),
    Nonempty (Comparison e hF hG)

/-- Two models of a common exact category, carrying the structures transported
by the given exact equivalences. The ambient category may be large. -/
def SmallModelIndependence : Prop :=
  ∀ {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
    {E : Type w} [Category.{z} E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData C) (B : ExactStructureData D) (T : ExactStructureData E)
    (e : C ≌ E) (e' : D ≌ E),
    C01.isExactFunctorValue A T e.functor → C01.isExactFunctorValue T A e.inverse →
    C01.isExactFunctorValue B T e'.functor → C01.isExactFunctorValue T B e'.inverse →
    ∃ (hF : C01.isExactFunctorValue A B (e.trans e'.symm).functor)
      (hG : C01.isExactFunctorValue B A (e.trans e'.symm).inverse),
      Nonempty (Comparison (e.trans e'.symm) hF hG)

open C02SmallModels

/-- The fixed projective model, with its split exact structure, compares with
every exact model of the same category of finite right projectives. -/
def ProjectiveModels : Prop :=
  FiniteProjectivesEssentiallySmall.{u,v} ∧
  ∀ (R : Type u) [Ring R],
    let F := projectiveComparison.{u,v} R
    ∃ e : F.IsEquivalence,
      letI := e
      ∃ (h : HasFiniteBiproducts (SmallFiniteProjective R))
        (k : HasFiniteBiproducts (Specs.FiniteProjective.{u,max u v} R)),
        letI := h
        letI := k
        ∃ (A : ExactStructureData (SmallFiniteProjective R))
          (B : ExactStructureData (Specs.FiniteProjective.{u,max u v} R)),
          (∀ S : ShortComplex (SmallFiniteProjective R),
            (A.IsConflation S ↔ Nonempty S.Splitting) ∧
            (A.IsConflation S ↔ (S.map (F ⋙ Specs.inclusion R)).ShortExact)) ∧
          (∀ S : ShortComplex (Specs.FiniteProjective.{u,max u v} R),
            (B.IsConflation S ↔ Nonempty S.Splitting) ∧
            (B.IsConflation S ↔ (S.map (Specs.inclusion R)).ShortExact)) ∧
          C01.isExactFunctorValue A B F ∧ C01.isExactFunctorValue B A F.inv ∧
          ∀ {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
            (T : ExactStructureData D) (e' : D ≌ Specs.FiniteProjective.{u,max u v} R),
            C01.isExactFunctorValue T B e'.functor → C01.isExactFunctorValue B T e'.inverse →
            ∃ (hF : C01.isExactFunctorValue A T (F.asEquivalence.trans e'.symm).functor)
              (hG : C01.isExactFunctorValue T A (F.asEquivalence.trans e'.symm).inverse),
              Nonempty (Comparison (F.asEquivalence.trans e'.symm) hF hG)

/-- For a right Noetherian ring the fixed finite-module model and the ambient
finite-module category are abelian with the inherited usual exact structures. -/
def ModuleModels : Prop :=
  FiniteModulesEssentiallySmall.{u,v} ∧
  ∀ (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ],
    let E := C02Modules.finiteModuleCategoryValue.{u,max u v} R
    let F := moduleComparison.{u,v} R
    ∃ e : F.IsEquivalence,
      letI := e
      ∃ (a : Abelian (SmallFiniteModule R)) (b : Abelian E),
        letI := a
        letI := b
        letI : HasFiniteProducts (SmallFiniteModule R) := a.has_finite_products
        letI : HasFiniteProducts E := b.has_finite_products
        letI : HasFiniteBiproducts (SmallFiniteModule R) := HasFiniteBiproducts.of_hasFiniteProducts
        letI : HasFiniteBiproducts E := HasFiniteBiproducts.of_hasFiniteProducts
        ∃ (A : ExactStructureData (SmallFiniteModule R)) (B : ExactStructureData E),
          (∀ S : ShortComplex (SmallFiniteModule R),
            (A.IsConflation S ↔ S.ShortExact) ∧
            (A.IsConflation S ↔ (S.map (F ⋙ C02Modules.inclusionValue R)).ShortExact)) ∧
          (∀ S : ShortComplex E,
            (B.IsConflation S ↔ S.ShortExact) ∧
            (B.IsConflation S ↔ (S.map (C02Modules.inclusionValue R)).ShortExact)) ∧
          C01.isExactFunctorValue A B F ∧ C01.isExactFunctorValue B A F.inv ∧
          ∀ {D : Type u'} [Category.{v'} D] [Preadditive D] [HasFiniteBiproducts D]
            (T : ExactStructureData D) (e' : D ≌ E),
            C01.isExactFunctorValue T B e'.functor → C01.isExactFunctorValue B T e'.inverse →
            ∃ (hF : C01.isExactFunctorValue A T (F.asEquivalence.trans e'.symm).functor)
              (hG : C01.isExactFunctorValue T A (F.asEquivalence.trans e'.symm).inverse),
              Nonempty (Comparison (F.asEquivalence.trans e'.symm) hF hG)

end KTheoryFoundations.Specs.C02Size
