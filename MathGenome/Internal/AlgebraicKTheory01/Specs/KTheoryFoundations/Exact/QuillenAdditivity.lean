import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.AdditivityQuotientMark
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenKSpace

/-! Quillen additivity for the termwise exact category of extensions. -/

open CategoryTheory CategoryTheory.Limits
open scoped Topology

universe u

namespace KTheoryFoundations.Specs.C05

open ExtensionCategoryData TopologyModelSpec

attribute [local instance] C03.categoryValue

/-- The classifying-space comparison for the actual pair of induced Q-functors. -/
def EndpointWeakEquivalence : Prop :=
  ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} [HasFiniteBiproducts (Extensions A)]
    {T : ExactStructureData (Extensions A)},
    (∀ S, T.IsConflation S ↔ termwise A S) →
    ∀ {hs : C01.isExactFunctorValue T A (source A)}
      {hq : C01.isExactFunctorValue T A (quotient A)}
      {Qs Qq : QuillenObject T ⥤ QuillenObject A},
      C03.IsInduced hs Qs → C03.IsInduced hq Qq →
        IsWeakEquivalence (classifyingSpace.map (Qs.prod' Qq).toCatHom).hom

/-- The same classifying-space map has an actual homotopy inverse. -/
def EndpointClassifyingEquivalence : Prop :=
  ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} [HasFiniteBiproducts (Extensions A)]
    {T : ExactStructureData (Extensions A)},
    (∀ S, T.IsConflation S ↔ termwise A S) →
    ∀ {hs : C01.isExactFunctorValue T A (source A)}
      {hq : C01.isExactFunctorValue T A (quotient A)}
      {Qs Qq : QuillenObject T ⥤ QuillenObject A},
      C03.IsInduced hs Qs → C03.IsInduced hq Qq →
        P202Specs.Topology.HasHomotopyInverse (classifyingSpace.map (Qs.prod' Qq).toCatHom).hom

/-- The classifying-space inverse is induced by the split exact sequence functor,
using the degreewise identification of the two Q-factors. -/
def SplitClassifyingEquivalence : Prop :=
  ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} [HasFiniteBiproducts (Extensions A)]
    {T : ExactStructureData (Extensions A)} {P : ExactStructureData (E × E)},
    (∀ S, T.IsConflation S ↔ termwise A S) →
    (∀ S, P.IsConflation S ↔ productConflation A S) →
    ∀ (hs : C01.isExactFunctorValue T A (source A))
      (hq : C01.isExactFunctorValue T A (quotient A))
      (he : C01.isExactFunctorValue T P (endpoints A))
      (hj : C01.isExactFunctorValue P T (split A)),
      ∃ (Qs Qq : QuillenObject T ⥤ QuillenObject A)
        (Qj : QuillenObject P ⥤ QuillenObject T)
        (Qe : QuillenObject T ⥤ QuillenObject P)
        (Q₁ Q₂ : QuillenObject P ⥤ QuillenObject A)
        (h₁ : C01.isExactFunctorValue P A (CategoryTheory.Prod.fst E E))
        (h₂ : C01.isExactFunctorValue P A (CategoryTheory.Prod.snd E E))
        (e : QuillenObject P ≌ QuillenObject A × QuillenObject A),
        C03.IsInduced hs Qs ∧ C03.IsInduced hq Qq ∧ C03.IsInduced hj Qj ∧
        C03.IsInduced h₁ Q₁ ∧ C03.IsInduced h₂ Q₂ ∧ C03.IsInduced he Qe ∧
        e.functor = Q₁.prod' Q₂ ∧ Qe ⋙ e.functor = Qs.prod' Qq ∧
        let F := (classifyingSpace.map (Qs.prod' Qq).toCatHom).hom
        let G := (classifyingSpace.map (e.inverse ⋙ Qj).toCatHom).hom
        (G.comp F).Homotopic (ContinuousMap.id _) ∧
          (F.comp G).Homotopic (ContinuousMap.id _)

/-- Before identifying the product model with the two factor spaces, the split
section yields based inverse maps on the loop spaces at a corresponding pair
of vertices. In particular, the zero vertex may be used in the product model. -/
def SplitLoopEquivalence : Prop :=
  ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} [HasFiniteBiproducts (Extensions A)]
    {T : ExactStructureData (Extensions A)} {P : ExactStructureData (E × E)},
    (∀ S, T.IsConflation S ↔ termwise A S) →
    (∀ S, P.IsConflation S ↔ productConflation A S) →
    ∀ (_hs : C01.isExactFunctorValue T A (source A))
      (_hq : C01.isExactFunctorValue T A (quotient A))
      (he : C01.isExactFunctorValue T P (endpoints A))
      (hj : C01.isExactFunctorValue P T (split A)),
      ∃ (Qe : QuillenObject T ⥤ QuillenObject P) (Qj : QuillenObject P ⥤ QuillenObject T),
        C03.IsInduced he Qe ∧ C03.IsInduced hj Qj ∧
        ∀ z : QuillenObject P,
          ∃ (f : BasedMap (classifyingVertex (Qj.obj z)) (classifyingVertex z))
            (j : BasedMap (classifyingVertex z) (classifyingVertex (Qj.obj z)))
            (e : BasedHomotopyEquiv (loopBasepoint (classifyingVertex (Qj.obj z)))
              (loopBasepoint (classifyingVertex z))),
            f.map = (classifyingSpace.map Qe.toCatHom).hom ∧
            j.map = (classifyingSpace.map Qj.toCatHom).hom ∧
            e.forward = loopMap f ∧ e.backward = loopMap j

/-- The endpoint loop maps have a continuous right homotopy inverse on the
ordinary product of the two compact-open loop spaces. -/
def EndpointSpaceRightInverse : Prop :=
  ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} [HasFiniteBiproducts (Extensions A)]
    {T : ExactStructureData (Extensions A)},
    (∀ S, T.IsConflation S ↔ termwise A S) →
    ∀ (hs : C01.isExactFunctorValue T A (source A))
      (hq : C01.isExactFunctorValue T A (quotient A)),
      ∃ (Ms : C04.ExactMaps hs) (Mq : C04.ExactMaps hq)
        (j : C(C04.KSpace A × C04.KSpace A, C04.KSpace T)),
        ((Ms.space.map.prodMk Mq.space.map).comp j).Homotopic (ContinuousMap.id _)

/-- Endpoint evaluation and the split sequence give inverse maps on K-spaces.
The middle of the split section induces concatenation under this comparison. -/
def EndpointComparison {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} [HasFiniteBiproducts (Extensions A)]
    {T : ExactStructureData (Extensions A)} {P : ExactStructureData (E × E)}
    (hs : C01.isExactFunctorValue T A (source A))
    (hm : C01.isExactFunctorValue T A (middle A))
    (hq : C01.isExactFunctorValue T A (quotient A))
    (hj : C01.isExactFunctorValue P T (split A)) : Prop :=
  ∃ (Ms : C04.ExactMaps hs) (Mm : C04.ExactMaps hm) (Mq : C04.ExactMaps hq) (Mj : C04.ExactMaps hj)
    (h₁ : C01.isExactFunctorValue P A (CategoryTheory.Prod.fst E E))
    (h₂ : C01.isExactFunctorValue P A (CategoryTheory.Prod.snd E E))
    (M₁ : C04.ExactMaps h₁) (M₂ : C04.ExactMaps h₂)
    (k : C(C04.KSpace A × C04.KSpace A, C04.KSpace P)),
    let e := M₁.space.map.prodMk M₂.space.map
    let f := Ms.space.map.prodMk Mq.space.map
    let g := Mj.space.map.comp k
    (k.comp e).Homotopic (ContinuousMap.id _) ∧
    (e.comp k).Homotopic (ContinuousMap.id _) ∧
    (g.comp f).Homotopic (ContinuousMap.id _) ∧
    (f.comp g).Homotopic (ContinuousMap.id _) ∧
    (Mm.space.map.comp g).Homotopic ⟨fun p => p.1.trans p.2, Path.continuous_trans⟩

/-- The comparison for any exact structures with the specified termwise conflations. -/
def EndpointSpaceEquivalence : Prop :=
  ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    {A : ExactStructureData E} [HasFiniteBiproducts (Extensions A)]
    {T : ExactStructureData (Extensions A)} {P : ExactStructureData (E × E)},
    (∀ S, T.IsConflation S ↔ termwise A S) →
    (∀ S, P.IsConflation S ↔ productConflation A S) →
    ∀ (hs : C01.isExactFunctorValue T A (source A))
      (hm : C01.isExactFunctorValue T A (middle A))
      (hq : C01.isExactFunctorValue T A (quotient A))
      (hj : C01.isExactFunctorValue P T (split A)),
      EndpointComparison hs hm hq hj

/-- Every small exact category has the comparison with its termwise exact
category of extensions and its termwise exact product. -/
def ExtensionAdditivity : Prop :=
  ∀ {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    (A : ExactStructureData E),
    ∃ h : HasFiniteBiproducts (Extensions A), letI := h
      ∃ (T : ExactStructureData (Extensions A)) (P : ExactStructureData (E × E)),
        (∀ S, T.IsConflation S ↔ termwise A S) ∧
        (∀ S, P.IsConflation S ↔ productConflation A S) ∧
        ∃ (hs : C01.isExactFunctorValue T A (source A))
          (hm : C01.isExactFunctorValue T A (middle A))
          (hq : C01.isExactFunctorValue T A (quotient A))
          (hj : C01.isExactFunctorValue P T (split A)),
          EndpointComparison hs hm hq hj

section NaturalSequence

variable {D E : Type u} [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
  [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
  {A : ExactStructureData E} {F₁ F₂ F₃ : D ⥤ E}

/-- The short complex at an object of an objectwise short exact natural sequence. -/
def naturalRow (i : F₁ ⟶ F₂) (p : F₂ ⟶ F₃)
    (w : ∀ X, i.app X ≫ p.app X = 0) (X : D) : ShortComplex E :=
  ShortComplex.mk (i.app X) (p.app X) (w X)

/-- An admissibly exact sequence factors through the extension category, with each
arrow given by the three components of the original functors. -/
def NaturalExtensionFunctor : Prop :=
  ∀ {D E : Type u} [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
    [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    {B : ExactStructureData D} {A : ExactStructureData E}
    [HasFiniteBiproducts (Extensions A)] {T : ExactStructureData (Extensions A)},
    (∀ S, T.IsConflation S ↔ termwise A S) →
    ∀ {F₁ F₂ F₃ : D ⥤ E}
      (i : F₁ ⟶ F₂) (p : F₂ ⟶ F₃) (w : ∀ X, i.app X ≫ p.app X = 0),
      (∀ X, A.IsConflation (naturalRow i p w X)) →
      C01.isExactFunctorValue B A F₁ → C01.isExactFunctorValue B A F₂ →
      C01.isExactFunctorValue B A F₃ →
      ∃ L : D ⥤ Extensions A,
        (∀ X, (L.obj X).obj = naturalRow i p w X) ∧
        L ⋙ source A = F₁ ∧ L ⋙ middle A = F₂ ∧ L ⋙ quotient A = F₃ ∧
        C01.isExactFunctorValue B T L

end NaturalSequence

/-- The middle-term map is homotopic to the pointwise concatenation of the
two endpoint loop maps on the actual K-spaces. -/
def NaturalSpaceAdditivity : Prop :=
  ∀ {D E : Type u} [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
    [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    {B : ExactStructureData D} {A : ExactStructureData E} {F₁ F₂ F₃ : D ⥤ E}
    (i : F₁ ⟶ F₂) (p : F₂ ⟶ F₃) (w : ∀ X, i.app X ≫ p.app X = 0),
    (∀ X, A.IsConflation (naturalRow i p w X)) →
    ∀ (h₁ : C01.isExactFunctorValue B A F₁) (h₂ : C01.isExactFunctorValue B A F₂)
      (h₃ : C01.isExactFunctorValue B A F₃),
      ∃ (M₁ : C04.ExactMaps h₁) (M₂ : C04.ExactMaps h₂) (M₃ : C04.ExactMaps h₃),
        M₂.space.map.Homotopic
          ⟨fun a => (M₁.space.map a).trans (M₃.space.map a),
            Path.continuous_trans.comp (M₁.space.map.continuous.prodMk M₃.space.map.continuous)⟩

/-- The group homomorphisms induced by the given natural sequence add in every degree. -/
def NaturalGroupAdditivity : Prop :=
  ∀ {D E : Type u} [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
    [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    {B : ExactStructureData D} {A : ExactStructureData E} {F₁ F₂ F₃ : D ⥤ E}
    (i : F₁ ⟶ F₂) (p : F₂ ⟶ F₃) (w : ∀ X, i.app X ≫ p.app X = 0),
    (∀ X, A.IsConflation (naturalRow i p w X)) →
    ∀ (h₁ : C01.isExactFunctorValue B A F₁) (h₂ : C01.isExactFunctorValue B A F₂)
      (h₃ : C01.isExactFunctorValue B A F₃),
      ∃ (M₁ : C04.ExactMaps h₁) (M₂ : C04.ExactMaps h₂) (M₃ : C04.ExactMaps h₃),
        ∀ n (a : C04.KGroup B n), M₂.group n a = M₁.group n a * M₃.group n a

/-- The sequence additivity homotopy and all degreewise addition formulas use
the same exact-functor actions. -/
def NaturalAdditivity : Prop :=
  ∀ {D E : Type u} [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
    [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    {B : ExactStructureData D} {A : ExactStructureData E} {F₁ F₂ F₃ : D ⥤ E}
    (i : F₁ ⟶ F₂) (p : F₂ ⟶ F₃) (w : ∀ X, i.app X ≫ p.app X = 0),
    (∀ X, A.IsConflation (naturalRow i p w X)) →
    ∀ (h₁ : C01.isExactFunctorValue B A F₁) (h₂ : C01.isExactFunctorValue B A F₂)
      (h₃ : C01.isExactFunctorValue B A F₃),
      ∃ (M₁ : C04.ExactMaps h₁) (M₂ : C04.ExactMaps h₂) (M₃ : C04.ExactMaps h₃),
        M₂.space.map.Homotopic
          ⟨fun a => (M₁.space.map a).trans (M₃.space.map a),
            Path.continuous_trans.comp (M₁.space.map.continuous.prodMk M₃.space.map.continuous)⟩ ∧
        ∀ n (a : C04.KGroup B n), M₂.group n a = M₁.group n a * M₃.group n a

end KTheoryFoundations.Specs.C05
