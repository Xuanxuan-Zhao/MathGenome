import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenKSpace
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.MarkedQuotientObjects
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.QuillenB
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.FiberGroups

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory Simplicial Topology unitInterval ZeroObject Topology.Homotopy

noncomputable section

universe u

namespace KTheoryFoundations.Specs.D04

open C04 D04Serre D04Marked TopologyModelSpec FiberGroupSpec
attribute [local instance] Abelian.hasFiniteBiproducts C03.categoryValue

section FiberSequence

variable {W X Y : Type u} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  {w : W} {x : X} {y : Y}
  {i : BasedMap w x} {s : BasedMap x y}

/-- The degree-lowering boundary after identifying the delooped fiber. -/
structure ExactSequence (c : BasedMap w (fiberBasepoint s)) where
  boundary : ∀ n, PiSucc (n + 1) y →* PiSucc n w
  boundary_on_cubes : ∀ n (p : Cubes (n + 2) y),
    piSuccMap n c (boundary n (Quotient.mk _ p)) =
      Quotient.mk _ ((cubesMap (n + 1) (loopsToFiber s)).map (cubeShift (n + 1) p))
  exact_at_quotient : ∀ n, PointedExact (piSuccMap (n + 1) s) (boundary n) 1
  exact_at_subcategory : ∀ n, PointedExact (boundary n) (piSuccMap n i) 1
  exact_at_ambient : ∀ n, PointedExact (piSuccMap n i) (piSuccMap n s) 1
  surjective_at_zero : Function.Surjective (piSuccMap 0 s)

end FiberSequence

section Serre

variable {A : Type u} [SmallCategory A] [Abelian A]
  {P : ObjectProperty A} [P.IsSerreClass]
  [HasFiniteBiproducts (subcategory P)]
  {EA : ExactStructureData A} {EB : ExactStructureData (subcategory P)}
  {ED : ExactStructureData (quotient P)}
  {hi : C01.isExactFunctorValue EB EA (inclusion P)}
  {hs : C01.isExactFunctorValue EA ED (quotientFunctor P)}

/-- The delooped comparison comes from the isomorphism marking of the zero
composite. Its loop comparison transposes the two path parameters. -/
structure LocalizationData (inc : ExactMaps hi) (S : ExactMaps hs) where
  lift : QuillenObject EB ⥤ StructuredArrow (⟨C01.zeroObjectValue ED⟩ : QuillenObject ED) S.q.pointed
  lift_projection : lift ⋙ StructuredArrow.proj _ S.q.pointed = inc.q.pointed
  marking_is_iso : ∀ b, IsIso (lift.obj b).hom
  delooped : BasedMap (zeroVertex EB) (fiberBasepoint S.bq)
  delooped_weak : IsWeakEquivalence delooped.map
  delooped_projection : (fiberProjection S.bq.map (zeroVertex ED)).comp
    delooped.map = inc.bq.map
  delooped_path : ∀ z : realization.obj (nerve (StructuredArrow
      (⟨C01.zeroObjectValue ED⟩ : QuillenObject ED) S.q.pointed) ⊗ Δ[1]),
    ∀ b : BQ EB,
    realization.map (fst _ (Δ[1] : SSet)) z = classifyingSpace.map lift.toCatHom b →
    (delooped.map b).val.2 (unitInterval.symm ((SSet.stdSimplex.toTopObjIsoI.hom
      (realization.map (snd _ (Δ[1] : SSet)) z)).down)) =
      realization.map (QuillenBSpec.commaCylinder S.q.pointed _) z
  comparison : BasedMap (KBasepoint EB) (fiberBasepoint S.space)
  comparison_weak : IsWeakEquivalence comparison.map
  comparison_projection : (fiberProjection S.space.map (KBasepoint ED)).comp
    comparison.map = inc.space.map
  comparison_path : ∀ (p : KSpace EB) (t r : unitInterval),
    (comparison.map p).val.2 t r = (delooped.map (p r)).val.2 t
  groups : ExactSequence (i := inc.bq) delooped

end Serre

/-- The boundary commutes with the maps of the sequence induced by a based
square and its compatible map of fibers. -/
def BoundaryNatural : Prop :=
  ∀ {W X Y W' X' Y' : Type u} [TopologicalSpace W] [TopologicalSpace X]
      [TopologicalSpace Y] [TopologicalSpace W'] [TopologicalSpace X'] [TopologicalSpace Y']
      {w : W} {x : X} {y : Y} {w' : W'} {x' : X'} {y' : Y'}
      {i : BasedMap w x} {s : BasedMap x y} {i' : BasedMap w' x'} {s' : BasedMap x' y'}
      {c : BasedMap w (fiberBasepoint s)} {c' : BasedMap w' (fiberBasepoint s')}
      (L : ExactSequence (i := i) c) (L' : ExactSequence (i := i') c')
      (_hc' : ∀ n, Function.Injective (piSuccMap n c'))
      (a : BasedMap x x') (b : BasedMap y y') (d : BasedMap w w')
      (h : b.map.comp s.map = s'.map.comp a.map)
      (_ : (squareFiberMap a b h).map.comp c.map = c'.map.comp d.map)
      (n : ℕ) (v : PiSucc (n + 1) y),
    piSuccMap n d (L.boundary n v) = L'.boundary n (piSuccMap (n + 1) b v)

/-- The usual exact structures and their localization sequence for a Serre pair. -/
structure SerreModel {A : Type u} [SmallCategory A] [Abelian A]
    (P : ObjectProperty A) [P.IsSerreClass] [HasFiniteBiproducts (subcategory P)] where
  ambient : ExactStructureData A
  sub : ExactStructureData (subcategory P)
  quot : ExactStructureData (quotient P)
  ambient_usual : Usual ambient
  sub_usual : Usual sub
  quot_usual : Usual quot
  hi : C01.isExactFunctorValue sub ambient (inclusion P)
  hs : C01.isExactFunctorValue ambient quot (quotientFunctor P)
  incl : ExactMaps hi
  proj : ExactMaps hs
  data : LocalizationData incl proj

/-- Localization for every Serre subcategory of every small abelian category. -/
def Localization : Prop :=
  ∀ {A : Type u} [SmallCategory A] [Abelian A] (P : ObjectProperty A) [P.IsSerreClass],
    ∃ hB : HasFiniteBiproducts (subcategory P),
    letI := hB
    Nonempty (SerreModel P)

section Naturality

variable {A A' : Type u} [SmallCategory A] [Abelian A] [SmallCategory A'] [Abelian A']
  {P : ObjectProperty A} [P.IsSerreClass] {P' : ObjectProperty A'} [P'.IsSerreClass]
  [HasFiniteBiproducts (subcategory P)] [HasFiniteBiproducts (subcategory P')]

/-- The restriction of a functor that carries the first Serre class to the second. -/
abbrev restrict (F : A ⥤ A') (h : ∀ X, P X → P' (F.obj X)) :
    subcategory P ⥤ subcategory P' :=
  P'.lift (inclusion P ⋙ F) (fun X => h X.obj X.property)

/-- The three maps on the exact categories of a map of Serre pairs. The
quotient map is the exact descent along the localization functor. -/
structure PairAction (M : SerreModel P) (N : SerreModel P') (F : A ⥤ A')
    (h : ∀ X, P X → P' (F.obj X))
    (hF : C01.isExactFunctorValue M.ambient N.ambient F) where
  quotientMap : quotient P ⥤ quotient P'
  descent : quotientFunctor P ⋙ quotientMap ≅ F ⋙ quotientFunctor P'
  subExact : C01.isExactFunctorValue M.sub N.sub (restrict F h)
  quotientExact : C01.isExactFunctorValue M.quot N.quot quotientMap
  ambientMaps : ExactMaps hF
  subMaps : ExactMaps subExact
  quotientMaps : ExactMaps quotientExact

/-- Every exact functor of Serre pairs induces exact functors on the Serre
subcategories and their quotients. -/
def PairActionExists : Prop :=
  ∀ {A A' : Type u} [SmallCategory A] [Abelian A] [SmallCategory A'] [Abelian A']
    {P : ObjectProperty A} [P.IsSerreClass] {P' : ObjectProperty A'} [P'.IsSerreClass]
    [HasFiniteBiproducts (subcategory P)] [HasFiniteBiproducts (subcategory P')]
    (M : SerreModel P) (N : SerreModel P') (F : A ⥤ A')
    (h : ∀ X, P X → P' (F.obj X))
    (hF : C01.isExactFunctorValue M.ambient N.ambient F),
    Nonempty (PairAction M N F h hF)

/-- Naturality for the actual restriction and exact descent of a map of Serre
pairs, with the classifying-space representatives allowed by C04. -/
def SerreNaturality : Prop :=
  ∀ {A A' : Type u} [SmallCategory A] [Abelian A] [SmallCategory A'] [Abelian A']
    {P : ObjectProperty A} [P.IsSerreClass] {P' : ObjectProperty A'} [P'.IsSerreClass]
    [HasFiniteBiproducts (subcategory P)] [HasFiniteBiproducts (subcategory P')]
    (M : SerreModel P) (N : SerreModel P') (F : A ⥤ A')
    (h : ∀ X, P X → P' (F.obj X))
    (hF : C01.isExactFunctorValue M.ambient N.ambient F)
    (a : PairAction M N F h hF) (n : ℕ),
    (a.subMaps.group n).comp (M.data.groups.boundary n) =
      (N.data.groups.boundary n).comp (a.quotientMaps.group (n + 1)) ∧
    (a.ambientMaps.group n).comp (M.incl.group n) =
      (N.incl.group n).comp (a.subMaps.group n) ∧
    (a.quotientMaps.group n).comp (M.proj.group n) =
      (N.proj.group n).comp (a.ambientMaps.group n)

end Naturality

end KTheoryFoundations.Specs.D04
