import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenCategory
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models

/-! The pointed Q-model and the cubical specifications of its delooping maps. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped unitInterval Topology

namespace KTheoryFoundations.Specs.C04

universe u v

variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

attribute [local instance] C03.categoryValue

abbrev BQ (A : ExactStructureData E) : TopCat.{max u v} :=
  TopologyModelSpec.classifyingSpace.obj (Cat.of (QuillenObject A))

def zeroVertex (A : ExactStructureData E) : BQ A :=
  TopologyModelSpec.classifyingVertex (⟨C01.zeroObjectValue A⟩ : QuillenObject A)

abbrev KSpace (A : ExactStructureData E) :=
  TopologyModelSpec.Loops (zeroVertex A)

abbrev KBasepoint (A : ExactStructureData E) : KSpace A :=
  TopologyModelSpec.loopBasepoint (zeroVertex A)

abbrev KGroup (A : ExactStructureData E) (n : ℕ) :=
  TopologyModelSpec.PiSucc n (zeroVertex A)

/-- Path components of the compact-open loop space are endpoint-relative
homotopy classes of based loops. -/
def componentLoopEquiv {X : Type u} [TopologicalSpace X] (x : X) :
    ZerothHomotopy (Path x x) ≃ FundamentalGroup X x := by
  let e : ZerothHomotopy (Path x x) ≃ Path.Homotopic.Quotient x x :=
    Quotient.congr (Equiv.refl _) fun p q => by
      change Joined p q ↔ p.Homotopic q
      constructor
      · rintro ⟨a⟩
        exact ⟨{
          toFun := fun t => a t.1 t.2
          continuous_toFun := Path.continuous_uncurry_iff.mpr a.continuous
          map_zero_left := fun t => congrArg (fun d : Path x x => d t) a.source
          map_one_left := fun t => congrArg (fun d : Path x x => d t) a.target
          prop' := by
            intro s t ht
            rcases ht with h | h
            · change t = 0 at h
              simp [h]
            · change t = 1 at h
              simp [h] }⟩
      · rintro ⟨H⟩
        refine ⟨⟨⟨H.eval, Path.continuous_uncurry_iff.mp ?_⟩,
          H.eval_zero, H.eval_one⟩⟩
        exact H.continuous
  exact e.trans (CategoryTheory.End.homEquiv (X := FundamentalGroupoid.mk x)).symm

/-- The degree-zero group is carried by path components, with multiplication
induced by loop concatenation (the later loop is the left factor). -/
instance loopComponentGroup {X : Type u} [TopologicalSpace X] (x : X) :
    Group (ZerothHomotopy (Path x x)) := (componentLoopEquiv x).group

def ComponentProduct : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {x : X} (p q : Path x x),
    ZerothHomotopy.mk p * ZerothHomotopy.mk q = ZerothHomotopy.mk (q.trans p)

/-- Delooping in degree zero sends a loop component to the class of the
same loop and is natural for pointed continuous maps. -/
def ZeroAdjunction : Prop :=
  ∃ e : ∀ {X : Type u} [TopologicalSpace X] (x : X),
      ZerothHomotopy (Path x x) ≃* TopologyModelSpec.PiSucc 0 x,
    (∀ {X : Type u} [TopologicalSpace X] {x : X} (p : Path x x),
      TopologyModelSpec.piOneIso x (e x (ZerothHomotopy.mk p)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) ∧
    ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
      (f : TopologyModelSpec.BasedMap x y) (a : ZerothHomotopy (Path x x)),
      e y (TopologyModelSpec.piZeroMap (TopologyModelSpec.loopMap f).map a) =
        TopologyModelSpec.piSuccMap 0 f (e x a)

/-- Positive-degree delooping is given by evaluating the loop on the last
coordinate. The comparison commutes with the appropriate group homomorphisms. -/
def PositiveAdjunction : Prop :=
  ∃ e : ∀ {X : Type u} [TopologicalSpace X] (x : X) (n : ℕ),
      TopologyModelSpec.PiSucc n (Path.refl x) ≃* TopologyModelSpec.PiSucc (n + 1) x,
    (∀ {X : Type u} [TopologicalSpace X] {x : X} {n : ℕ}
        (p : P202Specs.Topology.CubeMap (n + 1) (Path.refl x))
        (q : P202Specs.Topology.CubeMap (n + 2) x),
        (∀ t : Fin (n + 2) → I, q t = p (Fin.init t) (t (Fin.last (n + 1)))) →
        e x n (Quotient.mk _ p) = Quotient.mk _ q) ∧
    ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
      (f : TopologyModelSpec.BasedMap x y) (n : ℕ),
      (e y n).toMonoidHom.comp (TopologyModelSpec.piSuccMap n (TopologyModelSpec.loopMap f)) =
        (TopologyModelSpec.piSuccMap (n + 1) f).comp (e x n).toMonoidHom

section Functoriality

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D]

/-- Data specifying the point correction on the Q-category of an exact functor. -/
structure PointedQAction (A : ExactStructureData E) (B : ExactStructureData D)
    (F : E ⥤ D) (hF : C01.isExactFunctorValue A B F) where
  underlying : QuillenObject A ⥤ QuillenObject B
  underlying_induced : C03.IsInduced hF underlying
  pointed : QuillenObject A ⥤ QuillenObject B
  point_eq : pointed.obj ⟨C01.zeroObjectValue A⟩ = ⟨C01.zeroObjectValue B⟩
  comparison : underlying ≅ pointed
  zeroIso : F.obj (C01.zeroObjectValue A) ≅ C01.zeroObjectValue B
  comparison_at_zero :
    HEq (comparison.hom.app ⟨C01.zeroObjectValue A⟩)
      (C03.spanClass (C03.isoSpanValue B zeroIso))

variable {A : ExactStructureData E} {B : ExactStructureData D} {F : E ⥤ D}
  {hF : C01.isExactFunctorValue A B F}

/-- The classifying-space map of the strictly pointed representative. -/
abbrev bqUnderlyingMap (a : PointedQAction A B F hF) : C(BQ A, BQ B) :=
  (TopologyModelSpec.classifyingSpace.map a.pointed.toCatHom).hom

/-- The geometric map, its loop map, and the induced homomorphisms
all come from the same corrected Q-functor. -/
structure ExactMaps (hF : C01.isExactFunctorValue A B F) where
  q : PointedQAction A B F hF
  bq : TopologyModelSpec.BasedMap (zeroVertex A) (zeroVertex B)
  space : TopologyModelSpec.BasedMap (KBasepoint A) (KBasepoint B)
  group : ∀ n, KGroup A n →* KGroup B n
  bq_formula : bq.map = bqUnderlyingMap q
  space_formula : space = TopologyModelSpec.loopMap bq
  group_formula : ∀ n, group n = TopologyModelSpec.piSuccMap n bq
  pointing :
    ∃ H : ((TopologyModelSpec.classifyingSpace.map q.underlying.toCatHom).hom).Homotopy bq.map,
      ∀ t : I, H (t, zeroVertex A) =
        TopologyModelSpec.edgePathMap
          (nerve.edgeMk (q.comparison.hom.app ⟨C01.zeroObjectValue A⟩)) (ULift.up t)

set_option linter.checkUnivs false in
/-- Exact functors act on the based homotopy type and in each nonnegative degree.
The identity and composition laws concern the same maps as the geometric formulas. -/
def ExactFunctorialAction : Prop :=
  ∃ M : ∀ {E D : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
      [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D]
      {A : ExactStructureData E} {B : ExactStructureData D} {F : E ⥤ D}
      (hF : C01.isExactFunctorValue A B F), ExactMaps hF,
    (∀ {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
        {A : ExactStructureData E} (h : C01.isExactFunctorValue A A (𝟭 E)),
      (M h).bq.map = ContinuousMap.id _ ∧
      (M h).space.map = ContinuousMap.id _ ∧
      ∀ n, (M h).group n = MonoidHom.id _) ∧
    ∀ {E D H : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
      [Category.{v} D] [Preadditive D] [HasFiniteBiproducts D]
      [Category.{v} H] [Preadditive H] [HasFiniteBiproducts H]
      {A : ExactStructureData E} {B : ExactStructureData D} {T : ExactStructureData H}
      {F : E ⥤ D} {G : D ⥤ H}
      (hF : C01.isExactFunctorValue A B F) (hG : C01.isExactFunctorValue B T G)
      (hFG : C01.isExactFunctorValue A T (F ⋙ G)),
      (M hFG).bq.map.HomotopicRel ((M hG).bq.map.comp (M hF).bq.map) {zeroVertex A} ∧
      (M hFG).space.map.HomotopicRel ((M hG).space.map.comp (M hF).space.map) {KBasepoint A} ∧
      ∀ n, (M hFG).group n = ((M hG).group n).comp ((M hF).group n)

end Functoriality

section DefinitionTypes

set_option linter.checkUnivs false

def BQType := type_of% (@BQ)
def ZeroVertexType := type_of% (@zeroVertex)
def KSpaceType := type_of% (@KSpace)
def KBasepointType := type_of% (@KBasepoint)
def KGroupType := type_of% (@KGroup)

end DefinitionTypes
end KTheoryFoundations.Specs.C04
