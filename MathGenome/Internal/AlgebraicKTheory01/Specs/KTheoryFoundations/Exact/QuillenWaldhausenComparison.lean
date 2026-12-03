import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenWaldhausenFlagComparison
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.QuillenKSpace
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Waldhausen.ConnectiveSpectrum

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Topology

universe u

namespace KTheoryFoundations.Specs.C09

open TopologyModelSpec IntervalNerveSpec C09Flags
open _root_.KTheoryFoundations.Waldhausen
open SConstructionSpec

attribute [local instance] C03.categoryValue

/-- The second simplicial direction is the nerve of the isomorphisms of strings. -/
abbrev stringDoubleNerve {E : Type u} [Category.{u} E] [Preadditive E]
    [HasFiniteBiproducts E] (A : ExactStructureData E) : BisimplicialSet.{u} :=
  Functor.uncurry.obj (simplicialStrings A ⋙ nerveFunctor)

/-- The ordinary simplicial set embedded with a constant vertical direction. -/
abbrev constantVertical (X : SSet.{u}) : BisimplicialSet.{u} :=
  CategoryTheory.Prod.fst _ _ ⋙ X

/-- A horizontal string is made constant in the isomorphism direction. -/
def constantStrings {E : Type u} [Category.{u} E] [Preadditive E]
    [HasFiniteBiproducts E] (A : ExactStructureData E) :
    constantVertical (nerve (QuillenObject A)) ⟶ stringDoubleNerve A where
  app p := ↾fun x => (Functor.const _).obj (Core.mk x)
  naturality p q f := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

/-- The point of the subdivided realization represented by the zero flag of length one. -/
abbrev subdividedZero {E : Type u} [Category.{u} E] (W : WaldhausenStructure E) :
    bisimplicialRealization.obj (horizontalPairedSubdivision.obj (doubleNerve W)) :=
  vertex (X := bisimplicialDiagonal.obj (horizontalPairedSubdivision.obj (doubleNerve W)))
    (nerveEquiv.symm (⟨zeroFlag W 1⟩ : wS W 1))

/-- The comparison of the two based spaces is induced by the paired flag map and
the constant-string section, through the common realization of the string double nerve. -/
structure SpaceComparison {E : Type u} [Category.{u} E] [Preadditive E]
    [HasFiniteBiproducts E] (A : ExactStructureData E) (W : WaldhausenStructure E)
    (p : horizontalPairedSubdivision.{u} ⋙ bisimplicialRealization ≅ bisimplicialRealization) where
  flags : C09Flags.Comparison A W
  flags_equivalence : ∀ n, (flags.degree n).IsEquivalence
  paired_point : p.hom.app (doubleNerve W) (subdividedZero W) = realizedBasepoint W
  equivalence : BasedHomotopyEquiv (realizedBasepoint W) (C04.zeroVertex A)
  diagram :
    let paired := p.hom.app (doubleNerve W)
    let comparison :=
      bisimplicialRealization.map (Functor.uncurry.map (Functor.whiskerRight
        flags.simplicialMap nerveFunctor))
    let sectionMap := bisimplicialRealization.map (constantStrings A)
    (sectionMap.hom.comp (equivalence.forward.map.comp paired.hom)).HomotopicRel
      comparison.hom {subdividedZero W}

/-- In each nonnegative degree the identification uses the forward comparison on
the unlooped spaces. The loop-space formula includes the component group in degree zero. -/
structure GroupComparison {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (e : BasedHomotopyEquiv x y) where
  groups : ∀ n, PiSucc n x ≃* PiSucc n y
  formula : ∀ n, (groups n).toMonoidHom = piSuccMap n e.forward
  components : ZerothHomotopy (Loops x) ≃* PiSucc 0 y
  components_formula : ∀ a, components a =
    (C04.componentLoopEquiv y (piZeroMap (loopMap e.forward).map a) |> (piOneIso y).symm)
  positive : ∀ n, PiSucc n (loopBasepoint x) ≃* PiSucc (n + 1) y
  positive_formula : ∃ adj : ∀ n, PiSucc n (loopBasepoint y) ≃* PiSucc (n + 1) y,
    (∀ {n : ℕ} (p : P202Specs.Topology.CubeMap (n + 1) (loopBasepoint y))
        (q : P202Specs.Topology.CubeMap (n + 2) y),
      (∀ t : Fin (n + 2) → unitInterval, q t = p (Fin.init t) (t (Fin.last (n + 1)))) →
      adj n (Quotient.mk _ p) = Quotient.mk _ q) ∧
    ∀ n, (positive n).toMonoidHom =
      (adj n).toMonoidHom.comp (piSuccMap n (loopMap e.forward))

open ConnectiveSpectrumSpec in
/-- The natural comparison for small exact categories, with the admitted exact
structure and weak equivalences given by the isomorphisms. The level-zero loop
space belongs to the connective spectrum built from the same flags. -/
def ComparisonWithQ : Prop :=
  ∃ (M : RelativeSModels.{u}),
    @ConnectiveSpectrum M ∧ @NormalizedSpectrumFunctoriality M ∧ @StableSpectrumFunctoriality M ∧
    ∃ (p : horizontalPairedSubdivision.{u} ⋙ bisimplicialRealization ≅ bisimplicialRealization)
      (H : ∀ {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
        (A : ExactStructureData E) (W : WaldhausenStructure E), Models A W →
        SpaceComparison A W p)
      (G : ∀ {E : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
        (A : ExactStructureData E) (W : WaldhausenStructure E) (hW : Models A W),
        GroupComparison (H A W hW).equivalence)
      (Q : ∀ {E D : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
        [Category.{u} D] [Preadditive D] [HasFiniteBiproducts D]
        {A : ExactStructureData E} {B : ExactStructureData D} {F : E ⥤ D}
        (hF : C01.isExactFunctorValue A B F), C04.ExactMaps hF),
      ∀ {E D : Type u} [Category.{u} E] [Preadditive E] [HasFiniteBiproducts E]
        [Category.{u} D] [Preadditive D] [HasFiniteBiproducts D]
        {A : ExactStructureData E} {B : ExactStructureData D} {F : E ⥤ D}
        (hF : C01.isExactFunctorValue A B F)
        (W : WaldhausenStructure E) (V : WaldhausenStructure D)
        (hW : Models A W) (hV : Models B V),
        ∃ h : _root_.Specs.KTheoryFoundations.Waldhausen.isExact W V F,
          let f := realizedMapStrict W V (F ⋙ normalizeZeros V)
            (exactComposite h (normalize_isExact V)) (ite_eq_left h.1)
          let e := (H A W hW).equivalence
          let d := (H B V hV).equivalence
          ((Q hF).bq.map.comp e.forward.map).HomotopicRel
            (d.forward.map.comp f.map) {realizedBasepoint W} ∧
          ((Q hF).space.map.comp (loopMap e.forward).map).HomotopicRel
            ((loopMap d.forward).map.comp (KMap W V F h).map) {KBasepoint W} ∧
          ∀ n, ((Q hF).group n).comp ((G A W hW).groups n).toMonoidHom =
            ((G B V hV).groups n).toMonoidHom.comp (piSuccMap n f)

end KTheoryFoundations.Specs.C09
