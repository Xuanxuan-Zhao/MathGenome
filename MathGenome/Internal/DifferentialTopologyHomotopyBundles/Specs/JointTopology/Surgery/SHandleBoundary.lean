import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.BoundaryClass

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace JointTopology.HandleBoundary
open CategoryTheory HomologicalComplex Set HandleData SurgeryData
open Surgery.SDeckAction.Spec Surgery.SDeckHomology.Spec
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.ChainLES
open P202Specs.RelativeFundamentalClass P202Specs.RelativeFundamentalClass.Triple

abbrev K := ordinaryFunctor.{0,0,0} ℤ ℤ

/-- Exactness with the canonical mono and epi identifies the two modules
with the kernel and cokernel, including their deck actions. -/
def computation : Prop :=
  ∀ {d k : ℕ} {L M : Closed.{0} d} {C : Cobordism L M} (T : TwoLayer C k)
    {E : Type} [TopologicalSpace E] [ConnectedSpace E] {p : E → C.W.X},
    regularCover p →
    let V := range (id : C.W.X → C.W.X)
    let D := range T.upper.old
    let A := T.upper.old '' range T.lower.old
    let S := liftedSequence p V (show A ⊆ D from image_subset_range _ _)
    let ρ := MonoidHom.id (deckGroup p)
    let i : ℤ := ↑(k+1 : ℕ)
    let j : ℤ := k
    ∃ h : DegreewiseShortExact S,
      let δ := connecting h i j (by simp [i,j])
      let f := homologyMap S.f j
      let g := homologyMap S.g i
      actsLinearly (lowerAction p ρ V A D) (action p ρ V A) j j f ∧
      actsLinearly (action p ρ V A) (action p ρ V D) i i g ∧
      actsLinearly (action p ρ V D) (lowerAction p ρ V A D) i j δ ∧
      Function.Injective g ∧ Function.Exact g δ ∧
      Function.Exact δ f ∧ Function.Surjective f ∧
      ∀ n, n ≠ i → n ≠ j → Subsingleton (S.X₂.homology n)

/-- For every characteristic pair map (in particular the lifted disk maps
of OneLayer.statement), push the positive boundary by the attaching map
restricted to the sphere and then pass to relative homology. -/
def attachingFormula : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {A D : Set X} (h : A ⊆ D)
    (e : DegreewiseShortExact (tripleSequence K h))
    (P : Pair.{0}) (c : P ⟶ boundaryPair X D),
    ∃ b : DegreewiseShortExact (sequence K P),
      ∀ i j (r : (ComplexShape.down ℤ).Rel i j),
        homologyMap (relativeMap K c) i ≫ connecting e i j r =
        connecting b i j r ≫ homologyMap (K.map c.restrict ≫
          projection K (subspacePair A D)) j

/- The same positive connecting map, with the successor index transported,
on any compact oriented collared core. -/
open P202Specs.LocalOrientation in
def outwardFormula : Prop :=
  ∀ (q : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] (B : Set M),
    IsClosed B → ∀ (c : Collar B) (AI : P202Specs.LocalOrientation.Manifold (q+1) (Interior B))
    (AB : P202Specs.LocalOrientation.Manifold q B) (o : P202Specs.LocalOrientation.Orientation ℤ AI), IsCompact (univ : Set M) →
    ∃ a : P202Specs.LocalOrientation.Orientation ℤ AB, IsOutwardNormalFirst ℤ B c q o.val a.val ∧
      ∀ b : DegreewiseShortExact (sequence K (boundaryPair M B)),
        boundaryHomSucc ℤ B b q (fundamentalClass ℤ B (q+1) o.val) =
          boundaryClass ℤ B q a.val

def atLevel {d : ℕ} {M : Closed.{0} d} {W Y : Body (d+1)} {F : Face W M}
    {G : Face Y M} {f : W.X → Y.X} (e : Extension F G f) :
    M.X → unitInterval → Y.X := by
  cases e with
  | skip => exact fun x _ => F.map x
  | strip _ s _ _ => exact fun x t => s.strip (x,t)

/-- Slide any parametrized attaching sphere back to the cut, preserving
its level coordinates. Lift the entire slide starting on any sheet. -/
def collarProjection : Prop :=
  ∀ {d : ℕ} {M : Closed.{0} d} {W Y : Body (d+1)} {F : Face W M}
    {G : Face Y M} {f : W.X → Y.X} (e : Extension F G f),
    ∀ {X B E : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace E]
      {p : E → B}, regularCover p → ∀ (j : Y.X → B), Continuous j →
      ∀ (a : X → M.X), Continuous a →
      ∀ l : C(X,E), (∀ x, p (l x) = j (G.map (a x))) →
      ∃ H : C(X × unitInterval,E), (∀ x, H (x,0) = l x) ∧
        (∀ z, p (H z) = j (atLevel e (a z.1) (unitInterval.symm z.2))) ∧
        ∀ x, p (H (x,1)) = j (f (F.map (a x)))

end JointTopology.HandleBoundary
