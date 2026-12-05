import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CoveringClassification
import Mathlib.Algebra.MonoidAlgebra.Basic
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.CWCoveringHypotheses
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.SingularSimplexLifts

noncomputable section

namespace Top03.UniversalCoverDeckAction

open CategoryTheory P202.Cellular P202Specs.Topology
open P202Specs.SingularChains (Simplex Chains chainMap boundary)
universe u v

variable {X : Type u} [TopologicalSpace X]

abbrev Cover (b : X) := SubgroupCover b (⊥ : Subgroup (Pi1 X b))
abbrev endpoint (b : X) : Cover b → X := SubgroupCover.endpoint ⊥
abbrev GroupRing (b : X) := MonoidAlgebra ℤ (FundamentalGroup X b)
abbrev CoverCat (b : X) := TopCat.of (Cover b)
abbrev CoverChains (b : X) (n : ℕ) := Chains ℤ (CoverCat b) n

/-- An endpoint-fixed path class determines a point in its endpoint fiber. -/
def pathPoint {b x : X} (a : PathClass b x) : {q : Cover b // endpoint b q = x} :=
  ⟨SubgroupCover.mkClass ⊥ a, rfl⟩

private theorem eq_of_bottom_rel {b x : X} {a c : PathClass b x}
    (h : SubgroupCover.classRel b ⊥ x a c) : a = c := by
  change ofClass (a.trans c.symm) ∈ (⊥ : Subgroup (Pi1 X b)) at h
  have hloop := congrArg pathClass (Subgroup.mem_bot.mp h)
  change a.trans c.symm = Path.Homotopic.Quotient.refl b at hloop
  have h' := congrArg (fun d : PathClass b b => d.trans c) hloop
  simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] using h'

/-- The right deck action first traverses the loop and then the path to the endpoint. -/
def rightPoint {b : X} (q : Cover b) (g : FundamentalGroup X b) : Cover b :=
  ⟨q.1, Quotient.map (fun a => g.toPath.trans a)
    (fun _ _ h => by
      obtain rfl := eq_of_bottom_rel h
      exact (SubgroupCover.classSetoid b ⊥ q.1).iseqv.refl _) q.2⟩

def DeckContinuous (b : X) : Prop :=
  ∀ g : FundamentalGroup X b, Continuous (fun q : Cover b => rightPoint q g)

def deckMap {b : X} (hc : DeckContinuous b) (g : FundamentalGroup X b) :
    C(Cover b, Cover b) :=
  ⟨fun q => rightPoint q g, hc g⟩

def rightSimplex {b : X} (hc : DeckContinuous b) {n : ℕ}
    (s : Simplex (CoverCat b) n) (g : FundamentalGroup X b) : Simplex (CoverCat b) n :=
  Top03.SingularSimplexLifts.postcompose (deckMap hc g) s

/-- Inverting the right action gives the left action used in the equivariant Hom. -/
def leftSimplex {b : X} (hc : DeckContinuous b) {n : ℕ}
    (g : FundamentalGroup X b) (s : Simplex (CoverCat b) n) : Simplex (CoverCat b) n :=
  rightSimplex hc s g⁻¹

/-- The deck chain endomorphism is the ordinary singular chain map of the deck map. -/
abbrev rightChain {b : X} (hc : DeckContinuous b) (n : ℕ)
    (g : FundamentalGroup X b) : Module.End ℤ (CoverChains b n) :=
  ((chainMap ℤ ℤ (TopCat.ofHom (deckMap hc g))).f n).hom

/-- Both coefficient actions are carried by the original integral chain groups.
The opposite ring expresses a right module and the algebra homomorphism on the
left preserves the original integral scalars. -/
structure ChainActions (b : X) (hc : DeckContinuous b) where
  right : ∀ n, (GroupRing b)ᵐᵒᵖ →+* Module.End ℤ (CoverChains b n)
  left : ∀ n, GroupRing b →ₐ[ℤ] Module.End ℤ (CoverChains b n)
  right_generator : ∀ n g,
    right n (MulOpposite.op (MonoidAlgebra.of ℤ (FundamentalGroup X b) g)) = rightChain hc n g
  left_generator : ∀ n g,
    left n (MonoidAlgebra.of ℤ (FundamentalGroup X b) g) = rightChain hc n g⁻¹
  right_int : ∀ n (k : ℤ) c,
    right n (MulOpposite.op (algebraMap ℤ (GroupRing b) k)) c = k • c
  right_boundary : ∀ n r c,
    boundary ℤ ℤ (CoverCat b) n (right (n+1) r c) =
      right n r (boundary ℤ ℤ (CoverCat b) n c)
  left_boundary : ∀ n r c,
    boundary ℤ ℤ (CoverCat b) n (left (n+1) r c) =
      left n r (boundary ℤ ℤ (CoverCat b) n c)

abbrev ChainActions.rightModule {b : X} {hc : DeckContinuous b}
    (A : ChainActions b hc) (n : ℕ) : Module (GroupRing b)ᵐᵒᵖ (CoverChains b n) :=
  Module.compHom _ (A.right n)

abbrev ChainActions.leftModule {b : X} {hc : DeckContinuous b}
    (A : ChainActions b hc) (n : ℕ) : Module (GroupRing b) (CoverChains b n) :=
  Module.compHom _ (A.left n).toRingHom

end Top03.UniversalCoverDeckAction

namespace Top03Specs.UniversalCoverDeckAction

open P202.Cellular P202Specs.Topology
open P202Specs.SingularChains (Simplex)
open Top03.UniversalCoverDeckAction
open Top03.SingularSimplexLifts
universe u v

def universalCover : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] [PreconnectedSpace X] (b : X),
    Covering (endpoint b) ∧ SimplyConnectedSpace (Cover b) ∧
    ∀ (E : Type v) [TopologicalSpace E] [ConnectedSpace E] (e : E)
      (p : PointedMap E X e b), Covering p.map →
      ∃! L : C(Cover b, E),
        (∀ q, p.map (L q) = endpoint b q) ∧ L (SubgroupCover.basepoint ⊥) = e

def pathClassBijective : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b x : X),
    Function.Bijective (pathPoint (b := b) (x := x))

def deckPathClass : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {b x : X} (a : PathClass b x)
    (g : FundamentalGroup X b),
    rightPoint (pathPoint a).val g = (pathPoint (g.toPath.trans a)).val

def rightAction : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X),
    (∀ q : Cover b, rightPoint q 1 = q) ∧
    (∀ (q : Cover b) (g h : FundamentalGroup X b),
      rightPoint (rightPoint q g) h = rightPoint q (g * h)) ∧
    (∀ (q : Cover b) (g : FundamentalGroup X b), endpoint b (rightPoint q g) = endpoint b q)

def continuousDeck : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X), DeckContinuous b

def deckHomeomorphism : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X) (g : FundamentalGroup X b),
    ∃ F : Cover b ≃ₜ Cover b, (∀ q, F q = rightPoint q g) ∧
      (∀ q, F.symm q = rightPoint q g⁻¹) ∧ (∀ q, endpoint b (F q) = endpoint b q)

def pointTorsor : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b x : X)
    (q r : {a : Cover b // endpoint b a = x}),
    ∃! g : FundamentalGroup X b, rightPoint q.val g = r.val

def simplexAction : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X) (hc : DeckContinuous b) (n : ℕ),
    (∀ s : Simplex (CoverCat b) n, rightSimplex hc s 1 = s) ∧
    (∀ (s : Simplex (CoverCat b) n) (g h : FundamentalGroup X b),
      rightSimplex hc (rightSimplex hc s g) h = rightSimplex hc s (g * h)) ∧
    (∀ (s : Simplex (TopCat.of X) n) (t : Lifts (E := CoverCat b) (endpoint b) s)
      (g : FundamentalGroup X b), IsLift (endpoint b) s (rightSimplex hc t.val g))

def simplexTorsor : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] [PreconnectedSpace X]
    (b : X) (hc : DeckContinuous b) {n : ℕ} (s : Simplex (TopCat.of X) n),
    Nonempty (Lifts (E := CoverCat b) (endpoint b) s) ∧
    ∀ t v : Lifts (E := CoverCat b) (endpoint b) s,
      ∃! g : FundamentalGroup X b, rightSimplex hc t.val g = v.val

def chainActions : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X) (hc : DeckContinuous b),
    Nonempty (ChainActions b hc)

def rightChainOnSimplex : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (b : X) (hc : DeckContinuous b) (n : ℕ)
    (s : Simplex (CoverCat b) n) (g : FundamentalGroup X b) (k : ℤ),
    rightChain hc n g (Finsupp.single s k) = Finsupp.single (rightSimplex hc s g) k

end Top03Specs.UniversalCoverDeckAction
