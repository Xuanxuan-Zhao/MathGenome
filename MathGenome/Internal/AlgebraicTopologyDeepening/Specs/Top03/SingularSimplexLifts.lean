import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CoveringLifting
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.SingularChains

open CategoryTheory Opposite Convexity
open scoped Simplicial unitInterval
open P202Specs.SingularChains (Simplex simplexEquiv)
open P202Specs.Topology (Covering)

noncomputable section

namespace Top03.SingularSimplexLifts

universe u v u' v'

abbrev StandardSimplex (n : ℕ) := StdSimplex ℝ (Fin (n + 1))

variable {E : TopCat.{u}} {X : TopCat.{v}} {E' : TopCat.{u'}} {X' : TopCat.{v'}}
  {n m : ℕ}

/-- Ordered vertices in the native singular-simplex model. -/
def vertex (s : Simplex X n) (i : Fin (n + 1)) : X :=
  simplexEquiv X n s (StdSimplex.single i)

/-- The affine point at time `t` on the segment from `x` to `y`. -/
def segmentPoint (x y : StandardSimplex n) (t : unitInterval) : StandardSimplex n :=
  convexCombPair (R := ℝ) (unitInterval.symm t) t
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) x y

/-- The oriented affine edge, including the constant edge when `i = j`. -/
def edge (s : Simplex X n) (i j : Fin (n + 1)) : C(unitInterval, X) :=
  (simplexEquiv X n s).comp
    ⟨segmentPoint (StdSimplex.single i) (StdSimplex.single j),
      StdSimplex.continuous_convexCombPair _ _⟩

/-- Restriction along an ordered map of vertices. An injective ordered map
gives the corresponding face. -/
def restrict (φ : ⦋m⦌ ⟶ ⦋n⦌) (s : Simplex X n) : Simplex X m :=
  (TopCat.toSSet.obj X).map φ.op s

/-- Postcomposition of a native simplex by a continuous map. -/
def postcompose (a : C(X, X')) (s : Simplex X n) : Simplex X' n :=
  (simplexEquiv X' n).symm (a.comp (simplexEquiv X n s))

/-- A simplex in the total space projects to the specified base simplex. -/
def IsLift (p : E → X) (s : Simplex X n) (lift : Simplex E n) : Prop :=
  ∀ x, p (simplexEquiv E n lift x) = simplexEquiv X n s x

abbrev Lifts (p : E → X) (s : Simplex X n) := {lift : Simplex E n // IsLift p s lift}

abbrev Fiber (p : E → X) (x : X) := {e : E // p e = x}

/-- The indexing map on the entire set of lifts of a simplex. -/
def initialLift (p : E → X) (s : Simplex X n) (lift : Lifts p s) :
    Fiber p (vertex s 0) :=
  ⟨vertex lift.val 0, lift.property (StdSimplex.single 0)⟩

/-- The map on lifts induced by a commuting square of continuous maps. -/
def mapLifts (p : E → X) (p' : E' → X') (a : C(E, E')) (b : C(X, X'))
    (h : ∀ e, p' (a e) = b (p e)) (s : Simplex X n) :
    Lifts p s → Lifts p' (postcompose b s) :=
  fun lift => ⟨postcompose a lift.val, by
    intro x
    simp only [postcompose, Equiv.apply_symm_apply, ContinuousMap.comp_apply]
    rw [h, lift.property x]⟩

/-- The map on first-vertex fibers induced by the same square. -/
def mapInitialFiber (p : E → X) (p' : E' → X') (a : C(E, E')) (b : C(X, X'))
    (h : ∀ e, p' (a e) = b (p e)) (s : Simplex X n) :
    Fiber p (vertex s 0) → Fiber p' (vertex (postcompose b s) 0) :=
  fun e => ⟨a e.val, by
    simp only [vertex, postcompose, Equiv.apply_symm_apply, ContinuousMap.comp_apply]
    exact (h e.val).trans (congrArg (fun x => b x) e.property)⟩

namespace Expected

def existsUniqueLift : Prop :=
  ∀ {E : TopCat.{u}} {X : TopCat.{v}} (p : E → X), Covering p →
    ∀ {n : ℕ} (s : Simplex X n) (e : E), p e = vertex s 0 →
      ∃! lift : Simplex E n, IsLift p s lift ∧ vertex lift 0 = e

def initialLiftBijective : Prop :=
  ∀ {E : TopCat.{u}} {X : TopCat.{v}} (p : E → X), Covering p →
    ∀ {n : ℕ} (s : Simplex X n), Function.Bijective (initialLift p s)

def edgeLiftEndpoint : Prop :=
  ∀ {E : TopCat.{u}} {X : TopCat.{v}} (p : E → X), Covering p →
    ∀ {n : ℕ} (s : Simplex X n) (lift : Lifts p s) (j : Fin (n + 1))
      (L : C(unitInterval, E)), (∀ t, p (L t) = edge s 0 j t) →
        L 0 = vertex lift.val 0 → L 1 = vertex lift.val j

def identityEdgeLift : Prop :=
  ∀ {E : TopCat.{u}} {X : TopCat.{v}} (p : E → X), Covering p →
    ∀ {n : ℕ} (s : Simplex X n) (e : E), p e = vertex s 0 →
      ∀ (L : C(unitInterval, E)), (∀ t, p (L t) = edge s 0 0 t) →
        L 0 = e → ∀ t, L t = e

/-- On an ordered face, the first lift is transported along the original edge
from vertex zero to the first retained vertex. -/
def restrictLift : Prop :=
  ∀ {E : TopCat.{u}} {X : TopCat.{v}} (p : E → X), Covering p →
    ∀ {n m : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) (s : Simplex X n) (lift : Lifts p s)
      (L : C(unitInterval, E)), (∀ t, p (L t) = edge s 0 (φ.toOrderHom 0) t) →
        L 0 = vertex lift.val 0 → ∀ r : Simplex E m,
          (IsLift p (restrict φ s) r ∧ vertex r 0 = L 1) ↔ r = restrict φ lift.val

def initialLiftNatural : Prop :=
  ∀ {E : TopCat.{u}} {X : TopCat.{v}} {E' : TopCat.{u'}} {X' : TopCat.{v'}}
    (p : E → X) (p' : E' → X') (a : C(E, E')) (b : C(X, X'))
    (h : ∀ e, p' (a e) = b (p e)) {n : ℕ} (s : Simplex X n) (lift : Lifts p s),
      initialLift p' (postcompose b s) (mapLifts p p' a b h s lift) =
        mapInitialFiber p p' a b h s (initialLift p s lift)

end Expected
end Top03.SingularSimplexLifts
