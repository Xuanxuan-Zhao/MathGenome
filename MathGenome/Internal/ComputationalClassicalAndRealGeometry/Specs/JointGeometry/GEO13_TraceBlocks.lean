import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SignTests
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Trace.Defs

namespace Specs.JointGeometry.GEO13_TraceBlocks

open Polynomial
open Specs.JointGeometry.GEO13_RCF (AdjoinI i)
open Specs.JointGeometry.GEO13_SignTests (weightedTraceForm)
open scoped BigOperators

universe u

/-- The trace of multiplication in the quadratic adjunction, in coordinates (1,i). -/
def adjoinITraceStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c d : R),
    Algebra.trace R (AdjoinI R)
      (algebraMap R (AdjoinI R) c + algebraMap R (AdjoinI R) d * i R) = 2 * c

/-- The local weighted trace matrix in the ordered basis (1,i). -/
def adjoinITraceBlockStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] (c d : R),
    let w := algebraMap R (AdjoinI R) c + algebraMap R (AdjoinI R) d * i R
    Algebra.trace R (AdjoinI R) w = 2 * c ∧
    Algebra.trace R (AdjoinI R) (w * i R) = -2 * d ∧
    Algebra.trace R (AdjoinI R) (w * i R * i R) = -2 * c

/-- The evaluation isomorphism and the orthogonal sum of its weighted trace blocks.
The positive imaginary coordinate indexes each conjugate pair once. -/
def traceBlocksStatement : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (P : R[X]), P.Monic → Squarefree P → 0 < P.natDegree →
    ∃ (s : Finset R) (t : Finset (R × R))
      (e : AdjoinRoot P ≃ₐ[R] (s → R) × (t → AdjoinI R)),
      (∀ a : R, a ∈ s ↔ P.IsRoot a) ∧
      (∀ u v : R, (u,v) ∈ t ↔ 0 < v ∧
        P.eval₂ (algebraMap R (AdjoinI R))
          (algebraMap R (AdjoinI R) u + algebraMap R (AdjoinI R) v * i R) = 0) ∧
      (∀ u v : R, (u,v) ∈ t →
        P.eval₂ (algebraMap R (AdjoinI R))
          (algebraMap R (AdjoinI R) u - algebraMap R (AdjoinI R) v * i R) = 0) ∧
      (∀ F : R[X], ∀ a : s, (e (AdjoinRoot.mk P F)).1 a = F.eval a.val) ∧
      (∀ F : R[X], ∀ z : t,
        (e (AdjoinRoot.mk P F)).2 z =
          F.eval₂ (algebraMap R (AdjoinI R))
            (algebraMap R (AdjoinI R) z.1.1 + algebraMap R (AdjoinI R) z.1.2 * i R)) ∧
      ∀ (H : R[X]) (x y : AdjoinRoot P),
        weightedTraceForm P H x y =
          (∑ a : s, H.eval a.val * (e x).1 a * (e y).1 a) +
          ∑ z : t, Algebra.trace R (AdjoinI R)
            (H.eval₂ (algebraMap R (AdjoinI R))
                (algebraMap R (AdjoinI R) z.1.1 + algebraMap R (AdjoinI R) z.1.2 * i R) *
              (e x).2 z * (e y).2 z)

end Specs.JointGeometry.GEO13_TraceBlocks
