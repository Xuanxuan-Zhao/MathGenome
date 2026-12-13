import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayFiberRectification
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayFiberFrames
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayFiberFaces
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayFiberSeed
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayFiberMixed

open CategoryTheory Opposite
open scoped Simplicial
universe v

namespace GeoVolumeTwo.MotDayFiberRectification
open Mot MotDay.Operations MotDayPowerTransport

variable {E : SymmetricMonoidal.{v}} {C : SSet.{v}}

/-- Invariance under inert reindexing gives a factorization of the entire family.
The nullary operation supplies the vertex used to fill unused coordinates. -/
theorem fiberwise_of_invariant (d : Coordinates E C)
    (h : ∀ n (x : (nerve PointedArity.{v+1}).obj (op n)) (i j : Mot.Index n) (l : i ≤ j)
      m (s : Mot.Flag n m) (w : Mot.Admissible i j s),
      ∃ f : Mot.Family m (power C (x.obj i).size) (power C (x.obj j).size),
        HEq ((E.val.app _ x).act i j m s w) f ∧
        ∀ o, Bridge.Invariant (x.map (homOfLE l)) o (f ≫ entry C _ o)) :
    Fiberwise E C := by
  intro n x i j l m s w
  obtain ⟨f,e,k⟩ := h n x i j l m s w
  exact ⟨f,e,(Bridge.invariant_tuple_iff _ (baseVertex d) f).mp k⟩

namespace Comparison

/-- The right endpoint has strict projections. The prism supplies the strong
comparison, and its mixed cuts give the reindexing tests for each output. -/
theorem ofModel
    (build : ∀ (C : SSet.{v}) [C.Quasicategory] (D : SymmetricMonoidal.{v})
      (c : Coordinates D C), Strict c → Nonempty (Model D c)) :
    Expected.rectify.{v} := by
  intro C _ D c hc
  obtain ⟨z⟩ := build C D c hc
  let d : ∀ r, value z.G r ≅ power C r :=
    fun r => eqToIso (z.objects ⦋0⦌ (nerveEquiv.symm ⟨r⟩) 0)
  let E : SymmetricMonoidal.{v} := ⟨z.G,segal z.G d z.projections⟩
  let e : Coordinates E C := z.objects
  obtain ⟨k,a,ha,he⟩ := strong z.H c e z.left z.right z.edge
  refine ⟨E,e,k,a,z.projections,ha,he,fiberwise_of_invariant e ?_⟩
  intro n x i j l m s w
  obtain ⟨f,ef,h⟩ := z.cuts n x i j l m s w
  refine ⟨f,ef,?_⟩
  intro o r u v huv
  simpa only [Bridge.mixedEdge_inert c hc] using h o r u v huv

end Comparison

/-- For each nonconstant right simplex, use the same prescribed faces in the
seed construction and the extension to all mixed flags. -/
theorem rectify : Expected.rectify.{v} := by
  apply Comparison.ofModel
  apply Frames.glue
  intro C _ D c hc k x hx P
  obtain ⟨F⟩ := Frames.faces C D c hc k x hx P
  obtain ⟨s⟩ := Frames.seed C D c hc k x hx P F
  exact Frames.mixed C D c hc k x hx P F s

end GeoVolumeTwo.MotDayFiberRectification
