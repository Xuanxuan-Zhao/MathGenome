import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBands
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAnnulus

namespace JointTopology.SurfaceSum
open HandleData GlueData Cap Bands SmoothManifolds Set
universe u

/-- A finite family of iterated smooth connected sums. The intermediate
stages can be disconnected. A birth adds one round sphere, a crosscap
sums one component with the real projective plane, a tube merges two
distinct components, and a self-tube sums one component with the standard
torus or Klein bottle via two punctured surfaces. -/
inductive Generated : Body.{u} 2 → Prop
  | empty (X : Body.{u} 2) (h : IsEmpty X.X) : Generated X
  | change {X Y} (prev : Generated X) (e : Unchanged X Y) : Generated Y
  | birth {X Y : Body.{u} 2} (prev : Generated X)
      (e : X.X ⊕ Sphere 3 ≃ₜ Y.X)
      (left : openProduct (charts X.smooth) (charts Y.smooth) (e ∘ Sum.inl))
      (right : openProduct (ambient Subtype.val) (charts Y.smooth) (e ∘ Sum.inr)) :
      Generated Y
  | crosscap {X Y} (prev : Generated X) {s : Set X.X}
      (sum : AddCrosscap X Y s) : Generated Y
  | tube {C D : Input.{u} 1} {P : Joined C} {Q : Joined D}
      (prev : Generated (resultBody P)) (sum : connectedSumValue D C P Q) :
      Generated (resultBody Q)
  | selfTube {C D : Input.{u} 1} {P : Joined C} {Q : Joined D}
      (prev : Generated (resultBody P)) {twist : Bool}
      (sum : Annulus.SumModel P Q twist) : Generated (resultBody Q)

def decompositionType : Prop :=
  ∀ W : Closed.{u} 2, ConnectedSpace W.X → Generated W.toBody

end JointTopology.SurfaceSum
