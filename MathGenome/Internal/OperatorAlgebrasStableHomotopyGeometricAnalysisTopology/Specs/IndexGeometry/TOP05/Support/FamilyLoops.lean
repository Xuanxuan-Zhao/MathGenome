import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bott
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BundleTransport

noncomputable section
namespace IndexGeometry.TOP05.FamilyLoopsSpec
open BottSpec unitInterval
universe u
variable {X : Type u} [TopologicalSpace X] (E : PlaneBundle ℂ X)

abbrev Maps := ∀ x : X, Circle → Module.End ℂ (E.Fiber x)

variable {E}
def action (f : LoopIso E) : Maps E := fun x w => f.hom.linear (x,w)

def PathOf (f g : Maps E) (based : Bool) : Prop :=
  ∃ h : LoopIso (E.pullback (ContinuousMap.fst : C(X × I,X))),
    (∀ x w, h.hom.linear ((x,0),w) = f x w) ∧
    (∀ x w, h.hom.linear ((x,1),w) = g x w) ∧
    (based = true → normalized _ h)

def conjugate {F : PlaneBundle ℂ X} (e : E.Iso F) (g : LoopIso F) : Maps E :=
  fun x w => (e.inv.linear x).comp ((g.hom.linear (x,w)).comp (e.hom.linear x))

def classificationType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X],
    (∀ (E : PlaneBundle ℂ X) (f : LoopIso E), ∃ D, clutched E f D) ∧
    (∀ D : PlaneBundle ℂ (X × S2), ∃ E, ∃ f : LoopIso E, normalized E f ∧ clutched E f D) ∧
    ∀ (E F : PlaneBundle ℂ X) (f : LoopIso E) (g : LoopIso F) D G,
      clutched E f D → clutched F g G →
      (normalized E f → normalized F g →
        (Nonempty (D.Iso G) ↔ ∃ e : E.Iso F, PathOf (action f) (conjugate e g) true)) ∧
      ((∃ e : E.Iso F, PathOf (action f) (conjugate e g) false) → Nonempty (D.Iso G))

def scalarType : Prop :=
  ∃ f : LoopIso (PlaneBundle.trivial ℂ Unit 1),
    (∀ x w v, f.hom.linear (x,w) v = z w • v) ∧
    clutched _ f (H.dual.pullback (ContinuousMap.snd : C(Unit × S2,S2)))

def laurent {n : ℕ} (m : ℕ) (a : Coefficients E n) : Maps E :=
  fun x w => ((z w)^m)⁻¹ • polynomial a x w

def approximationType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E : PlaneBundle ℂ X) (f : LoopIso E),
    ∃ m n, ∃ a : Coefficients E n, PathOf (action f) (laurent m a) false

def relativeType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E : PlaneBundle ℂ X) (m n r k : ℕ) (a : Coefficients E n) (b : Coefficients E k),
    PathOf (laurent m a) (laurent r b) false →
    ∃ l d, ∃ c : Coefficients (E.pullback (ContinuousMap.fst : C(X × I,X))) d,
      (∀ x w, laurent l c (x,0) w = laurent m a x w) ∧
      (∀ x w, laurent l c (x,1) w = laurent r b x w) ∧
      ∀ x t w, Function.Bijective (laurent l c (x,t) w)

def companionType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E : PlaneBundle ℂ X) (n : ℕ) (a : Coefficients E n),
    (∀ x w, Function.Bijective (polynomial a x w)) →
    ∃ h : I → ∀ x : X, Circle → Module.End ℂ (Fin (n+1) → E.Fiber x),
      (∀ t x w, Function.Bijective (h t x w)) ∧
      (∀ x w, h 1 x w = pencil a x w) ∧
      (∀ x w v (i : Fin n), h 0 x w v i.castSucc = v i.castSucc) ∧
      (∀ x w v, h 0 x w v (Fin.last n) = polynomial a x w (v (Fin.last n))) ∧
      ∀ {T : Type u} [TopologicalSpace T] (t : T → I) (x : T → X) (w : T → Circle)
        (v : ∀ y, Fin (n+1) → E.Fiber (x y)),
        Continuous t → Continuous x → Continuous w →
        (∀ i, Continuous fun y => E.point (x y) (v y i)) →
        ∀ i, Continuous fun y => E.point (x y) (h (t y) (x y) (w y) (v y) i)
end IndexGeometry.TOP05.FamilyLoopsSpec
