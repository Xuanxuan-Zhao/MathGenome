import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Rounding

noncomputable section
namespace IndexGeometry.TOP08.Surgery.Reduction
open Geometry Effects Rounding P202Specs.Topology
open P202.Cellular.DiskAttachment

/-- The circle orientation is chosen by the generator. The whisker
allows arbitrary based representatives of a prescribed conjugacy class. -/
def Represents {M : Geometry.Space} {q : ℕ} (A : Datum M 1 q) {x : M}
    (b : Pi1 M x) : Prop :=
  ∃ (z : S 1) (d : Path x (core A z)) (η : Pi1 (S 1) z ≃* Multiplicative ℤ),
    attachingHom (attach A) z d (η.symm (Multiplicative.ofAdd 1)) = b

/-- Compose oriented collared traces in order. At each seam the next
incoming manifold is literally the previous outgoing manifold. The
boundary equation is in the group of the trace before transport by
the presentation homeomorphism. An empty sequence denotes the cylinder. -/
inductive Sequence : (M : Geometry.Space) → GEO12.Orientation M → (x : M) →
    List (Pi1 M x) → (N : Geometry.Space) → GEO12.Orientation N → (y : N) →
    (Pi1 M x →* Pi1 N y) → Prop where
  | nil {M o x} : Sequence M o x [] M o x (MonoidHom.id _)
  | cons {M : Geometry.Space} {o : GEO12.Orientation M} {x : M}
      {b : Pi1 M x} {bs : List (Pi1 M x)} {q : ℕ} (A : Datum M 1 q)
      (rep : Represents A b) (G : Germs A) (P : Presentation A G) (ends : Ends G P)
      (w : GEO12.Orientation P.W) (n : GEO12.Orientation P.N)
      (neg : EndSign M P.W (bottom G P) P.traceDim o w (-1))
      (pos : EndSign P.N P.W (topEnd G P) (P.levelDim ▸ P.traceDim) n w 1)
      (y : Outgoing A) (d : Path (incoming A x) (outgoingMap A y))
      (h : Continuous (outgoingMap A))
      (iso : Function.Bijective (piMap ⟨outgoingMap A,h⟩ y))
      (f : Pi1 M x →* Pi1 (Outgoing A) y)
      (comm : ∀ a, changeBasepoint d (piMap ⟨outgoingMap A,h⟩ y (f a)) =
        piMap (start A) x a)
      {N : Geometry.Space} {u : GEO12.Orientation N} {z : N}
      {g : Pi1 P.N (P.level y) →* Pi1 N z}
      (tail : Sequence P.N n (P.level y)
        (bs.map ((piMap P.level.toHomotopyEquiv.toFun y).comp f)) N u z g) :
      Sequence M o x (b :: bs) N u z
        (g.comp ((piMap P.level.toHomotopyEquiv.toFun y).comp f))

/-- A cobordism with its two marked ends, retaining the underlying topology. -/
structure Span (M N : Type) [TopologicalSpace M] [TopologicalSpace N] where
  W : Type
  [topology : TopologicalSpace W]
  first : C(M,W)
  last : C(N,W)

attribute [instance] Span.topology

namespace Span
variable {M B N : Type} [TopologicalSpace M] [TopologicalSpace B] [TopologicalSpace N]

def empty (M : Type) [TopologicalSpace M] : Span M M where
  W := M × unitInterval
  first := ⟨fun x => (x,0),continuous_id.prodMk continuous_const⟩
  last := ⟨fun x => (x,1),continuous_id.prodMk continuous_const⟩

variable (L : Span M B) (R : Span B N)

/-- Insert a product collar at the common level and identify its two
ends by the marked boundary inclusions. -/
inductive Seam : L.W ⊕ R.W ⊕ B × unitInterval → L.W ⊕ R.W ⊕ B × unitInterval → Prop
  | left (b : B) : Seam (.inl (L.last b)) (.inr (.inr (b,0)))
  | right (b : B) : Seam (.inr (.inl (R.first b))) (.inr (.inr (b,1)))

def left : C(L.W, Quot (Seam L R)) :=
  ⟨fun x => Quot.mk _ (.inl x),continuous_quot_mk.comp continuous_inl⟩
def right : C(R.W, Quot (Seam L R)) :=
  ⟨fun y => Quot.mk _ (.inr (.inl y)),continuous_quot_mk.comp (continuous_inr.comp continuous_inl)⟩

def join : Span M N where
  W := Quot (Seam L R)
  first := (left L R).comp L.first
  last := (right L R).comp R.last

def Realizes (T : Span M N) {x : M} {y : N} (f : Pi1 M x →* Pi1 N y) : Prop :=
  Function.Bijective (piMap T.last y) ∧
    ∃ d : Path (T.first x) (T.last y), ∀ a,
      changeBasepoint d (piMap T.last y (f a)) = piMap T.first x a
end Span

def single {M : Geometry.Space} {q} {A : Datum M 1 q} {G : Germs A}
    (P : Presentation A G) (h : Continuous (outgoingMap A)) : Span M P.N where
  W := Trace A
  first := start A
  last := ⟨outgoingMap A ∘ P.level.symm,h.comp P.level.symm.continuous⟩

inductive Traced : (M : Geometry.Space) → GEO12.Orientation M → (x : M) →
    List (Pi1 M x) → (N : Geometry.Space) → GEO12.Orientation N → (y : N) →
    (Pi1 M x →* Pi1 N y) → Span M N → Prop where
  | nil {M o x} : Traced M o x [] M o x (MonoidHom.id _) (Span.empty M)
  | cons {M : Geometry.Space} {o : GEO12.Orientation M} {x : M}
      {b : Pi1 M x} {bs : List (Pi1 M x)} {q : ℕ} (A : Datum M 1 q)
      (rep : Represents A b) (G : Germs A) (P : Presentation A G) (ends : Ends G P)
      (w : GEO12.Orientation P.W) (n : GEO12.Orientation P.N)
      (neg : EndSign M P.W (bottom G P) P.traceDim o w (-1))
      (pos : EndSign P.N P.W (topEnd G P) (P.levelDim ▸ P.traceDim) n w 1)
      (y : Outgoing A) (d : Path (incoming A x) (outgoingMap A y))
      (h : Continuous (outgoingMap A))
      (iso : Function.Bijective (piMap ⟨outgoingMap A,h⟩ y))
      (f : Pi1 M x →* Pi1 (Outgoing A) y)
      (comm : ∀ a, changeBasepoint d (piMap ⟨outgoingMap A,h⟩ y (f a)) =
        piMap (start A) x a)
      {N : Geometry.Space} {u : GEO12.Orientation N} {z : N}
      {g : Pi1 P.N (P.level y) →* Pi1 N z}
      {T : Span P.N N} (tail : Traced P.N n (P.level y)
        (bs.map ((piMap P.level.toHomotopyEquiv.toFun y).comp f)) N u z g T) :
      Traced M o x (b :: bs) N u z
        (g.comp ((piMap P.level.toHomotopyEquiv.toFun y).comp f)) (Span.join (single P h) T)

def killLoops : Prop :=
  ∀ (M : Geometry.Space) [ConnectedSpace M], ClosedSpace M → 5 ≤ M.dim →
    ∀ (o : GEO12.Orientation M) (x : M) (bs : List (Pi1 M x)),
    ∃ (N : Geometry.Space) (u : GEO12.Orientation N) (y : N),
      ClosedSpace N ∧ ConnectedSpace N ∧ N.dim = M.dim ∧
      ∃ e : Pi1 M x ⧸ Subgroup.normalClosure {b | b ∈ bs} ≃* Pi1 N y,
        let f := e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.normalClosure {b | b ∈ bs}))
        Sequence M o x bs N u y f ∧
          ∃ T : Span M N, Traced M o x bs N u y f T ∧ T.Realizes f

end IndexGeometry.TOP08.Surgery.Reduction
