import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Bott
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BundleTransport

noncomputable section
namespace IndexGeometry.TOP05.PencilSpec
open unitInterval PlaneBundle BottSpec
universe u
variable {X : Type u} [TopologicalSpace X] {E F : PlaneBundle ℂ X}

structure Data (E : PlaneBundle ℂ X) where
  a : E.Hom E
  b : E.Hom E
  regular : ∀ x (w : Circle), Function.Bijective
    (z w • (a.linear x : Module.End ℂ (E.Fiber x)) + b.linear x)

def lead (L : Data E) (t : ℝ) (x : X) : Module.End ℂ (E.Fiber x) :=
  L.a.linear x + (t : ℂ) • L.b.linear x

def Good (L : Data E) (t : ℝ) : Prop :=
  0 ≤ t ∧ t < 1 ∧ ∀ s ∈ Set.Icc t 1, ∀ x, Function.Bijective (lead L s x)

def coords (P Q : PlaneBundle ℂ X) (x : X) :
    (P.Fiber x × Q.Fiber x) ≃ₗ[ℂ] (P.sum Q).Fiber x :=
  (Assembly.fiberEquiv (P.rank.prodMk Q.rank)
    (fun i => (jointLeft P Q i).sum (jointRight P Q i)) x).toLinearEquiv

def Split (L : Data E) (t : ℝ) (P Q : PlaneBundle ℂ X)
    (e : (P.sum Q).Iso E) (d : P.Hom P) (g : Q.Hom Q) : Prop :=
  Good L t ∧
  (∃ (j : P.Hom E) (p : E.Hom P), ∀ x,
    let f := (coords P Q x).trans (Transport.fiberIso e x)
    (∀ v, j.linear x v = f (v,0)) ∧ (∀ w, p.linear x w = (f.symm w).1)) ∧
  (∀ x,
    let f := (coords P Q x).trans (Transport.fiberIso e x)
    let D := f.conj ((d.linear x).prodMap (g.linear x))
    D.comp (lead L t x) = (t : ℂ) • L.a.linear x + L.b.linear x) ∧
  (∀ x (r : ℂ), 1 ≤ ‖r‖ → Function.Bijective
    (r • (1 : Module.End ℂ (P.Fiber x)) - (show Module.End ℂ (P.Fiber x) from d.linear x))) ∧
  (∀ x (r : ℂ), ‖r‖ ≤ 1 → Function.Bijective
    (r • (1 : Module.End ℂ (Q.Fiber x)) - (show Module.End ℂ (Q.Fiber x) from g.linear x)))

def Inner (L : Data E) (P : PlaneBundle ℂ X) : Prop :=
  ∃ t Q e d g, Split L t P Q e d g

abbrev cyl (E : PlaneBundle ℂ X) := E.pullback (ContinuousMap.fst : C(X × I,X))

def AtTime (H : Data (cyl E)) (s : I) (L : Data E) : Prop :=
  ∀ x, H.a.linear (x,s) = L.a.linear x ∧ H.b.linear (x,s) = L.b.linear x

/-- A constant change of the infinity chart followed by deformation through pencils. -/
def Deform (L : Data E) (P Q : PlaneBundle ℂ X) (e : (P.sum Q).Iso E)
    (g : Q.Hom Q) : Prop :=
  ∃ (H : Data (cyl E)) (c : E.Iso E),
    (∀ x, (H.a.linear (x,0)).comp (c.hom.linear x) = L.a.linear x ∧
      (H.b.linear (x,0)).comp (c.hom.linear x) = L.b.linear x) ∧
    ∀ x (v : P.Fiber x) (w : Q.Fiber x),
      let f := (coords P Q x).trans (Transport.fiberIso e x)
      H.a.linear (x,1) (f (v,w)) = f (v,0) ∧
      H.b.linear (x,1) (f (v,w)) = f (0,g.linear x w)

section
variable [T2Space X] [CompactSpace X]
def existenceType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {E : PlaneBundle ℂ X} (L : Data E), ∃ t, Good L t

def splittingType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {E : PlaneBundle ℂ X} (L : Data E) (t : ℝ), Good L t →
    ∃ P Q e d g, Split L t P Q e d g ∧ Deform L P Q e g

def invariantType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {E P R : PlaneBundle ℂ X} (L M : Data E) (H : Data (cyl E)),
    AtTime H 0 L → AtTime H 1 M → Inner L P → Inner M R → Nonempty (P.Iso R)

def uniqueType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {E P R : PlaneBundle ℂ X} (L : Data E),
    Inner L P → Inner L R → Nonempty (P.Iso R)

def additiveType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {E F P R S : PlaneBundle ℂ X} (L : Data E) (M : Data F) (N : Data (E.sum F)),
    (∀ x, N.a.linear x = (coords E F x).conj ((L.a.linear x).prodMap (M.a.linear x)) ∧
      N.b.linear x = (coords E F x).conj ((L.b.linear x).prodMap (M.b.linear x))) →
    Inner L P → Inner M R → Inner N S → Nonempty (S.Iso (P.sum R))

def constantType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {E P : PlaneBundle ℂ X} (L : Data E),
    (∀ x, L.a.linear x = 0 ∧ L.b.linear x = LinearMap.id) →
    Inner L P → Nonempty (P.Iso (.trivial ℂ X 0))

def coordinateType : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {E P : PlaneBundle ℂ X} (L : Data E),
    (∀ x, L.a.linear x = LinearMap.id ∧ L.b.linear x = 0) →
    Inner L P → Nonempty (P.Iso E)
end
end IndexGeometry.TOP05.PencilSpec
