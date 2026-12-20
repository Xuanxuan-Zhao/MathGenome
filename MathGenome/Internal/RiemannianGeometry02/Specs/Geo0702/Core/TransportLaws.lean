import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.TransportData

set_option linter.unusedVariables false

set_option autoImplicit false

namespace Specs.Geo0702.Core.TransportLaws

open Set
open _root_.Geo0702
open _root_.SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
open P202.CurveData P202.ParallelData
open Specs.Geo0702.Core.TransportData

universe u v w

variable {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E} (C : Geo0702.BundleData.BundleConnection B)

/-- A real parameter map continuous on the full interval and differentiable on
each of finitely many closed subintervals that cover it. -/
def PiecewiseDifferentiable (φ : ℝ → ℝ) (l h : ℝ) : Prop :=
  ContinuousOn φ (Icc l h) ∧
  ∃ (m : ℕ) (left right : Fin m → ℝ),
    (∀ i, Icc (left i) (right i) ⊆ Icc l h) ∧
    (∀ x ∈ Icc l h, ∃ i, x ∈ Icc (left i) (right i)) ∧
    ∀ i, DifferentiableOn ℝ φ (Icc (left i) (right i))

def LinearEquivType {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s t : Icc a b) : Prop :=
  ∃ L : E (γ s) ≃ₗ[ℝ] E (γ t),
    (∀ x, L x = transportAtValue C γ s t x) ∧
    ∀ y, L.symm y = transportAtValue C γ t s y

def Composition {a b : ℝ} (γ : PiecewiseSmoothPath S a b)
    (s t u : Icc a b) (x : E (γ s)) : Prop :=
  transportAtValue C γ t u (transportAtValue C γ s t x) = transportAtValue C γ s u x

def Constant {a b : ℝ} {p : M} (γ : BasedLoop S a b p)
    (hγ : ∀ t, γ.val t = p) (x : E p) : Prop :=
  basedTransportValue C γ x = x

/-- Naturality on a closed segment, including decreasing parameters and
parameters with plateaus. Agreement is required only on the given segment.
Taking the parameter to be the identity gives independence of both the
piece subdivisions and the ambient extensions, and the restriction law. -/
def Reparam {a b d e l h : ℝ}
    (γ : PiecewiseC1Curve S a b) (η : PiecewiseC1Curve S d e)
    (φ : ℝ → ℝ) (hsub : Icc l h ⊆ Icc d e) (hmaps : MapsTo φ (Icc l h) (Icc a b))
    (heq : EqOn (γ ∘ φ) η (Icc l h))
    (hφ : PiecewiseDifferentiable φ l h)
    (hmono : MonotoneOn φ (Icc l h) ∨ AntitoneOn φ (Icc l h))
    (s t : Icc l h) (x : E (γ (φ s))) : Prop :=
  let s' : Icc a b := ⟨φ s, hmaps s.property⟩
  let t' : Icc a b := ⟨φ t, hmaps t.property⟩
  let s'' : Icc d e := ⟨s, hsub s.property⟩
  let t'' : Icc d e := ⟨t, hsub t.property⟩
  transport C η s'' t'' (fiberCastValue (heq s.property) x) =
    fiberCastValue (heq t.property) (transport C γ s' t' x)

def Concat {a b c d : ℝ} {p q z : M} (γ : BasedPath S a b p q)
    (η : BasedPath S c d q z) (κ : BasedPath S 0 1 p z)
    (hκ : κ.toPath = γ.toPath.trans η.toPath) (x : E p) : Prop :=
  basedTransportValue C κ x = basedTransportValue C η (basedTransportValue C γ x)

def Reverse {a b : ℝ} {p q : M} (γ : BasedPath S a b p q) (η : BasedPath S a b q p)
    (hη : η.toPath = γ.toPath.symm) : Prop :=
  Function.LeftInverse (basedTransportValue C η) (basedTransportValue C γ) ∧
  Function.RightInverse (basedTransportValue C η) (basedTransportValue C γ)

/-- Parallelism of a field is equivalent to recovering its values on the
whole interval by transport from one specified time in that interval. -/
def FieldIff {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s : Icc a b)
    (f : (t : ℝ) → E (representative γ t)) : Prop :=
  ParallelField C (representative γ) f ↔
    ∀ t : Icc a b, f t = transport C (representative γ) s t (f s)

/-- The product rule is valid for any smooth compatible real bilinear
pairing, including both positive-definite and indefinite metrics. -/
def PairingPreserved (g : (p : M) → LinearMap.BilinForm ℝ (E p))
    (hg : ∀ (i : ι) (j k : Fin r), SmoothOnBase S
      (fun p => g p ((B.trivialization i).symm p (Pi.single j 1))
        ((B.trivialization i).symm p (Pi.single k 1))) (B.baseSet i))
    (hc : Geo0702.BundleData.IsMetricCompatible C g)
    {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s t : Icc a b) (x y : E (γ s)) : Prop :=
  g (γ t) (transportAtValue C γ s t x) (transportAtValue C γ s t y) = g (γ s) x y

def HermitianPreserved {k : ℕ} [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    {B' : SmoothVectorBundle S (k + k) ι E}
    (J : Geo0702.BundleData.ComplexStructure B') (g : Geo0702.BundleData.HermitianMetric J)
    (C' : Geo0702.BundleData.BundleConnection B') (hc : Geo0702.BundleData.IsHermitianConnection J g C')
    {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s t : Icc a b) (x y : E (γ s)) : Prop :=
  g.form (γ t) (transportAtValue C' γ s t x) (transportAtValue C' γ s t y) = g.form (γ s) x y


def SmoothReparam (C : Geo0702.BundleData.BundleConnection B) {a b d e l h : ℝ}
    (γ : PiecewiseSmoothPath S a b) (η : PiecewiseSmoothPath S d e)
    (φ : ℝ → ℝ) (hsub : Icc l h ⊆ Icc d e) (hmaps : MapsTo φ (Icc l h) (Icc a b))
    (heq : ∀ z (hz : z ∈ Icc l h), γ ⟨φ z, hmaps hz⟩ = η ⟨z, hsub hz⟩)
    (hφ : SmoothManifolds.PathIntegrationData.ScalarPiecewiseSmoothOn φ l h)
    (hmono : MonotoneOn φ (Icc l h) ∨ AntitoneOn φ (Icc l h))
    (s t : Icc l h) (x : E (γ ⟨φ s, hmaps s.property⟩)) : Prop :=
  transportAtValue C η ⟨s, hsub s.property⟩ ⟨t, hsub t.property⟩
    (fiberCastValue (heq s s.property) x) =
    fiberCastValue (heq t t.property)
      (transportAtValue C γ ⟨φ s, hmaps s.property⟩ ⟨φ t, hmaps t.property⟩ x)

def SubdivisionIndependent (C : Geo0702.BundleData.BundleConnection B)
    {a b : ℝ} (γ η : PiecewiseC1Curve S a b) (heq : EqOn γ η (Icc a b))
    (s t : Icc a b) (x : E (γ s)) : Prop :=
  transport C η s t (fiberCastValue (heq s.property) x) =
    fiberCastValue (heq t.property) (transport C γ s t x)

def ParallelSectionTransport (C : Geo0702.BundleData.BundleConnection B)
    (σ : P202.ConnectionData.Section B) (hσ : Geo0702.BundleData.IsParallelSection C σ)
    {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s t : Icc a b) : Prop :=
  transportAtValue C γ s t (σ.val (γ s)) = σ.val (γ t)

def ReverseExistsStatement : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {a b : ℝ} {p q : M} (γ : BasedPath S a b p q),
    ∃ η : BasedPath S a b q p, η.toPath = γ.toPath.symm

def LinearEquivTypeStatement : Prop :=
  ∀ {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Geo0702.BundleData.BundleConnection B)
    {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s t : Icc a b),
    LinearEquivType C γ s t

def CompositionStatement : Prop :=
  ∀ {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Geo0702.BundleData.BundleConnection B)
    {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s t z : Icc a b) (x : E (γ s)),
    Composition C γ s t z x

def ConstantStatement : Prop :=
  ∀ {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Geo0702.BundleData.BundleConnection B)
    {a b : ℝ} {p : M} (γ : BasedLoop S a b p) (hγ : ∀ t, γ.val t = p) (x : E p),
    Constant C γ hγ x

def ReparamStatement : Prop :=
  ∀ {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Geo0702.BundleData.BundleConnection B)
    {a b d e l h : ℝ} (γ : PiecewiseC1Curve S a b) (η : PiecewiseC1Curve S d e)
    (φ : ℝ → ℝ) (hsub : Icc l h ⊆ Icc d e) (hmaps : MapsTo φ (Icc l h) (Icc a b))
    (heq : EqOn (γ ∘ φ) η (Icc l h)) (hφ : PiecewiseDifferentiable φ l h)
    (hmono : MonotoneOn φ (Icc l h) ∨ AntitoneOn φ (Icc l h))
    (s t : Icc l h) (x : E (γ (φ s))),
    Reparam C γ η φ hsub hmaps heq hφ hmono s t x

def SmoothReparamStatement : Prop :=
  ∀ {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Geo0702.BundleData.BundleConnection B)
    {a b d e l h : ℝ} (γ : PiecewiseSmoothPath S a b) (η : PiecewiseSmoothPath S d e)
    (φ : ℝ → ℝ) (hsub : Icc l h ⊆ Icc d e) (hmaps : MapsTo φ (Icc l h) (Icc a b))
    (heq : ∀ z (hz : z ∈ Icc l h), γ ⟨φ z, hmaps hz⟩ = η ⟨z, hsub hz⟩)
    (hφ : SmoothManifolds.PathIntegrationData.ScalarPiecewiseSmoothOn φ l h)
    (hmono : MonotoneOn φ (Icc l h) ∨ AntitoneOn φ (Icc l h))
    (s t : Icc l h) (x : E (γ ⟨φ s, hmaps s.property⟩)),
    SmoothReparam C γ η φ hsub hmaps heq hφ hmono s t x

def SubdivisionIndependentStatement : Prop :=
  ∀ {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Geo0702.BundleData.BundleConnection B)
    {a b : ℝ} (γ η : PiecewiseC1Curve S a b) (heq : EqOn γ η (Icc a b))
    (s t : Icc a b) (x : E (γ s)),
    SubdivisionIndependent C γ η heq s t x

def ConcatStatement : Prop :=
  ∀ {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Geo0702.BundleData.BundleConnection B)
    {a b c d : ℝ} {p q z : M} (γ : BasedPath S a b p q) (η : BasedPath S c d q z)
    (κ : BasedPath S 0 1 p z) (hκ : κ.toPath = γ.toPath.trans η.toPath) (x : E p),
    Concat C γ η κ hκ x

def ReverseStatement : Prop :=
  ∀ {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Geo0702.BundleData.BundleConnection B)
    {a b : ℝ} {p q : M} (γ : BasedPath S a b p q) (η : BasedPath S a b q p)
    (hη : η.toPath = γ.toPath.symm),
    Reverse C γ η hη

def FieldIffStatement : Prop :=
  ∀ {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Geo0702.BundleData.BundleConnection B)
    {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s : Icc a b)
    (f : (t : ℝ) → E (representative γ t)),
    FieldIff C γ s f

def PairingPreservedStatement : Prop :=
  ∀ {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Geo0702.BundleData.BundleConnection B)
    (g : (p : M) → LinearMap.BilinForm ℝ (E p))
    (hg : ∀ (i : ι) (j k : Fin r), SmoothOnBase S
      (fun p => g p ((B.trivialization i).symm p (Pi.single j 1))
        ((B.trivialization i).symm p (Pi.single k 1))) (B.baseSet i))
    (hc : Geo0702.BundleData.IsMetricCompatible C g)
    {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s t : Icc a b) (x y : E (γ s)),
    PairingPreserved C g hg hc γ s t x y

def ParallelSectionTransportStatement : Prop :=
  ∀ {n r : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (C : Geo0702.BundleData.BundleConnection B)
    (σ : P202.ConnectionData.Section B) (hσ : Geo0702.BundleData.IsParallelSection C σ)
    {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s t : Icc a b),
    ParallelSectionTransport C σ hσ γ s t

def HermitianPreservedStatement : Prop :=
  ∀ {n : ℕ} {kind : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n kind M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)] {k : ℕ}
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (k + k)) E)]
    {B : SmoothVectorBundle S (k + k) ι E}
    (J : Geo0702.BundleData.ComplexStructure B) (g : Geo0702.BundleData.HermitianMetric J)
    (C : Geo0702.BundleData.BundleConnection B)
    (hc : Geo0702.BundleData.IsHermitianConnection J g C)
    {a b : ℝ} (γ : PiecewiseSmoothPath S a b) (s t : Icc a b) (x y : E (γ s)),
    HermitianPreserved J g C hc γ s t x y

end Specs.Geo0702.Core.TransportLaws
