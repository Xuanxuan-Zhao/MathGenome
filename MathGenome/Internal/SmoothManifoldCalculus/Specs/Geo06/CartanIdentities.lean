import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FormContraction
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ExteriorDerivativeLaws
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FlowBracketDerivative

/-! Lie differentiation of exterior forms on the ordinary manifold models. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.CartanIdentities

open _root_.SmoothManifolds (ModelKind SmoothManifold)
open _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.VectorFieldData _root_.SmoothManifolds.LieBracketData
open _root_.SmoothManifolds.CartanData (fieldEvaluation scalarAction)
open MaximalSmoothFlow (CurveFamily IsMaximalFamily flowDomain)
open FlowBracketDerivative (asMathGenomeFamily HasPullbackTimeDerivative PullbackCorrect)
open BoundaryTangentFlow (IsTangentToBoundary)
open ExteriorDerivative (exteriorDerivativeValue)
open FormContraction (contractionValue)
open Set

universe u

section
variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M}

/-- The intrinsic Cartan expression, with only the second summand in degree zero. -/
def lieDerivativeValue (C : CotangentBundle S) (X : SmoothField C.tangent) :
    (k : ℕ) → Field S k → Field S k
  | 0, ω => contractionValue C X.val 1 (exteriorDerivativeValue C 0 ω)
  | k+1, ω => exteriorDerivativeValue C k (contractionValue C X.val (k+1) ω) +
      (by simpa only [Nat.add_sub_cancel] using
        contractionValue C X.val (k+1+1) (exteriorDerivativeValue C (k+1) ω))

/-- Smooth two-sided solutions for states in an open neighborhood. The ambient
representatives are those of the shared flow, including its true time intervals. -/
abbrev IsLocalFlowOn {B : TangentBundleStructure S} (X : SmoothField B)
    (F : CurveFamily M) (U : Set M) : Prop :=
  _root_.SmoothManifolds.CartanData.IsLocalFlowOn X (asMathGenomeFamily F) U

/-- Coefficientwise time derivative in the fixed exterior fiber at the initial
point, using pullback by the forward time differential. -/
abbrev HasFlowLieDerivativeOn (C : CotangentBundle S) (F : CurveFamily M)
    (k : ℕ) (ω η : Field S k) (U : Set M) : Prop :=
  _root_.SmoothManifolds.CartanData.HasFlowLieDerivativeOn C (asMathGenomeFamily F) k ω η U

end

abbrev lieDerivativeType := type_of% @lieDerivativeValue.{u}

def smoothType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (B : ∀ k, FormBundle C k)
    (X : SmoothField C.tangent) (k : ℕ) (ω : Field S k), IsForm (B k) ω →
    IsForm (B k) (lieDerivativeValue C X k ω)

/-- The Cartan expression computes the genuine time-zero pullback derivative. -/
def local_flowType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (B : ∀ k, FormBundle C k)
    (X : SmoothField C.tangent) (F : CurveFamily M) (U : Set M),
    IsLocalFlowOn X F U → ∀ k ω, IsForm (B k) ω →
    HasFlowLieDerivativeOn C F k ω (lieDerivativeValue C X k ω) U

/-- At the recorded local times the linear map used in form pullback is the
actual intrinsic differential of the forward time map. -/
def time_differentialType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {B : TangentBundleStructure S} (X : SmoothField B)
    (F : CurveFamily M) (U : Set M), IsLocalFlowOn X F U →
    ∀ p ∈ U, ∀ t ∈ (F.interval p).carrier,
      _root_.SmoothManifolds.DifferentialData.IsDifferential S S (fun q => F.curve q t) p
        (_root_.SmoothManifolds.CartanData.timeDifferential S (asMathGenomeFamily F) t p)

/-- The maximal smooth flow is available on a boundaryless manifold and for
boundary-tangent fields in general. Its open domain supplies common local time intervals. -/
def tangent_flowType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (B : ∀ k, FormBundle C k)
    (X : SmoothField C.tangent), (intrinsicBoundary S = ∅ ∨ IsTangentToBoundary X) →
    ∃ F : CurveFamily M, IsMaximalFamily X F ∧ IsOpen (flowDomain F) ∧
      IsLocalFlowOn X F univ ∧
      ∀ k ω, IsForm (B k) ω →
        HasFlowLieDerivativeOn C F k ω (lieDerivativeValue C X k ω) univ

def interior_flowType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (B : ∀ k, FormBundle C k)
    (X : SmoothField C.tangent) (p : M), p ∈ manifoldInterior S →
    ∃ (F : CurveFamily M) (U : Set M) (I : D13Unified.OpenTimeInterval),
      p ∈ U ∧ U ⊆ manifoldInterior S ∧
      (∀ q ∈ U, F.interval q = I) ∧ IsLocalFlowOn X F U ∧
      (∀ q ∈ U, ∀ t ∈ I.carrier, F.curve q t ∈ manifoldInterior S) ∧
      (∀ q ∈ U, ∀ s ∈ I.carrier, ∀ t : ℝ, s + t ∈ I.carrier →
        F.curve (F.curve q s) t = F.curve q (s + t)) ∧
      (∀ (b : SmoothField C.tangent → SmoothField C.tangent → SmoothField C.tangent),
        BracketOperation b → ∀ (Y : SmoothField C.tangent) (q : M), q ∈ U →
          HasPullbackTimeDerivative C.tangent F Y.val (b X Y).val q 0) ∧
      ∀ k ω, IsForm (B k) ω →
        HasFlowLieDerivativeOn C F k ω (lieDerivativeValue C X k ω) U

def pullback_bracketType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (B : TangentBundleStructure S)
    (b : SmoothField B → SmoothField B → SmoothField B), BracketOperation b →
    ∀ (X Y : SmoothField B), IsTangentToBoundary X → ∀ F : CurveFamily M,
    IsMaximalFamily X F → PullbackCorrect S F ∧
      ∀ p : M, HasPullbackTimeDerivative B F Y.val (b X Y).val p 0

def bracket_tangentType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (B : TangentBundleStructure S)
    (b : SmoothField B → SmoothField B → SmoothField B), BracketOperation b →
    ∀ (X Y : SmoothField B), IsTangentToBoundary X → IsTangentToBoundary Y →
      IsTangentToBoundary (b X Y)

def commutes_dType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (B : ∀ k, FormBundle C k)
    (X : SmoothField C.tangent) (k : ℕ) (ω : Field S k), IsForm (B k) ω →
    lieDerivativeValue C X (k+1) (exteriorDerivativeValue C k ω) -
      exteriorDerivativeValue C k (lieDerivativeValue C X k ω) = 0

def commutes_contractionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (B : ∀ k, FormBundle C k)
    (b : SmoothField C.tangent → SmoothField C.tangent → SmoothField C.tangent),
    BracketOperation b → ∀ (X Y : SmoothField C.tangent) (k : ℕ) (ω : Field S k),
    IsForm (B k) ω →
    lieDerivativeValue C X (k-1) (contractionValue C Y.val k ω) -
      contractionValue C Y.val k (lieDerivativeValue C X k ω) =
        contractionValue C (b X Y).val k ω

def commutes_lieType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (B : ∀ k, FormBundle C k)
    (b : SmoothField C.tangent → SmoothField C.tangent → SmoothField C.tangent),
    BracketOperation b → ∀ (X Y : SmoothField C.tangent) (k : ℕ) (ω : Field S k),
    IsForm (B k) ω →
    lieDerivativeValue C X k (lieDerivativeValue C Y k ω) -
      lieDerivativeValue C Y k (lieDerivativeValue C X k ω) =
        lieDerivativeValue C (b X Y) k ω

def evaluationType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (B : ∀ k, FormBundle C k)
    (b : SmoothField C.tangent → SmoothField C.tangent → SmoothField C.tangent),
    BracketOperation b → ∀ (X : SmoothField C.tangent) (k : ℕ)
    (ω : Field S k) (Y : Fin k → SmoothField C.tangent), IsForm (B k) ω →
    _root_.SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val
      (fieldEvaluation k ω (fun i => (Y i).val)) ∧
    ∀ p, fieldEvaluation k (lieDerivativeValue C X k ω) (fun i => (Y i).val) p =
      scalarAction X.val (fieldEvaluation k ω (fun i => (Y i).val)) p -
        ∑ i : Fin k, fieldEvaluation k ω
          (fun j => (Function.update Y i (b X (Y i)) j).val) p

end Specs.Geo06.CartanIdentities
