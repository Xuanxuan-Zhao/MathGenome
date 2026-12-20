import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.FundamentalData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Specs.Geo0702.Immersion.AugmentedConnection

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.SectionExtensionData
open P202.ConnectionData P202.MetricData
open _root_.SmoothManifolds.TangentData
open Specs.Geo0702.Immersion.ImmersionData (NormalData)
universe u v w

/-- The actual real line, with its single standard linear trivialization. -/
structure RealLine {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) where
  space : BundleSpace S 1 Unit (fun _ => ℝ)
  baseSet : letI := space.topology; space.bundle.baseSet () = Set.univ
  coordinates : letI := space.topology; ∀ (p : M) (x : ℝ),
    ((space.bundle.trivialization ()) ⟨p, x⟩).2 0 = x

/-- The direct sum atlas of a given bundle and the standard line. -/
structure AugmentedBundle {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {F : M → Type w}
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) F)]
    (V : SmoothVectorBundle S r ι F) where
  line : RealLine S
  sum : letI := line.space.topology; DirectSumBundle V line.space.bundle

def BundleExists : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {F : M → Type w}
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) F)]
    (V : SmoothVectorBundle S r ι F), Nonempty (AugmentedBundle V)

section Pairing

variable {F : Type w} [AddCommGroup F] [Module ℝ F]

/-- The paper's bilinear form on the actual product fiber. -/
def pairingValue (g : LinearMap.BilinForm ℝ F) (c : ℝ) :
    LinearMap.BilinForm ℝ (F × ℝ) :=
  g.compl₁₂ (LinearMap.fst ℝ F ℝ) (LinearMap.fst ℝ F ℝ) +
    c⁻¹ • (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.snd ℝ F ℝ) (LinearMap.snd ℝ F ℝ)

abbrev PairingType := type_of% (@pairingValue)

end Pairing

section Formulas

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {F : M → Type w}
  [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) F)]
  {V : SmoothVectorBundle S r ι F}

def pairingSmoothFor (W : AugmentedBundle V) (g : SmoothFiberMetric V) (c : ℝ) : Prop :=
  letI := W.line.space.topology
  letI := W.sum.space.topology
  ∀ (i : ι × Unit) (j k : Fin (r + 1)), SmoothOnBase S
    (fun p => pairingValue (g.form p) c ((W.sum.space.bundle.trivialization i).symm p (Pi.single j 1))
      ((W.sum.space.bundle.trivialization i).symm p (Pi.single k 1))) (W.sum.space.bundle.baseSet i)

def connectionFormulaValue (W : AugmentedBundle V) (g : SmoothFiberMetric V)
    (D : Connection V) (θ : Field S →ₗ[ℝ] Section V) (c : ℝ) :
    letI := W.line.space.topology
    letI := W.sum.space.topology
    Connection W.sum.space.bundle → Prop := by
  letI := W.line.space.topology
  letI := W.sum.space.topology
  exact fun Dhat => ∀ (X : Field S) (s : Section V) (b : GlobalSmooth S)
      (t : Section W.sum.space.bundle), (∀ p, t.val p = (s.val p, b.val p)) →
    ∀ p, (Dhat.cov X t).val p =
      ((D.cov X s).val p + b.val p • (θ X).val p,
        (act S X b).val p - c * g.form p ((θ X).val p) (s.val p))

abbrev ConnectionFormulaType := type_of% (@connectionFormulaValue)

end Formulas

def PairingSmooth : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {F : M → Type w}
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) F)]
    {V : SmoothVectorBundle S r ι F} (W : AugmentedBundle V) (g : SmoothFiberMetric V) (c : ℝ),
    pairingSmoothFor W g c

def PairingNondegenerate : Prop :=
  ∀ {F : Type w} [AddCommGroup F] [Module ℝ F]
    (g : LinearMap.BilinForm ℝ F) (c : ℝ), c ≠ 0 →
    (∀ x, x ≠ 0 → 0 < g x x) → (pairingValue g c).Nondegenerate

def PairingSymmetric : Prop :=
  ∀ {F : Type w} [AddCommGroup F] [Module ℝ F]
    (g : LinearMap.BilinForm ℝ F) (c : ℝ), (∀ x y, g x y = g y x) →
    ∀ x y, pairingValue g c x y = pairingValue g c y x

def ConnectionExistsUnique : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {F : M → Type w}
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) F)]
    {V : SmoothVectorBundle S r ι F} (W : AugmentedBundle V) (g : SmoothFiberMetric V)
    (D : Connection V) (θ : Field S →ₗ[ℝ] Section V)
    (hθ : ∀ (f : GlobalSmooth S) (X : Field S), θ (mulSection f X) = mulSection f (θ X))
    (c : ℝ), c ≠ 0 → letI := W.line.space.topology; letI := W.sum.space.topology
      ∃! Dhat : Connection W.sum.space.bundle, connectionFormulaValue W g D θ c Dhat

section FundamentalData

variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
  {B : SmoothVectorBundle S k ι E}

def adaptedFormulaValue (V : FundamentalData.SumBundle B) (g : RiemannianMetric S)
    (N : NormalData B) :
    letI := V.space.topology
    (W : AugmentedBundle V.space.bundle) → Connection V.space.bundle → ℝ →
      letI := W.line.space.topology
      letI := W.sum.space.topology
      Connection W.sum.space.bundle → Prop := by
  letI := V.space.topology
  intro W D c
  letI := W.line.space.topology
  letI := W.sum.space.topology
  exact fun Dhat => ∀ (X : Field S) (s : Section V.space.bundle) (b : GlobalSmooth S)
      (t : Section W.sum.space.bundle), (∀ p, t.val p = (s.val p, b.val p)) →
    ∀ p, (Dhat.cov X t).val p =
      ((D.cov X s).val p + b.val p • FundamentalData.thetaValue p (X.val p),
        (act S X b).val p -
          c * FundamentalData.sumPairingValue g N p (FundamentalData.thetaValue p (X.val p)) (s.val p))

abbrev AdaptedFormulaType := type_of% (@adaptedFormulaValue)

def AdaptedConnectionExistsUnique : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E} (V : FundamentalData.SumBundle B)
    (g : RiemannianMetric S) (N : NormalData B),
    letI := V.space.topology
    ∀ (W : AugmentedBundle V.space.bundle) (D : Connection V.space.bundle) (c : ℝ), c ≠ 0 →
      letI := W.line.space.topology
      letI := W.sum.space.topology
      ∃! Dhat : Connection W.sum.space.bundle, adaptedFormulaValue V g N W D c Dhat

end FundamentalData

end Specs.Geo0702.Immersion.AugmentedConnection
