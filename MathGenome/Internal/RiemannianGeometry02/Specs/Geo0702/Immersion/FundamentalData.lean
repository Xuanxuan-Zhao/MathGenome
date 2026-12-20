import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.ImmersionData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Specs.Geo0702.Immersion.FundamentalData

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.SectionExtensionData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData
open Specs.Geo0702.Immersion.ImmersionData (NormalData)

universe u v w

variable {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
  {B : SmoothVectorBundle S k ι E}

def shapeValue (g : RiemannianMetric S) (N : NormalData B) (p : M)
    (ξ : E p) : TangentSpace S p →ₗ[ℝ] TangentSpace S p :=
  (P202.ScalarData.musical g p).symm.toLinearMap.comp
    ((N.form p).compr₂ ((N.metric.form p).flip ξ))

abbrev ShapeType := type_of% (@shapeValue)

def ShapePairingFor : Prop :=
  ∀ (g : RiemannianMetric S) (N : NormalData B) (p : M) (ξ : E p) (x y : TangentSpace S p),
    pairing g p (shapeValue g N p ξ x) y = N.metric.form p (N.form p x y) ξ

def ShapeSmoothFor : Prop :=
  ∀ (g : RiemannianMetric S) (N : NormalData B) (ξ : Section B) (X : Field S),
    SmoothSection (tangentBundle S) (fun p => shapeValue g N p (ξ.val p) (X.val p))

def secondSection (N : NormalData B) (X Y : Field S) : Section B :=
  ⟨fun p => N.form p (X.val p) (Y.val p), N.smooth X Y⟩

def covariantBValue (C : Connection (tangentBundle S)) (N : NormalData B)
    (X Y Z : Field S) : Section B :=
  N.connection.cov X (secondSection N Y Z) -
    secondSection N (C.cov X Y) Z - secondSection N Y (C.cov X Z)

abbrev CovariantBType := type_of% (@covariantBValue)

/-- The three space-form equations, evaluated on arbitrary smooth fields and normal sections. -/
def equationsValue (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (_hC : IsLeviCivita g C) (N : NormalData B) (c : ℝ) : Prop :=
  (∀ (X Y Z : Field S) (p : M),
    (P202.CurvatureData.curvature C X Y Z).val p =
      c • (pairing g p (Y.val p) (Z.val p) • X.val p -
        pairing g p (X.val p) (Z.val p) • Y.val p) +
      shapeValue g N p (N.form p (Y.val p) (Z.val p)) (X.val p) -
      shapeValue g N p (N.form p (X.val p) (Z.val p)) (Y.val p)) ∧
  (∀ (X Y Z : Field S) (p : M),
    (covariantBValue C N X Y Z).val p = (covariantBValue C N Y X Z).val p) ∧
  (∀ (X Y : Field S) (ξ η : Section B) (p : M),
    N.metric.form p ((P202.CurvatureEquationsData.bundleCurvature N.connection X Y ξ).val p)
      (η.val p) =
      pairing g p
        (shapeValue g N p (ξ.val p) (shapeValue g N p (η.val p) (X.val p)) -
          shapeValue g N p (η.val p) (shapeValue g N p (ξ.val p) (X.val p))) (Y.val p))

abbrev EquationsType := type_of% (@equationsValue)

def sumPairingValue (g : RiemannianMetric S) (N : NormalData B) (p : M) :
    LinearMap.BilinForm ℝ (TangentSpace S p × E p) :=
  (pairing g p).compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.fst ℝ _ _) +
    (N.metric.form p).compl₁₂ (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _)

abbrev SumPairingType := type_of% (@sumPairingValue)

def thetaValue (p : M) : TangentSpace S p →ₗ[ℝ] TangentSpace S p × E p :=
  (LinearMap.id : TangentSpace S p →ₗ[ℝ] TangentSpace S p).prod 0

abbrev ThetaType := type_of% (@thetaValue)

abbrev SumBundle (B : SmoothVectorBundle S k ι E) := DirectSumBundle (tangentBundle S) B

def SumBundleExistsFor : Prop := Nonempty (SumBundle B)

def ThetaSmoothFor (V : SumBundle B) : Prop :=
  letI := V.space.topology
  ∀ X : Field S, SmoothSection V.space.bundle (fun p => thetaValue (E := E) p (X.val p))

/-- Component formula on the canonical smooth direct sum. -/
def connectionFormulaValue (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (N : NormalData B) (V : SumBundle B) :
    letI := V.space.topology
    Connection V.space.bundle → Prop := by
  letI := V.space.topology
  exact fun D =>
    ∀ (X Y : Field S) (ξ : Section B) (s : Section V.space.bundle),
      (∀ p, s.val p = (Y.val p, ξ.val p)) →
      ∀ p, (D.cov X s).val p =
        ((C.cov X Y).val p - shapeValue g N p (ξ.val p) (X.val p),
          (N.connection.cov X ξ).val p + N.form p (X.val p) (Y.val p))

abbrev ConnectionFormulaType := type_of% (@connectionFormulaValue)

def ConnectionExistsUniqueFor (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (N : NormalData B) (V : SumBundle B) : Prop :=
  letI := V.space.topology
  ∃! D : Connection V.space.bundle, connectionFormulaValue g C N V D

def ShapePairing : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E}, ShapePairingFor (B := B)

def ShapeSmooth : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E}, ShapeSmoothFor (B := B)

def SumBundleExists : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E}, SumBundleExistsFor (B := B)

def ThetaSmooth : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E} (V : SumBundle B), ThetaSmoothFor V

def ConnectionExistsUnique : Prop :=
  ∀ {n k : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E} (V : SumBundle B)
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (N : NormalData B),
    ConnectionExistsUniqueFor g C N V

end Specs.Geo0702.Immersion.FundamentalData
