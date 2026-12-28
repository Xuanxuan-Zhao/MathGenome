import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothPrincipal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C1_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.VCompare
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.BundleMetrics

noncomputable section
namespace JointTopology.Bundles.SmoothFrames
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames FrameEquivalence
open Specs.Geo0702.Core.Principal
variable {n r d : ℕ} {K G X Y P Q : Type} [RCLike K] [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
  {S : Manifold n .euclidean X} {V W : VBundle K X}

/-- A real smooth bundle presenting V, with K-linear charts after a fixed
real change of model coordinates. The total homeomorphism records the topology. -/
structure Lift (S : Manifold n .euclidean X) (V : VBundle K X) where
  dim : ℕ
  index : Type
  E : X → Type
  [add : ∀ x, AddCommGroup (E x)]
  [module : ∀ x, Module ℝ (E x)]
  [top : TopologicalSpace (Bundle.TotalSpace (Euclidean dim) E)]
  B : BundleDefs.VectorBundle S dim index E
  e : ∀ x, E x ≃+ V.E x
  total : Bundle.TotalSpace (Euclidean dim) E ≃ₜ V.Total
  over : ∀ x v, total ⟨x,v⟩ = ⟨x,e x v⟩
  model : Euclidean dim ≃ₗ[ℝ] Std K V.rank
  adapted : ∀ i x, x ∈ B.baseSet i → ∃ a : V.E x ≃ₗ[K] Std K V.rank,
    ∀ v, a (e x v) = model (B.trivialization i ⟨x,v⟩).2

attribute [instance] Lift.add Lift.module Lift.top

def Plot (A : Lift S V) {t : ℕ} (T : Manifold t .euclidean Y) (f : Y → V.Total) :=
  IsSmooth T A.B.totalManifold (A.total.symm ∘ f)

def Regular (A : Lift S V) (m : Option V.Metric) : Prop :=
  ∀ i (j k : Fin A.dim), SmoothOnBase S (fun x =>
    form m x (A.e x ((A.B.trivialization i).symm x (Pi.single j 1)))
      (A.e x ((A.B.trivialization i).symm x (Pi.single k 1)))) (A.B.baseSet i)

def Carries (A : Lift S V) (D : Lift S W) (f : V.Total → W.Total) : Prop :=
  IsSmooth A.B.totalManifold D.B.totalManifold (D.total.symm ∘ f ∘ A.total)

structure MatrixModel (ρ : G →* GeneralLinear K r) where
  dim : ℕ
  L : Manifold dim .euclidean G
  H : LieStructure L
  test : ∀ {t : ℕ} {Z : Type} [TopologicalSpace Z] (T : Manifold t .euclidean Z)
    (f : Z → G), IsSmooth T L f ↔ ∀ v, SmoothOnBase T (fun z => ρ (f z) v) Set.univ

variable {ρ : G →* GeneralLinear K r} {m : Option V.Metric} {l : Option W.Metric}
  {C : MatrixModel ρ}

abbrev Principal (C : MatrixModel ρ) (S : Manifold n .euclidean X)
    (P : Type) [TopologicalSpace P] := SmoothData.SmoothPrincipalBundle S C.L C.H P

/-- Frames vary smoothly exactly when their columns do. Include evaluation
on arbitrary smooth vector parameters. -/
def Evaluates {B : Principal C S P} (A : Lift S V)
    (J : Link ρ B.toPrincipalBundle V m) : Prop :=
  Regular A m ∧ ∀ {t : ℕ} {Z : Type} [TopologicalSpace Z] (T : Manifold t .euclidean Z)
    (p : Z → P), (IsSmooth T B.totalManifold p ↔ ∀ v, Plot A T (fun z => J.ev (p z) v)) ∧
    (IsSmooth T B.totalManifold p → ∀ v : Z → Std K r, SmoothOnBase T v Set.univ →
      Plot A T (fun z => J.ev (p z) (v z)))

def SmoothVIso (A : Lift S V) (D : Lift S W) (m : Option V.Metric) (l : Option W.Metric) :=
  {i : VIso m l // Carries A D i.map ∧
    Carries D A (fun z => ⟨z.1,(i.equiv z.1).symm z.2⟩)}

def CarriesPull (A : Lift S V) {t : ℕ} {T : Manifold t .euclidean Y} (f : C(Y,X))
    (D : Lift T (V.pullback f)) : Prop :=
  Plot A D.B.totalManifold (fun z => ⟨f (D.total z).1,(D.total z).2⟩)

def Equivalence (C : MatrixModel ρ) (b : Bool) : Prop :=
  ∀ {n : ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
    {S : Manifold n .euclidean X} (B : Principal C S P),
    (∃ (V : VBundle K X) (A : Lift S V) (m : Option V.Metric),
      m.isSome = b ∧ ∃ J : Link ρ B.toPrincipalBundle V m, Evaluates (B := B) A J) ∧
    ∀ {V : VBundle K X} (A : Lift S V) {m : Option V.Metric}, m.isSome = b →
    ∀ J : Link ρ B.toPrincipalBundle V m, Evaluates (B := B) A J →
    (∃ e : AssociatedTotal B.toPrincipalBundle (standardPerm ρ) ≃ₜ V.Total,
      ∀ p v, e (associatedMk B.toPrincipalBundle (standardPerm ρ) p v) = J.ev p v) ∧
    (∀ {Q : Type} [TopologicalSpace Q] (F : Principal C S Q) {W : VBundle K X}
      (D : Lift S W) {l : Option W.Metric}, l.isSome = b →
      ∀ I : Link ρ F.toPrincipalBundle W l, Evaluates (B := F) D I →
      ∃ E : SmoothPrincipalIso B F ≃ SmoothVIso A D m l, ∀ i p v,
        (E i).val.map (J.ev p v) = I.ev (i.toHomeomorph p) v) ∧
    ∀ {t : ℕ} {Y : Type} [TopologicalSpace Y] (T : Manifold t .euclidean Y)
      (f : C(Y,X)), IsSmooth T S f →
      ∃ (R : SmoothPrincipalPullback B T f f.continuous) (D : Lift T (V.pullback f))
        (l : Option (V.pullback f).Metric), l.isSome = b ∧
        (∀ y u v, form l y u v = form m (f y) u v) ∧
        CarriesPull A f D ∧
        ∃ I : Link ρ R.bundle.toPrincipalBundle (V.pullback f) l,
          Evaluates (B := R.bundle) D I ∧
          ∀ p v, (⟨f (I.ev p v).1,(I.ev p v).2⟩ : V.Total) = J.ev p.val.2 v

def framesType : Prop :=
  ∀ (K : Type) [RCLike K] (r : ℕ),
    (∃ C : MatrixModel (MonoidHom.id (GeneralLinear K r)), Equivalence C false) ∧
    (∃ C : MatrixModel (isometryGroup K r).subtype, Equivalence C true)

def tautologicalType : Prop :=
  ∀ (K : Type) [RCLike K] {n : ℕ} {X : Type} [TopologicalSpace X]
    {S : Manifold n .euclidean X} {V : VBundle K X} (A : Lift S V),
    (∀ C : MatrixModel (MonoidHom.id (GeneralLinear K V.rank)),
      ∃ B : Principal C S (Frame V), B.proj = Frame.base ∧ B.action.act = right V ∧
        ∃ J : Link (MonoidHom.id _) B.toPrincipalBundle V none, Evaluates (B := B) A J ∧
          ∀ p v, J.ev p v = ⟨p.base,p.iso v⟩) ∧
    ∀ (m : V.Metric), Regular A (some m) →
      ∀ C : MatrixModel (isometryGroup K V.rank).subtype,
      ∃ B : Principal C S (OrthoFrame V m), B.proj = (fun p => p.val.base) ∧
        B.action.act = orthoRight V m ∧
        ∃ J : Link (isometryGroup K V.rank).subtype B.toPrincipalBundle V (some m),
          Evaluates (B := B) A J ∧ ∀ p v, J.ev p v = ⟨p.val.base,p.val.iso v⟩

def metricsType : Prop :=
  ∀ (K : Type) [RCLike K] {n : ℕ} {X : Type} [TopologicalSpace X]
    {S : Manifold n .euclidean X} {V : VBundle K X} (A : Lift S V),
    ∃ m : V.Metric, Regular A (some m)

def SumLift (A : Lift S V) (D : Lift S W) (U : Lift S (V.sum W)) : Prop :=
  Carries U A (fun z => ⟨z.1,z.2.1⟩) ∧ Carries U D (fun z => ⟨z.1,z.2.2⟩)

def operationsType : Prop :=
  ∀ (K : Type) [RCLike K] {n : ℕ} {X : Type} [TopologicalSpace X]
    {S : Manifold n .euclidean X} {V : VBundle K X} (A : Lift S V),
    (∃ D : Lift S V.dual, ∃ U : Lift S (V.dual.sum V), SumLift D A U ∧
      SmoothOnBase U.B.totalManifold (fun z =>
        let p := U.total z
        (show V.E p.1 →L[K] K from p.2.1) p.2.2) Set.univ) ∧
    ∀ {W : VBundle K X} (D : Lift S W),
      (∃ U : Lift S (V.sum W), SumLift A D U) ∧
      ∀ (m : W.Metric), Regular D (some m) →
      ∀ (i : V.MapOver W (ContinuousMap.id X)), (∀ x, Function.Injective (i.linear x)) →
      Carries A D (fun z => ⟨z.1,i.linear z.1 z.2⟩) →
      ∃ (R : VBundle K X) (F : Lift S R) (U : Lift S (V.sum R)) (e : (V.sum R).Iso W),
        SumLift A F U ∧ Carries U D (fun z => ⟨z.1,e.equiv z.1 z.2⟩) ∧
        Carries D U (fun z => ⟨z.1,(e.equiv z.1).symm z.2⟩) ∧
        (∀ x v, e.equiv x (v,0) = i.linear x v) ∧
        ∀ x v w, m.inner x (i.linear x v) (e.equiv x (0,w)) = 0

def complexificationType : Prop :=
  ∀ {n : ℕ} {X : Type} [TopologicalSpace X]
    {S : Manifold n .euclidean X} {V : VBundle ℝ X} (A : Lift S V),
    ∃ (W : VBundle ℂ X) (D : Lift S W) (U : Lift S (V.sum V))
      (e : (V.sum V).Iso W.underlyingReal), SumLift A A U ∧ W.rank = V.rank ∧
      (∀ x v w, e.equiv x (-w,v) = Complex.I • (show W.E x from e.equiv x (v,w))) ∧
      IsSmooth U.B.totalManifold D.B.totalManifold (fun z =>
        let p := U.total z
        D.total.symm ⟨p.1,e.equiv p.1 p.2⟩) ∧
      IsSmooth D.B.totalManifold U.B.totalManifold (fun z =>
        let p := D.total z
        U.total.symm ⟨p.1,(e.equiv p.1).symm p.2⟩)

open SmoothManifolds.BundleOperationsData Comparison

def realType : Prop :=
  ∀ {n r : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
    {ι : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
    (B : BundleDefs.VectorBundle S r ι E) (P : Presentation B),
    ∃ A : Lift S P.V,
      (∀ (g : SmoothData.SmoothMetric B), ∃ m : P.V.Metric, Regular A (some m) ∧
        ∀ x u v, m.inner x (P.e x u) (P.e x v) = g.form x u v) ∧
      ∃ h : Bundle.TotalSpace (Euclidean r) E ≃ₜ P.V.Total,
        (∀ x v, h ⟨x,v⟩ = ⟨x,P.e x v⟩) ∧
        IsSmooth B.totalManifold A.B.totalManifold (A.total.symm ∘ h) ∧
        IsSmooth A.B.totalManifold B.totalManifold (h.symm ∘ A.total)

def complexType : Prop :=
  ∀ {n k : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
    {ι : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (k+k)) E)]
    {B : BundleDefs.VectorBundle S (k+k) ι E} (J : SmoothData.SmoothComplexStructure B),
    Nonempty (SmoothData.SmoothHermitianMetric J) ∧
    ∃ (V : VBundle ℂ X) (A : Lift S V) (e : ∀ x, E x ≃ₗ[ℝ] V.underlyingReal.E x),
      V.rank = k ∧ (∀ x v, e x (J.mulI x v) = Complex.I • (show V.E x from e x v)) ∧
      (∀ (g : SmoothData.SmoothHermitianMetric J), ∃ m : V.Metric, Regular A (some m) ∧
        ∀ x u v, m.inner x (e x u) (e x v) = g.form x v u) ∧
      ∃ h : Bundle.TotalSpace (Euclidean (k+k)) E ≃ₜ V.Total,
        (∀ x v, h ⟨x,v⟩ = ⟨x,e x v⟩) ∧
        IsSmooth B.totalManifold A.B.totalManifold (A.total.symm ∘ h) ∧
        IsSmooth A.B.totalManifold B.totalManifold (h.symm ∘ A.total)

def realOperationsType : Prop :=
  Specs.SmoothManifolds.Ch05.BundleMetrics.exists_smoothFiberMetricType.{0,0,0} ∧
  Specs.SmoothManifolds.Ch05.BundleOperations.exists_directSumType.{0,0,0,0,0} ∧
  Comparison.Spec.sum.{0,0,0,0,0} ∧
  Specs.SmoothManifolds.Ch05.BundleOperations.exists_dualType.{0,0,0} ∧
  Comparison.Spec.dual.{0,0,0} ∧ Comparison.Spec.metric.{0,0,0}

end JointTopology.Bundles.SmoothFrames
