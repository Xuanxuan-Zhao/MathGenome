import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CornerManifolds
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FormPullback
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Corners.Stokes

/-! Exterior fields and pullback on the shared maximal corner atlas. -/
noncomputable section

namespace Specs.Geo06.CornerForms

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.CovectorData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorDerivativeData _root_.SmoothManifolds.CornerData
  _root_.SmoothManifolds.CornerProductData _root_.SmoothManifolds.CornerStokesData
open Specs.Geo06.CornerManifolds (orthantDerivative tangentFiber CornerChartAt)
open Set
open scoped ContDiff
universe u

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- The domain in the source orthant on which the two charts represent the map. -/
def mapDomain (f : M → N) (c : CornerChart n M) (d : CornerChart m N) :
    Set (Orthant n c.1) :=
  {x | x ∈ c.2.target ∧ f (c.2.symm x) ∈ d.2.source}

/-- The full coordinate derivative, determined on the actual chart domain. -/
def coordinateDerivativeValue (f : M → N) (c : CornerChart n M)
    (d : CornerChart m N) (p : M) : Euclidean n →L[ℝ] Euclidean m :=
  orthantDerivative (mapDomain f c d) (fun x => (d.2 (f (c.2.symm x))).val) (c.2 p)

abbrev coordinateDerivativeType := type_of% @coordinateDerivativeValue

variable {S : CornerManifold n M} {T : CornerManifold m N} {k : ℕ}

/-- Evaluation of the actual pullback in any source and target charts. -/
def IsPullback (f : M → N) (α : Form T k) (β : Form S k) : Prop :=
  ∀ (c : CornerChart n M) (hc : c ∈ S.atlas)
    (d : CornerChart m N) (hd : d ∈ T.atlas) (p : c.2.source)
    (hq : f p.val ∈ d.2.source),
    β.field c hc p =
      (α.field d hd ⟨f p.val, hq⟩).compContinuousLinearMap
        (coordinateDerivativeValue f c d p.val)

/-- Evaluation on each increasing coordinate frame detects continuity. -/
def IsContinuousForm (α : Form S k) : Prop :=
  ∀ c (hc : c ∈ S.atlas) (I : Index n k),
    Continuous (fun p => α.field c hc p
      (fun j => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I j) 1))

/-- Alternating fields on the full tangent spaces obtained by the derivative gluing. -/
abbrev TangentField (S : CornerManifold n M) (k : ℕ) :=
  ∀ p : M, (↥(tangentFiber S.atlas p)) [⋀^Fin k]→ₗ[ℝ] ℝ

def EvaluatesAs (α : Form S k) (η : TangentField S k) : Prop :=
  ∀ (p : M) (c : CornerChartAt S.atlas p) (v : Fin k → ↥(tangentFiber S.atlas p)),
    η p v = α.field c.val c.property.1 ⟨p, c.property.2⟩ (fun j => (v j).val c)

def tangent_fieldType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M],
  ∀ (S : CornerManifold n M) (k : ℕ),
    (∀ α : Form S k, ∃! η : TangentField S k, EvaluatesAs α η) ∧
    (∀ η : TangentField S k, ∃! α : Form S k, EvaluatesAs α η)

def continuous_coefficientsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M],
  ∀ (S : CornerManifold n M) (k : ℕ) (α : Form S k),
    IsContinuousForm α ↔ ∀ c (hc : c ∈ S.atlas), Continuous (α.field c hc)

def regular_coefficientsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M],
  ∀ (S : CornerManifold n M) (k : ℕ) (r : ℕ∞) (α : Form S k),
    IsRegularForm r α ↔ ∀ c (hc : c ∈ S.atlas),
      LocallyContDiffAlong r (fun p : c.2.source => (c.2 p.val).val)
        (fun p (I : Index n k) => α.field c hc p
          (fun j => Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I j) 1))

def pullback_existsType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N],
  ∀ (S : CornerManifold n M) (T : CornerManifold m N) (k : ℕ) (f : M → N),
    CornerMapContDiff 1 S T f → ∀ α : Form T k, ∃! β : Form S k, IsPullback f α β

def pullback_continuousType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N],
  ∀ (S : CornerManifold n M) (T : CornerManifold m N) (k : ℕ) (f : M → N),
    CornerMapContDiff 1 S T f → ∀ (α : Form T k) (β : Form S k),
      IsPullback f α β → IsContinuousForm α → IsContinuousForm β

def pullback_regularType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N],
  ∀ (S : CornerManifold n M) (T : CornerManifold m N) (k : ℕ) (f : M → N),
    CornerMapContDiff ⊤ S T f → ∀ (r : ℕ∞) (α : Form T k) (β : Form S k),
      IsPullback f α β → IsRegularForm r α → IsRegularForm r β

/-- The linear tangent map has the literal coordinate Jacobian in every chart pair. -/
def IsTangentDifferential (f : M → N) (p : M)
    (L : ↥(tangentFiber S.atlas p) →ₗ[ℝ] ↥(tangentFiber T.atlas (f p))) : Prop :=
  ∀ (c : CornerChartAt S.atlas p) (d : CornerChartAt T.atlas (f p))
    (v : ↥(tangentFiber S.atlas p)),
    (L v).val d = coordinateDerivativeValue f c.val d.val p (v.val c)

def differential_existsType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : CornerManifold n M) (T : CornerManifold m N) (f : M → N),
    CornerMapContDiff 1 S T f → ∀ p,
      ∃! L : ↥(tangentFiber S.atlas p) →ₗ[ℝ] ↥(tangentFiber T.atlas (f p)),
        IsTangentDifferential f p L

def pullback_evaluationType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : CornerManifold n M) (T : CornerManifold m N) (f : M → N) (k : ℕ)
    (α : Form T k) (β : Form S k) (η : TangentField T k) (θ : TangentField S k),
    IsPullback f α β → EvaluatesAs α η → EvaluatesAs β θ →
    ∀ (p : M) (L : ↥(tangentFiber S.atlas p) →ₗ[ℝ] ↥(tangentFiber T.atlas (f p))),
      IsTangentDifferential f p L → ∀ (v : Fin k → ↥(tangentFiber S.atlas p)),
        θ p v = η (f p) (fun j => L (v j))

/-- Chartwise multiplication uses the same homogeneous exterior algebra. -/
def IsWedge {l : ℕ} (α : Form S k) (β : Form S l) (γ : Form S (k+l)) : Prop :=
  ∀ c (hc : c ∈ S.atlas) (p : c.2.source),
    ∃ x : Fiber (Euclidean n) k, ∃ y : Fiber (Euclidean n) l,
      evaluate (Euclidean n) k x = (α.field c hc p).toAlternatingMap ∧
      evaluate (Euclidean n) l y = (β.field c hc p).toAlternatingMap ∧
      evaluate (Euclidean n) (k+l) (wedge x y) = (γ.field c hc p).toAlternatingMap

def wedge_existsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : CornerManifold n M)
    (k l : ℕ) (α : Form S k) (β : Form S l), ∃! γ : Form S (k+l), IsWedge α β γ

def wedge_regularType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : CornerManifold n M)
    (k l : ℕ) (α : Form S k) (β : Form S l) (γ : Form S (k+l)), IsWedge α β γ →
    (IsContinuousForm α → IsContinuousForm β → IsContinuousForm γ) ∧
    (∀ s : ℕ∞, IsRegularForm s α → IsRegularForm s β → IsRegularForm s γ)

def pullback_wedgeType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : CornerManifold n M) (T : CornerManifold m N) (f : M → N) (k l : ℕ)
    (α : Form T k) (β : Form T l) (γ : Form T (k+l))
    (α' : Form S k) (β' : Form S l) (γ' : Form S (k+l)), IsWedge α β γ →
    IsPullback f α α' → IsPullback f β β' → IsPullback f γ γ' → IsWedge α' β' γ'

def pullback_idType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : CornerManifold n M)
    (k : ℕ) (α : Form S k), IsPullback id α α

def pullback_compType : Prop :=
  ∀ {n m l : ℕ} {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace P] (S : CornerManifold n M) (T : CornerManifold m N)
    (R : CornerManifold l P) (k : ℕ) (f : M → N) (g : N → P),
    CornerMapContDiff 1 S T f → CornerMapContDiff 1 T R g →
    ∀ (α : Form R k) (β : Form T k) (γ : Form S k),
      IsPullback g α β → IsPullback f β γ →
      CornerMapContDiff 1 S R (g ∘ f) ∧ IsPullback (g ∘ f) α γ

def pullback_degree_zeroType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : CornerManifold n M) (T : CornerManifold m N)
    (f : M → N) (α : Form T 0) (β : Form S 0), IsPullback f α β →
      ∀ (c : CornerChart n M) (hc : c ∈ S.atlas)
        (d : CornerChart m N) (hd : d ∈ T.atlas) (p : c.2.source) (hp : f p.val ∈ d.2.source),
        β.field c hc p (Fin.elim0 : Fin 0 → Euclidean n) =
          α.field d hd ⟨f p.val,hp⟩ (Fin.elim0 : Fin 0 → Euclidean m)

def pullback_top_degreeType : Prop :=
  ∀ {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : CornerManifold n M) (T : CornerManifold n N)
    (f : M → N) (α : Form T n) (β : Form S n), IsPullback f α β →
      ∀ (c : CornerChart n M) (hc : c ∈ S.atlas)
        (d : CornerChart n N) (hd : d ∈ T.atlas) (p : c.2.source) (hp : f p.val ∈ d.2.source),
        β.field c hc p (Pi.basisFun ℝ (Fin n)) =
          (coordinateDerivativeValue f c d p.val).toLinearMap.det *
            α.field d hd ⟨f p.val,hp⟩ (Pi.basisFun ℝ (Fin n))

section Ordinary
variable {a b : ModelKind} {A : SmoothManifold n a M} {B : SmoothManifold m b N}

/-- The maximal corner atlas determined by the ordinary charts in linear orthant coordinates. -/
def IsOrdinaryRealization (A : SmoothManifold n a M) (E : ModelOrthantCoordinates n a)
    (S : CornerManifold n M) : Prop :=
  S.atlas = cornerMaximalExtension (ordinaryCornerAtlas E A.smoothStructure.val)

/-- Coordinate extensions with genuine ordinary charts on the target. -/
def CornerToOrdinaryContDiff (s : ℕ∞) (S : CornerManifold n M)
    (B : SmoothManifold m b N) (f : M → N) : Prop :=
  Continuous f ∧ ∀ (c : CornerChart n M), c ∈ S.atlas →
    ∀ (d : ModelChart m b N), d ∈ B.smoothStructure.val →
    ∀ p ∈ c.2.source, f p ∈ d.source →
      LocalCoordinateExtension s (fun q => (c.2 q).val) (fun q => (d (f q)).val) p

def mixed_mapType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {b : ModelKind} (S : CornerManifold n M) (B : SmoothManifold m b N)
    (F : ModelOrthantCoordinates m b) (T : CornerManifold m N),
    IsOrdinaryRealization B F T → ∀ (s : ℕ∞) (f : M → N),
      CornerToOrdinaryContDiff s S B f ↔ CornerMapContDiff s S T f

/-- The ordinary exterior field and corner field have the same exterior evaluation. -/
def AgreesWithOrdinary (A : SmoothManifold n a M) (C : CotangentBundle A)
    (E : ModelOrthantCoordinates n a) (α : Field A k) (β : Form S k) : Prop :=
  ∀ (c : ModelChart n a M) (hc : c ∈ A.smoothStructure.val)
    (he : ordinaryCornerChart E c ∈ S.atlas)
    (p : M) (hp : p ∈ c.source) (hq : p ∈ (ordinaryCornerChart E c).2.source)
    (v : Fin k → Euclidean n),
    β.field (ordinaryCornerChart E c) he ⟨p, hq⟩ v =
      evaluate (TangentSpace A p) k (α p)
        (fun j => (C.tangent.fiberCoordinates.equiv c hc p hp).symm (E.linearEquiv.symm (v j)))

def ordinary_fieldsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M],
  ∀ {a : ModelKind} (A : SmoothManifold n a M) (C : CotangentBundle A) (E : ModelOrthantCoordinates n a)
    (S : CornerManifold n M), IsOrdinaryRealization A E S → ∀ k,
      (∀ α : Field A k, ∃! β : Form S k, AgreesWithOrdinary A C E α β) ∧
      (∀ β : Form S k, ∃! α : Field A k, AgreesWithOrdinary A C E α β)

def ordinary_regularityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M],
  ∀ {a : ModelKind} (A : SmoothManifold n a M) (C : CotangentBundle A) (E : ModelOrthantCoordinates n a)
    (S : CornerManifold n M), IsOrdinaryRealization A E S →
    ∀ (k : ℕ) (α : Field A k) (β : Form S k), AgreesWithOrdinary A C E α β →
      (IsContinuousField C k α ↔ IsContinuousForm β) ∧
      ∀ r : ℕ∞, IsRegularField C r k α ↔ IsRegularForm r β

def ordinary_pullbackType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N],
  ∀ {a b : ModelKind} (A : SmoothManifold n a M) (B : SmoothManifold m b N)
    (C : CotangentBundle A) (D : CotangentBundle B)
    (E : ModelOrthantCoordinates n a) (F : ModelOrthantCoordinates m b)
    (S : CornerManifold n M) (T : CornerManifold m N),
    IsOrdinaryRealization A E S → IsOrdinaryRealization B F T →
    ∀ (f : M → N) (hf : IsSmoothMap A B f) (k : ℕ) (α : Field B k) (β : Form T k),
      AgreesWithOrdinary B D F α β →
      CornerMapContDiff ⊤ S T f ∧
      ∀ γ : Form S k, IsPullback f β γ →
        AgreesWithOrdinary A C E (Specs.Geo06.FormPullback.smoothPullbackValue A B f hf α) γ

def ordinary_finite_pullbackType : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {a b : ModelKind} (A : SmoothManifold n a M) (B : SmoothManifold m b N)
    (C : CotangentBundle A) (D : CotangentBundle B)
    (E : ModelOrthantCoordinates n a) (F : ModelOrthantCoordinates m b)
    (S : CornerManifold n M) (T : CornerManifold m N),
    IsOrdinaryRealization A E S → IsOrdinaryRealization B F T →
    ∀ (f : M → N), ManifoldContDiff 1 A.smoothStructure.val B.smoothStructure.val f →
    ∀ (k : ℕ) (α : Field B k) (β : Form T k), AgreesWithOrdinary B D F α β →
      CornerMapContDiff 1 S T f ∧
      ∀ (X : ∀ p, Specs.Geo06.FormPullback.TangentComparison A p)
        (Y : ∀ q, Specs.Geo06.FormPullback.TangentComparison B q)
        (γ : Form S k), IsPullback f β γ →
        AgreesWithOrdinary A C E (Specs.Geo06.FormPullback.finitePullbackValue A B f X Y α) γ

end Ordinary
end Specs.Geo06.CornerForms
