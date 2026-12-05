import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OpenSubmanifoldsAndProducts
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentBundleStructure
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch06.VectorFieldDerivations
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.RegularDomains

namespace Specs.Geo06.InwardBoundaryFlowout

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.VectorFieldData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.RegularDomainData
  Set Filter
open scoped Topology

universe u

/-- An inward vector has positive normal component in every boundary chart.
The other models have empty intrinsic boundary. -/
def PositiveNormal : (n : ℕ) → ModelKind → Euclidean n → Prop
  | n + 1, .halfSpace, v => 0 < v (Fin.last n)
  | _, _, _ => True

def IsStrictlyInward {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {B : TangentBundleStructure S} (X : SmoothField B) : Prop :=
  ∀ (q : intrinsicBoundary S) (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val)
    (hq : q.val ∈ e.source), PositiveNormal n a (B.fiberCoordinates.equiv e he q.val hq (X.val q.val))

/-- Boundary-product coordinates delete the ambient normal coordinate and append
elapsed time. In dimension zero the source is empty. -/
def coordinates {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (e : ModelChart n a M)
    (x : intrinsicBoundary S × ℝ) : Euclidean (n - 1 + 1) :=
  Fin.snoc (fun i : Fin (n - 1) =>
    (e x.1.val).val ⟨i.val, lt_of_lt_of_le i.isLt (Nat.sub_le n 1)⟩) x.2

/-- Relative openness in boundary times nonnegative real time. -/
def IsRelativelyOpen {Q : Type u} [TopologicalSpace Q] (W : Set (Q × ℝ)) : Prop :=
  W ⊆ univ ×ˢ Ici 0 ∧
    IsOpen ((fun z : Q × ↥(Ici (0 : ℝ)) => (z.1, z.2.val)) ⁻¹' W)

/-- The intrinsic ODE on a right interval, including a right derivative at zero. -/
def IsIntegralOn {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {B : TangentBundleStructure S} (X : SmoothField B)
    (I : Set ℝ) (γ : ℝ → M) : Prop :=
  ContinuousOn γ I ∧ ∀ t ∈ I,
    ∀ (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) (ht : γ t ∈ e.source),
      HasDerivWithinAt (fun s => (e (γ s)).val)
        (B.fiberCoordinates.equiv e he (γ t) ht (X.val (γ t))) I t

/-- A real coordinate is conserved when its differential annihilates the field.
At each point a local Euclidean representative in one chart suffices. In a
product with the parameter line this tests the parameter component of the field. -/
def IsFirstIntegral {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {B : TangentBundleStructure S}
    (X : SmoothField B) (f : M → ℝ) : Prop :=
  ∀ p : M, ∃ (e : ModelChart n a M) (he : e ∈ S.smoothStructure.val) (hp : p ∈ e.source)
    (g : Euclidean n → ℝ) (D : Euclidean n →L[ℝ] ℝ),
    HasFDerivAt g D (e p).val ∧
    (fun y => g (e y).val) =ᶠ[𝓝 p] f ∧
    D (B.fiberCoordinates.equiv e he p hp (X.val p)) = 0

/-- The flowout along the full zero section, before shrinking for injectivity. -/
structure IsFlowout {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {B : TangentBundleStructure S} (X : SmoothField B)
    (W : Set (intrinsicBoundary S × ℝ)) (F : W → M) : Prop where
  isRelativelyOpen : IsRelativelyOpen W
  zero_mem : ∀ q : intrinsicBoundary S, (q, 0) ∈ W
  zero : ∀ q (h : (q, 0) ∈ W), F ⟨(q, 0), h⟩ = q.val
  continuous : Continuous F
  smooth : ∀ (e d : ModelChart n a M),
    e ∈ S.smoothStructure.val → d ∈ S.smoothStructure.val →
    ∀ x : W, x.val.1.val ∈ e.source → F x ∈ d.source →
      LocalCoordinateExtension (⊤ : ℕ∞) (fun y : W => coordinates e y.val)
        (fun y => (d (F y)).val) x
  initialSegment : ∀ x : W, ∃ b : ℝ, 0 < b ∧ x.val.2 < b ∧
    ∀ t ∈ Ico 0 b, (x.val.1, t) ∈ W
  trajectory : ∀ (q : intrinsicBoundary S) (b : ℝ), 0 < b →
    (∀ t ∈ Ico 0 b, (q, t) ∈ W) →
    ∃ γ : ℝ → M, IsIntegralOn X (Ico 0 b) γ ∧ γ 0 = q.val ∧
      ∀ t (_ht : t ∈ Ico 0 b) (h : (q, t) ∈ W), γ t = F ⟨(q, t), h⟩
  agrees : ∀ (x : W) (b : ℝ) (γ : ℝ → M), 0 < b → x.val.2 ∈ Icc 0 b →
    IsIntegralOn X (Icc 0 b) γ → γ 0 = x.val.1.val → F x = γ x.val.2
  preserves : ∀ f : M → ℝ, IsFirstIntegral X f → ∀ x : W, f (F x) = f x.val.1.val

/-- An open restriction of the same flowout that is a smooth diffeomorphism. -/
def HasDiffeomorphicRestriction {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (W : Set (intrinsicBoundary S × ℝ)) (F : W → M) :
    Prop :=
  ∃ (A : Set W) (V : Set M), IsOpen A ∧ IsOpen V ∧
    (∀ q (h : (q, 0) ∈ W), (⟨(q, 0), h⟩ : W) ∈ A) ∧ intrinsicBoundary S ⊆ V ∧
    ∃ H : A ≃ₜ V, (∀ x : A, (H x).val = F x.val) ∧
      ∀ (d e : ModelChart n a M), d ∈ S.smoothStructure.val → e ∈ S.smoothStructure.val →
        ∀ y : V, y.val ∈ d.source → (H.symm y).val.val.1.val ∈ e.source →
          LocalCoordinateExtension (⊤ : ℕ∞) (fun z : V => (d z.val).val)
            (fun z => coordinates e (H.symm z).val.val) y

def inward_flowoutType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (B : TangentBundleStructure S) (X : SmoothField B),
    IsStrictlyInward X →
    ∃ (W : Set (intrinsicBoundary S × ℝ)) (F : W → M),
      IsFlowout X W F ∧ HasDiffeomorphicRestriction W F

/-- A field given only on an open boundary neighborhood is a field on the
restricted manifold. The displayed boundary identification uses the actual
inclusion into the ambient manifold. The open image in the restricted manifold
is open in the ambient manifold by the open inclusion. -/
def inward_flowout_on_openType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M) (U : Set M) (hU : IsOpen U)
    (R : SmoothManifold n a U),
    R.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val U hU) →
    intrinsicBoundary S ⊆ U →
    ∀ (B : TangentBundleStructure R) (X : SmoothField B), IsStrictlyInward X →
    ∃ E : intrinsicBoundary R ≃ₜ intrinsicBoundary S,
      (∀ q : intrinsicBoundary R, (E q).val = q.val.val) ∧
      (∀ V : Set U, IsOpen V → IsOpen (Subtype.val '' V : Set M)) ∧
      ∃ (W : Set (intrinsicBoundary R × ℝ)) (F : W → U),
        IsFlowout X W F ∧ HasDiffeomorphicRestriction W F

/-- In the ordinary product with the standard real line, a zero parameter
component makes the flowout preserve the actual second projection. -/
def parameter_flowout_on_openType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : SmoothManifold n a M)
    (C : ProductCoordinates n a 1 .euclidean (productKind n a 1 .euclidean))
    (P : SmoothManifold (n + 1) (productKind n a 1 .euclidean) (M × ℝ)),
    P.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (productAtlas C S.smoothStructure.val {realChart}) →
    ∀ (U : Set (M × ℝ)) (hU : IsOpen U) (R : SmoothManifold (n + 1) (productKind n a 1 .euclidean) U),
    R.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (openSubsetAtlas P.smoothStructure.val U hU) →
    intrinsicBoundary P ⊆ U →
    ∀ (B : TangentBundleStructure R) (X : SmoothField B), IsStrictlyInward X →
    (∀ (p : U) (e : ModelChart n a M), e ∈ S.smoothStructure.val →
      let d := (productChart C e realChart).subtypeRestr (s := ⟨U, hU⟩) ⟨p⟩
      ∀ (hd : d ∈ R.smoothStructure.val) (hp : p ∈ d.source),
        (C.linearEquiv.symm (B.fiberCoordinates.equiv d hd p hp (X.val p))).2 = 0) →
    ∃ E : intrinsicBoundary R ≃ₜ intrinsicBoundary P,
      (∀ q : intrinsicBoundary R, (E q).val = q.val.val) ∧
      (∀ V : Set U, IsOpen V → IsOpen (Subtype.val '' V : Set (M × ℝ))) ∧
      ∃ (W : Set (intrinsicBoundary R × ℝ)) (F : W → U),
        IsFlowout X W F ∧ HasDiffeomorphicRestriction W F ∧
        ∀ x : W, (F x).val.2 = (E x.val.1).val.2

end Specs.Geo06.InwardBoundaryFlowout
