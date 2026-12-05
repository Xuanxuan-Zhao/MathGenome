import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.LocalSystems
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.LocalOrientation
import Mathlib.LinearAlgebra.TensorProduct.Map

/-! The orientation system on the actual integral local homology groups. -/

open CategoryTheory
open scoped unitInterval TensorProduct

universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Top03Specs.OrientationSignSystem

open P202Specs.LocalOrientation P202Specs.Topology

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

abbrev fiber (n : ℕ) (x : M) := LocalGroup ℤ M x n

def projection (A : Manifold n M) : IntegralCover A → M := Sigma.fst

def negGenerator {V : Type*} [AddCommGroup V] [Module ℤ V]
    (u : Generators ℤ V) : Generators ℤ V :=
  ⟨-u.val, by
    unfold IsGenerator
    simpa only [Function.comp_def, Equiv.neg_apply, smul_neg] using
      ((Equiv.neg V).bijective.comp u.property)⟩

def sheetSwap (A : Manifold n M) (z : IntegralCover A) : IntegralCover A :=
  ⟨z.1, negGenerator z.2⟩

def Lifts (A : Manifold n M) {x y : M} (p : Path x y) (u : IntegralFiber A x)
    (L : C(unitInterval, IntegralCover A)) : Prop :=
  (∀ t, projection A (L t) = p t) ∧ L 0 = ⟨x, u⟩

/-- A map realizes a path class if all its path lifts have the prescribed endpoints. -/
def Realizes (A : Manifold n M) {x y : M} (γ : Path.Homotopic.Quotient x y)
    (T : fiber n x →ₗ[ℤ] fiber n y) : Prop :=
  ∀ (p : Path x y), Path.Homotopic.Quotient.mk p = γ →
    ∀ (u : IntegralFiber A x) (L : C(unitInterval, IntegralCover A)), Lifts A p u L →
      ∃ v : IntegralFiber A y, L 1 = ⟨y, v⟩ ∧ T u.val = v.val

/-- The canonical linear extension of the endpoint correspondence. -/
def classMap (A : Manifold n M) {x y : M} (γ : Path.Homotopic.Quotient x y) :
    fiber n x →ₗ[ℤ] fiber n y := by
  classical
  exact if h : ∃ T, Realizes A γ T then h.choose else 0

def MapLaws (A : Manifold n M) : Prop :=
  (∀ x, classMap A (Path.Homotopic.Quotient.refl x) = LinearMap.id) ∧
  ∀ {x y z : M} (α : Path.Homotopic.Quotient x y) (β : Path.Homotopic.Quotient y z),
    classMap A (α.trans β) = (classMap A β).comp (classMap A α)

/-- Assemble maps on the specified local groups using the functor laws. -/
def systemOfMaps (A : Manifold n M) (h : MapLaws A) : LocalSystem.{u,u} M where
  obj x := fiber n x.as
  map γ := ModuleCat.ofHom (classMap A γ)
  map_id x := ModuleCat.hom_ext (h.1 x.as)
  map_comp α β := ModuleCat.hom_ext (h.2 α β)

/-- The canonical orientation system. The laws are established on every manifold
by the lifting and sign-system theorems. -/
def system (A : Manifold n M) : LocalSystem.{u,u} M := by
  classical
  exact if h : MapLaws A then systemOfMaps A h else LocalSystem.constantLift M

/-- The bilinear form specified by the product of coefficients in either generator. -/
def bilinear (n : ℕ) (x : M) : fiber n x →ₗ[ℤ] fiber n x →ₗ[ℤ] ℤ := by
  classical
  exact if h : ∃ B : fiber n x →ₗ[ℤ] fiber n x →ₗ[ℤ] ℤ,
      ∀ (g : Generators ℤ (fiber n x)) (a b : ℤ),
        B (a • g.val) (b • g.val) = a * b
    then h.choose else 0

def pairing (n : ℕ) (x : M) : fiber n x ⊗[ℤ] fiber n x →ₗ[ℤ] ℤ :=
  TensorProduct.lift (bilinear n x)

/-- The fiber identification coming from the actual object equality. -/
def fiberIso (A : Manifold n M) (x : M)
    (h : LocalSystem.fiber (system A) x = fiber n x) :
    LocalSystem.fiber (system A) x ≃ₗ[ℤ] fiber n x :=
  (eqToIso h).toLinearEquiv

/-- The pointwise tensor square, with transport acting on both factors. -/
def tensorSquare (L : LocalSystem.{u,u} M) : LocalSystem.{u,u} M where
  obj x := ModuleCat.of ℤ (L.obj x ⊗[ℤ] L.obj x)
  map f := ModuleCat.ofHom (TensorProduct.map (L.map f).hom (L.map f).hom)
  map_id x := by
    rw [L.map_id]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  map_comp f g := by
    rw [L.map_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb]

def IsPairingMorphism (A : Manifold n M)
    (η : tensorSquare (system A) ⟶ LocalSystem.constantLift.{u,u} M) : Prop :=
  ∀ (x : M) (h : LocalSystem.fiber (system A) x = fiber n x)
    (a b : LocalSystem.fiber (system A) x),
    (η.app (FundamentalGroupoid.mk x) (a ⊗ₜ[ℤ] b)).down =
      pairing n x (fiberIso A x h a ⊗ₜ[ℤ] fiberIso A x h b)

def pairingMorphism (A : Manifold n M) :
    tensorSquare (system A) ⟶ LocalSystem.constantLift.{u,u} M := by
  classical
  exact if h : ∃ η, IsPairingMorphism A η then h.choose else 0

def rankOne : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (_A : Manifold n M) (x : M),
    Nonempty (fiber n x ≃ₗ[ℤ] ℤ)

def doubleCover : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M),
    Covering (projection A) ∧ ∀ x : M, Nonempty (IntegralFiber A x ≃ Bool)

def swapsSheets : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M),
    Continuous (sheetSwap A) ∧ Function.Involutive (sheetSwap A) ∧
    ∀ z : IntegralCover A, projection A (sheetSwap A z) = projection A z ∧
      sheetSwap A z ≠ z ∧
      ∀ w : IntegralCover A, projection A w = projection A z → w = z ∨ w = sheetSwap A z

def liftsUniquely : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M)
    {x y : M} (p : Path x y) (g : IntegralFiber A x),
    ∃! L, Lifts A p g L

def transportUnique : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M)
    {x y : M} (γ : Path.Homotopic.Quotient x y),
    Realizes A γ (classMap A γ) ∧
    ∀ T, Realizes A γ T → T = classMap A γ

def transportFromGenerator : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M)
    {x y : M} (p : Path x y) (u : IntegralFiber A x)
    (L : C(unitInterval, IntegralCover A)), Lifts A p u L →
      ∃ v : IntegralFiber A y, L 1 = ⟨y, v⟩ ∧
        ∀ T : fiber n x →ₗ[ℤ] fiber n y,
          T u.val = v.val ↔ T = classMap A (Path.Homotopic.Quotient.mk p)

def systemTransport : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M),
    ∃ h : ∀ x, LocalSystem.fiber (system A) x = fiber n x,
      ∀ {x y : M} (γ : Path.Homotopic.Quotient x y)
        (a : LocalSystem.fiber (system A) x),
        fiberIso A y (h y) (LocalSystem.transport (system A) γ a) =
          classMap A γ (fiberIso A x (h x) a)

def pairingFormula : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (_A : Manifold n M)
    (x : M) (g : IntegralFiber _A x) (a b : ℤ),
    pairing n x ((a • g.val) ⊗ₜ[ℤ] (b • g.val)) = a * b

def pairingPerfect : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (_A : Manifold n M) (x : M),
    Function.Bijective (bilinear n x)

def pairingInvariant : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M)
    {x y : M} (γ : Path.Homotopic.Quotient x y) (a b : fiber n x),
    pairing n y (classMap A γ a ⊗ₜ[ℤ] classMap A γ b) = pairing n x (a ⊗ₜ[ℤ] b)

def pairingMorphismFormula : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M),
    IsPairingMorphism A (pairingMorphism A)


abbrev FiberType := ∀ {M : Type u} [TopologicalSpace M], ℕ → M → ModuleCat.{u} ℤ
abbrev ProjectionType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
  (A : Manifold n M), IntegralCover A → M
abbrev NegGeneratorType := ∀ {V : Type u} [AddCommGroup V] [Module ℤ V],
  Generators ℤ V → Generators ℤ V
abbrev SheetSwapType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
  (A : Manifold n M), IntegralCover A → IntegralCover A
abbrev ClassMapType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
  (A : Manifold n M) {x y : M}, Path.Homotopic.Quotient x y → (fiber n x →ₗ[ℤ] fiber n y)
abbrev SystemType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M],
  Manifold n M → LocalSystem.{u,u} M
abbrev FiberIsoType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
  (A : Manifold n M) (x : M), LocalSystem.fiber (system A) x = fiber n x →
    (LocalSystem.fiber (system A) x ≃ₗ[ℤ] fiber n x)
abbrev BilinearType := ∀ {M : Type u} [TopologicalSpace M] (n : ℕ) (x : M),
  fiber n x →ₗ[ℤ] fiber n x →ₗ[ℤ] ℤ
abbrev PairingType := ∀ {M : Type u} [TopologicalSpace M] (n : ℕ) (x : M),
  (fiber n x ⊗[ℤ] fiber n x) →ₗ[ℤ] ℤ
abbrev PairingMorphismType := ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
  (A : Manifold n M), tensorSquare (system A) ⟶ LocalSystem.constantLift.{u,u} M

end Top03Specs.OrientationSignSystem
