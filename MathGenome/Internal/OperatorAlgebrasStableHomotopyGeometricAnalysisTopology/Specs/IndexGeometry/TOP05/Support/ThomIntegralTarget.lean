import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MilnorCoextension

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.ThomIntegralTargetSpec
open MilnorGradedModelSpec MilnorCoextensionSpec ModOperationsSpec MilnorSpec
open TheoriesSpec IndexGeometry.TOP05.Sequential ThomLevels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {p : ℕ} {I : Type} (M : Model p)

/-- Coefficient part of the tensor identity on V ⊗ (A □ k),
written in the ambient A ⊗ V. -/
def shear (V : Comodule M.toCoalgebra I) (x : Tensor p I (B p)) :=
  ext (fun z => ext (fun w =>
    sign p (V.deg w.2) (deg z.2) • ten (M.mul w.1 z.2) (b p w.2))
    (V.coact z.1)) x

def counit (x : Tensor p (B p) I) := ext (fun z => M.eps z.1 • b p z.2) x

/-- After tensor identity and projection on coefficients, only the
restriction on the bars remains. The formula allows arbitrary bar length. -/
def comparison : Prop :=
  ∀ (I : Type) (V : Comodule M.toCoalgebra I) (x : Vec p I),
    let y := shear M V (ten x (b p (one p)))
    y = ext V.coact x ∧ counit M y = x ∧
    ∀ (s : ℕ) (bars : Fin s → A p),
      ((fun i => project E0 (project E (bars i))), counit M y) =
      ((fun i => project E0 (bars i)), x)

section
variable {C : Type 1} [Category.{1} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] (F : C) [MonObj F] (S : ℤ → C) (Z : C)
  (η : 𝟙_ C ⟶ Z) (red : Z ⟶ F)

/-- Use the natural balanced tensor presentation with the field between
the two spectra. Its second input retains the suspension by j. -/
def smashUnit (X : C) : Prop :=
  RightBasisSpec.Kunneth F S X ∧
  ∀ (n j : ℤ) (x : S j ⟶ X ⊗ F) (y : S n ⟶ (S j ⊗ F) ⊗ 𝟙_ C),
    RightBasisSpec.external F S X (𝟙_ C) n j x y ≫
      (𝟙 (X ⊗ F) ⊗ₘ η) =
    RightBasisSpec.external F S X Z n j x (y ≫ (S j ⊗ F) ◁ η)

def coords (r : ∀ i : B p, HH F S (deg i)) (n : ℕ) (x : A p) : HH F S n :=
  x.sum fun i c => if h : deg i = n then c.val • castGrade S h (r i) else 0

/-- Describe the subcomodule via the injective map induced by reduction.
The coaction is specified after this inclusion on the second factor. -/
def identifies (r : ∀ i : B p, HH F S (deg i)) (m : Join S) : Prop :=
  (∀ j : ℤ, j < 0 → Subsingleton (S j ⟶ F ⊗ Z)) ∧
  (∀ n : ℕ, Function.Injective (fun a : S n ⟶ F ⊗ Z => a ≫ F ◁ red)) ∧
  (∀ n : ℕ, ∀ x : A p, homogeneous deg n x →
    (fixed M E0 x ↔ ∃ a : S n ⟶ F ⊗ Z, a ≫ F ◁ red = coords F S r n x)) ∧
  (∀ n : ℕ, ∀ a : S n ⟶ F ⊗ Z, ∃! x : A p,
    homogeneous deg n x ∧ fixed M E0 x ∧ a ≫ F ◁ red = coords F S r n x) ∧
  ∀ n : ℕ, ∀ a : S n ⟶ F ⊗ Z, ∀ x : A p, homogeneous deg n x →
    a ≫ F ◁ red = coords F S r n x →
    a ≫ coact F Z ≫ F ◁ (F ◁ red) =
      (ext M.comul x).sum fun z c => if h : deg z.1 + deg z.2 = n then
        c.val • pureTensor F S m (r z.1) (r z.2) h else 0
end

def integral (P : Presentation.{0}) [Preadditive Ho.{0}]
    (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (field.{0} p))) : Prop :=
  letI := P.derived
  letI := P.braiding
  let F := underlying P (OrthogonalSpec.restrict (EMSpec.HSp h))
  ∀ (_ : MonObj F) (_ : IsCommMonObj F) (S : ℤ → Ho.{0})
    (π : ∀ j X, (S j ⟶ X) ≃+ (homotopy j).obj X)
    (u : S 0 ≅ 𝟙_ Ho.{0}) (m : Join S)
    (ξ : ∀ k, HH F S (xiDeg p k)) (τ : ∀ k, HH F S (tauDeg p k)),
    (∀ j X Y (f : X ⟶ Y) x, π j Y (x ≫ f) = (homotopy j).map f (π j X x)) →
    Duality F S (field.{0} p) →
    (∀ i : ℤ, i < 0 → Subsingleton (S i ⟶ F ⊗ F)) →
    (∀ i (x : HH F S i), mul F S m x (unit F S u) = x) →
    Transport u m ξ τ M →
    ∃ (hz : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB ℤ)),
      let Z := underlying P (OrthogonalSpec.restrict (EMSpec.HSp hz))
      ∃ (η : 𝟙_ Ho.{0} ⟶ Z) (red : Z ⟶ F)
        (e : ∀ d, ThomComoduleSpec.SplitIndex p d ≃ Index p d),
        let r := fun i : B p => mon u m ξ τ (deg i) (e _ (idx i))
        (∀ d x, (ThomComoduleSpec.powersOf (e d x).val.1,
          ThomComoduleSpec.powersOf (e d x).val.2) = ThomComoduleSpec.encodePowers p x.val) ∧
        Function.Bijective (fun n : ℤ => n • η) ∧ η ≫ red = MonObj.one ∧
        u.hom ≫ MonObj.one ≫ (ρ_ F).inv ≫ F ◁ η ≫ F ◁ red =
          coords F S r 0 (b p (one p)) ∧
        identifies M F S Z red r m ∧
        ∀ (T : Utower) (R : ThomRingSpec.Ring T) d (U : SequentialSpectrum.{0}),
          RankOneSpec.Stage T R d → interleaves T.level d U →
          smashUnit F S Z η (underlying P U)

def target : Prop := ∀ (p : ℕ), p.Prime → ∀ M : Model p, GeneratorLaws M →
  First M ∧ comparison M ∧ ∀ (P : Presentation.{0}) (_ : Preadditive Ho.{0}) h, integral M P h
end IndexGeometry.TOP05.ThomIntegralTargetSpec
