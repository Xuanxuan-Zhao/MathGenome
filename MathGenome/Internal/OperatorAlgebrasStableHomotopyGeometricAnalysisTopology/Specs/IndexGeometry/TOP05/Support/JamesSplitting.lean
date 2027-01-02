import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Telescope
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Connectivity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_4
import Mathlib.Data.ZMod.Basic

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.JamesSplittingSpec
open TriangleSpec TelescopeSpec
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs

/-- Ordered configurations in the plane labelled by a based space, with a
separate point so the zeroth power is S⁰. -/
abbrev Raw (n : ℕ) (X : BasedSpace.{0}) :=
  ({z : Fin n → ℝ × ℝ // Function.Injective z} × (Fin n → X)) ⊕ Unit

inductive Identify (n : ℕ) (X : BasedSpace.{0}) : Raw n X → Raw n X → Prop
  | perm (z x) (σ : Equiv.Perm (Fin n)) :
      Identify n X (.inl (z,x))
        (.inl (⟨z.val ∘ σ, z.property.comp σ.injective⟩, x ∘ σ))
  | collapse (z x) (i : Fin n) (h : x i = X.point) :
      Identify n X (.inl (z,x)) (.inr ())

def power (n r : ℕ) : BasedSpace.{0} :=
  based (Quot (Identify n (Spaces.sphere r))) (Quot.mk _ (.inr ()))

def loopsPlus (d : ℕ) :=
  Spaces.plus (Spaces.mappingSpace (Spaces.sphere 2) (Spaces.sphere (d+1))).space

abbrev Spc := ConvenientSpectrum.{0}
abbrev CatSp := stableCategory.{0}
abbrev susp (n : ℕ) (X : Spc) := L.obj (convenientShift (n : ℤ) X)

section
variable [Preadditive CatSp]

def Local (p : ℕ) (X : CatSp) : Prop :=
  ∀ n : ℕ, ¬ p ∣ n → IsIso (n • 𝟙 X)

def LocalizationAt (p : ℕ) (X Y : CatSp) : Prop :=
  Local p Y ∧ ∃ a : X ⟶ Y, ∀ Z : CatSp, Local p Z →
    Function.Bijective (fun f : Y ⟶ Z => a ≫ f)

def FromSpace (p : ℕ) (X : BasedSpace.{0}) (Y : CatSp) : Prop :=
  ∃ h : IsCGWH X, LocalizationAt p (L.obj (Sequential.suspensionSpectrumOf ⟨X,h⟩)) Y

/-- Flatten the two summands of the sphere wedge into one coproduct. -/
def Splits (p d : ℕ) (D : ℕ → Spc) : Prop :=
  (∀ i, FromSpace p (power (p*i) (d-1)) (susp (i*(p*d-2)) (D i))) ∧
  ∃ W : CatSp, FromSpace p (loopsPlus d) W ∧
    ∃ a : ∀ t : ℕ × Bool,
      susp (t.1*(p*d-2) + if t.2 then d-1 else 0) (D t.1) ⟶ W,
      Nonempty (IsColimit (Cofan.mk W a))

def Bottom (p : ℕ) (S : Spc) (F : J.{0} ⥤ CatSp) : Prop :=
  ∃ b : ∀ i, L.obj S ⟶ F.obj i,
    (∀ i, b i ≫ F.map (step i) = b (next i)) ∧
    (∀ Z : CatSp, Local p Z →
      Function.Bijective (fun f : F.obj ⟨0⟩ ⟶ Z => b ⟨0⟩ ≫ f)) ∧
    ∀ i, ∃ e : ZMod p ≃+ (L.obj S ⟶ F.obj (next i)), e 1 = b (next i)

def Tower (p : ℕ) (S : Spc) (F : J.{0} ⥤ CatSp) : Prop :=
  Bottom p S F ∧ ∃ D : ℕ → Spc,
    (∀ i, F.obj ⟨i⟩ = L.obj (D i) ∧ ConnectivitySpec.lower (D i) 0 ∧
      ∃ A : CatSp, CompactSpec.Cell A ∧ LocalizationAt p A (F.obj ⟨i⟩)) ∧
    ∀ k j : ℕ, 1 ≤ k → Splits p (2*k*p^j) D

end

def result : Prop :=
  ∀ [a : Preadditive CatSp],
  ∀ p : ℕ, p.Prime → ∃ (S : Spc) (F : J.{0} ⥤ CatSp),
    S.obj = sphereSpectrum ∧ Tower p S F ∧
    ∃ (c : Cocone F) (h : OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (ZMod p))),
      Tel F c ∧ Nonempty (c.pt ≅ L.obj (OrthogonalSpec.restrict (EMSpec.HSp h)))

end IndexGeometry.TOP05.JamesSplittingSpec
