import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Linearize
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Convolution

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.EMSpec
open OrthogonalSpec LinearizeSpec ConvolutionSpec MonoidalCategory
universe u
variable {B : Type u} [AddCommGroup B]

abbrev HSp (h : IsSpectrum (HB B)) : Sp := ⟨HB B,h⟩
abbrev coeff (B : Type u) [AddCommGroup B] (n : ℕ) := SumAt B (S.{u} n).point
def gen (n : ℕ) (v : J 0 n) (b : B) : coeff B n :=
  symbol B (S n).point ⟨v⟩ b

/-- Stabilize a point twice to reach the first term of the stable group diagram. -/
def stabilize (h : IsSpectrum (HB B)) (x : (HB B).level 0) :
    stablePi (restrict (HSp h)).obj 0 :=
  let E := (restrict (HSp h)).obj
  let z : CubicalLoop 0 (E.stage 0) :=
    ⟨ContinuousMap.const _ x, fun _ ⟨j,_⟩ => Fin.elim0 j⟩
  let y := mapLoop (E.structureMap 0) (suspendLoop z)
  colimit.ι (stablePiDiagram E 0) 0
    (Additive.ofMul (⟦mapLoop (E.structureMap 1) (suspendLoop y)⟧ : Spaces.pi 2 (E.stage 2)))

def groups (h : IsSpectrum (HB B)) : Prop :=
  let E := (restrict (HSp h)).obj
  (∃ e : B ≃+ stablePi E 0, ∀ b, e b = stabilize h (gen 0 (unit 0) b)) ∧
  ∀ j : ℤ, j ≠ 0 → Subsingleton (stablePi E j)

variable {A M : Type u} [Ring A] [AddCommGroup M]
def represents (h : IsSpectrum (HB A)) (k : IsSpectrum (HB M))
    (op : A → M → M) (p : Pairing (HSp h) (HSp k) (HSp k)) : Prop :=
  (∀ a b, ∃ f : coeff A a →+ coeff M b →+ coeff M (a+b),
    (∀ x y, p.pair a b x y = f x y) ∧
    ∀ v w x y, f (gen a v x) (gen b w y) = gen _ (directSum v w) (op x y)) ∧
  ∀ x y, p.pair 0 0 (gen 0 (unit 0) x) (gen 0 (unit 0) y) = gen 0 (unit 0) (op x y)

def result : Prop :=
  ∃ (_ : MonoidalCategory Sp.{u}) (_ : SymmetricCategory Sp.{u})
    (d : ∀ X Y : Sp.{u}, Day X Y (X ⊗ Y))
    (s : ∀ n, homSpace.{u} 0 n ≃ₜ (𝟙_ Sp.{u}).val.level n),
    (∀ n, s n (homSpace 0 n).point = ((𝟙_ Sp.{u}).val.level n).point) ∧
    (∀ m n (j : J m n) v, (𝟙_ Sp.{u}).val.act j (s m ⟨v⟩) = s n ⟨compose j v⟩) ∧
    (∀ (X Y Z W : Sp.{u}) (f : Map X Z) (g : Map Y W) a b x y,
      (show Map _ _ from (show X ⟶ Z from f) ⊗ₘ (show Y ⟶ W from g)).level _
        ((d X Y).p a b x y) = (d Z W).p a b (f.level a x) (g.level b y)) ∧
    ∀ (A : Type u) [Ring A], ∃ h : IsSpectrum (HB A),
    let R := HSp h
    ∃ (η : 𝟙_ Sp.{u} ⟶ R) (μ : R ⊗ R ⟶ R) (p : Pairing R R R),
      groups h ∧ represents h h (· * ·) p ∧
      (∀ n v, (show Map _ _ from η).level n (s n ⟨v⟩) = gen n v (1 : A)) ∧
      (∀ a b x y, (show Map _ _ from μ).level _ ((d R R).p a b x y) = p.pair a b x y) ∧
      (η ⊗ₘ 𝟙 R) ≫ μ = (λ_ R).hom ∧
      (𝟙 R ⊗ₘ η) ≫ μ = (ρ_ R).hom ∧
      (μ ⊗ₘ 𝟙 R) ≫ μ = (α_ R R R).hom ≫ (𝟙 R ⊗ₘ μ) ≫ μ ∧
      ((∀ a b : A, a*b = b*a) → (β_ R R).hom ≫ μ = μ) ∧
      ∀ (M : Type u) [AddCommGroup M] [Module A M], ∃ k : IsSpectrum (HB M),
      let N := HSp k
      ∃ (act : R ⊗ N ⟶ N) (q : Pairing R N N),
        groups k ∧ represents h k (· • ·) q ∧
        (∀ a b x y, (show Map _ _ from act).level _ ((d R N).p a b x y) = q.pair a b x y) ∧
        (η ⊗ₘ 𝟙 N) ≫ act = (λ_ N).hom ∧
        (μ ⊗ₘ 𝟙 N) ≫ act = (α_ R R N).hom ≫ (𝟙 R ⊗ₘ act) ≫ act
end IndexGeometry.TOP05.EMSpec
