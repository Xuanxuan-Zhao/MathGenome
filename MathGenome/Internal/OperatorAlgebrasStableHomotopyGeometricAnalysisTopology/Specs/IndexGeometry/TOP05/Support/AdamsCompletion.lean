import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Tower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.FiniteGeneration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.StableCones
import Mathlib.Data.ZMod.Basic

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
namespace IndexGeometry.TOP05.AdamsCompletionSpec
open TheoriesSpec AdamsSpec TowerSpec FiniteGenerationSpec StableConesSpec
universe u

def Input (P : Presentation.{u}) (X : Ho.{u}) : Prop :=
  ∃ A, (CompactSpec.Cell A ∨ ∃ b, Model b A) ∧ Summand (P.comparison.inverse.obj X) A

def Bounds (P : Presentation.{u}) (X : Ho.{u}) : Prop :=
  let B := P.comparison.inverse.obj X
  FG B ∧ ∃ b : ℤ, ∀ j : ℤ, j < b → Subsingleton ((groups j).obj B)

/-- Characterization of the underlying Eilenberg–Mac Lane spectrum. -/
def ModPrime (p : Nat.Primes) (E : Ho.{u}) : Prop :=
  Nonempty (group E 0 ≃+ ZMod p.val) ∧ ∀ j : ℤ, j ≠ 0 → Subsingleton (group E j)

def power {V : ConvenientSpectrum.{u}} (f : V ⟶ V) : ℕ → (V ⟶ V)
  | 0 => 𝟙 V
  | k+1 => f ≫ power f k

/-- Use strict powers of one representative, so the square inducing the
transition has a specified homotopy (the constant homotopy). -/
structure Moore (P : Presentation.{u}) (p : Nat.Primes) (X : Ho.{u}) where
  [add : Preadditive Ho.{u}]
  V : ConvenientSpectrum.{u}
  e : X ≅ (seq P).obj V
  f : V ⟶ V
  represents : ∀ k, (seq P).map (power f k) = (p.val ^ k) • 𝟙 _
  c : ∀ k, convenientMappingCofiber (power f (k+1)) ⟶ convenientMappingCofiber (power f k)
  induced : ∀ k, reflection (power f (k+1)) ≫ (c k).hom =
    JointGeometry.StableExcision.Specs.cofiberMap (f := (power f (k+1)).hom)
      (f' := (power f k).hom) f.hom (𝟙 V.obj)
      (congrArg (fun g : V ⟶ V => g.hom) (Category.comp_id (power f (k+1)))) ≫
        reflection (power f k)
  incl : ∀ k, convenientCofiberInclusion (power f (k+1)) ≫ c k =
    convenientCofiberInclusion (power f k)

variable {P : Presentation.{u}} {X : Ho.{u}} {p : Nat.Primes} (W : Moore P p X)
def Moore.obj (k : ℕ) := (seq P).obj (convenientMappingCofiber (power W.f k))
def Moore.q (k : ℕ) : X ⟶ W.obj k :=
  W.e.hom ≫ (seq P).map (convenientCofiberInclusion (power W.f k))
def Moore.down (k : ℕ) : W.obj (k+1) ⟶ W.obj k := (seq P).map (W.c k)

structure Limit where
  prod : Ho.{u}
  pr : ∀ k, prod ⟶ W.obj k
  product : ∀ (Y : Ho.{u}) (f : ∀ k, Y ⟶ W.obj k), ∃! g : Y ⟶ prod, ∀ k, g ≫ pr k = f k
  diff : prod ⟶ prod
  formula : letI := W.add; ∀ k, diff ≫ pr k = pr k - pr (k+1) ≫ W.down k
  target : Ho.{u}
  into : target ⟶ prod
  limit : Triangle P into diff
  compare : X ⟶ target
  compatible : ∀ k, compare ≫ into ≫ pr k = W.q k

def Moore.vanishes : Prop :=
  ∀ (j : ℤ) (a : ∀ k, group (W.obj k) j), ∃ b : ∀ k, group (W.obj k) j,
    ∀ k, b k - (homotopy j).map (W.down k) (b (k+1)) = a k

def result : Prop :=
  ∀ (P : Presentation.{u}) (p : Nat.Primes) (X : Ho.{u}), Input P X →
    Bounds P X ∧ ∃ (W : Moore P p X) (N : Limit W), W.vanishes ∧
      ∀ (E : Ho.{u}) (R : StableRing P E), ModPrime p E →
        ∃ (F : Fiber P R) (_ : IsIso F.loc) (D : Resolution F X)
          (T : Quotients D) (L : Completion T) (a : N.target ≅ L.target),
          derivedVanishes T ∧ N.compare ≫ a.hom = L.compare ∧
            ∀ j : ℤ, Function.Bijective ((homotopy j).map a.hom)

end IndexGeometry.TOP05.AdamsCompletionSpec
