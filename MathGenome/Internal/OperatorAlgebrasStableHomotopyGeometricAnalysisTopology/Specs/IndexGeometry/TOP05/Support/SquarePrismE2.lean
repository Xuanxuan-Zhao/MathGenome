import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalSquareStep
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SquarePrismProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Counit

noncomputable section
namespace IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
open UniversalHomologySpec EMRepresentSpec OddPowerSpec ProductSpec
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open P202Specs.SingularChains (Simplex simplexEquiv)
open P202Specs.RelativeSingularChains (projection)
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev base (n : ℕ) := (K (ZMod 2) (n+1)).point
abbrev E (n : ℕ) := Page (base n)
abbrev Rel (n j : ℕ) := (RC (space 2 n) (ZMod 2)).cycles (j : ℤ)

def endpoint {B : Type} [TopologicalSpace B] {b : B} {p q : ℕ} (u : Cell b p q) :
    Simplex (TopCat.of B) p :=
  (simplexEquiv _ _).symm ⟨fun x => u.eval (x,.single 0,1), by fun_prop⟩

def horizontal {n j : ℕ} (a : Rel (n+1) j) : Prisms.Co (base n) :=
  atCell j 0 fun u => rVal _ _ j a (Finsupp.single (endpoint (B := (K (ZMod 2) (n+1)).space) u) 1)

abbrev SpectrumProof := OrthogonalSpec.IsSpectrum (LinearizeSpec.HB (ZMod 2))

def vertical {n j : ℕ} (h : SpectrumProof) (s : Simplex (K (ZMod 2) n).space j) :
    Cell (base n) 0 j where
  eval := ⟨fun z => asPath (adjoint (sigma (ZMod 2) h n) (simplexEquiv _ _ s z.2.1)) z.2.2,
    by
      let f : C(Δ j, Path (base n) (base n)) :=
        (adjoint (sigma (ZMod 2) h n)).hom.comp (simplexEquiv _ _ s)
      change Continuous fun z : Δ 0 × Δ j × I => f z.2.1 z.2.2
      exact (show Continuous fun a : Path (base n) (base n) × I => a.1 a.2 from
        continuous_eval).comp ((f.continuous.comp continuous_snd.fst).prodMk continuous_snd.snd)⟩
  start _ _ := by dsimp; simp only [Path.source]; rfl
  finish _ _ _ := by dsimp; simp only [Path.target]

def Restricted {n j : ℕ} (h : SpectrumProof) (x : Prisms.Co (base n))
    (y : UniversalHomologySpec.Group 2 n j) : Prop :=
  let X := (K (ZMod 2) n).space
  ∃ a : (RC (absPair X) (ZMod 2)).cycles (j : ℤ),
    BocksteinSpec.back (projection OrdinarySpec.sing (absPair X)) (ZMod 2) j
      (rClass _ _ j a) =
    BocksteinSpec.back (projection OrdinarySpec.sing (space 2 n)) (ZMod 2) j y ∧
    ∀ s : Simplex X j, rVal _ _ j a (Finsupp.single s 1) = x 0 j (vertical h s)

def Basis {J T : Type} [AddCommGroup T] (z : J → T) : Prop :=
  Function.Bijective (fun a : J →₀ ZMod 2 => a.sum fun i r => r.val • z i)

def Mixed (n : ℕ) (p q : ℤ) : Prop :=
  ∀ {J : Type} [DecidableEq J] (z : J → E n 0 q), Basis z →
    ∃ e : E n p q ≃+ (J →₀ E n p 0), ∀ j a,
      mul₂ ⟨0,q,z j⟩ ⟨p,0,a⟩ = (⟨p,q,e.symm (Finsupp.single j a)⟩ : Graded (base n))

structure Identification (n : ℕ) where
  comm : Commutative₂ (base n)
  origin : E n 0 0 ≃+ ZMod 2
  unit : origin (one₂ (base n)) = 1
  row : ∀ j : ℕ, 0 < j → E n j 0 ≃+ UniversalHomologySpec.Group 2 (n+1) j
  column : ∀ j : ℕ, 0 < j → E n 0 j ≃+ UniversalHomologySpec.Group 2 n j
  row_mul : ∀ c : Cups 2 (space 2 (n+1)), IsCup c →
    ∀ (i j : ℕ) (hi : 0 < i) (hj : 0 < j) x y,
      mul₂ ⟨i,0,(row i hi).symm x⟩ ⟨j,0,(row j hj).symm y⟩ =
      (⟨↑(i+j),0,(row (i+j) (by omega)).symm (c i j x y)⟩ : Graded (base n))
  column_mul : ∀ c : Cups 2 (space 2 n), IsCup c →
    ∀ (i j : ℕ) (hi : 0 < i) (hj : 0 < j) x y,
      mul₂ ⟨0,i,(column i hi).symm x⟩ ⟨0,j,(column j hj).symm y⟩ =
      (⟨0,↑(i+j),(column (i+j) (by omega)).symm (c i j x y)⟩ : Graded (base n))
  row_edge : ∀ (j : ℕ) hj (a : Rel (n+1) j),
    horizontal a ∈ Cycle (base n) j 0 ∧
    row j hj (class₂ j 0 (horizontal a)) = rClass _ _ j a
  column_edge : ∀ (j : ℕ) hj (x : Prisms.Co (base n)), x ∈ (total (base n) false).Z j 0 2 →
    ∀ h : SpectrumProof, Restricted h x (column j hj (class₂ 0 j x))
  mixed : ∀ p : ℤ, 0 < p → ∀ q, Mixed n p q

def Expected.identify : Prop :=
  ∀ n : ℕ, 1 ≤ n → (∀ j : ℕ, 0 < j → Finite (UniversalHomologySpec.Group 2 n j)) →
    Nonempty (Identification n)

end IndexGeometry.TOP05.UniversalSquareStep.Prisms.E2
