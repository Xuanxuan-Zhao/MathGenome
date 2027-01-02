import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result6_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_17

noncomputable section
open CategoryTheory MonoidalCategory
namespace IndexGeometry.TOP05.LowStemsSpec
open TheoriesSpec AdamsSpec TowerSpec TowerSpec.Multiplication AdamsCompletionSpec
open ModTwoAdamsSpec Couples PrimeAdamsSpec
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {P : Presentation.{0}} {E : Ho.{0}} {R : StableRing P E}
  {F : Fiber P R} {D : Resolution F (AdamsSpec.sphere P)} (V : Data D)

/-- A single permanent representative, spanning a group of order two
on every page from E₂ onwards, with its completed detection. -/
def Line (s : ℕ) (n : ℤ) (x : group (AdamsSpec.sphere P) (-n))
    (a : V.cpl.E s n) : Prop :=
  let y := (homotopy (-n)).map V.lim.compare x
  y ∈ filtration V.lim (-n) s ∧ y ∉ filtration V.lim (-n) (s+1) ∧
  Detects V s n y a ∧ (∀ r, Z V.cpl r s n a) ∧
  ∀ r, 1 ≤ r → ∀ h, (V.pages.page r s n).cls a h ≠ 0 ∧
    ∀ z : (V.pages.page r s n).G, z = 0 ∨ z = (V.pages.page r s n).cls a h

def result : Prop :=
  FirstStemSpec.statement ∧
  (∃ (P : Presentation.{0}) (E : Ho.{0}) (R : StableRing P E),
    ModPrime two E ∧ StableComm P E R) ∧
  ∀ (P : Presentation.{0}) (E : Ho.{0}) (R : StableRing P E),
    ModPrime two E → StableComm P E R →
    letI := P.derived
    ∃ (F : Fiber P R) (_ : IsIso F.loc) (D : Resolution F (AdamsSpec.sphere P))
      (V : Data D) (U : Symbols V) (J : Degrees P)
      (M : Pairing V V V J (λ_ (AdamsSpec.sphere P)).hom U U U),
      Calculation two V U ∧
      ∃ (a : ∀ s : ℕ, V.cpl.E s 0) (b : V.cpl.E 1 (-1))
        (η : group (AdamsSpec.sphere P) (-(-1 : ℤ))),
        η ≠ 0 ∧ (∀ x : group (AdamsSpec.sphere P) (-(-1 : ℤ)), x = 0 ∨ x = η) ∧
        -- The integral Hopf generator of FirstStemSpec.statement is nonzero.
        (∃ e : group (AdamsSpec.sphere P) (-(-1 : ℤ)) ≃+ FirstStemSpec.stem,
          ∀ z, z ≠ 0 → e η = z) ∧
        (∀ s : ℕ, Line V s 0 ((2^s : ℕ) • (homotopy 0).map J.zero.hom (J.a 0)) (a s)) ∧
        Line V 1 (-1) η b ∧
        (∀ s : ℕ, s ≠ 1 → Subsingleton (V.pages.page 1 s (-1)).G) ∧
        (∀ (s : ℕ) h k l, (M.pages 1).mul s 1 0 0 (s+1 : ℕ) 0 (by omega) rfl
          ((V.pages.page 1 s 0).cls (a s) h) ((V.pages.page 1 1 0).cls (a 1) k) =
          (V.pages.page 1 (s+1 : ℕ) 0).cls (a (s+1)) l) ∧
        ∀ h k, (M.pages 1).mul 1 1 0 (-1) 2 (-1) rfl rfl
          ((V.pages.page 1 1 0).cls (a 1) h) ((V.pages.page 1 1 (-1)).cls b k) = 0 ∧
          (M.pages 1).mul 1 1 (-1) 0 2 (-1) rfl rfl
          ((V.pages.page 1 1 (-1)).cls b k) ((V.pages.page 1 1 0).cls (a 1) h) = 0
end IndexGeometry.TOP05.LowStemsSpec
