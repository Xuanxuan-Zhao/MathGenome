import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CobarCore

noncomputable section
open CategoryTheory MonoidalCategory BraidedCategory
universe u
namespace IndexGeometry.TOP05.CobarWindowSpec
open TheoriesSpec AdamsSpec TowerSpec CobarSpec Multiplication Products
set_option maxHeartbeats 2000000

variable {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
  {F : Fiber P R} {D : Resolution F F.U} (S : SphereSystem P)

def grading : Degrees P :=
  ⟨S.S,S.a,S.universal,S.zero,S.split,S.leftUnit,S.rightUnit,S.assoc⟩

def A (F : Fiber P R) (p : ℕ) := smash P (layer F F.U p) (S.S p)

abbrev Edges (F : Fiber P R) :=
  ∀ p : ℕ, layer F F.U p ⟶ smash P (stage F F.U (p+1)) (S.S 1)

def differential (a : Edges S F) (p : ℕ) : A S F p ⟶ A S F (p+1) :=
  letI := P.derived
  (a p ▷ S.S p ≫ (α_ _ _ _).hom ≫
    stage F F.U (p+1) ◁ (S.split 1 p (p+1:ℕ) (by omega)).inv) ≫
    insert P R (stage F F.U (p+1)) ▷ S.S (p+1:ℕ)

variable [Preadditive Ho.{u}]

def ChainPair (a : Edges S F)
    (v : ∀ p r, smash P (layer F F.U p) (layer F F.U r) ⟶ layer F F.U (p+r)) : Prop :=
  letI := P.derived
  letI := P.braiding
  let d := differential S a
  ∃ b : ∀ n p r : ℕ, A S F p ⊗ A S F r ⟶ A S F n,
    (∀ n p r, p+r = n →
      ((-1:ℤ)^r • (d p ▷ A S F r)) ≫ b (n+1) (p+1) r +
        (A S F p ◁ d r) ≫ b (n+1) p (r+1) = b n p r ≫ d n) ∧
    ∀ p r, b (p+r) p r = (-1:ℤ)^(p*r) •
      ((tensorμ (layer F F.U p) (S.S p) (layer F F.U r) (S.S r) ≫
        (layer F F.U p ⊗ layer F F.U r) ◁ (S.split p r (p+r:ℕ) (by omega)).inv) ≫
        v p r ▷ S.S (p+r:ℕ))

/-- The complement at the first degeneracy and realization using the prescribed
right desuspension. Only the maps of the boundary family enter ChainPair. -/
def Compatible (V : Data D) (a : Edges S F) : Prop :=
  letI := P.derived
  letI := P.braiding
  letI : MonObj E := R
  (∀ p, let Y := stage F F.U p
        let i : E ⊗ Y ⟶ E ⊗ E ⊗ Y := E ◁ insert P R Y
        let r := contract E Y
        let b : E ⊗ E ⊗ Y ⟶ (E ⊗ stage F F.U (p+1)) ⊗ S.S 1 := E ◁ a p ≫ (α_ E (stage F F.U (p+1)) (S.S 1)).inv
        ∃ s, i ≫ r = 𝟙 _ ∧ i ≫ b = 0 ∧ s ≫ r = 0 ∧ s ≫ b = 𝟙 _ ∧
          r ≫ i + b ≫ s = 𝟙 _) ∧
  ∀ p (j : ℤ) x,
    (S.cal.shift j).inv.app _ ((homotopy (j+1)).map
      (β_ (stage F F.U (p+1)) (S.S 1)).hom ((homotopy (j+1)).map (a p) x)) =
      delta (V.model.cone p) V.model.hs V.model.e (j+1) j rfl x

def windowsType : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}, StableComm P E R →
    ∀ F : Fiber P R, letI := P.derived
      letI := F.idempotent
      ∃ (_ : Preadditive Ho.{u}) (_ : ∀ j : ℤ, (homotopy.{u} j).Additive)
        (_ : ∀ X : Ho.{u}, (tensorLeft X).Additive)
        (_ : ∀ X : Ho.{u}, (tensorRight X).Additive)
        (D : Resolution F F.U) (V : Data D) (S : SphereSystem P)
        (a : Edges S F) (U : Symbols V)
        (B : Pairing V V V (grading S) (inv (right P F.loc F.U) ≫ (λ_ F.U).hom) U U U),
        Compatible S V a ∧
        (∀ p, step F F.U p (D.localStage p) ≫ insert P R (stage F F.U p) = 0) ∧
        (∀ p, insert P R (stage F F.U p) ≫ a p = 0) ∧
        (∀ p, a p ≫ right P (step F F.U p (D.localStage p)) (S.S 1) = 0) ∧
        ChainPair S a B.layerMap
end IndexGeometry.TOP05.CobarWindowSpec
