import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesCellDisks

noncomputable section
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.JamesCellExactSpec
open JamesCellDisksSpec JamesSplittingSpec TriangleSpec Sequential

abbrev spectrum (X : Spaces.Objects.{0}) := L.obj (suspensionSpectrumOf X)
abbrev stable {X Y : Spaces.Objects.{0}} (f : BasedMap X.val Y.val) :=
  L.map (freeMap (X := X) (Y := Y) f)

variable {n : ℕ} {Q : BasedSpace.{0}} (G : Diagram n Q)
abbrev layer (k : ℕ) : Spaces.Objects.{0} := ⟨stage (G.X k) (G.pt k),G.cg k⟩
abbrev rim (k : ℕ) : Spaces.Objects.{0} := ⟨Rim (k+1),G.rimCG k⟩
abbrev ball (k : ℕ) : Spaces.Objects.{0} := ⟨BallSphere (k+1),G.sphereCG k⟩
abbrev X (k : ℕ) := spectrum (layer G k)
def incl (k : ℕ) : BasedMap (layer G k).val (layer G (k+1)).val :=
  ⟨⟨Set.inclusion (G.mono (Nat.le_succ k)),continuous_inclusion _⟩,rfl⟩
def into (k : ℕ) : BasedMap (layer G k).val Q := ⟨⟨Subtype.val,continuous_subtype_val⟩,rfl⟩
abbrev u (k : ℕ) := stable (X := layer G k) (Y := layer G (k+1)) (incl G k)
abbrev v (h : IsCGWH Q) (k : ℕ) := stable (X := layer G k) (Y := ⟨Q,h⟩) (into G k)
abbrev D (S : Spc) (k : ℕ) := ConnectivitySpec.sphere S k
variable {S : Spc}
abbrev A (k : ℕ) (α : spectrum (rim G k) ≅ D S k) (i : CellIndex n (k+1)) :=
  α.inv ≫ stable (X := rim G k) (Y := layer G k) (G.a k i)
abbrev P (k : ℕ) (β : spectrum (ball G k) ≅ D S (k+1)) (i : CellIndex n (k+1)) :=
  stable (X := layer G (k+1)) (Y := ball G k) (G.p k i) ≫ β.hom

def result : Prop :=
  ∀ [Preadditive CatSp] (S : Spc), S.obj = sphereSpectrum →
  ∀ (n : ℕ), 2 ≤ n → ∀ (Q : BasedSpace.{0}) (G : Diagram n Q),
  ∃ h : IsCGWH Q, CompactSpec.Cell (spectrum ⟨Q,h⟩) ∧ IsZero (X G 0) ∧
    (∀ k, u G k ≫ v G h (k+1) = v G h k) ∧ IsIso (v G h (2*n-1)) ∧
    ∃ (α : ∀ k, spectrum (rim G k) ≅ D S k)
      (β : ∀ k, spectrum (ball G k) ≅ D S (k+1)),
    ∀ k, (∀ i, A G k (α k) i ≫ u G k = 0) ∧
    ∀ (B : CatSp) (x : B ⟶ X G (k+1)),
      ((∀ i, x ≫ P G k (β k) i = 0) → ∃ y : B ⟶ X G k, y ≫ u G k = x) ∧
      (1 ≤ k → ∀ (q : X G k ⟶ D S k) (b : CellIndex n (k+1) → ℤ),
        (∀ i, A G k (α k) i ≫ q = b i • 𝟙 _) →
        ∑ i, b i • (x ≫ P G k (β k) i) = 0)
end IndexGeometry.TOP05.JamesCellExactSpec
