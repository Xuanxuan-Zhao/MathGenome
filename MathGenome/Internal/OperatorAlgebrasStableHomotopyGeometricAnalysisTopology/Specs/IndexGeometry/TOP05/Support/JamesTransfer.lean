import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesSplitting

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs Topology
namespace IndexGeometry.TOP05.JamesTransferSpec
open TriangleSpec JamesSplittingSpec

abbrev Tuple (r n : ℕ) :=
  {z : Fin n → ℝ × ℝ // Function.Injective z} × (Fin n → Spaces.sphere r)
abbrev Domain (r N : ℕ) := Σ n : {n : ℕ // n ≤ N}, Tuple r n.val

def graph {r n : ℕ} (u : Tuple r n) : Set ((ℝ × ℝ) × Spaces.sphere r) :=
  {t | ∃ i, u.2 i ≠ (Spaces.sphere r).point ∧ (u.1.val i,u.2 i) = t}

structure Presents {r N : ℕ} (Y : BasedSpace.{0}) (P : Domain r N → Y) : Prop where
  quot : IsQuotientMap P
  empty : ∀ u : Tuple r 0, P ⟨⟨0,Nat.zero_le N⟩,u⟩ = Y.point
  fiber : ∀ u v, P u = P v ↔ graph u.2 = graph v.2

abbrev spectrum {X : BasedSpace.{0}} (h : IsCGWH X) :=
  L.obj (Sequential.suspensionSpectrumOf ⟨X,h⟩)

abbrev induced {X Y : BasedSpace.{0}} (hx : IsCGWH X) (hy : IsCGWH Y)
    (f : BasedMap X Y) : spectrum hx ⟶ spectrum hy :=
  L.map (freeMap (X := ⟨X,hx⟩) (Y := ⟨Y,hy⟩) f)

def result : Prop :=
  ∀ [Preadditive CatSp], ∀ (r q N : ℕ), 1 ≤ r → 1 ≤ q → ∀ (le : q ≤ N)
    (Y : BasedSpace.{0}) (hy : IsCGWH Y) (P : Domain r N → Y), Presents Y P →
    ∀ ht : IsCGWH (power q r), ∃ h : spectrum hy ⟶ spectrum ht,
      ∀ (A : BasedSpace.{0}) (ha : IsCGWH A) (P' : Domain r q → A), Presents A P' →
      ∀ (j : BasedMap A Y) (π : BasedMap A (power q r)),
        (∀ u, j (P' u) = P ⟨⟨u.1.val,u.1.property.trans le⟩,u.2⟩) →
        (∀ u, u.1.val < q → π (P' u) = (power q r).point) →
        (∀ u : Tuple r q, π (P' ⟨⟨q,le_rfl⟩,u⟩) = Quot.mk _ (.inl u)) →
        induced ha hy j ≫ h = induced ha ht π

end IndexGeometry.TOP05.JamesTransferSpec
