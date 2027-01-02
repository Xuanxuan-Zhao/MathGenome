import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesSplitting

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs Topology
namespace IndexGeometry.TOP05.JamesApproximationSpec
open TriangleSpec JamesSplittingSpec

abbrev Tuple (r n : ℕ) :=
  {z : Fin n → ℝ × ℝ // Function.Injective z} × (Fin n → Spaces.sphere r)

def support {r : ℕ} (u : Σ n, Tuple r n) : Set ((ℝ × ℝ) × Spaces.sphere r) :=
  {t | ∃ i, u.2.2 i ≠ (Spaces.sphere r).point ∧ (u.2.1.val i, u.2.2 i) = t}

def empty (r : ℕ) : Σ n, Tuple r n :=
  ⟨0, ⟨Fin.elim0, fun i => Fin.elim0 i⟩, Fin.elim0⟩

abbrev specObj (X : BasedSpace.{0}) (h : IsCGWH X) : CatSp :=
  L.obj (Sequential.suspensionSpectrumOf ⟨X,h⟩)

def result : Prop :=
  ∀ [a : Preadditive CatSp] (r : ℕ), 1 ≤ r →
  ∀ (C : BasedSpace.{0}) (hc : IsCGWH C) (q : (Σ n, Tuple r n) → C),
    IsQuotientMap q → q (empty r) = C.point →
    (∀ u v, q u = q v ↔ support u = support v) →
    ∀ (hl : IsCGWH (loopsPlus (r+1))) (hp : IsCGWH (power 0 r)),
    ∃ (i : specObj (power 0 r) hp ⟶ specObj (loopsPlus (r+1)) hl)
      (j : specObj C hc ⟶ specObj (loopsPlus (r+1)) hl),
      Nonempty (IsColimit (BinaryCofan.mk i j))

end IndexGeometry.TOP05.JamesApproximationSpec
