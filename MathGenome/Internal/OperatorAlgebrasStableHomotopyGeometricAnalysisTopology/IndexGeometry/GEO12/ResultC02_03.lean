import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC02_03
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC02_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_04
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.GEO12.C02_03
open C01_05 Sobolev.Scale
open private harmonicZero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC02_02
open private lapEll from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultC01_05

variable {M : Manifold} {n : ℕ} {C : FirstOrderComplex M ℂ n} {A : C.Adjoints}

private lemma classes {V : Type} [AddCommGroup V] [Module ℂ V]
    (H Z W : Submodule ℂ V) (hc : H ≤ Z)
    (hr : ∀ x ∈ Z, ∃! y, y ∈ H ∧ x - y ∈ W) :
    Nonempty (H ≃ₗ[ℂ] (Z ⧸ W.comap Z.subtype)) := by
  let B : Submodule ℂ Z := W.comap Z.subtype
  let inc := Submodule.inclusion hc
  let q : H →ₗ[ℂ] (Z ⧸ B) := B.mkQ.comp inc
  refine ⟨LinearEquiv.ofBijective q ⟨?_, ?_⟩⟩
  · intro x y h
    have hd : inc x - inc y ∈ B := (Submodule.Quotient.eq B).mp h
    apply Subtype.ext
    exact (hr x.val (hc x.property)).unique
      ⟨x.property, by rw [sub_self]; exact Submodule.zero_mem _⟩ ⟨y.property, hd⟩
  · intro z
    obtain ⟨x, rfl⟩ := B.mkQ_surjective z
    obtain ⟨y, ⟨hy, hd⟩, _⟩ := hr x.val x.property
    refine ⟨⟨y, hy⟩, Eq.symm ?_⟩
    exact (Submodule.Quotient.eq B).mpr (show x - inc ⟨y, hy⟩ ∈ B from hd)

/-- Taking the class of a harmonic section is bijective by uniqueness
and existence of harmonic representatives, respectively. -/
lemma harmonicClasses (i : Fin n) (hc : C.harmonic A i ≤ C.cycles i)
    (hr : C02_02.representatives C A i) :
    Nonempty (C.harmonic A i ≃ₗ[ℂ] C.Cohomology i) := by
  exact classes _ _ (LinearMap.range (Operators.block C.d (Operators.prev i) i)) hc hr

theorem cohomologyIndex : result := by
  intro M hM n C hell A ν
  let R : Parts C := fun i => Classical.choice (partition_exists hM (C.B i))
  let U : Scale C A R 1 := fun i => Classical.choice (model_exists hM (R i) 1)
  let V : Scale C A R 0 := fun i => Classical.choice (model_exists hM (R i) 0)
  obtain ⟨_, _, hs⟩ := C02_02.hodge hM C hell A ν R U V
  have equiv (i : Fin n) : Nonempty (C.harmonic A i ≃ₗ[ℂ] C.Cohomology i) :=
    harmonicClasses i (fun f hf => (harmonicZero hM ν R i f hf).1) (hs i).2.2
  constructor
  · intro i
    obtain ⟨_, _, _, hfin, _⟩ :=
      (C01_04.elliptic hM (lapEll hM hell A i) ν (A.metric i) (A.metric i) (R i) (R i)).2.2
    have : FiniteDimensional ℂ (C.harmonic A i) := hfin
    exact Module.Finite.equiv (Classical.choice (equiv i))
  · intro P X Y
    obtain ⟨a, b, L, ha, hb, hL, hf, hi⟩ := (parityIndex hM C hell A ν P).2.2 X Y
    refine ⟨a, b, L, ha, hb, hL, hf, hi.trans ?_⟩
    apply Finset.sum_congr rfl
    intro i _
    rw [(Classical.choice (equiv i)).finrank_eq]

end IndexGeometry.GEO12.C02_03
