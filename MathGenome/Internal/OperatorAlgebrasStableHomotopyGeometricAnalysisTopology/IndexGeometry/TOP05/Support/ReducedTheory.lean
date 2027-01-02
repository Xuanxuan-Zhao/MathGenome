import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ReducedTheory

noncomputable section
open JointGeometry.Spectra.Specs
universe u

namespace IndexGeometry.TOP05

abbrev ReducedTheory : Cohomology.TheoryType := Cohomology.Theory
abbrev TheoryComparison : Cohomology.ComparisonType := Cohomology.Comparison
abbrev connectingMap : Cohomology.boundaryType := @Cohomology.boundary

namespace Cohomology

/-- The wedge isomorphism is given by restriction to each summand. -/
def Theory.wedgeEquiv (E : Theory.{u}) (j : ℤ) {J : Type u} (X : J → CW.{u})
    (w : IsObject (Spaces.bouquet (fun i => (X i).val))) :
    E.H j ⟨_, w⟩ ≃+ ∀ i, E.H j (X i) :=
  AddEquiv.ofBijective (restrictions E.toGradedFunctor j X w) (E.wedge j X w)

theorem Comparison.boundary_comm {E F : Theory.{u}} (η : Comparison E F)
    (j : ℤ) {A X C : CW.{u}} {f : BasedMap A.val X.val}
    (D : ConeModel f C) (s : IsObject (suspension A.val)) (a : E.H j A) :
    η.app (j+1) C (connectingMap E.toGradedFunctor j D s a) =
      connectingMap F.toGradedFunctor j D s (η.app j A a) := by
  have h := η.natural (j+1) (X := C) (Y := Susp A s)
    ((collapse f).comp D.toCone) (E.shift j A s a)
  rw [η.suspension_comm] at h
  exact h

end Cohomology
end IndexGeometry.TOP05
