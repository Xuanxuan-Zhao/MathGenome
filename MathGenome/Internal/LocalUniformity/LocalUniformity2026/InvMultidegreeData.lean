import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMultidegreeData

namespace LocalUniformity.InvMultidegreeData

noncomputable section

abbrev DegreeSet := InvMultidegreeDataSpec.DegreeSet
def tupleDegreeSet := @InvMultidegreeDataSpec.tupleDegreeSet

abbrev Filtration := @InvMultidegreeDataSpec.Filtration
def ControlledFiltration := @InvMultidegreeDataSpec.ControlledFiltration

abbrev Trajectory := @InvMultidegreeDataSpec.Trajectory
def Trajectory.logPolynomial := @InvMultidegreeDataSpec.Trajectory.logPolynomial
def Trajectory.eval := @InvMultidegreeDataSpec.Trajectory.eval

def ControlledObservable := @InvMultidegreeDataSpec.ControlledObservable

abbrev Test := @InvMultidegreeDataSpec.Test
def Test.eval := @InvMultidegreeDataSpec.Test.eval
def Test.IsControlled := @InvMultidegreeDataSpec.Test.IsControlled

abbrev ScalarTest := @InvMultidegreeDataSpec.ScalarTest
def ScalarTest.conj := @InvMultidegreeDataSpec.ScalarTest.conj

abbrev VectorTest := @InvMultidegreeDataSpec.VectorTest
def ControlledVectorObservable := @InvMultidegreeDataSpec.ControlledVectorObservable
def VectorTest.IsControlled := @InvMultidegreeDataSpec.VectorTest.IsControlled
def IsUnitVectorObservable := @InvMultidegreeDataSpec.IsUnitVectorObservable
def VectorTest.IsUnit := @InvMultidegreeDataSpec.VectorTest.IsUnit
def HasVectorVerticalFrequency := @InvMultidegreeDataSpec.HasVectorVerticalFrequency

theorem Test.eval_degreeZero : InvMultidegreeDataSpec.evalDegreeZeroStatement := by
  intro N k r D L M E f hD x
  suffices hlog : f.trajectory.logPolynomial x = f.trajectory.logPolynomial 0 by
    change f.observable (QuotientGroup.mk (N.exp (f.trajectory.logPolynomial x))) =
      f.observable (QuotientGroup.mk (N.exp (f.trajectory.logPolynomial 0)))
    rw [hlog]
  unfold InvMultidegreeDataSpec.Trajectory.logPolynomial
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases hα : α.val = 0
  · simp [InvPolySpec.monomial, hα]
  · have hnot : α.val ∉ D.indices := fun hm => hα (hD hm)
    have hzero := f.trajectory.mem_layer α
    rw [L.trivial _ hnot, Submodule.mem_bot] at hzero
    simp [hzero]

theorem ScalarTest.conj_controlled : InvMultidegreeDataSpec.conjControlledStatement := by
  intro N k r d D L M f B A C hf
  rcases hf with ⟨hL, s, l, hs, hl, hQ, hsup, hlip⟩
  refine ⟨hL, s, l, hs, hl, hQ, ?_, ?_⟩
  · intro x
    change ‖(starRingEnd ℂ) (f.observable x)‖ ≤ s
    rw [Complex.norm_conj]
    exact hsup x
  · intro x y
    change ‖(starRingEnd ℂ) (f.observable x) - (starRingEnd ℂ) (f.observable y)‖ ≤
      l * B.quotientDistance x y
    rw [← map_sub, Complex.norm_conj]
    exact hlip x y

theorem ScalarTest.conj_eval : InvMultidegreeDataSpec.conjEvalStatement := by
  intro N k r D L M f x
  rfl

end

end LocalUniformity.InvMultidegreeData
