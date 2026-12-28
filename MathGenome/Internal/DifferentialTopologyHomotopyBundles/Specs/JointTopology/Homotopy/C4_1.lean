import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPageHomology

namespace JointTopology.HPages.FilteredChain
universe u

/-- Total degree is n. The comparison sends a genuine filtered cycle to
its homology class modulo the preceding image, including outside the strip. -/
def stabilization : Prop :=
  ∀ (C : FilteredChain.{u}) (r p n : ℤ), 1 ≤ r → C.hi - C.lo + 1 < r →
    ∃ e : C.E r p n ≃+ C.graded p n,
      ∀ (x : C.Z r p n) (z : C.cycles n) (y : C.imageFiltration p n),
        x.val = z.val → y.val = QuotientAddGroup.mk z →
        e (QuotientAddGroup.mk x) = QuotientAddGroup.mk y

/-- Negating both indices gives the decreasing image filtration, with
the preceding chain layer at -p-1 corresponding to cochain layer p+1. -/
def boundedFiltrations : Prop :=
  differentialLaws.{u} ∧ naturality.{u} ∧ firstPage.{u} ∧ pageStep.{u} ∧
  stabilization.{u} ∧ (∀ C : FilteredChain.{u}, C.Converges) ∧
  (∀ (C : FilteredChain.{u}) (r p n : ℤ), p < C.lo ∨ C.hi < p →
    Subsingleton (C.E r p n)) ∧
  (∀ (A : FilteredCochain.{u}) (r p n : ℤ), 1 ≤ r → A.hi - A.lo + 1 < r →
    Nonempty (A.E r p n ≃+ A.reverse.graded (-p) (-n))) ∧
  (∀ (A : FilteredCochain.{u}) (r p q : ℤ),
    ∃ d : A.E r p (p+q) →+ A.E r (p+r) (p+q+1),
      d = A.differential r p (p+q) ∧ (p+q+1)-(p+r) = q+1-r)

end JointTopology.HPages.FilteredChain
