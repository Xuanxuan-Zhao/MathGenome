import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_ModuleDefs

namespace JointGeometry.GEO02.ModuleDefs

noncomputable section

abbrev Exponent := @Specs.JointGeometry.GEO02.ModuleDefs.Exponent
abbrev Polynomial := @Specs.JointGeometry.GEO02.ModuleDefs.Polynomial
abbrev FreeModule := @Specs.JointGeometry.GEO02.ModuleDefs.FreeModule
abbrev Term := @Specs.JointGeometry.GEO02.ModuleDefs.Term
abbrev multiplyTerm := @Specs.JointGeometry.GEO02.ModuleDefs.multiplyTerm
abbrev divides := @Specs.JointGeometry.GEO02.ModuleDefs.divides
abbrev TermOrder := @Specs.JointGeometry.GEO02.ModuleDefs.TermOrder
abbrev termVector := @Specs.JointGeometry.GEO02.ModuleDefs.termVector
abbrev coefficient := @Specs.JointGeometry.GEO02.ModuleDefs.coefficient
abbrev support := @Specs.JointGeometry.GEO02.ModuleDefs.support
abbrev leadingTerm := @Specs.JointGeometry.GEO02.ModuleDefs.leadingTerm
abbrev leadingCoefficient := @Specs.JointGeometry.GEO02.ModuleDefs.leadingCoefficient
abbrev isMonic := @Specs.JointGeometry.GEO02.ModuleDefs.isMonic
abbrev initialSubmodule := @Specs.JointGeometry.GEO02.ModuleDefs.initialSubmodule
abbrev isGroebnerBasis := @Specs.JointGeometry.GEO02.ModuleDefs.isGroebnerBasis
abbrev sVector := @Specs.JointGeometry.GEO02.ModuleDefs.sVector
abbrev weightedTerm := @Specs.JointGeometry.GEO02.ModuleDefs.weightedTerm
abbrev schreyerOrder := @Specs.JointGeometry.GEO02.ModuleDefs.schreyerOrder
abbrev schreyerOrderOf := @Specs.JointGeometry.GEO02.ModuleDefs.schreyerOrderOf
abbrev termDegree := @Specs.JointGeometry.GEO02.ModuleDefs.termDegree
abbrev isHomogeneous := @Specs.JointGeometry.GEO02.ModuleDefs.isHomogeneous
abbrev degreeProjection := @Specs.JointGeometry.GEO02.ModuleDefs.degreeProjection
abbrev isHomogeneousSubmodule := @Specs.JointGeometry.GEO02.ModuleDefs.isHomogeneousSubmodule

variable {k : Type*} [Field k] {n r s : ℕ}

@[simp]
theorem mem_support (f : FreeModule k n r) (t : Term n r) :
    t ∈ support f ↔ coefficient f t ≠ 0 :=
  Specs.JointGeometry.GEO02.ModuleDefs.mem_support f t

theorem leadingTerm_spec (o : TermOrder n r) (f : FreeModule k n r) (hf : f ≠ 0) :
    leadingTerm o f hf ∈ support f ∧ ∀ t ∈ support f, o.order.le t (leadingTerm o f hf) := by
  exact ⟨@Finset.max'_mem _ o.order _ _, fun t ht => @Finset.le_max' _ o.order _ t ht⟩

theorem leadingCoefficient_ne_zero (o : TermOrder n r) (f : FreeModule k n r) (hf : f ≠ 0) :
    leadingCoefficient o f hf ≠ 0 :=
  (mem_support f _).mp (leadingTerm_spec o f hf).1

theorem schreyerOrder_lt_iff (o : TermOrder n r) (heads : Fin s → Term n r) (u v : Term n s) :
    (schreyerOrder o heads).order.lt u v ↔
      o.order.lt (weightedTerm heads u) (weightedTerm heads v) ∨
        weightedTerm heads u = weightedTerm heads v ∧ u.2 < v.2 :=
  Prod.lex_def

/-- The source's example which compares monomials first and positions second.
An order on a rank-one free module gives the order on its monomials. -/
def termOverPosition (o : TermOrder n 1) (r : ℕ) : TermOrder n r :=
  schreyerOrder o (fun _ => (0, 0))

theorem termOverPosition_lt_iff (o : TermOrder n 1) (u v : Term n r) :
    (termOverPosition o r).order.lt u v ↔
      o.order.lt (u.1, 0) (v.1, 0) ∨ u.1 = v.1 ∧ u.2 < v.2 := by
  rw [termOverPosition, schreyerOrder_lt_iff]
  change o.order.lt (u.1 + 0, 0) (v.1 + 0, 0) ∨
    (u.1 + 0, (0 : Fin 1)) = (v.1 + 0, 0) ∧ u.2 < v.2 ↔
      o.order.lt (u.1, 0) (v.1, 0) ∨ u.1 = v.1 ∧ u.2 < v.2
  simp

@[simp]
theorem coefficient_degreeProjection (shifts : Fin r → ℤ) (d : ℤ)
    (f : FreeModule k n r) (t : Term n r) :
    coefficient (degreeProjection shifts d f) t =
      if termDegree shifts t = d then coefficient f t else 0 := by
  obtain ⟨a, i⟩ := t
  unfold degreeProjection coefficient Specs.JointGeometry.GEO02.ModuleDefs.degreeProjection
    Specs.JointGeometry.GEO02.ModuleDefs.coefficient
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_filter]
  by_cases hd : termDegree shifts (a, i) = d
  · by_cases ha : a ∈ (f i).support
    · simp [hd, ha]
    · simp [hd, ha, MvPolynomial.notMem_support_iff.mp ha]
  · simp [hd]

end

end JointGeometry.GEO02.ModuleDefs
