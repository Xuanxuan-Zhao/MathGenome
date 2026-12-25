import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_VariableBlocks

namespace JointGeometry.VariableBlocks

noncomputable section

/-- The indices of the retained variables in the joint polynomial ring. -/
def retainedIndex : Specs.VariableBlocks.retainedIndexType :=
  Specs.VariableBlocks.retainedIndexValue

/-- The indices of the added variables in the joint polynomial ring. -/
def addedIndex : Specs.VariableBlocks.addedIndexType :=
  Specs.VariableBlocks.addedIndexValue

/-- Inclusion of the retained polynomial ring by renaming its variables. -/
def inclusion : Specs.VariableBlocks.inclusionType :=
  Specs.VariableBlocks.inclusionValue

/-- Projection of a point onto its retained coordinates. -/
def project : Specs.VariableBlocks.projectType :=
  Specs.VariableBlocks.projectValue

/-- Contraction of an ideal along the inclusion of the retained variables. -/
def contraction : Specs.VariableBlocks.contractionType :=
  Specs.VariableBlocks.contractionValue

/-- The common zero locus of an ideal at points over the specified extension field. -/
def zeroLocus : Specs.VariableBlocks.zeroLocusType :=
  fun L _ {_} _ _ {_} I => MvPolynomial.zeroLocus L I

/-- Extend a retained exponent vector by zero on the added variables. -/
def extendExponent : Specs.VariableBlocks.extendExponentType :=
  Specs.VariableBlocks.extendExponentValue

/-- Form an exponent vector with the given power of the last variable. -/
def appendExponent : Specs.VariableBlocks.appendExponentType :=
  Specs.VariableBlocks.appendExponentValue

/-- Append one coordinate to a point. -/
def appendPoint : Specs.VariableBlocks.appendPointType :=
  Specs.VariableBlocks.appendPointValue

/-- View a multivariate polynomial as a univariate polynomial in the last variable,
with coefficients in the polynomial ring on the retained variables. -/
def lastVariable : Specs.VariableBlocks.lastVariableType :=
  Specs.VariableBlocks.lastVariableValue

/-- The coefficient of a specified power of the last variable. -/
def lastCoefficient : Specs.VariableBlocks.lastCoefficientType :=
  Specs.VariableBlocks.lastCoefficientValue

/-- The powers of the last variable with nonzero coefficient polynomials. -/
def lastDegreeSupport : Specs.VariableBlocks.lastDegreeSupportType :=
  Specs.VariableBlocks.lastDegreeSupportValue

/-- Evaluate the retained variables at a point, leaving the last variable free. -/
def specializeLast : Specs.VariableBlocks.specializeLastType :=
  Specs.VariableBlocks.specializeLastValue

@[simp] theorem extendExponent_retained {m r : ℕ} (a : Fin m →₀ ℕ) (i : Fin m) :
    extendExponent r a (retainedIndex m r i) = a i :=
  Finsupp.embDomain_apply_self (Fin.castAddEmb r) a i

@[simp] theorem extendExponent_added {m r : ℕ} (a : Fin m →₀ ℕ) (i : Fin r) :
    extendExponent r a (addedIndex m r i) = 0 := by
  apply Finsupp.embDomain_of_notMem_range
  rintro ⟨j, h⟩
  have he := congrArg Fin.val h
  change j.val = m + i.val at he
  omega

@[simp] theorem appendPoint_castSucc {A : Type*} {n : ℕ}
    (x : Fin n → A) (z : A) (i : Fin n) :
    appendPoint x z i.castSucc = x i := by
  simp [appendPoint, Specs.VariableBlocks.appendPointValue]

@[simp] theorem appendPoint_last {A : Type*} {n : ℕ} (x : Fin n → A) (z : A) :
    appendPoint x z (Fin.last n) = z := by
  simp [appendPoint, Specs.VariableBlocks.appendPointValue]

@[simp] theorem appendExponent_castSucc {n : ℕ} (a : Fin n →₀ ℕ) (d : ℕ) (i : Fin n) :
    appendExponent a d i.castSucc = a i := by
  change Finsupp.equivFunOnFinite.symm (Fin.snoc (fun j => a j) d) i.castSucc = a i
  simp

@[simp] theorem appendExponent_last {n : ℕ} (a : Fin n →₀ ℕ) (d : ℕ) :
    appendExponent a d (Fin.last n) = d := by
  change Finsupp.equivFunOnFinite.symm (Fin.snoc (fun j => a j) d) (Fin.last n) = d
  simp

@[simp] theorem lastVariable_X_last (K : Type*) [CommSemiring K] (n : ℕ) :
    lastVariable K n (MvPolynomial.X (Fin.last n)) = Polynomial.X := by
  simp [lastVariable, Specs.VariableBlocks.lastVariableValue,
    MvPolynomial.finSuccEquiv_X_zero]

@[simp] theorem lastVariable_X_castSucc (K : Type*) [CommSemiring K] {n : ℕ} (i : Fin n) :
    lastVariable K n (MvPolynomial.X i.castSucc) = Polynomial.C (MvPolynomial.X i) := by
  have h : finRotate (n + 1) i.castSucc = i.succ := finRotate_of_lt i.isLt
  simp [lastVariable, Specs.VariableBlocks.lastVariableValue, h,
    MvPolynomial.finSuccEquiv_X_succ]

end

end JointGeometry.VariableBlocks
