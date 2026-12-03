import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.DualNumbers

namespace KTheoryFoundations.DualNumbers

open Polynomial

universe u

/-- The common ring of dual numbers used in the calculations of `K₀` and `K₁`. -/
abbrev Dual (k : Type u) : Type u := DualNumber k

variable (k : Type u) [Field k]

abbrev eps : Dual k := DualNumber.eps

/-- Reduction of a dual number sends `a + bε` to `a`. -/
def constantTerm : Dual k →ₐ[k] k :=
  TrivSqZeroExt.fstHom k k k

@[simp] theorem eps_sq : (eps k) ^ 2 = 0 := DualNumber.eps_pow_two

theorem isLocalRing : IsLocalRing (Dual k) := inferInstance

theorem maximalIdeal_eq_span_eps :
    IsLocalRing.maximalIdeal (Dual k) = Ideal.span {eps k} :=
  DualNumber.maximalIdeal_eq_span_singleton_eps

private abbrev QuotientByXSq := AdjoinRoot ((X : k[X]) ^ 2)

private noncomputable def quotientToDual : QuotientByXSq k →ₐ[k] Dual k :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId k (Dual k)) (eps k) (by simp)

private noncomputable def dualToQuotient : Dual k →ₐ[k] QuotientByXSq k :=
  DualNumber.lift ⟨(Algebra.ofId k _, AdjoinRoot.root _), by
    rw [← pow_two]
    change (AdjoinRoot.mk _ X) ^ 2 = 0
    rw [← map_pow, AdjoinRoot.mk_eq_zero], fun _ => Commute.all _ _⟩

@[simp] private theorem quotientToDual_root :
    quotientToDual k (AdjoinRoot.root _) = eps k := by
  simp [quotientToDual]

@[simp] private theorem dualToQuotient_eps :
    dualToQuotient k (eps k) = AdjoinRoot.root _ := by
  simp [dualToQuotient, eps]

/-- Evaluation at `ε` identifies `k[X]/(X²)` with the dual-number algebra. -/
noncomputable def polynomialEquiv : AdjoinRoot ((X : k[X]) ^ 2) ≃ₐ[k] Dual k :=
  AlgEquiv.ofAlgHom (quotientToDual k) (dualToQuotient k)
    (DualNumber.algHom_ext (by simp)) (AdjoinRoot.algHom_ext (by simp))

@[simp] theorem polynomialEquiv_root :
    polynomialEquiv k (AdjoinRoot.root _) = eps k :=
  quotientToDual_root k

@[simp] theorem polynomialEquiv_C (a : k) :
    polynomialEquiv k (AdjoinRoot.mk _ (C a)) = TrivSqZeroExt.inl a :=
  (polynomialEquiv k).commutes a

@[simp] theorem constantTerm_polynomialEquiv_mk (p : k[X]) :
    constantTerm k (polynomialEquiv k (AdjoinRoot.mk _ p)) = p.coeff 0 := by
  let atZero : QuotientByXSq k →ₐ[k] k :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId k k) 0 (by simp)
  have h : (constantTerm k).comp (polynomialEquiv k).toAlgHom = atZero := by
    apply AdjoinRoot.algHom_ext
    simp [atZero, constantTerm]
  change ((constantTerm k).comp (polynomialEquiv k).toAlgHom) (AdjoinRoot.mk _ p) = _
  rw [h]
  simp [atZero, Polynomial.eval₂_at_zero]

theorem polynomialPresentation : Specs.KTheoryFoundations.DualNumbers.polynomialPresentation :=
  fun k _ => ⟨polynomialEquiv k, polynomialEquiv_root k, polynomialEquiv_C k,
    constantTerm_polynomialEquiv_mk k⟩

theorem maximalIdeal_eq_ker_constantTerm :
    IsLocalRing.maximalIdeal (Dual k) = RingHom.ker (constantTerm k : Dual k →+* k) := by
  rw [maximalIdeal_eq_span_eps]
  ext x
  rw [Ideal.mem_span_singleton, RingHom.mem_ker]
  exact DualNumber.fst_eq_zero_iff_eps_dvd.symm

/-- The residue field of the dual numbers, identified with the coefficient field. -/
def residueEquiv : IsLocalRing.ResidueField (Dual k) ≃ₐ[k] k :=
  (Ideal.quotientEquivAlgOfEq k (maximalIdeal_eq_ker_constantTerm k)).trans
    (Ideal.quotientKerAlgEquivOfRightInverse (f := constantTerm k)
      (g := algebraMap k (Dual k)) (fun a => (constantTerm k).commutes a))

@[simp] theorem residueEquiv_residue (x : Dual k) :
    residueEquiv k (IsLocalRing.residue (Dual k) x) = constantTerm k x :=
  rfl

theorem residuePresentation : Specs.KTheoryFoundations.DualNumbers.residuePresentation :=
  fun k _ => ⟨residueEquiv k, residueEquiv_residue k⟩

end KTheoryFoundations.DualNumbers
