import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_TraceBlocks
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Inertia
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C01_03

namespace JointGeometry.GEO13

open Polynomial
open scoped BigOperators

noncomputable section

/-- The diagonal of the multiplication matrix comes from the monic remainders
of the products with the respective power basis vectors. -/
theorem weightedTraceForm_powerBasis_entry {R : Type*} [Field R]
    (P H : R[X]) (hP : P.Monic) (a b : Fin P.natDegree) :
    (weightedTraceForm P H).toMatrix (AdjoinRoot.powerBasis' hP).basis a b =
      ∑ k : Fin P.natDegree, ((H * X ^ ((a : ℕ) + (b : ℕ) + (k : ℕ))) %ₘ P).coeff k := by
  let B : Module.Basis (Fin P.natDegree) R (AdjoinRoot P) := (AdjoinRoot.powerBasis' hP).basis
  have hb (k : Fin P.natDegree) : B k = AdjoinRoot.mk P (X ^ (k : ℕ)) := by
    change (AdjoinRoot.powerBasis' hP).basis k = _
    exact ((AdjoinRoot.powerBasis' hP).basis_eq_pow k).trans
      (by rw [map_pow, AdjoinRoot.mk_X]; rfl)
  refine (LinearMap.BilinForm.toMatrix_apply B (weightedTraceForm P H) a b).trans ?_
  rw [weightedTraceForm_apply, LinearMap.trace_eq_matrix_trace R B, Matrix.trace]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change B.repr ((AdjoinRoot.mk P H * B a * B b) * B k) k = _
  simp only [hb, ← map_mul, pow_add, ← mul_assoc]
  exact (AdjoinRoot.powerBasisAux'_repr_apply_to_fun hP _ _).trans (by
    rw [AdjoinRoot.modByMonicHom_mk])

/-- One symbolic monic division over the coefficient ring produces a polynomial
in the input coefficients for each weighted power basis entry. -/
theorem weightedTraceForm_matrix_polynomial :
    Specs.JointGeometry.GEO13_C01_03.weightedTraceMatrixStatement := by
  intro n m _hn
  let A := MvPolynomial (Fin n ⊕ Fin (m + 1)) ℤ
  let P₀ : A[X] := X ^ n + ∑ k : Fin n, C (MvPolynomial.X (Sum.inl k)) * X ^ (k : ℕ)
  let H₀ : A[X] := ∑ k : Fin (m + 1), C (MvPolynomial.X (Sum.inr k)) * X ^ (k : ℕ)
  have hP₀ : P₀.Monic := by
    apply monic_X_pow_add
    apply (degree_sum_le _ _).trans_lt
    apply (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr
    intro k _
    exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr k.isLt)
  refine ⟨fun a b => ∑ k : Fin n, ((H₀ * X ^ ((a : ℕ) + (b : ℕ) + (k : ℕ))) %ₘ P₀).coeff k, ?_⟩
  intro R _ _ _ _ P H hP hn _ hH a b
  let f : A →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R)
    (Sum.elim (fun k : Fin n => P.coeff k) (fun k : Fin (m + 1) => H.coeff k))
  have hf₁ (k : Fin n) : f (MvPolynomial.X (Sum.inl k)) = P.coeff k :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hf₂ (k : Fin (m + 1)) : f (MvPolynomial.X (Sum.inr k)) = H.coeff k :=
    MvPolynomial.eval₂Hom_X' _ _ _
  have hp : P₀.map f = P := by
    simp only [P₀, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
      Polynomial.map_mul, map_C, hf₁]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => C (P.coeff k) * X ^ k)]
    simpa only [hn] using hP.as_sum.symm
  have hh : H₀.map f = H := by
    simp only [H₀, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow,
      map_X, hf₂]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => C (H.coeff k) * X ^ k)]
    exact (H.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hH)).symm
  rw [weightedTraceForm_powerBasis_entry]
  change _ = f (∑ k : Fin n,
    ((H₀ * X ^ ((a : ℕ) + (b : ℕ) + (k : ℕ))) %ₘ P₀).coeff k)
  simp only [map_sum, ← coeff_map, map_modByMonic f hP₀, Polynomial.map_mul, Polynomial.map_pow,
    map_X, hp, hh]
  exact Fintype.sum_equiv (finCongr hn) _ _ (fun _ => rfl)

section Signature

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [IsStrictOrderedRing R] in
private theorem diagonalSignature_eq_sum_sign {ι : Type*} [Fintype ι] (d : ι → R) :
    diagonalSignature d = ∑ k, (SignType.sign (d k) : ℤ) := by
  unfold diagonalSignature Specs.JointGeometry.GEO13_SignTests.diagonalSignature
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rcases lt_trichotomy (d k) 0 with h | h | h
  · simp [h, sign_neg, not_lt_of_ge h.le]
  · simp [h]
  · simp [h, sign_pos, not_lt_of_ge h.le]

private def complexTrace (w : AdjoinI R) : LinearMap.BilinForm R (AdjoinI R) :=
  LinearMap.compr₂ (Algebra.lmul R (AdjoinI R)).toLinearMap
    ((Algebra.trace R (AdjoinI R)).comp (Algebra.lmul R (AdjoinI R) w))

private theorem complexTrace_apply (w x y : AdjoinI R) :
    complexTrace w x y = Algebra.trace R (AdjoinI R) (w * x * y) := by
  change Algebra.trace R (AdjoinI R) (w * (x * y)) = _
  rw [mul_assoc]

private theorem complexTrace_symm (w : AdjoinI R) : (complexTrace w).IsSymm := by
  constructor
  intro x y
  simp only [complexTrace_apply]
  congr 1
  ring

private theorem complexTrace_sum_sign [FiniteDimensional R (AdjoinI R)]
    {ι : Type*} [Fintype ι] (w : AdjoinI R) (b : Module.Basis ι R (AdjoinI R))
    (hb : (complexTrace w).IsOrthoᵢ b) :
    ∑ k, (SignType.sign (complexTrace w (b k) (b k)) : ℤ) = 0 := by
  have hi : i R ≠ 0 := by
    intro he
    simpa [he] using i_sq R
  let E := (Units.mk0 (i R) hi).mulLeftLinearEquiv R (AdjoinI R)
  have hE (x y : AdjoinI R) : complexTrace w (E x) (E y) = -complexTrace w x y := by
    simp only [complexTrace_apply, E, Units.mulLeftLinearEquiv_apply, Units.val_mk0, ← map_neg]
    congr 1
    calc
      w * (i R * x) * (i R * y) = i R ^ 2 * (w * x * y) := by ring
      _ = _ := by rw [i_sq, neg_one_mul]
  have hb' : (complexTrace w).IsOrthoᵢ (b.map E) := by
    intro j k hjk
    change complexTrace w (E (b j)) (E (b k)) = 0
    rw [hE, hb hjk, neg_zero]
  have he := (signature_of_orthogonal_basis (complexTrace w) (complexTrace_symm w) b hb).symm.trans
    (signature_of_orthogonal_basis (complexTrace w) (complexTrace_symm w) (b.map E) hb')
  simp only [diagonalSignature_eq_sum_sign, Module.Basis.map_apply, hE, Left.sign_neg,
    SignType.coe_neg, Finset.sum_neg_distrib] at he
  omega

private def coordinateBasis {t : Type*} [Fintype t] {ν : t → Type*} [∀ z, Fintype (ν z)]
    {V : Type*} [AddCommGroup V] [Module R V] (b : ∀ z, Module.Basis (ν z) R V) :
    Module.Basis (Sigma ν) R (t → V) :=
  Module.Basis.ofEquivFun ((LinearEquiv.piCongrRight fun z => (b z).equivFun).trans
    (LinearEquiv.piCurry R (fun (z : t) (_ : ν z) => R)).symm)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem coordinateBasis_apply {t : Type*} [Fintype t] {ν : t → Type*}
    [∀ z, Fintype (ν z)] {V : Type*} [AddCommGroup V] [Module R V]
    (b : ∀ z, Module.Basis (ν z) R V) (z : t) (k : ν z) :
    haveI := Classical.decEq t
    coordinateBasis b ⟨z, k⟩ = Pi.single z (b z k) := by
  classical
  rw [coordinateBasis, Module.Basis.coe_ofEquivFun]
  change (fun a => (b a).equivFun.symm (fun l =>
    (Pi.single (⟨z, k⟩ : Sigma ν) (1 : R) : Sigma ν → R) ⟨a, l⟩)) = Pi.single z (b z k)
  ext a : 1
  by_cases ha : a = z
  · subst a
    rw [Pi.single_eq_same]
    apply (b z).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext l
    simp [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  · rw [Pi.single_eq_of_ne ha, ← (b a).equivFun.symm.map_zero]
    congr 1
    funext l
    have hne : (⟨a, l⟩ : Sigma ν) ≠ ⟨z, k⟩ := fun hh => ha (congrArg Sigma.fst hh)
    simp [Pi.single_eq_of_ne, hne]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem sum_bilin_single {t : Type*} [Fintype t] [DecidableEq t]
    {V : Type*} [AddCommGroup V] [Module R V]
    (B : t → LinearMap.BilinForm R V) (a b : t) (x y : V) :
    (∑ z, B z ((Pi.single a x : t → V) z) ((Pi.single b y : t → V) z)) = if a = b then B a x y else 0 := by
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b
    · subst b
      simp
    · simp [h, Pi.single_eq_of_ne]
  · intro z _ hz
    simp [Pi.single_eq_of_ne hz]
  · simp

/-- The real evaluation factors contribute their weight signs. Multiplication by
the imaginary unit reverses each complex block, so its signature vanishes. -/
theorem weightedTraceForm_signature :
    Specs.JointGeometry.GEO13_C01_03.weightedTraceSignatureStatement := by
  intro R _ _ _ _ P H hP hsf hdeg hsymm
  classical
  let : FiniteDimensional R (AdjoinRoot P) := hP.finite_adjoinRoot
  have hMonic : (Specs.JointGeometry.GEO13_RCF.imaginaryPolynomial R).Monic :=
    monic_X_pow_add_C 1 (by decide)
  let : FiniteDimensional R (AdjoinI R) := hMonic.finite_adjoinRoot
  obtain ⟨s, t, e, hs, _, _, _, _, hblock⟩ := weightedTraceForm_blocks P hP hsf hdeg
  let B := weightedTraceForm P H
  let w (z : t) : AdjoinI R := H.eval₂ (algebraMap R (AdjoinI R))
    (algebraMap R (AdjoinI R) z.1.1 + algebraMap R (AdjoinI R) z.1.2 * i R)
  let ν := Fin (Module.finrank R (AdjoinI R))
  have hchoice (z : t) : ∃ b : Module.Basis ν R (AdjoinI R), (complexTrace (w z)).IsOrthoᵢ b :=
    let ⟨b, hb, _⟩ := signature_diagonalization (complexTrace (w z)) (complexTrace_symm (w z))
    ⟨b, hb⟩
  choose b hb using hchoice
  let c := ((Pi.basisFun R s).prod (coordinateBasis b)).map e.toLinearEquiv.symm
  have hleft (a : s) : e (c (Sum.inl a)) = (Pi.single a 1, 0) := by
    dsimp only [c, Module.Basis.map_apply]
    rw [← AlgEquiv.toLinearEquiv_apply, LinearEquiv.apply_symm_apply]
    exact Prod.ext (by rw [Module.Basis.prod_apply_inl_fst, Pi.basisFun_apply])
      (Module.Basis.prod_apply_inl_snd _ _ _)
  have hright (z : t) (k : ν) : e (c (Sum.inr ⟨z, k⟩)) = (0, Pi.single z (b z k)) := by
    dsimp only [c, Module.Basis.map_apply]
    rw [← AlgEquiv.toLinearEquiv_apply, LinearEquiv.apply_symm_apply]
    exact Prod.ext (Module.Basis.prod_apply_inr_fst _ _ _)
      (by
        rw [Module.Basis.prod_apply_inr_snd, coordinateBasis_apply]
        funext y
        by_cases hy : y = z <;> simp [hy, Pi.single_eq_of_ne])
  have hll (a a' : s) :
      B (c (Sum.inl a)) (c (Sum.inl a')) = if a = a' then H.eval a.val else 0 := by
    change weightedTraceForm P H _ _ = _
    rw [hblock, hleft, hleft]
    simp only [Pi.zero_apply, mul_zero, map_zero, Finset.sum_const_zero,
      add_zero]
    rw [Finset.sum_eq_single a]
    · by_cases h : a = a'
      · subst a'
        simp
      · simp [Pi.single_eq_of_ne, h]
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  have hrr (z z' : t) (k k' : ν) :
      B (c (Sum.inr ⟨z, k⟩)) (c (Sum.inr ⟨z', k'⟩)) =
        if z = z' then complexTrace (w z) (b z k) (b z' k') else 0 := by
    change weightedTraceForm P H _ _ = _
    rw [hblock, hright, hright]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    simpa only [complexTrace_apply, w] using
      sum_bilin_single (fun z => complexTrace (w z)) z z' (b z k) (b z' k')
  have hlr (a : s) (z : t) (k : ν) : B (c (Sum.inl a)) (c (Sum.inr ⟨z, k⟩)) = 0 := by
    change weightedTraceForm P H _ _ = _
    rw [hblock, hleft, hright]
    simp
  have hc : B.IsOrthoᵢ c := by
    rintro (a | ⟨z, k⟩) (a' | ⟨z', k'⟩) h
    · change B _ _ = 0
      rw [hll, ite_eq_right (fun ha => h (congrArg Sum.inl ha))]
    · exact hlr a z' k'
    · change B _ _ = 0
      exact (hsymm.eq _ _).trans (hlr a' z k)
    · change B _ _ = 0
      by_cases hz : z = z'
      · subst z'
        rw [hrr, ite_eq_left rfl]
        exact hb z (fun hk => h (by subst k'; rfl))
      · rw [hrr, ite_eq_right hz]
  change signature B hsymm = _
  rw [signature_of_orthogonal_basis B hsymm c hc, diagonalSignature_eq_sum_sign,
    Fintype.sum_sum_type]
  have hz : (∑ q : Sigma (fun _ : t => ν),
      (SignType.sign (B (c (Sum.inr q)) (c (Sum.inr q))) : ℤ)) = 0 := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_eq_zero
    intro z _
    simp only [hrr, ite_true]
    exact complexTrace_sum_sign (w z) (b z) (hb z)
  rw [hz, add_zero]
  simp only [hll, ite_true]
  have hroots : s = P.roots.toFinset := by
    ext a
    exact (hs a).trans (Multiset.mem_toFinset.trans (mem_roots hP.ne_zero)).symm
  rw [hroots]
  exact Finset.sum_coe_sort P.roots.toFinset (fun a : R => (SignType.sign (H.eval a) : ℤ))

end Signature

end

end JointGeometry.GEO13
