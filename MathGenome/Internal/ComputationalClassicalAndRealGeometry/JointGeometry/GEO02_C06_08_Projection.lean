import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_08_Projection
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_CADDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_BlockBridge

namespace JointGeometry.CAD.Projection

open Polynomial Finset JointGeometry.Specs.CADProjection
open JointGeometry.Specs.VariableBlocks
open scoped BigOperators

abbrev compute := @Code.project

theorem specialize_coeff : specializeCoeff.{u} := by
  intro L _ _ n x f i
  exact JointGeometry.VariableBlocks.coeffSpecializeLast x f i

theorem specialize_derivative : specializeDerivative.{u} := by
  intro L _ _ n x f j
  simp only [specializeLastValue, AlgEquiv.apply_symm_apply,
    Polynomial.iterate_derivative_map]

theorem specialize_product : specializeProduct.{u} := by
  intro L _ _ n x sub
  change Polynomial.mapRingHom (MvPolynomial.aeval x).toRingHom
      (lastVariableValue ℚ n (∏ f ∈ sub, f)) =
    ∏ f ∈ sub, Polynomial.mapRingHom (MvPolynomial.aeval x).toRingHom (lastVariableValue ℚ n f)
  rw [map_prod, map_prod]

private theorem coeff_truncateAt {A : Type*} [Semiring A] (p : Polynomial A) (d i : ℕ) :
    (truncateAt p d).coeff i = if i ≤ d then p.coeff i else 0 := by
  classical
  simp [truncateAt, Specs.CAD.truncateAt, finsetSum_coeff, coeff_monomial,
    Finset.sum_ite_eq']

private theorem truncateAt_eq_self {A : Type*} [Semiring A] (p : Polynomial A) {d : ℕ}
    (h : p.natDegree ≤ d) : truncateAt p d = p := by
  ext i
  rw [coeff_truncateAt]
  split_ifs with hi
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private theorem map_truncateAt {A B : Type*} [Semiring A] [Semiring B]
    (e : A →+* B) (p : Polynomial A) (d : ℕ) :
    (truncateAt p d).map e = truncateAt (p.map e) d := by
  ext i
  simp only [coeff_map, coeff_truncateAt, apply_ite e, map_zero]

theorem map_sylvesterAtDegree : mapSylvesterAtDegree.{u, v} := by
  intro A B _ _ e p d
  unfold Specs.CAD.sylvesterAtDegree
  rw [← Polynomial.sylvester_map_map, ← Polynomial.derivative_map, map_truncateAt]

theorem map_matrixMinor : mapMatrixMinor.{u, v} := by
  intro A B _ _ e m r a rows cols hr hc
  rw [Specs.CAD.matrixMinor, RingHom.map_det]
  rfl

theorem specialize_degree_le {L : Type*} [CommRing L] [Algebra ℚ L] {n : ℕ}
    (x : Fin n → L) (p : RationalPolynomial (n + 1)) :
    (specializeLastValue x p).natDegree ≤ (lastVariableValue ℚ n p).natDegree :=
  Polynomial.natDegree_map_le

theorem specialize_at_actual_degree : specializeAtActualDegree.{u} := by
  intro L _ _ n x f d hd
  rw [map_sylvesterAtDegree]
  change sylvesterAtDegree (specializeLastValue x f) d = _
  simp only [sylvesterAtDegree, Specs.CAD.sylvesterAtDegree, truncateAt_eq_self _ hd]

private theorem productProjection_mem_project {n : ℕ}
    {fs : Finset (RationalPolynomial (n + 1))} {sub : Finset (RationalPolynomial (n + 1))}
    (hs : sub ⊆ derivativeClosure fs) (hn : sub.Nonempty) {g : RationalPolynomial n}
    (hg : g ∈ productProjection (∏ f ∈ sub, f)) : g ∈ CAD.project fs := by
  classical
  exact mem_biUnion.mpr ⟨sub, mem_erase.mpr ⟨hn.ne_empty, mem_powerset.mpr hs⟩, hg⟩

theorem coefficient_mem_project : projectCoefficients := by
  intro n fs sub hs hn i hi
  classical
  apply productProjection_mem_project hs hn
  exact mem_union_left _ (mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩)

theorem minor_mem_project : projectMinors := by
  intro n fs sub hs hn p d hd hdp r hr rows cols hrs hcs
  classical
  apply productProjection_mem_project hs hn
  apply mem_union_right
  apply mem_biUnion.mpr
  refine ⟨d, mem_Icc.mpr ⟨hd, hdp⟩, ?_⟩
  change _ ∈ matrixMinors (sylvesterAtDegree p d)
  unfold matrixMinors Specs.CAD.matrixMinors
  have hrm : r ≤ d + (d - 1) := hrs ▸ card_finset_fin_le rows
  refine mem_biUnion.mpr ⟨r, mem_Icc.mpr ⟨hr, hrm⟩, ?_⟩
  let rs : {s // s ∈ (univ : Finset (Fin (d + (d - 1)))).powersetCard r} :=
    ⟨rows, mem_powersetCard.mpr ⟨subset_univ _, hrs⟩⟩
  let cs : {s // s ∈ (univ : Finset (Fin (d + (d - 1)))).powersetCard r} :=
    ⟨cols, mem_powersetCard.mpr ⟨subset_univ _, hcs⟩⟩
  exact mem_biUnion.mpr ⟨rs, mem_attach _ _, mem_image.mpr ⟨cs, mem_attach _ _, rfl⟩⟩

theorem project_zero_product : zeroProductProjection := by
  intro n
  classical
  simp [Specs.CAD.productProjection]

private theorem finsupp_add {n : ℕ} (a b : Exponent n) :
    Exponent.toFinsupp (a + b) = Exponent.toFinsupp a + Exponent.toFinsupp b := by
  ext i
  rfl

private theorem denote_cons {n : ℕ} (a : Exponent n) (c : ℚ) (p : Code n) :
    Code.denote ((a, c) :: p) =
      MvPolynomial.monomial (Exponent.toFinsupp a) c + Code.denote p := rfl

private theorem denote_append {n : ℕ} (p q : Code n) :
    (p ++ q).denote = p.denote + q.denote := by
  simp [Code.denote, List.sum_append]

private theorem denote_constant {n : ℕ} (c : ℚ) :
    (Code.constant (n := n) c).denote = MvPolynomial.C c := by
  have h : Exponent.toFinsupp (0 : Exponent n) = 0 := by ext i; rfl
  simp [Code.denote, Code.constant, h, MvPolynomial.monomial_zero']

private theorem denote_mul {n : ℕ} (p q : Code n) : (p.mul q).denote = p.denote * q.denote := by
  have term (a : Exponent n) (c : ℚ) (q : Code n) :
      Code.denote (q.map fun (b, e) => (a + b, c * e)) =
        MvPolynomial.monomial (Exponent.toFinsupp a) c * q.denote := by
    induction q with
    | nil => simp [Code.denote]
    | cons b q ih =>
        obtain ⟨b, e⟩ := b
        simp only [List.map_cons, denote_cons, mul_add, ← MvPolynomial.monomial_mul_monomial,
          finsupp_add, ih]
  induction p with
  | nil => simp [Code.mul, Code.denote]
  | cons a p ih =>
      obtain ⟨a, c⟩ := a
      change Code.denote (_ ++ Code.mul p q) = _
      rw [denote_append, term, ih, denote_cons, add_mul]

private theorem denote_coeff {n : ℕ} (p : Code n) (a : Exponent n) :
    p.denote.coeff (Exponent.toFinsupp a) = p.coeff a := by
  induction p with
  | nil => simp [Code.denote, Code.coeff]
  | cons b p ih =>
      obtain ⟨b, c⟩ := b
      simp only [denote_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
        Equiv.apply_eq_iff_eq, Code.coeff, List.map_cons, List.sum_cons] at *
      rw [ih]
      by_cases h : a = b
      · simp [h]
      · simp [h, Ne.symm h]

private theorem coeff_eq_zero_of_not_mem {n : ℕ} {p : Code n} {a : Exponent n}
    (h : a ∉ p.map Prod.fst) : p.coeff a = 0 := by
  induction p with
  | nil => rfl
  | cons b p ih =>
      obtain ⟨b, c⟩ := b
      simp only [List.map_cons, List.mem_cons, not_or] at h
      change (if a = b then c else 0) + Code.coeff p a = 0
      simp [h.1, ih h.2]

private theorem mem_support_code {n : ℕ} (p : Code n) (a : Exponent n) :
    a ∈ p.support ↔ p.denote.coeff (Exponent.toFinsupp a) ≠ 0 := by
  classical
  rw [denote_coeff]
  simp only [Code.support, mem_filter, List.mem_toFinset]
  exact ⟨And.right, fun h => ⟨by by_contra hn; exact h (coeff_eq_zero_of_not_mem hn), h⟩⟩

private theorem sort_key_eq {α β : Type} [LinearOrder β] (s : Finset α)
    (key : α → β) (h : Function.Injective key) : (Code.sortByKey s key h : Multiset α) = s.val := by
  unfold Code.sortByKey
  apply Finset.sort_eq

private theorem denote_normalize {n : ℕ} (p : Code n) : p.normalize.denote = p.denote := by
  classical
  unfold Code.normalize Code.denote
  rw [List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, sort_key_eq]
  change (∑ a ∈ p.support, MvPolynomial.monomial (Exponent.toFinsupp a) (p.coeff a)) = p.denote
  have hs : p.support.map (Exponent.toFinsupp.toEmbedding) = p.denote.support := by
    ext a
    obtain ⟨b, rfl⟩ := Exponent.toFinsupp.surjective a
    simp [mem_support_code, MvPolynomial.mem_support_iff]
  conv_rhs => rw [MvPolynomial.as_sum p.denote]
  simp only [← hs, Finset.sum_map, Equiv.toEmbedding_apply, denote_coeff]

private theorem normalize_eq {n : ℕ} {p q : Code n} (h : p.denote = q.denote) :
    p.normalize = q.normalize := by
  have hs : p.support = q.support := by ext a; rw [mem_support_code, mem_support_code, h]
  have hc (a) : p.coeff a = q.coeff a := by rw [← denote_coeff, ← denote_coeff, h]
  simp only [Code.normalize, hs, hc]

theorem code_covers : codeCovers := by
  intro n p
  classical
  refine ⟨p.support.toList.map fun a => (Exponent.toFinsupp.symm a, p.coeff a), ?_⟩
  unfold Code.denote
  rw [List.map_map]
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  simp

theorem family_codes_cover (n : ℕ) : Function.Surjective (@Code.family n) := by
  classical
  intro fs
  induction fs using Finset.induction_on with
  | empty => exact ⟨∅, rfl⟩
  | insert f fs _ ih =>
      obtain ⟨p, hp⟩ := code_covers n f
      obtain ⟨ps, hps⟩ := ih
      exact ⟨insert p ps, by simp [Code.family, hp, ← hps]⟩

private theorem lastVariable_monomial {n : ℕ} (a : Exponent (n + 1)) (c : ℚ) :
    lastVariableValue ℚ n (MvPolynomial.monomial (Exponent.toFinsupp a) c) =
      Polynomial.monomial (a (Fin.last n))
        (MvPolynomial.monomial (Exponent.toFinsupp (Fin.init a)) c) := by
  classical
  apply Polynomial.ext
  intro i
  apply MvPolynomial.ext
  intro b
  change (lastCoefficientValue (MvPolynomial.monomial (Exponent.toFinsupp a) c) i).coeff b = _
  change (JointGeometry.VariableBlocks.lastCoefficient
    (MvPolynomial.monomial (Exponent.toFinsupp a) c) i).coeff b = _
  rw [JointGeometry.VariableBlocks.coeffLastCoefficient]
  obtain ⟨b, rfl⟩ := Exponent.toFinsupp.surjective b
  have happ : JointGeometry.VariableBlocks.appendExponent (Exponent.toFinsupp b) i = Exponent.toFinsupp (Fin.snoc b i) := rfl
  have he : a = Fin.snoc b i ↔ a (Fin.last n) = i ∧ Fin.init a = b := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨hi, hb⟩
      rw [← hb, ← hi, Fin.snoc_init_self]
  simp only [happ, MvPolynomial.coeff_monomial, Equiv.apply_eq_iff_eq, coeff_monomial, he]
  by_cases hi : a (Fin.last n) = i <;> simp [hi]

private theorem denote_lastCoeff {n : ℕ} (p : Code (n + 1)) (i : ℕ) :
    (p.lastCoeff i).denote = lastCoefficientValue p.denote i := by
  induction p with
  | nil => simp [Code.lastCoeff, Code.denote, lastCoefficientValue]
  | cons b p ih =>
      obtain ⟨b, c⟩ := b
      change Code.denote ((List.filter _ p).map _) =
        (lastVariableValue ℚ n (Code.denote p)).coeff i at ih
      by_cases h : b (Fin.last n) = i
      · change Code.denote (((b, c) :: p).filter _ |>.map _) = _
        rw [List.filter_cons]
        simp only [beq_iff_eq, h, ite_true, List.map_cons, denote_cons, ih,
          lastCoefficientValue, map_add, Polynomial.coeff_add, lastVariable_monomial,
          coeff_monomial]
      · change Code.denote (((b, c) :: p).filter _ |>.map _) = _
        rw [List.filter_cons]
        simp only [beq_iff_eq, h, ite_false, denote_cons, ih, lastCoefficientValue, map_add,
          Polynomial.coeff_add, lastVariable_monomial, coeff_monomial, zero_add]

private theorem denote_scale {n : ℕ} (p : Code n) (c : ℚ) :
    Code.denote (p.map fun (a, b) => (a, b * c)) = p.denote * MvPolynomial.C c := by
  induction p with
  | nil => simp [Code.denote]
  | cons a p ih =>
      obtain ⟨a, b⟩ := a
      simp only [List.map_cons, denote_cons, ih, add_mul]
      rw [mul_comm (MvPolynomial.monomial (Exponent.toFinsupp a) b),
        MvPolynomial.C_mul_monomial, mul_comm c b]

private theorem denote_derivative {n : ℕ} (p : Code (n + 1)) :
    lastVariableValue ℚ n p.derivative.denote =
      Polynomial.derivative (lastVariableValue ℚ n p.denote) := by
  induction p with
  | nil => simp [Code.derivative, Code.denote]
  | cons a p ih =>
      obtain ⟨a, c⟩ := a
      change lastVariableValue ℚ n (Code.denote (_ :: Code.derivative p)) = _
      simp only [denote_cons, map_add, ih, lastVariable_monomial,
        derivative_monomial, Fin.snoc_last, Fin.init_snoc]
      rw [← MvPolynomial.C_eq_coe_nat, mul_comm _ (MvPolynomial.C _),
        MvPolynomial.C_mul_monomial, mul_comm (↑(a (Fin.last n)) : ℚ) c]

private theorem denote_iterate_derivative {n : ℕ} (p : Code (n + 1)) (j : ℕ) :
    lastVariableValue ℚ n ((Code.derivative^[j]) p).denote =
      (Polynomial.derivative^[j]) (lastVariableValue ℚ n p.denote) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      simp only [Function.iterate_succ_apply', denote_derivative, ih]

private theorem lastDegree_eq {n : ℕ} (p : Code (n + 1)) :
    p.lastDegree = (lastVariableValue ℚ n p.denote).natDegree := by
  classical
  let q := lastVariableValue ℚ n p.denote
  have hs : q.support = p.support.image (fun a => a (Fin.last n)) := by
    rw [show q.support = JointGeometry.VariableBlocks.lastDegreeSupport p.denote from rfl,
      JointGeometry.VariableBlocks.lastDegreeSupportEqImage]
    ext i
    simp only [mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨b, rfl⟩ := Exponent.toFinsupp.surjective a
      exact ⟨b, (mem_support_code ..).mpr (MvPolynomial.mem_support_iff.mp ha), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨Exponent.toFinsupp a, MvPolynomial.mem_support_iff.mpr
        ((mem_support_code ..).mp ha), rfl⟩
  change p.support.sup _ = q.natDegree
  refine le_antisymm (Finset.sup_le_iff.mpr fun a ha => ?_) ?_
  · exact le_natDegree_of_mem_supp _ (hs ▸ mem_image_of_mem _ ha)
  · by_cases hq : q = 0
    · simp [hq]
    · obtain ⟨a, ha, he⟩ := mem_image.mp (hs ▸ natDegree_mem_support_of_nonzero hq)
      rw [← he]
      exact Finset.le_sup (f := fun a : Exponent (n + 1) => a (Fin.last n)) ha

private theorem normalized_eq_nil {n : ℕ} (p : Code n) : p.normalize = [] ↔ p.denote = 0 := by
  constructor
  · intro h
    rw [← denote_normalize p, h]
    rfl
  · intro h
    have he := normalize_eq (q := []) h
    simpa [Code.normalize, Code.support, Code.sortByKey] using he

private theorem derivativeFamily_exact {n : ℕ} (ps : Finset (Code (n + 1))) :
    Code.family (Code.derivativeFamily ps) = derivativeClosure (Code.family ps) := by
  classical
  ext f
  rw [mem_derivativeClosure]
  simp only [Code.family, Code.derivativeFamily, mem_image, mem_union, mem_biUnion, mem_erase,
    mem_range]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, hn, j, hj, rfl⟩, rfl⟩
    · exact Or.inl ⟨p, hp, (denote_normalize p).symm⟩
    · rw [denote_normalize]
      exact Or.inr ⟨mt (normalized_eq_nil _).mpr hn, p.denote, ⟨p, hp, rfl⟩, j,
        denote_iterate_derivative p j⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨hf, _, ⟨p, hp, rfl⟩, j, hj⟩)
    · exact ⟨p.normalize, Or.inl ⟨p, hp, rfl⟩, denote_normalize p⟩
    · have he : ((Code.derivative^[j]) p).denote = f :=
        (lastVariableValue ℚ n).injective ((denote_iterate_derivative p j).trans hj.symm)
      have hlt : j < p.lastDegree + 1 := by
        rw [lastDegree_eq]
        by_contra! h
        apply hf
        apply (lastVariableValue ℚ n).injective
        rw [hj, map_zero, Polynomial.iterate_derivative_eq_zero (by omega)]
      exact ⟨((Code.derivative^[j]) p).normalize, Or.inr ⟨p, hp,
        mt (normalized_eq_nil _).mp (he ▸ hf), j, hlt, rfl⟩, (denote_normalize _).trans he⟩

private theorem derivativeFamily_normalized {n : ℕ} {ps : Finset (Code (n + 1))} {p : Code (n + 1)}
    (hp : p ∈ Code.derivativeFamily ps) : ∃ q : Code (n + 1), p = q.normalize := by
  simp only [Code.derivativeFamily, mem_union, mem_image, mem_biUnion, mem_erase] at hp
  rcases hp with ⟨q, _, rfl⟩ | ⟨q, _, _, j, _, rfl⟩
  · exact ⟨q, rfl⟩
  · exact ⟨(Code.derivative^[j]) q, rfl⟩

private theorem denote_injOn {n : ℕ} (ps : Finset (Code (n + 1))) :
    Set.InjOn Code.denote (Code.derivativeFamily ps : Set (Code (n + 1))) := by
  intro p hp q hq he
  obtain ⟨p, rfl⟩ := derivativeFamily_normalized hp
  obtain ⟨q, rfl⟩ := derivativeFamily_normalized hq
  simp only [denote_normalize] at he
  exact normalize_eq he

private theorem denote_product {n : ℕ} (ps : Finset (Code n))
    (h : Set.InjOn Code.denote (ps : Set (Code n))) :
    (Code.product ps).denote = ∏ p ∈ Code.family ps, p := by
  classical
  unfold Code.product Code.family
  rw [Finset.prod_image h]
  have fold_prod (l : List (Code n)) :
      (l.foldr Code.mul (Code.constant 1)).denote = (l.map Code.denote).prod := by
    induction l with
    | nil => simp [denote_constant]
    | cons p l ih => simp [denote_mul, ih]
  rw [fold_prod, ← Multiset.prod_coe, ← Multiset.map_coe, sort_key_eq]
  rfl

private theorem denote_flatMap {α : Type*} {n : ℕ} (l : List α) (f : α → Code n) :
    Code.denote (l.flatMap f) = (l.map fun a => (f a).denote).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [denote_append, ih]

private theorem denote_det {n r : ℕ} (a : Matrix (Fin r) (Fin r) (Code n)) :
    (Code.det a).denote = (a.map Code.denote).det := by
  induction r with
  | zero => simp [Code.det, denote_constant, Matrix.det_fin_zero]
  | succ r ih =>
      rw [Code.det, denote_flatMap, Matrix.det_succ_row_zero]
      simp only [denote_mul, denote_constant, ih, map_pow, map_neg, map_one,
        Matrix.map_apply, Matrix.submatrix_map]
      rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

private theorem denote_sylvester {n : ℕ} (p : Code (n + 1)) (d : ℕ) :
    (Code.sylvester p d).map Code.denote =
      Specs.CAD.sylvesterAtDegree (lastVariableValue ℚ n p.denote) d := by
  apply Matrix.ext
  intro i j
  induction j using Fin.addCases with
  | left j =>
      simp only [Code.sylvester, Specs.CAD.sylvesterAtDegree,
        Polynomial.sylvester, Matrix.map_apply, Matrix.of_apply, Fin.addCases_left,
        Set.mem_Icc]
      split_ifs with h
      · have hl : (i : ℕ) - j + 1 ≤ d := by omega
        rw [denote_scale, denote_lastCoeff, coeff_derivative, coeff_truncateAt,
          MvPolynomial.C_eq_coe_nat, Nat.cast_add, Nat.cast_one]
        simp only [hl, ite_true, lastCoefficientValue]
      · rfl
  | right j =>
      simp only [Code.sylvester, Specs.CAD.sylvesterAtDegree,
        Polynomial.sylvester, Matrix.map_apply, Matrix.of_apply, Fin.addCases_right,
        Set.mem_Icc]
      split_ifs with h
      · have hl : (i : ℕ) - j ≤ d := by omega
        rw [denote_lastCoeff, coeff_truncateAt]
        simp only [hl, ite_true, lastCoefficientValue]
      · rfl

private theorem minors_exact {n m : ℕ} (a : Matrix (Fin m) (Fin m) (Code n)) :
    Code.family (Code.minors a) = Specs.CAD.matrixMinors (a.map Code.denote) := by
  classical
  ext p
  simp only [Code.family, Code.minors, Specs.CAD.matrixMinors,
    mem_biUnion, mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases hb with ⟨r, hr, rows, hrows, cols, hcols, rfl⟩
    exact ⟨r, hr, rows, hrows, cols, hcols, (denote_det _).symm⟩
  · rintro ⟨r, hr, rows, hrows, cols, hcols, rfl⟩
    exact ⟨_, ⟨r, hr, rows, hrows, cols, hcols, rfl⟩, denote_det _⟩

private theorem productProjection_exact {n : ℕ} (p : Code (n + 1)) :
    Code.family (Code.projectProduct p) = Specs.CAD.productProjection p.denote := by
  classical
  unfold Code.projectProduct Specs.CAD.productProjection
  rw [lastDegree_eq]
  ext f
  simp only [Code.family, mem_image, mem_union, mem_biUnion, mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases hb with ⟨i, hi, rfl⟩ | ⟨d, ⟨hd, hd'⟩, hf⟩
    · exact Or.inl ⟨i, hi, (denote_lastCoeff p i).symm⟩
    · refine Or.inr ⟨d, ⟨hd, hd'⟩, ?_⟩
      rw [← denote_sylvester, ← minors_exact]
      exact mem_image_of_mem _ hf
  · rintro (⟨i, hi, rfl⟩ | ⟨d, ⟨hd, hd'⟩, hf⟩)
    · exact ⟨_, Or.inl ⟨i, hi, rfl⟩, denote_lastCoeff p i⟩
    · rw [← denote_sylvester, ← minors_exact] at hf
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hf
      exact ⟨_, Or.inr ⟨d, ⟨hd, hd'⟩, ha⟩, rfl⟩

theorem compute_exact : projectionExact := by
  intro n ps
  classical
  refine ⟨derivativeFamily_exact ps, ?_⟩
  change Code.family (((Code.derivativeFamily ps).powerset.erase ∅).biUnion
    fun sub => Code.projectProduct (Code.product sub)) = _
  rw [Specs.CAD.project, ← show _ = Specs.CAD.derivativeClosure _ from derivativeFamily_exact ps]
  let hs := Code.derivativeFamily ps
  change Code.family ((hs.powerset.erase ∅).biUnion _) =
    ((Code.family hs).powerset.erase ∅).biUnion _
  have hprod {sub : Finset (Code (n + 1))} (hsub : sub ⊆ hs) :=
    denote_product sub ((denote_injOn ps).mono hsub)
  ext a
  simp only [Code.family, mem_image, mem_biUnion, mem_erase, mem_powerset]
  constructor
  · rintro ⟨b, ⟨sub, ⟨hn, hs'⟩, hb⟩, rfl⟩
    refine ⟨Code.family sub, ⟨fun he => hn (image_eq_empty.mp he), image_subset_image hs'⟩, ?_⟩
    rw [← hprod hs', ← productProjection_exact]
    exact mem_image_of_mem _ hb
  · rintro ⟨sub, ⟨hn, hs'⟩, ha⟩
    have hm : sub ∈ (Code.family hs).powerset := mem_powerset.mpr hs'
    rw [Code.family, Finset.powerset_image] at hm
    obtain ⟨codes, hcodes, he⟩ := mem_image.mp hm
    have hc := mem_powerset.mp hcodes
    change Code.family codes = sub at he
    rw [← he, ← hprod hc, ← productProjection_exact] at ha
    obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
    refine ⟨b, ⟨codes, ⟨?_, hc⟩, hb⟩, rfl⟩
    intro hz
    apply hn
    simp [← he, hz, Code.family]

end JointGeometry.CAD.Projection
