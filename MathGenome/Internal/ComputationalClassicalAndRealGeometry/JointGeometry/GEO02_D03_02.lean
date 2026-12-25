import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_01
import Mathlib.Logic.Equiv.Fin.Rotate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_HomogeneousIdentities
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.BoundedIdeal.UnitCertificate

open MvPolynomial Coded
open JointGeometry.Homogenize
open _root_.Specs.JointGeometry.Residual (t degreePiece NoChartZero)

variable {k : Type*} [Field k] {n s d : ℕ}

private theorem witness_noCommonZero {f : Fin s → Poly k n} {v : Fin s → Poly k n}
    (h : IsWitness (d ^ n) f 1 v) : NoCommonZero f := by
  rintro ⟨x, hx⟩
  have he := congrArg (aeval x) h.1
  simp [map_sum, hx] at he

private theorem sum_on_indices {A : Finset (Fin s)} {M : Type*} [AddCommMonoid M]
    (g : Fin s → M) :
    (∑ i ∈ A, g i) = ∑ j : Fin A.card, g (A.orderEmbOfFin rfl j) := by
  rw [← Finset.sum_attach A g]
  exact (Fintype.sum_equiv (A.orderIsoOfFin rfl).toEquiv _ _ (fun _ => rfl)).symm

private theorem restore_witness {A : Finset (Fin s)} {B : ℕ} {f : Fin s → Poly k n}
    {h : Poly k n} {w : Fin A.card → Poly k n}
    (hw : IsWitness B (fun j => f (A.orderEmbOfFin rfl j)) h w) :
    IsWitness B f h (restore A w) := by
  refine ⟨?_, ?_⟩
  · rw [← Finset.sum_subset (Finset.subset_univ A) (fun i _ hi => ?_), sum_on_indices]
    · simpa [restore, Finset.orderEmbOfFin_mem, ← Finset.coe_orderIsoOfFin_apply] using hw.1
    · simp [restore, hi]
  · intro i hi
    by_cases hm : i ∈ A
    · let j := (A.orderIsoOfFin rfl).symm ⟨i, hm⟩
      have hj : A.orderEmbOfFin rfl j = i := by
        rw [← Finset.coe_orderIsoOfFin_apply]
        simp [j]
      simp only [restore, dite_eq_left hm] at hi ⊢
      have hne : w j * f (A.orderEmbOfFin rfl j) ≠ 0 := by rwa [hj]
      simpa only [hj] using hw.2 j hne
    · simp [restore, hm] at hi

private theorem noCommonZero_restrict {A : Finset (Fin s)} {f : Fin s → Poly k n}
    (hA : ∀ i, i ∉ A → f i = 0) :
    NoCommonZero (fun j => f (A.orderEmbOfFin rfl j)) ↔ NoCommonZero f := by
  constructor
  · intro h
    rintro ⟨x, hx⟩
    exact h ⟨x, fun j => hx _⟩
  · intro h
    rintro ⟨x, hx⟩
    apply h
    refine ⟨x, fun i => ?_⟩
    by_cases hi : i ∈ A
    · simpa [← Finset.coe_orderIsoOfFin_apply] using hx ((A.orderIsoOfFin rfl).symm ⟨i, hi⟩)
    · simp [hA i hi]

/-- The auxiliary bound uses coordinate zero for the homogenizing variable. -/
private noncomputable def chart {K : Type*} [Field K] :
    Poly K (n + 1) →ₐ[K] Poly K n :=
  dehomogenize.comp (rename (finRotate (n + 1)).symm)

private theorem chart_t {K : Type*} [Field K] : chart (t K n) = 1 := by
  have he : (finRotate (n + 1)).symm 0 = Fin.last n :=
    (Equiv.symm_apply_eq _).mpr (finRotate_last (n := n)).symm
  simp [chart, t, he]

private theorem chart_rename {K : Type*} [Field K] (p : Poly K (n + 1)) :
    chart (rename (finRotate (n + 1)) p) = dehomogenize p := by
  change dehomogenize (rename (finRotate (n + 1)).symm
    (rename (finRotate (n + 1)) p)) = dehomogenize p
  rw [rename_rename, Equiv.symm_comp_self, rename_id_apply]

private theorem eval_chart {K : Type*} [Field K] (x : Fin n → K) (p : Poly K (n + 1)) :
    eval x (chart p) = eval (Fin.cases 1 x) p := by
  have he : (aeval x).comp (chart (K := K) (n := n)) = aeval (Fin.cases 1 x) := by
    ext j
    have hco : Fin.snoc (α := fun _ => K) x 1 ((finRotate (n + 1)).symm j) =
        Fin.cases (motive := fun _ => K) 1 x j := by
      rw [Fin.snoc_eq_cons_rotate]
      simp only [Equiv.apply_symm_apply, Fin.cons]
    have heval (i : Fin (n + 1)) :
        aeval x (VariableBlocks.appendPoint (X (R := K)) 1 i) =
          Fin.snoc (α := fun _ => K) x 1 i := by
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    change aeval x (dehomogenize (rename (finRotate (n + 1)).symm (X j))) =
      aeval (Fin.cases 1 x) (X j)
    rw [rename_X, dehomogenize, aeval_X, heval, aeval_X]
    exact hco
  exact DFunLike.congr_fun he p

private theorem bounded_over_algClosed {K : Type*} [Field K] [IsAlgClosed K]
    (f : Fin s → Poly K n) (hn : 2 ≤ n) (hd : 3 ≤ d) (hf : ∀ i, (f i).totalDegree ≤ d)
    (hz : ∀ x : Fin n → K, ∃ i, eval x (f i) ≠ 0) :
    ∃ v, IsWitness (d ^ n) f 1 v := by
  classical
  let F (i : Fin s) := rename (finRotate (n + 1)) (homogenizeTo d (f i) (hf i))
  have hF : ∀ i, (F i).IsHomogeneous d :=
    fun i => (homogenizeTo_isHomogeneous (f i) (hf i)).rename_isHomogeneous
  have hchart (i : Fin s) : chart (F i) = f i :=
    (chart_rename _).trans (dehomogenize_homogenizeTo _ _)
  let V : Submodule K (Poly K (n + 1)) := Submodule.span K (Set.range F)
  have hV : V ≤ degreePiece K n d :=
    Submodule.span_le.mpr (fun _ ⟨i, hi⟩ => hi ▸ hF i)
  have hVz : NoChartZero V := by
    intro x
    obtain ⟨i, hi⟩ := hz x
    exact ⟨F i, Submodule.subset_span (Set.mem_range_self i), by rwa [← eval_chart, hchart]⟩
  have hm := JointGeometry.GEO02.homogeneousUnitCertificate hn hd hV hVz
  have hspan : Ideal.span (V : Set (Poly K (n + 1))) = Ideal.span (Set.range F) := by
    apply le_antisymm
    · exact Ideal.span_le.mpr
        (Submodule.span_le.mpr (fun _ hi => Ideal.subset_span hi) :
          V ≤ (Ideal.span (Set.range F)).restrictScalars K)
    · exact Ideal.span_mono Submodule.subset_span
  rw [hspan] at hm
  have hp : (t K n ^ (d ^ n)).IsHomogeneous (d ^ n) := by
    simpa [t] using (isHomogeneous_X (R := K) (0 : Fin (n + 1))).pow (d ^ n)
  obtain ⟨W, hW, hWd, _⟩ :=
    exists_homogeneous_multipliers F (fun _ => d) (d ^ n) _ hF hp hm
  have hdB : d ≤ d ^ n := by
    calc
      d = d ^ 1 := (pow_one _).symm
      _ ≤ d ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨fun i => chart (W i), ⟨?_, fun i _ => ?_⟩⟩
  · have he := congrArg (chart (K := K) (n := n)) hW
    simpa only [map_sum, map_mul, map_pow, chart_t, one_pow, hchart] using he.symm
  · have hdeg : (chart (W i)).totalDegree ≤ d ^ n - d :=
      (totalDegree_dehomogenize_le _).trans ((hWd i).rename_isHomogeneous.totalDegree_le)
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add hdeg (hf i)).trans
      (Nat.sub_add_cancel hdB).le)

theorem sharpBound : sharpBoundType := by
  classical
  intro k _ _ n s d f hn hd hf
  refine ⟨fun hz => ?_, fun ⟨_, hv⟩ => witness_noCommonZero hv⟩
  let A := Finset.univ.filter (fun i => f i ≠ 0)
  let g : Fin A.card → Poly k n := fun j => f (A.orderEmbOfFin rfl j)
  have hA (i : Fin s) (hi : i ∉ A) : f i = 0 := by
    simpa [A] using hi
  have hg (j : Fin A.card) : g j ≠ 0 := by
    have hj := A.orderEmbOfFin_mem rfl j
    exact (Finset.mem_filter.mp hj).2
  have hz' : NoCommonZero g := (noCommonZero_restrict hA).mpr hz
  let φ := algebraMap k (AlgebraicClosure k)
  have hdeg (j : Fin A.card) : (MvPolynomial.map φ (g j)).totalDegree ≤ d := by
    have hmap : (MvPolynomial.map φ (g j)).totalDegree ≤ (g j).totalDegree :=
      Finset.sup_mono (support_map_subset φ (g j))
    exact hmap.trans (hf (A.orderEmbOfFin rfl j))
  obtain ⟨w, hw⟩ := bounded_over_algClosed _ hn hd hdeg
    (fun x => by
      by_contra h
      push Not at h
      exact hz' ⟨x, fun j => (eval₂_eq_eval_map φ x (g j)).trans (h j)⟩)
  have hw' : ∃ w, IsWitness (d ^ n) (fun j => MvPolynomial.map φ (g j))
      (MvPolynomial.map φ 1) w := ⟨w, by simpa only [map_one] using hw⟩
  obtain ⟨v, hv⟩ := boundedWitnessDescends φ (d ^ n) g 1 hg hw'
  exact ⟨_, restore_witness hv⟩

abbrev solveUnit : solveUnitType := solveUnitValue

open private sparse_nodup record_support from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01_Storage

private theorem polynomial_eq_zero_iff {E : EffectiveField k} {order : StorageOrder n}
    (p : Input E order) : polynomial p = 0 ↔ p.val.isEmpty = true := by
  cases h : p.val with
  | nil => simp [polynomial, SparseStorage.denote, h]
  | cons e es =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, iff_false]
    intro hp
    have he : e ∈ p.val := by simp [h]
    have hs := record_support E.toEffectiveRing (sparse_nodup p.property) he (p.property.2 e he).2
    change Exponent.toFinsupp e.1 ∈ (polynomial p).support at hs
    simp [hp] at hs

private theorem polynomial_unitInput (E : EffectiveField k) (order : StorageOrder n) :
    polynomial (unitInput E order) = 1 := by
  simp [polynomial, unitInput, SparseStorage.denote, ScalarCoding.value, E.one_correct,
    show Exponent.toFinsupp (0 : Exponent n) = 0 by ext; rfl]

theorem solveUnitCorrect : solveUnitCorrectType := by
  intro k _ n s E order d f hn hd hf
  let A := active f
  let g := generators f
  let h := unitInput E order
  have hA (i : Fin s) (hi : i ∉ A) : polynomial (f i) = 0 := by
    apply (polynomial_eq_zero_iff _).mpr
    simpa [A, active] using hi
  have hg (j : Fin A.card) : polynomial (g j) ≠ 0 := by
    have hj := A.orderEmbOfFin_mem rfl j
    simpa [A, active, g, generators, polynomial_eq_zero_iff] using hj
  have hc := solveBoundedCorrect (d ^ n) g h hg
  unfold solveUnitValue
  cases hx : Coded.solve (d ^ n) g h with
  | some x =>
    rw [hx] at hc
    have hv : IsWitness (d ^ n) (fun i => polynomial (f i)) 1 (decodeCertificate d f x) :=
      restore_witness (by simpa only [h, g, generators, polynomial_unitInput] using hc)
    exact ⟨witness_noCommonZero hv, hv, (verifyBoundedCorrect _ _ _ _).mpr hc⟩
  | none =>
    rw [hx] at hc
    by_contra hz
    have hz' : NoCommonZero (fun j => polynomial (g j)) := (noCommonZero_restrict hA).mpr hz
    apply hc
    simpa only [h, g, generators, polynomial_unitInput] using
      (sharpBound E (fun j => polynomial (g j)) hn hd (fun j => hf (A.orderEmbOfFin rfl j))).mp hz'

end JointGeometry.BoundedIdeal.UnitCertificate
