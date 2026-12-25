import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ProjectorModels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ChartSmooth
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.RelativeManifoldApproximation
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SliceStructures
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Examples.RealProjectiveSpace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace JointGeometry.ProjectorModels

open Specs.JointGeometry.ProjectorModels
open Specs.JointGeometry.RealAffine
open MvPolynomial Set
open scoped BigOperators

noncomputable section

abbrev projectorSet := Specs.JointGeometry.ProjectorModels.projectorSet
abbrev lineProjector := @Specs.JointGeometry.ProjectorModels.lineProjector
abbrev normalizedColumn := @Specs.JointGeometry.ProjectorModels.normalizedColumn
abbrev padMatrix := @Specs.JointGeometry.ProjectorModels.padMatrix
abbrev incidenceSet := @Specs.JointGeometry.ProjectorModels.incidenceSet
abbrev orthogonalLines := @Specs.JointGeometry.ProjectorModels.orthogonalLines

@[simp] private theorem matrixOf_coordinatesOf {d : ℕ} (A : Mat d) :
    matrixOf (coordinatesOf A) = A := by
  ext i j
  simp [matrixOf, coordinatesOf]

@[simp] private theorem coordinatesOf_matrixOf {d : ℕ} (x : Point (size d)) :
    coordinatesOf (matrixOf x) = x := by
  funext k
  change x (finProdFinEquiv (finProdFinEquiv.symm k)) = x k
  rw [Equiv.apply_symm_apply]

private theorem squareSum_pos {d : ℕ} {v : Vec d} (hv : v ≠ 0) :
    0 < ∑ k, v k ^ 2 := by
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra! hall
    exact hv (funext hall)
  exact (sq_pos_of_ne_zero hk).trans_le
    (Finset.single_le_sum (f := fun l => v l ^ 2) (fun l _ => sq_nonneg (v l))
      (Finset.mem_univ k))

private theorem lineProjector_mem {d : ℕ} {v : Vec d} (hv : v ≠ 0) :
    coordinatesOf (lineProjector v) ∈ projectorSet d := by
  change (matrixOf (coordinatesOf (lineProjector v))).transpose = _ ∧ _ ∧ _
  simp only [matrixOf_coordinatesOf]
  have hD := (squareSum_pos hv).ne'
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    change v j * v i / _ = v i * v j / _
    rw [mul_comm (v j)]
  · ext i j
    simp only [Matrix.mul_apply, Specs.JointGeometry.ProjectorModels.lineProjector]
    trans ∑ k, v k ^ 2 * (v i * v j / (∑ l, v l ^ 2) ^ 2)
    · apply Finset.sum_congr rfl
      intro k _
      ring
    rw [← Finset.sum_mul]
    field_simp
  · simp only [Matrix.trace, Matrix.diag_apply, Specs.JointGeometry.ProjectorModels.lineProjector, ← pow_two, ← Finset.sum_div]
    exact div_self hD

private theorem projector_rank {d : ℕ} (A : Mat d)
    (hid : A * A = A) (htr : A.trace = 1) : A.rank = 1 := by
  have hid' : IsIdempotentElem A.toLin' := by
    change A.toLin' * A.toLin' = A.toLin'
    change Matrix.toLinAlgEquiv' A * Matrix.toLinAlgEquiv' A = Matrix.toLinAlgEquiv' A
    rw [← map_mul, hid]
  have ht := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hid').trace
  rw [Matrix.trace_toLin'_eq, htr] at ht
  exact_mod_cast ht.symm

private theorem projector_chart {d : ℕ} (A : Mat d) (hs : A.transpose = A)
    (hid : A * A = A) (hr : A.rank = 1) (i : Ix d) (hi : A i i ≠ 0) :
    normalizedColumn A i i = 1 ∧ lineProjector (normalizedColumn A i) = A := by
  have hsym (k l : Ix d) : A k l = A l k :=
    congrArg (fun B : Mat d => B l k) hs
  let W := Submodule.span ℝ (Set.range A.col)
  have hdim : Module.finrank ℝ W = 1 := (Matrix.rank_eq_finrank_span_cols A).symm.trans hr
  have hcol : A.col i ≠ 0 := fun h => hi (congrFun h i)
  have hW : ℝ ∙ A.col i = W := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.subset_span ⟨i, rfl⟩)
    · rw [hdim, finrank_span_singleton hcol]
  have hentry (k l : Ix d) : A k l = A k i * A l i / A i i := by
    have hl : A.col l ∈ W := Submodule.subset_span ⟨l, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hW ▸ hl)
    have hc' (j : Ix d) : c * A j i = A j l := congrFun hc j
    have hc0 : c = A l i / A i i :=
      (eq_div_iff hi).mpr ((hc' i).trans (hsym i l))
    rw [← hc' k, hc0]
    ring
  have hsum : (∑ k, A k i ^ 2) = A i i := by
    have hh := congrArg (fun B : Mat d => B i i) hid
    change (∑ k, A i k * A k i) = A i i at hh
    simpa only [hsym i, pow_two] using hh
  refine ⟨div_self hi, ?_⟩
  ext k l
  simp only [Specs.JointGeometry.ProjectorModels.lineProjector,
    Specs.JointGeometry.ProjectorModels.normalizedColumn, div_pow, ← Finset.sum_div, hsum]
  rw [hentry k l]
  field_simp

theorem chartFormulas : ChartFormulas := by
  refine ⟨?_, fun _ _ hv => lineProjector_mem hv, ?_⟩
  · intro d x
    obtain ⟨hs, hid, ht⟩ := x.property
    have hr := projector_rank _ hid ht
    refine ⟨hr, ?_, fun i hi => projector_chart _ hs hid hr i hi⟩
    by_contra! hall
    simp [Matrix.trace, hall] at ht
  · intro d i v hv
    have hv0 : v ≠ 0 := fun h => by simp [congrFun h i] at hv
    have hD := (squareSum_pos hv0).ne'
    refine ⟨by simp [Specs.JointGeometry.ProjectorModels.lineProjector, hv, hD], ?_⟩
    funext k
    simp only [Specs.JointGeometry.ProjectorModels.normalizedColumn,
      Specs.JointGeometry.ProjectorModels.lineProjector, hv, mul_one]
    field_simp

private theorem scalar_direction {a b : ℕ} (h : a ≤ b) (i : Ix a) (j : Ix b)
    (v : Vec a) (w : Vec b) (hvi : v i = 1) (hwj : w j = 1) (ho : scalar h v w = 0) :
    ∃ k : Ix a, padIndex h k ≠ j ∧ v k ≠ 0 := by
  by_contra! hall
  have hij : padIndex h i = j := by
    by_contra hh
    simpa [hvi] using hall i hh
  have he : scalar h v w = 1 := by
    unfold scalar
    rw [Finset.sum_eq_single i]
    · rw [hvi, hij, hwj, one_mul]
    · intro k _ hk
      rw [hall k (fun he => hk ((padIndex h).injective (he.trans hij.symm))), zero_mul]
    · simp
  linarith

theorem incidenceTransverse : IncidenceTransverse := by
  intro a b h i j v w hv hw ho
  obtain ⟨k, hkj, hk⟩ := scalar_direction h i j v w hv hw ho
  let u : Vec b := fun l => if l = padIndex h k then (v k)⁻¹ else 0
  have hu : scalar h v u = 1 := by
    unfold scalar
    rw [Finset.sum_eq_single k]
    · simp [u, hk]
    · intro l _ hl
      have hne : padIndex h l ≠ padIndex h k := fun he => hl ((padIndex h).injective he)
      simp [u, hne]
    · simp
  refine ⟨u, by simp [u, hkj.symm], ?_⟩
  have he : (fun t : ℝ => scalar h v (w + t • u)) = fun t : ℝ => t := by
    funext t
    calc
      scalar h v (w + t • u) = scalar h v w + t * scalar h v u := by
        simp only [scalar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro l _
        ring
      _ = t := by rw [ho, hu, mul_one, zero_add]
  rw [he]
  exact hasDerivAt_id 0

private theorem sum_padded {a b : ℕ} (h : a ≤ b) (g : Ix b → ℝ)
    (hz : ∀ j, j ∉ Set.range (padIndex h) → g j = 0) :
    (∑ j, g j) = ∑ k, g (padIndex h k) := by
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  apply hz
  rintro ⟨k, rfl⟩
  exact hj (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩)

private theorem choose_padIndex {a b : ℕ} (h : a ≤ b) (k : Ix a)
    (hk : ∃ l, padIndex h l = padIndex h k) : Classical.choose hk = k :=
  (padIndex h).injective (Classical.choose_spec hk)

private theorem padMatrix_at {a b : ℕ} (h : a ≤ b) (A : Mat a) (r : Ix b) (k : Ix a) :
    padMatrix h A r (padIndex h k) =
      if hr : ∃ l, padIndex h l = r then A (Classical.choose hr) k else 0 := by
  classical
  unfold padMatrix Specs.JointGeometry.ProjectorModels.padMatrix
  split
  · have hk : ∃ l, padIndex h l = padIndex h k := ⟨k, rfl⟩
    simp only [dite_eq_left hk, choose_padIndex]
  · rfl

private theorem padded_product {a b : ℕ} (h : a ≤ b) (v : Vec a) (w : Vec b) (r s : Ix b) :
    (padMatrix h (lineProjector v) * lineProjector w) r s =
      (if hr : ∃ k, padIndex h k = r then v (Classical.choose hr) else 0) * w s *
        scalar h v w / ((∑ k, v k ^ 2) * (∑ k, w k ^ 2)) := by
  classical
  rw [Matrix.mul_apply, sum_padded h]
  · simp only [padMatrix_at]
    split
    · rename_i hr
      unfold scalar
      rw [Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro l _
      simp only [Specs.JointGeometry.ProjectorModels.lineProjector]
      ring
    · simp_all
  · intro l hl
    have hn : ¬ ∃ k, padIndex h k = l := hl
    by_cases hr : ∃ k, padIndex h k = r <;>
      simp [padMatrix, Specs.JointGeometry.ProjectorModels.padMatrix, hr, hn]

@[simp] private theorem eval_normalizedLeft {a b : ℕ} (i : Ix a) (j : Ix b)
    (u : Point (a + b)) (k : Ix a) :
    eval u ((normalizedPolys i j).1 k) = i.insertNth (α := fun _ => ℝ) 1 (Specs.JointGeometry.LabeledUnion.left u) k := by
  refine Fin.succAboveCases i ?_ (fun l => ?_) k
  · simp [normalizedPolys]
  · simp [normalizedPolys, Function.comp_def]

@[simp] private theorem eval_normalizedRight {a b : ℕ} (i : Ix a) (j : Ix b)
    (u : Point (a + b)) (k : Ix b) :
    eval u ((normalizedPolys i j).2 k) = j.insertNth (α := fun _ => ℝ) 1 (Specs.JointGeometry.LabeledUnion.right u) k := by
  refine Fin.succAboveCases j ?_ (fun l => ?_) k
  · simp [normalizedPolys]
  · simp [normalizedPolys, Function.comp_def]

theorem incidenceIdeal : IncidenceIdeal := by
  classical
  intro a b h i j
  let v := (normalizedPolys i j).1
  let w := (normalizedPolys i j).2
  let f : Poly (a + b) := ∑ k, v k * w (padIndex h k)
  let m : Ix b → Poly (a + b) :=
    fun r => if hr : ∃ k, padIndex h k = r then v (Classical.choose hr) else 0
  change Ideal.span (Set.range fun rs : Ix b × Ix b => m rs.1 * w rs.2 * f) =
    Ideal.span ({f} : Set (Poly (a + b))) ∧ _
  have hm : m (padIndex h i) = 1 := by
    have hi : ∃ k, padIndex h k = padIndex h i := ⟨i, rfl⟩
    simp [m, v, normalizedPolys]
  have hw : w j = 1 := by simp [w, normalizedPolys]
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · apply Ideal.span_le.mpr
    rintro _ ⟨⟨r,s⟩, rfl⟩
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton f))
  · apply Ideal.span_le.mpr
    rintro _ rfl
    apply Ideal.subset_span
    refine ⟨(padIndex h i, j), ?_⟩
    simp [hm, hw]
  · intro u
    let V := i.insertNth (α := fun _ => ℝ) 1 (Specs.JointGeometry.LabeledUnion.left u)
    let W := j.insertNth (α := fun _ => ℝ) 1 (Specs.JointGeometry.LabeledUnion.right u)
    change eval u f = scalar h V W ∧
      (∑ k, V k ^ 2) * (∑ k, W k ^ 2) ≠ 0 ∧
      ∀ r s, _ = eval u (m r * w s * f) / _
    have hf : eval u f = scalar h V W := by
      simp only [f, map_sum, map_mul, v, w, eval_normalizedLeft, eval_normalizedRight, scalar, V, W]
    have hV : V ≠ 0 := fun he => by simpa [V] using congrFun he i
    have hW : W ≠ 0 := fun he => by simpa [W] using congrFun he j
    refine ⟨hf, mul_ne_zero (squareSum_pos hV).ne' (squareSum_pos hW).ne', ?_⟩
    intro r s
    rw [padded_product]
    simp only [map_mul, hf, w, eval_normalizedRight]
    unfold m
    split <;> simp [v, V, W, *]

private def projectorEquations {d N : ℕ} (P : Ix d → Ix d → Poly N) : Set (Poly N) :=
  (Set.range fun ij : Ix d × Ix d => P ij.2 ij.1 - P ij.1 ij.2) ∪
  (Set.range fun ij : Ix d × Ix d => (∑ k, P ij.1 k * P k ij.2) - P ij.1 ij.2) ∪
  { (∑ k, P k k) - 1 }

private theorem zeroLocus_projectorEquations {d N : ℕ} (P : Ix d → Ix d → Poly N)
    (z : Point N) :
    z ∈ zeroLocus (projectorEquations P) ↔
      let A : Mat d := fun i j => eval z (P i j)
      A.transpose = A ∧ A * A = A ∧ A.trace = 1 := by
  let A : Mat d := fun i j => eval z (P i j)
  change (∀ p ∈ projectorEquations P, eval z p = 0) ↔
    A.transpose = A ∧ A * A = A ∧ A.trace = 1
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · ext i j
      change eval z (P j i) = eval z (P i j)
      simpa only [map_sub, sub_eq_zero] using
        h _ (Or.inl (Or.inl ⟨(i,j), rfl⟩))
    · ext i j
      change (∑ k, eval z (P i k) * eval z (P k j)) = eval z (P i j)
      simpa only [map_sub, map_mul, map_sum, sub_eq_zero] using
        h _ (Or.inl (Or.inr ⟨(i,j), rfl⟩))
    · change (∑ k, eval z (P k k)) = 1
      simpa only [map_sub, map_sum, map_one, sub_eq_zero] using h _ (Or.inr rfl)
  · rintro ⟨hs, hm, ht⟩ p ((⟨⟨i,j⟩, rfl⟩ | ⟨⟨i,j⟩, rfl⟩) | rfl)
    · have he : eval z (P j i) = eval z (P i j) := congrArg (fun M : Mat d => M i j) hs
      simp [he]
    · have he : (∑ k, eval z (P i k) * eval z (P k j)) = eval z (P i j) :=
        congrArg (fun M : Mat d => M i j) hm
      simp [he]
    · change (∑ k, eval z (P k k)) = 1 at ht
      simp [ht]

theorem projectorSet_isAlgebraic (d : ℕ) : isAlgebraic (projectorSet d) := by
  refine ⟨projectorEquations (fun i j => X (finProdFinEquiv (i,j))), ?_⟩
  ext z
  rw [zeroLocus_projectorEquations]
  simp only [eval_X]
  rfl

private theorem padded_mul_apply {a b : ℕ} (h : a ≤ b) (A : Mat a) (B : Mat b)
    (r s : Ix b) : (padMatrix h A * B) r s =
      if hr : ∃ k, padIndex h k = r then ∑ k, A (Classical.choose hr) k * B (padIndex h k) s
      else 0 := by
  classical
  rw [Matrix.mul_apply, sum_padded h]
  · simp only [padMatrix_at]
    split
    · rfl
    · simp
  · intro l hl
    have hn : ¬ ∃ k, padIndex h k = l := hl
    simp [padMatrix, Specs.JointGeometry.ProjectorModels.padMatrix, hn]

theorem incidenceSet_isAlgebraic {a b : ℕ} (h : a ≤ b) : isAlgebraic (incidenceSet h) := by
  classical
  let P (i j : Ix a) : Poly (size a + size b) :=
    X (Fin.castAdd (size b) (finProdFinEquiv (i,j)))
  let Q (i j : Ix b) : Poly (size a + size b) :=
    X (Fin.natAdd (size a) (finProdFinEquiv (i,j)))
  let F (r s : Ix b) : Poly (size a + size b) :=
    if hr : ∃ k, padIndex h k = r then
      ∑ k, P (Classical.choose hr) k * Q (padIndex h k) s else 0
  refine ⟨projectorEquations P ∪ projectorEquations Q ∪
    (Set.range fun ij : Ix b × Ix b => F ij.1 ij.2), ?_⟩
  ext z
  have hP : z ∈ zeroLocus (projectorEquations P) ↔
      Specs.JointGeometry.LabeledUnion.left z ∈ projectorSet a := by
    rw [zeroLocus_projectorEquations]
    simp only [P, eval_X]
    rfl
  have hQ : z ∈ zeroLocus (projectorEquations Q) ↔
      Specs.JointGeometry.LabeledUnion.right z ∈ projectorSet b := by
    rw [zeroLocus_projectorEquations]
    simp only [Q, eval_X]
    rfl
  have hF (r s : Ix b) :
      eval z (F r s) = (padMatrix h (matrixOf (Specs.JointGeometry.LabeledUnion.left z)) *
        matrixOf (Specs.JointGeometry.LabeledUnion.right z)) r s := by
    rw [padded_mul_apply]
    unfold F
    split <;> simp [P, Q, matrixOf, *]
  change (_ ∧ _ ∧ _) ↔ (∀ p ∈ _, eval z p = 0)
  constructor
  · rintro ⟨hzP, hzQ, hzF⟩ p ((hp | hp) | ⟨⟨r,s⟩, rfl⟩)
    · exact hP.mpr hzP p hp
    · exact hQ.mpr hzQ p hp
    · simp [hF, hzF]
  · intro hz
    refine ⟨hP.mp (fun p hp => hz p (Or.inl (Or.inl hp))),
      hQ.mp (fun p hp => hz p (Or.inl (Or.inr hp))), ?_⟩
    ext r s
    simpa only [← hF, Matrix.zero_apply] using hz _ (Or.inr ⟨(r,s), rfl⟩)

private theorem closed_algebraic {N : ℕ} {X : Set (Point N)} (hX : isAlgebraic X) :
    IsClosed X := by
  obtain ⟨E, rfl⟩ := hX
  change IsClosed {z | ∀ p ∈ E, eval z p = 0}
  simpa only [Set.ofPred_forall] using
    (isClosed_iInter fun p => isClosed_iInter fun (_ : p ∈ E) =>
      isClosed_eq (MvPolynomial.continuous_eval p) continuous_const)

private theorem projector_entry_bound {d : ℕ} (x : projectorSet d) (t : Fin (size d)) :
    x.val t ∈ Icc (-1 : ℝ) 1 := by
  let A := matrixOf x.val
  obtain ⟨hs, hm, ht⟩ := x.property
  have hnorm (i : Ix d) : (∑ k, A i k ^ 2) = A i i := by
    have he := congrArg (fun M : Mat d => M i i) hm
    change (∑ k, A i k * A k i) = A i i at he
    have hsym (k : Ix d) : A k i = A i k := congrArg (fun M : Mat d => M i k) hs
    simpa only [hsym, pow_two] using he
  have hnonneg (i : Ix d) : 0 ≤ A i i :=
    hnorm i ▸ Finset.sum_nonneg (fun j _ => sq_nonneg (A i j))
  have hle (i j : Ix d) : A i j ^ 2 ≤ 1 := by
    have hj := Finset.single_le_sum (f := fun k => A i k ^ 2)
      (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)
    have hi := Finset.single_le_sum (f := fun k => A k k)
      (fun k _ => hnonneg k) (Finset.mem_univ i)
    change (∑ k, A k k) = 1 at ht
    rw [hnorm] at hj
    rw [ht] at hi
    exact hj.trans hi
  let ij := finProdFinEquiv.symm t
  have hb := hle ij.1 ij.2
  change x.val (finProdFinEquiv (finProdFinEquiv.symm t)) ^ 2 ≤ 1 at hb
  rw [Equiv.apply_symm_apply] at hb
  constructor <;> nlinarith

theorem projectorSet_isCompact (d : ℕ) : IsCompact (projectorSet d) :=
  (isCompact_Icc (a := fun _ : Fin (size d) => (-1 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
    (closed_algebraic (projectorSet_isAlgebraic d)) (fun z hz =>
      ⟨fun t => (projector_entry_bound ⟨z, hz⟩ t).1,
       fun t => (projector_entry_bound ⟨z, hz⟩ t).2⟩)

theorem incidenceSet_isCompact {a b : ℕ} (h : a ≤ b) : IsCompact (incidenceSet h) := by
  apply (isCompact_Icc (a := fun _ : Fin (size a + size b) => (-1 : ℝ))
    (b := fun _ => 1)).of_isClosed_subset (closed_algebraic (incidenceSet_isAlgebraic h))
  intro z hz
  have hbound (t : Fin (size a + size b)) : z t ∈ Icc (-1 : ℝ) 1 :=
    Fin.addCases (fun i => projector_entry_bound ⟨_, hz.1⟩ i)
      (fun j => projector_entry_bound ⟨_, hz.2.1⟩ j) t
  exact ⟨fun i => (hbound i).1, fun i => (hbound i).2⟩

open JointGeometry.Nash (Euclidean coordinates polynomialMap)
open Filter
open scoped Topology
open private exists_normal_split polynomialDerivative polynomialMap_hasFDerivAt
  polynomialMap_eq_zero from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts

/-- Full rank follows if every target velocity is achieved by a differentiable
arc through the point. All equations are taken in the real vanishing ideal
after multiplication by a single polynomial nonzero at the point. -/
private theorem nonsingular_of_equation_arcs {n : ℕ} {X : Set (Point n)}
    (x : X) {α : Type} [Fintype α]
    (p : α → Poly n) (q : Poly n) (U : Set (Point n))
    (hx : x.val ∈ U) (hU : IsOpen U) (hq : eval x.val q ≠ 0)
    (halg : isAlgebraic X) (hp : ∀ j, q * p j ∈ vanishingIdeal X)
    (heq : ∀ y ∈ U, y ∈ X ↔ ∀ j, eval y (p j) = 0)
    (harc : ∀ v : α → ℝ, ∃ (c : ℝ → Point n) (w : Point n),
      c 0 = x.val ∧ HasDerivAt c w 0 ∧
      ∀ j, HasDerivAt (fun t => eval (c t) (p j)) (v j) 0) :
    localDimension (evalPoint x) = ((n - Fintype.card α : ℕ) : WithBot ℕ∞) ∧
      isNonsingularAt x := by
  classical
  let k := Fintype.card α
  let e := Fintype.equivFin α
  let P (j : Fin k) := p (e.symm j)
  let z := (coordinates n).symm x.val
  let D := polynomialDerivative P z
  have hD : Function.Surjective D := by
    intro y
    obtain ⟨c, w, hc, hw, hv⟩ := harc (fun j => coordinates k y (e j))
    have hcz : (coordinates n).symm (c 0) = z := by rw [hc]
    have hcurve := (coordinates n).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hw
    have hcomp : HasDerivAt (fun t => polynomialMap P ((coordinates n).symm (c t)))
        (D ((coordinates n).symm w)) 0 :=
      (polynomialMap_hasFDerivAt P z).comp_hasDerivAt_of_eq 0 hcurve hcz.symm
    have hcurve' : HasDerivAt (fun t => fun j => eval (c t) (P j)) (coordinates k y) 0 := by
      apply hasDerivAt_pi.mpr
      intro j
      simpa [P] using hv (e.symm j)
    have hre : HasDerivAt (fun t => polynomialMap P ((coordinates n).symm (c t))) y 0 := by
      simpa [polynomialMap, Function.comp_def] using
        (coordinates k).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hcurve'
    exact ⟨_, hcomp.unique hre⟩
  obtain ⟨s, hs⟩ := exists_normal_split D hD
  have hnormal :
      HasFDerivAt (fun b => polynomialMap P (s.symm ((s z).1, b)))
        (ContinuousLinearEquiv.refl ℝ (Euclidean k)).toContinuousLinearMap (s z).2 := by
    have ha := s.symm.toContinuousLinearMap.hasFDerivAt.comp (s z).2
      (hasFDerivAt_prodMk_right (s z).1 (s z).2)
    have hb : HasFDerivAt (polynomialMap P) D (s.symm ((s z).1, (s z).2)) := by
      simpa only [Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply] using
        polynomialMap_hasFDerivAt P z
    have he' : D.comp (s.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)) =
        (ContinuousLinearEquiv.refl ℝ (Euclidean k)).toContinuousLinearMap := by
      ext b : 1
      exact hs 0 b
    have hc := hb.comp (s z).2 ha
    rw [he'] at hc
    exact hc
  refine JointGeometry.RealAffine.fullRankLocalEquations x s P q
    ((coordinates n) ⁻¹' U) (ContinuousLinearEquiv.refl ℝ (Euclidean k))
    halg hq (fun j => hp _) (hU.preimage (coordinates n).continuous) ?_ ?_ hnormal
  · simpa [z] using hx
  · intro y hy
    rw [polynomialMap_eq_zero]
    change coordinates n y ∈ X ↔ _
    rw [heq _ hy]
    exact ⟨fun hh j => hh (e.symm j), fun hh j => by simpa [P] using hh (e j)⟩

private theorem lineProjector_scale {d : ℕ} (c : ℝ) (hc : c ≠ 0) (v : Vec d) :
    lineProjector (c • v) = lineProjector v := by
  ext i j
  change (c * v i) * (c * v j) / (∑ k, (c * v k) ^ 2) = _
  simp only [Specs.JointGeometry.ProjectorModels.lineProjector, mul_pow, ← Finset.mul_sum]
  rw [show c * v i * (c * v j) = c ^ 2 * (v i * v j) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- The normal equations retain the pivot and the entries outside its column.
The other entries of the column give the normalized line coordinates. -/
private abbrev NormalSlot (d : ℕ) := Option (Ix d × Fin d)

private def normalSlot {d : ℕ} (i : Ix d) : NormalSlot d → Ix d × Ix d
  | none => (i,i)
  | some (r,s) => (r,i.succAbove s)

private def normalEquation {d n : ℕ} (A : Ix d → Ix d → Poly n) (i : Ix d)
    (j : NormalSlot d) : Poly n :=
  let (r,s) := normalSlot i j
  (∑ k, A k i ^ 2) * A r s - A r i * A s i

private theorem eval_normalEquation {d n : ℕ} (A : Ix d → Ix d → Poly n)
    (i : Ix d) (j : NormalSlot d) (z : Point n) :
    eval z (normalEquation A i j) =
      let B : Mat d := fun r s => eval z (A r s)
      (∑ k, B k i ^ 2) * B (normalSlot i j).1 (normalSlot i j).2 -
        B (normalSlot i j).1 i * B (normalSlot i j).2 i := by
  simp [normalEquation]

private theorem normalEquations_iff {d : ℕ} (A : Mat d) (i : Ix d) (hi : A i i ≠ 0) :
    (A.transpose = A ∧ A * A = A ∧ A.trace = 1) ↔
      ∀ j : NormalSlot d,
        (∑ k, A k i ^ 2) * A (normalSlot i j).1 (normalSlot i j).2 =
          A (normalSlot i j).1 i * A (normalSlot i j).2 i := by
  let v : Vec d := fun k => A k i
  have hv : v ≠ 0 := fun he => hi (congrFun he i)
  let S := ∑ k, v k ^ 2
  have hS : S ≠ 0 := (squareSum_pos hv).ne'
  constructor
  · rintro ⟨hs, hm, ht⟩ j
    have hv' : normalizedColumn A i = (A i i)⁻¹ • v := by
      funext k
      change A k i / A i i = (A i i)⁻¹ * A k i
      ring
    have h := (projector_chart A hs hm (projector_rank A hm ht) i hi).2
    rw [hv', lineProjector_scale _ (inv_ne_zero hi)] at h
    have he := congrArg (fun M : Mat d => M (normalSlot i j).1 (normalSlot i j).2) h
    change _ / S = _ at he
    exact mul_comm S _ |>.trans ((div_eq_iff hS).mp he).symm
  · intro h
    have hpivot : S = A i i := by
      have hh := h none
      change S * A i i = A i i * A i i at hh
      exact mul_right_cancel₀ hi hh
    have he : lineProjector v = A := by
      ext r s
      apply (div_eq_iff hS).mpr
      refine Fin.succAboveCases i ?_ (fun l => ?_) s
      · change A r i * A i i = A r i * S
        rw [hpivot]
      · have hh := h (some (r,l))
        exact hh.symm.trans (mul_comm _ _)
    have hm := lineProjector_mem hv
    change (matrixOf (coordinatesOf (lineProjector v))).transpose = _ ∧ _ ∧ _ at hm
    simpa only [matrixOf_coordinatesOf, he] using hm

private def projectorVariables (d : ℕ) (r s : Ix d) : Poly (size d) :=
  X (finProdFinEquiv (r,s))

private theorem normal_equations_local {d : ℕ} (i : Ix d) (y : Point (size d))
    (hy : matrixOf y i i ≠ 0) :
    y ∈ projectorSet d ↔ ∀ j, eval y (normalEquation (projectorVariables d) i j) = 0 := by
  simp only [eval_normalEquation, projectorVariables, eval_X, sub_eq_zero]
  exact normalEquations_iff (matrixOf y) i hy

private def normalVelocity {d : ℕ} (A : Mat d) (i : Ix d) (v : NormalSlot d → ℝ) : Mat d :=
  fun r => i.insertNth ((A r i / A i i) * v none) (fun s => v (some (r,s)))

private theorem normalVelocity_at {d : ℕ} (A : Mat d) (i : Ix d) (hi : A i i ≠ 0)
    (v : NormalSlot d → ℝ) (j : NormalSlot d) :
    normalVelocity A i v (normalSlot i j).1 (normalSlot i j).2 = v j := by
  cases j with
  | none => simp [normalVelocity, normalSlot, hi]
  | some rs => obtain ⟨r,s⟩ := rs; simp [normalVelocity, normalSlot]

private theorem normal_derivative {d : ℕ} (x : projectorSet d) (i : Ix d)
    (hi : matrixOf x.val i i ≠ 0) (v : NormalSlot d → ℝ) (j : NormalSlot d) :
    HasDerivAt (fun t : ℝ =>
      eval (x.val + t • coordinatesOf (normalVelocity (matrixOf x.val) i v))
        (normalEquation (projectorVariables d) i j))
      ((∑ k, matrixOf x.val k i ^ 2) * v j) 0 := by
  let A := matrixOf x.val
  let w := normalVelocity A i v
  let S : ℝ := ∑ k, A k i ^ 2
  let rs := normalSlot i j
  have hzero : S * A rs.1 rs.2 = A rs.1 i * A rs.2 i :=
    (normalEquations_iff A i hi).mp x.property j
  let l (t : ℝ) := 1 + t * (v none / A i i)
  have hcol (t : ℝ) (k : Ix d) : (A + t • w) k i = l t * A k i := by
    change A k i + t * w k i = _
    simp only [w, normalVelocity, Fin.insertNth_apply_same, l]
    ring
  have hslot (t : ℝ) : (A + t • w) rs.1 rs.2 = A rs.1 rs.2 + t * v j := by
    change A rs.1 rs.2 + t * w rs.1 rs.2 = _
    rw [show w rs.1 rs.2 = v j from normalVelocity_at A i hi v j]
  have he (t : ℝ) :
      eval (x.val + t • coordinatesOf w) (normalEquation (projectorVariables d) i j) =
        (l t ^ 2 * S) * (t * v j) := by
    simp only [eval_normalEquation, projectorVariables, eval_X, Pi.add_apply, Pi.smul_apply,
      coordinatesOf, Equiv.symm_apply_apply]
    change (∑ k, ((A + t • w) k i) ^ 2) * (A + t • w) rs.1 rs.2 -
      (A + t • w) rs.1 i * (A + t • w) rs.2 i = _
    simp only [hslot, hcol, mul_pow, ← Finset.mul_sum]
    linear_combination l t ^ 2 * hzero
  have hl : HasDerivAt l (v none / A i i) 0 := by
    have hh := (hasDerivAt_const (x := (0 : ℝ)) (1 : ℝ)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (v none / A i i))
    rw [one_mul, zero_add] at hh
    exact hh
  have hder := ((hl.fun_pow 2).mul_const S).mul ((hasDerivAt_id' (0 : ℝ)).mul_const (v j))
  change HasDerivAt (fun t => eval (x.val + t • coordinatesOf w) _) (S * v j) 0
  simp only [he]
  convert hder using 1
  simp [l]

private theorem projector_regular_at {d : ℕ} (x : projectorSet d) :
    localDimension (evalPoint x) = (d : WithBot ℕ∞) ∧ isNonsingularAt x := by
  obtain ⟨i, hi⟩ := ((chartFormulas.1 d x).2.1)
  let q : Poly (size d) := projectorVariables d i i
  let U : Set (Point (size d)) := {y | matrixOf y i i ≠ 0}
  let p := normalEquation (projectorVariables d) i
  have hU : IsOpen U := (isClosed_eq (continuous_apply (finProdFinEquiv (i,i)))
    continuous_const).isOpen_compl
  have hp (j : NormalSlot d) : q * p j ∈ vanishingIdeal (projectorSet d) := by
    apply JointGeometry.RealAffine.mem_vanishingIdeal.mpr
    intro y hy
    by_cases hyi : matrixOf y i i = 0
    · have hqy : eval y q = 0 := by simpa only [q, projectorVariables, eval_X, matrixOf] using hyi
      rw [map_mul, hqy, zero_mul]
    · exact by simp [normal_equations_local i y hyi |>.mp hy j, p]
  have harc (v : NormalSlot d → ℝ) : ∃ (c : ℝ → Point (size d)) (w : Point (size d)),
      c 0 = x.val ∧ HasDerivAt c w 0 ∧ ∀ j, HasDerivAt (fun t => eval (c t) (p j)) (v j) 0 := by
    let S := ∑ k, (matrixOf x.val k i) ^ 2
    have hs : S ≠ 0 := (squareSum_pos (d := d) (v := fun k => matrixOf x.val k i)
      (fun hh => hi (congrFun hh i))).ne'
    let V := normalVelocity (matrixOf x.val) i (fun j => v j / S)
    refine ⟨fun t => x.val + t • coordinatesOf V, coordinatesOf V, by simp, ?_, ?_⟩
    · have hh := (hasDerivAt_const (x := (0 : ℝ)) x.val).add
        ((hasDerivAt_id' (0 : ℝ)).smul_const (coordinatesOf V))
      rw [one_smul, zero_add] at hh
      exact hh
    · intro j
      simpa [S, mul_div_cancel₀, hs] using normal_derivative x i hi (fun j => v j / S) j
  have H := nonsingular_of_equation_arcs x p q U hi hU
    (by simpa only [q, projectorVariables, eval_X, matrixOf] using hi) (projectorSet_isAlgebraic d) hp
    (fun y hy => normal_equations_local i y hy) harc
  have hcard : size d - Fintype.card (NormalSlot d) = d := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, size]
    have hh : (d + 1) * (d + 1) = (d + 1) * d + d + 1 := by ring
    omega
  simpa only [hcard] using H

private theorem scalar_columns_iff {a b : ℕ} (h : a ≤ b) (x : projectorSet a)
    (y : projectorSet b) (i : Ix a) (j : Ix b)
    (hi : matrixOf x.val i i ≠ 0) (hj : matrixOf y.val j j ≠ 0) :
    padMatrix h (matrixOf x.val) * matrixOf y.val = 0 ↔
      scalar h (fun k => matrixOf x.val k i) (fun k => matrixOf y.val k j) = 0 := by
  let A := matrixOf x.val
  let B := matrixOf y.val
  let v : Vec a := fun k => A k i
  let w : Vec b := fun k => B k j
  have ha : lineProjector v = A := by
    have hc := (chartFormulas.1 a x).2.2 i hi |>.2
    have he : normalizedColumn A i = (A i i)⁻¹ • v := by
      funext k
      change A k i / A i i = (A i i)⁻¹ * A k i
      ring
    change lineProjector (normalizedColumn A i) = A at hc
    rwa [he, lineProjector_scale _ (inv_ne_zero hi)] at hc
  have hb : lineProjector w = B := by
    have hc := (chartFormulas.1 b y).2.2 j hj |>.2
    have he : normalizedColumn B j = (B j j)⁻¹ • w := by
      funext k
      change B k j / B j j = (B j j)⁻¹ * B k j
      ring
    change lineProjector (normalizedColumn B j) = B at hc
    rwa [he, lineProjector_scale _ (inv_ne_zero hj)] at hc
  change padMatrix h A * B = 0 ↔ scalar h v w = 0
  constructor
  · intro he
    have he' := congrArg (fun M : Mat b => M (padIndex h i) j) he
    change (padMatrix h A * B) (padIndex h i) j = 0 at he'
    rw [← ha, ← hb, padded_product] at he'
    have ht : ∃ k, padIndex h k = padIndex h i := ⟨i, rfl⟩
    rw [dite_eq_left ht, choose_padIndex h i ht] at he'
    have hv : v ≠ 0 := fun he => hi (congrFun he i)
    have hw : w ≠ 0 := fun he => hj (congrFun he j)
    exact (mul_eq_zero.mp
      ((div_eq_zero_iff.mp he').resolve_right (mul_ne_zero (squareSum_pos hv).ne' (squareSum_pos hw).ne'))).resolve_left
        (mul_ne_zero hi hj)
  · intro he
    rw [← ha, ← hb]
    ext r s
    rw [padded_product, he, mul_zero, zero_div, Matrix.zero_apply]

private def leftBlock {a b : ℕ} (z : Point (size a + size b)) : Point (size a) :=
  Specs.JointGeometry.LabeledUnion.left z

private def rightBlock {a b : ℕ} (z : Point (size a + size b)) : Point (size b) :=
  Specs.JointGeometry.LabeledUnion.right z

private def incidenceEquation {a b : ℕ} (h : a ≤ b) (i : Ix a) (j : Ix b) :
    Poly (size a + size b) :=
  ∑ k, rename (Fin.castAdd (size b)) (projectorVariables a k i) *
    rename (Fin.natAdd (size a)) (projectorVariables b (padIndex h k) j)

private theorem eval_incidenceEquation {a b : ℕ} (h : a ≤ b) (i : Ix a) (j : Ix b)
    (z : Point (size a + size b)) :
    eval z (incidenceEquation h i j) =
      scalar h (fun k => matrixOf (leftBlock z) k i) (fun k => matrixOf (rightBlock z) k j) := by
  simp only [incidenceEquation, map_sum, map_mul, eval_rename, projectorVariables, eval_X]
  rfl

private abbrev IncidenceSlot (a b : ℕ) := NormalSlot a ⊕ (NormalSlot b ⊕ Unit)

private def incidenceSystem {a b : ℕ} (h : a ≤ b) (i : Ix a) (j : Ix b) :
    IncidenceSlot a b → Poly (size a + size b)
  | Sum.inl k => rename (Fin.castAdd (size b)) (normalEquation (projectorVariables a) i k)
  | Sum.inr (Sum.inl k) => rename (Fin.natAdd (size a)) (normalEquation (projectorVariables b) j k)
  | Sum.inr (Sum.inr _) => incidenceEquation h i j

@[simp] private theorem eval_incidenceSystem_left {a b : ℕ} (h : a ≤ b)
    (i : Ix a) (j : Ix b) (k : NormalSlot a) (z : Point (size a + size b)) :
    eval z (incidenceSystem h i j (Sum.inl k)) =
      eval (leftBlock z) (normalEquation (projectorVariables a) i k) := by
  rw [incidenceSystem, eval_rename]
  rfl

@[simp] private theorem eval_incidenceSystem_right {a b : ℕ} (h : a ≤ b)
    (i : Ix a) (j : Ix b) (k : NormalSlot b) (z : Point (size a + size b)) :
    eval z (incidenceSystem h i j (Sum.inr (Sum.inl k))) =
      eval (rightBlock z) (normalEquation (projectorVariables b) j k) := by
  rw [incidenceSystem, eval_rename]
  rfl

private theorem incidence_equations_local {a b : ℕ} (h : a ≤ b) (i : Ix a) (j : Ix b)
    (z : Point (size a + size b)) (hi : matrixOf (leftBlock z) i i ≠ 0)
    (hj : matrixOf (rightBlock z) j j ≠ 0) :
    z ∈ incidenceSet h ↔ ∀ k, eval z (incidenceSystem h i j k) = 0 := by
  change (_ ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨ha,hb,hc⟩ (k | (k | k))
    · exact (normal_equations_local i (leftBlock z) hi).mp ha k |> fun he =>
        by simpa only [incidenceSystem, eval_rename, leftBlock, rightBlock] using he
    · exact (normal_equations_local j (rightBlock z) hj).mp hb k |> fun he =>
        by simpa only [incidenceSystem, eval_rename, leftBlock, rightBlock] using he
    · simp only [incidenceSystem, eval_incidenceEquation]
      exact (scalar_columns_iff h ⟨leftBlock z, ha⟩ ⟨rightBlock z, hb⟩ i j hi hj).mp hc
  · intro he
    have ha : leftBlock z ∈ projectorSet a := (normal_equations_local i _ hi).mpr
      (fun k => by simpa only [incidenceSystem, eval_rename, leftBlock, rightBlock] using he (Sum.inl k))
    have hb : rightBlock z ∈ projectorSet b := (normal_equations_local j _ hj).mpr
      (fun k => by simpa only [incidenceSystem, eval_rename, leftBlock, rightBlock] using he (Sum.inr (Sum.inl k)))
    refine ⟨ha, hb, (scalar_columns_iff h ⟨leftBlock z, ha⟩ ⟨rightBlock z, hb⟩ i j hi hj).mpr ?_⟩
    simpa only [incidenceSystem, eval_incidenceEquation] using he (Sum.inr (Sum.inr ()))

@[simp] private theorem leftBlock_append {a b : ℕ} (u : Point (size a)) (v : Point (size b)) :
    leftBlock (Fin.append u v) = u := by
  funext k
  exact Fin.append_left _ _ _

@[simp] private theorem rightBlock_append {a b : ℕ} (u : Point (size a)) (v : Point (size b)) :
    rightBlock (Fin.append u v) = v := by
  funext k
  exact Fin.append_right _ _ _

private theorem append_blocks {a b : ℕ} (z : Point (size a + size b)) :
    Fin.append (leftBlock z) (rightBlock z) = z := by
  funext k
  refine Fin.addCases (fun l => ?_) (fun l => ?_) k
  · exact Fin.append_left _ _ _
  · exact Fin.append_right _ _ _

private theorem append_hasDerivAt {a b : ℕ} {f : ℝ → Point (size a)} {g : ℝ → Point (size b)}
    {df dg} (hf : HasDerivAt f df 0) (hg : HasDerivAt g dg 0) :
    HasDerivAt (fun t => Fin.append (f t) (g t)) (Fin.append df dg) 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i
  · simpa only [Fin.append_left] using (hasDerivAt_pi.mp hf) l
  · simpa only [Fin.append_right] using (hasDerivAt_pi.mp hg) l

private theorem scalar_scale {a b : ℕ} (h : a ≤ b) (v : Vec a) (w : Vec b) (c e : ℝ) :
    scalar h (c • v) (e • w) = (c * e) * scalar h v w := by
  simp only [scalar, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem normalVelocity_column {d : ℕ} (A : Mat d) (i : Ix d)
    (v : NormalSlot d → ℝ) (t : ℝ) :
    (fun k => (A + t • normalVelocity A i v) k i) =
      (1 + t * (v none / A i i)) • (fun k => A k i) := by
  funext k
  change A k i + t * normalVelocity A i v k i = (1 + t * (v none / A i i)) * A k i
  simp only [normalVelocity, Fin.insertNth_apply_same]
  ring

/-- Vary the normal equations in the two blocks while retaining both column
directions, so the incidence equation remains zero along the arc. -/
private theorem normal_incidence_arc {a b : ℕ} (h : a ≤ b) (z : incidenceSet h)
    (i : Ix a) (j : Ix b) (hi : matrixOf (leftBlock z.val) i i ≠ 0)
    (hj : matrixOf (rightBlock z.val) j j ≠ 0)
    (v : NormalSlot a → ℝ) (w : NormalSlot b → ℝ) :
    ∃ (c : ℝ → Point (size a + size b)) (dc : Point (size a + size b)),
      c 0 = z.val ∧ HasDerivAt c dc 0 ∧ ∀ k,
        HasDerivAt (fun t => eval (c t) (incidenceSystem h i j k))
          (Sum.elim v (Sum.elim w (fun _ => 0)) k) 0 := by
  let x : projectorSet a := ⟨leftBlock z.val, z.property.1⟩
  let y : projectorSet b := ⟨rightBlock z.val, z.property.2.1⟩
  let A := matrixOf x.val
  let B := matrixOf y.val
  let S := ∑ k, A k i ^ 2
  let T := ∑ k, B k j ^ 2
  have hS : S ≠ 0 := (squareSum_pos (v := fun k => A k i) (fun he => hi (congrFun he i))).ne'
  have hT : T ≠ 0 := (squareSum_pos (v := fun k => B k j) (fun he => hj (congrFun he j))).ne'
  let V (k : NormalSlot a) := v k / S
  let W (k : NormalSlot b) := w k / T
  let f (t : ℝ) := x.val + t • coordinatesOf (normalVelocity A i V)
  let g (t : ℝ) := y.val + t • coordinatesOf (normalVelocity B j W)
  refine ⟨fun t => Fin.append (f t) (g t),
    Fin.append (coordinatesOf (normalVelocity A i V)) (coordinatesOf (normalVelocity B j W)),
    ?_, ?_, ?_⟩
  · simpa only [f, g, zero_smul, add_zero] using append_blocks z.val
  · apply append_hasDerivAt
    · have hh := (hasDerivAt_const (x := (0 : ℝ)) x.val).add
        ((hasDerivAt_id' (0 : ℝ)).smul_const (coordinatesOf (normalVelocity A i V)))
      rw [one_smul, zero_add] at hh
      exact hh
    · have hh := (hasDerivAt_const (x := (0 : ℝ)) y.val).add
        ((hasDerivAt_id' (0 : ℝ)).smul_const (coordinatesOf (normalVelocity B j W)))
      rw [one_smul, zero_add] at hh
      exact hh
  · rintro (k | (k | k))
    · simp only [eval_incidenceSystem_left, leftBlock_append, Sum.elim_inl]
      simpa only [V, ← show S = ∑ k, matrixOf x.val k i ^ 2 from rfl, mul_div_cancel₀ _ hS]
        using normal_derivative x i hi V k
    · simp only [eval_incidenceSystem_right, rightBlock_append, Sum.elim_inr, Sum.elim_inl]
      simpa only [W, ← show T = ∑ k, matrixOf y.val k j ^ 2 from rfl, mul_div_cancel₀ _ hT]
        using normal_derivative y j hj W k
    · have he : scalar h (fun k => A k i) (fun k => B k j) = 0 :=
        (scalar_columns_iff h x y i j hi hj).mp z.property.2.2
      have hm {d : ℕ} (x : projectorSet d) (i : Ix d) (v : NormalSlot d → ℝ) (t : ℝ) :
          matrixOf (x.val + t • coordinatesOf (normalVelocity (matrixOf x.val) i v)) =
            matrixOf x.val + t • normalVelocity (matrixOf x.val) i v := by
        ext r s
        change _ + t * coordinatesOf (normalVelocity (matrixOf x.val) i v) (finProdFinEquiv (r,s)) = _
        simp [coordinatesOf, matrixOf]
      have hh (t : ℝ) : eval (Fin.append (f t) (g t)) (incidenceEquation h i j) = 0 := by
        rw [eval_incidenceEquation, leftBlock_append, rightBlock_append, show f t = _ from rfl,
          show g t = _ from rfl, hm, hm, normalVelocity_column, normalVelocity_column, scalar_scale, he, mul_zero]
      change HasDerivAt (fun t => eval (Fin.append (f t) (g t)) (incidenceEquation h i j)) 0 0
      simp only [hh]
      exact hasDerivAt_const _ _

/-- Vary the second normalized line inside its chart. The matrices stay in
the projector loci, and the scalar-product transversality gives the last row. -/
private theorem transverse_incidence_arc {a b : ℕ} (h : a ≤ b) (z : incidenceSet h)
    (i : Ix a) (j : Ix b) (hi : matrixOf (leftBlock z.val) i i ≠ 0)
    (hj : matrixOf (rightBlock z.val) j j ≠ 0) (m : ℝ) :
    ∃ (c : ℝ → Point (size a + size b)) (dc : Point (size a + size b)),
      c 0 = z.val ∧ HasDerivAt c dc 0 ∧ ∀ k,
        HasDerivAt (fun t => eval (c t) (incidenceSystem h i j k))
          (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => m)) k) 0 := by
  let x : projectorSet a := ⟨leftBlock z.val, z.property.1⟩
  let y : projectorSet b := ⟨rightBlock z.val, z.property.2.1⟩
  let A := matrixOf x.val
  let B := matrixOf y.val
  let v := normalizedColumn A i
  let w := normalizedColumn B j
  have hv : v i = 1 := div_self hi
  have hw : w j = 1 := div_self hj
  have hB : lineProjector w = B := ((chartFormulas.1 b y).2.2 j hj).2
  have hvcol : (fun k => A k i) = A i i • v := by
    funext k
    change A k i = A i i * (A k i / A i i)
    exact (mul_div_cancel₀ _ hi).symm
  have hwcol : (fun k => B k j) = B j j • w := by
    funext k
    change B k j = B j j * (B k j / B j j)
    exact (mul_div_cancel₀ _ hj).symm
  have ho : scalar h v w = 0 := by
    have he : scalar h (fun k => A k i) (fun k => B k j) = 0 :=
      (scalar_columns_iff h x y i j hi hj).mp z.property.2.2
    rw [hvcol, hwcol, scalar_scale] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hi hj)
  obtain ⟨u, hu, hd⟩ := incidenceTransverse a b h i j v w hv hw ho
  let N := ∑ k, w k ^ 2
  have hN : N ≠ 0 := (squareSum_pos (v := w) (fun he => by simpa [hw] using congrFun he j)).ne'
  let l := m / (A i i / N)
  let W (t : ℝ) := w + (t * l) • u
  let Y (t : ℝ) := coordinatesOf (lineProjector (W t))
  have hW (t : ℝ) : W t j = 1 := by simp [W, hw, hu]
  have hWne (t : ℝ) : W t ≠ 0 := fun he => by simpa [hW] using congrFun he j
  have hW0 : W 0 = w := by simp [W]
  have hy0 : Y 0 = y.val := by simp only [Y, hW0, hB, B, coordinatesOf_matrixOf]
  let R (t : ℝ) := A i i / (∑ k, (W t k) ^ 2)
  have hR0 : R 0 = A i i / N := by simp [R, N, hW0]
  have hD0 : (∑ k, (W 0 k) ^ 2) ≠ 0 := (squareSum_pos (hWne 0)).ne'
  have dW : ∀ k, DifferentiableAt ℝ (fun t => W t k) 0 := by
    intro k
    change DifferentiableAt ℝ (fun t => w k + (t * l) * u k) 0
    fun_prop
  have dD : DifferentiableAt ℝ (fun t => ∑ k, (W t k)^2) 0 :=
    DifferentiableAt.fun_sum (fun k _ => (dW k).pow 2)
  have dR : DifferentiableAt ℝ R 0 := (differentiableAt_const _).div dD hD0
  have dY : DifferentiableAt ℝ Y 0 := by
    apply differentiableAt_pi.mpr
    intro k
    change DifferentiableAt ℝ (fun t =>
      W t (finProdFinEquiv.symm k).1 * W t (finProdFinEquiv.symm k).2 /
        (∑ s, (W t s)^2)) 0
    exact ((dW _).mul (dW _)).div dD hD0
  refine ⟨fun t => Fin.append x.val (Y t), _, ?_, append_hasDerivAt (hasDerivAt_const _ _) dY.hasDerivAt, ?_⟩
  · change Fin.append x.val (Y 0) = z.val
    rw [hy0]
    exact append_blocks z.val
  · rintro (k | (k | k))
    · have he (t : ℝ) :
          eval (Fin.append x.val (Y t)) (incidenceSystem h i j (Sum.inl k)) = 0 := by
        rw [eval_incidenceSystem_left, leftBlock_append]
        exact (normal_equations_local i _ hi).mp x.property k
      simp only [he, Sum.elim_inl]
      exact hasDerivAt_const _ _
    · have he (t : ℝ) :
          eval (Fin.append x.val (Y t)) (incidenceSystem h i j (Sum.inr (Sum.inl k))) = 0 := by
        rw [eval_incidenceSystem_right, rightBlock_append]
        apply (normal_equations_local j _ _).mp (lineProjector_mem (hWne t)) k
        simpa only [Y, matrixOf_coordinatesOf] using ((chartFormulas.2.2 b j (W t) (hW t)).1)
      simp only [he, Sum.elim_inr, Sum.elim_inl]
      exact hasDerivAt_const _ _
    · have he (t : ℝ) :
          eval (Fin.append x.val (Y t)) (incidenceEquation h i j) = R t * scalar h v (W t) := by
        rw [eval_incidenceEquation, leftBlock_append, rightBlock_append]
        change scalar h (fun k => A k i) (fun k => matrixOf (Y t) k j) = _
        rw [hvcol]
        have hcol : (fun k => matrixOf (Y t) k j) = (∑ k, (W t k)^2)⁻¹ • W t := by
          simp only [Y, matrixOf_coordinatesOf]
          funext k
          change W t k * W t j / _ = _ * W t k
          rw [hW, mul_one, div_eq_mul_inv, mul_comm]
        rw [hcol, scalar_scale]
        rfl
      change HasDerivAt (fun t => eval (Fin.append x.val (Y t)) (incidenceEquation h i j)) m 0
      simp only [he]
      have hd' : HasDerivAt (fun t => scalar h v (W t)) l 0 := by
        have hs : HasDerivAt (fun t : ℝ => t * l) l 0 := by
          simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const l
        have hh := hd.comp_of_eq 0 hs (by simp)
        simpa only [W, Function.comp_def, zero_mul, one_mul] using hh
      have hh := dR.hasDerivAt.mul hd'
      have hvw : scalar h v (W 0) = 0 := hW0 ▸ ho
      have he' : R 0 * l = m := by
        rw [hR0]
        exact mul_div_cancel₀ _ (div_ne_zero hi hN)
      simp only [hvw, mul_zero, zero_add, he'] at hh
      exact hh

open private eval_hasFDerivAt from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts

private theorem add_equation_arcs {n : ℕ} {α : Type} (p : α → Poly n)
    {z : Point n} {f g : ℝ → Point n} {f' g' : Point n} {v w : α → ℝ}
    (hf0 : f 0 = z) (hg0 : g 0 = z) (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0)
    (hv : ∀ j, HasDerivAt (fun t => eval (f t) (p j)) (v j) 0)
    (hw : ∀ j, HasDerivAt (fun t => eval (g t) (p j)) (w j) 0) :
    ∃ (c : ℝ → Point n) (dc : Point n), c 0 = z ∧ HasDerivAt c dc 0 ∧
      ∀ j, HasDerivAt (fun t => eval (c t) (p j)) (v j + w j) 0 := by
  let c (t : ℝ) := f t + g t - z
  have hc0 : c 0 = z := by simp [c, hf0, hg0]
  have hc : HasDerivAt c (f' + g') 0 := by
    have hh := (hf.add hg).sub (hasDerivAt_const 0 z)
    rw [sub_zero] at hh
    exact hh
  refine ⟨c, f' + g', hc0, hc, fun j => ?_⟩
  let H := eval_hasFDerivAt (p j) z
  have he := H.comp_hasDerivAt_of_eq 0 hc hc0.symm
  rw [map_add, (H.comp_hasDerivAt_of_eq 0 hf hf0.symm).unique (hv j),
    (H.comp_hasDerivAt_of_eq 0 hg hg0.symm).unique (hw j)] at he
  exact he

private theorem incidence_regular_at {a b : ℕ} (h : a ≤ b) (z : incidenceSet h) :
    localDimension (evalPoint z) = ((a + b - 1 : ℕ) : WithBot ℕ∞) ∧ isNonsingularAt z := by
  let x : projectorSet a := ⟨leftBlock z.val, z.property.1⟩
  let y : projectorSet b := ⟨rightBlock z.val, z.property.2.1⟩
  obtain ⟨i, hi⟩ := (chartFormulas.1 a x).2.1
  obtain ⟨j, hj⟩ := (chartFormulas.1 b y).2.1
  let L := rename (Fin.castAdd (size b)) (projectorVariables a i i)
  let R := rename (Fin.natAdd (size a)) (projectorVariables b j j)
  let q := L * R
  let U : Set (Point (size a + size b)) :=
    {z | matrixOf (leftBlock z) i i ≠ 0 ∧ matrixOf (rightBlock z) j j ≠ 0}
  have hL (w : Point (size a + size b)) : eval w L = matrixOf (leftBlock w) i i := by
    simp only [L, eval_rename, projectorVariables, eval_X]
    rfl
  have hR (w : Point (size a + size b)) : eval w R = matrixOf (rightBlock w) j j := by
    simp only [R, eval_rename, projectorVariables, eval_X]
    rfl
  have hq (w : Point (size a + size b)) : eval w q ≠ 0 ↔ w ∈ U := by
    rw [map_mul, mul_ne_zero_iff, hL, hR]
    rfl
  have hU : IsOpen U := by
    have he : U = {w | eval w q ≠ 0} := Set.ext fun w => (hq w).symm
    rw [he]
    exact (isClosed_eq (MvPolynomial.continuous_eval q) continuous_const).isOpen_compl
  let p := incidenceSystem h i j
  have hp (k : IncidenceSlot a b) : q * p k ∈ vanishingIdeal (incidenceSet h) := by
    apply JointGeometry.RealAffine.mem_vanishingIdeal.mpr
    intro w hw
    by_cases hh : w ∈ U
    · rw [map_mul, (incidence_equations_local h i j w hh.1 hh.2).mp hw k, mul_zero]
    · rw [map_mul, not_ne_iff.mp ((hq w).not.mpr hh), zero_mul]
  have harc (v : IncidenceSlot a b → ℝ) :
      ∃ (c : ℝ → Point (size a + size b)) (w : Point (size a + size b)),
        c 0 = z.val ∧ HasDerivAt c w 0 ∧ ∀ k, HasDerivAt (fun t => eval (c t) (p k)) (v k) 0 := by
    obtain ⟨f, f', hf0, hf, hdf⟩ := normal_incidence_arc h z i j hi hj
      (fun k => v (Sum.inl k)) (fun k => v (Sum.inr (Sum.inl k)))
    obtain ⟨g, g', hg0, hg, hdg⟩ := transverse_incidence_arc h z i j hi hj (v (Sum.inr (Sum.inr ())))
    obtain ⟨c, dc, hc0, hc, hdc⟩ := add_equation_arcs p hf0 hg0 hf hg hdf hdg
    refine ⟨c, dc, hc0, hc, ?_⟩
    rintro (k | (k | k))
    · simpa only [Sum.elim_inl, add_zero] using hdc (Sum.inl k)
    · simpa only [Sum.elim_inl, Sum.elim_inr, add_zero] using hdc (Sum.inr (Sum.inl k))
    · cases k
      simpa only [Sum.elim_inr, zero_add] using hdc (Sum.inr (Sum.inr ()))
  have H := nonsingular_of_equation_arcs z p q U ⟨hi, hj⟩ hU ((hq z.val).mpr ⟨hi,hj⟩)
    (incidenceSet_isAlgebraic h) hp (fun w hw => incidence_equations_local h i j w hw.1 hw.2) harc
  have hcard : size a + size b - Fintype.card (IncidenceSlot a b) = a + b - 1 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_unit, size]
    have ha : (a + 1) * (a + 1) = (a + 1) * a + a + 1 := by ring
    have hb : (b + 1) * (b + 1) = (b + 1) * b + b + 1 := by ring
    omega
  simpa only [hcard] using H

theorem algebraicModels : AlgebraicModels := by
  refine ⟨fun d => ⟨projectorSet_isCompact d, projectorSet_isAlgebraic d, ?_, ?_⟩,
    fun a b _ h => ⟨incidenceSet_isCompact h, incidenceSet_isAlgebraic h, ?_, ?_⟩⟩
  · exact fun x => (projector_regular_at x).2
  · exact fun x => (projector_regular_at x).1
  · exact fun x => (incidence_regular_at h x).2
  · exact fun x => (incidence_regular_at h x).1

open _root_.SmoothManifolds.ProjectiveData
open _root_.SmoothManifolds.Projective (ratios_fiber ratios_projection locus_cover
  projection_mem_locus inverse_ratios continuous_inverse normalized_coordinate sqrt_normalizer_pos)
open _root_.SmoothManifolds.SphereTorusData (Sphere squareSum)

private theorem sphere_nonzero {d : ℕ} (v : Sphere d) : v.val ≠ 0 := by
  intro he
  have hp := v.property
  simp [squareSum, he] at hp

private def projectOnSphere {d : ℕ} (v : Sphere d) : projectorSet d :=
  ⟨coordinatesOf (lineProjector v.val), lineProjector_mem (sphere_nonzero v)⟩

private theorem projectOnSphere_antipode {d : ℕ} (v : Sphere d) :
    projectOnSphere (antipode v) = projectOnSphere v := by
  apply Subtype.ext
  change coordinatesOf (lineProjector (-v.val)) = coordinatesOf (lineProjector v.val)
  rw [← neg_one_smul ℝ v.val, lineProjector_scale _ (by norm_num)]

private def projectOnLines {d : ℕ} : RealProjectiveSpace d → projectorSet d :=
  Quotient.lift projectOnSphere (by
    rintro x y (h | h)
    · rw [h]
    · rw [h, projectOnSphere_antipode])

@[simp] private theorem projectOnLines_projection {d : ℕ} (v : Sphere d) :
    projectOnLines (projectiveProjection v) = projectOnSphere v := rfl

private theorem projectOnSphere_entry {d : ℕ} (v : Sphere d) (i j : Ix d) :
    matrixOf (projectOnSphere v).val i j = v.val i * v.val j := by
  have hv : (∑ k, v.val k ^ 2) = 1 := v.property
  simp [projectOnSphere, Specs.JointGeometry.ProjectorModels.lineProjector, hv]

private theorem projectOnLines_ratios {d : ℕ} (p : RealProjectiveSpace d) (i : Ix d)
    (hp : p ∈ projectiveLocus i) :
    projectiveRatios i p = fun k =>
      normalizedColumn (matrixOf (projectOnLines p).val) i (i.succAbove k) := by
  induction p using Quotient.inductionOn with | _ v =>
  change projectiveProjection v ∈ projectiveLocus i at hp
  have hvi := (projection_mem_locus i v).mp hp
  funext k
  change v.val (i.succAbove k) / v.val i =
    matrixOf (projectOnSphere v).val (i.succAbove k) i / matrixOf (projectOnSphere v).val i i
  rw [projectOnSphere_entry, projectOnSphere_entry]
  field_simp

private theorem projectOnLines_locus {d : ℕ} (p : RealProjectiveSpace d) (i : Ix d) :
    p ∈ projectiveLocus i ↔ matrixOf (projectOnLines p).val i i ≠ 0 := by
  induction p using Quotient.inductionOn with | _ v =>
  change projectiveProjection v ∈ projectiveLocus i ↔ matrixOf (projectOnSphere v).val i i ≠ 0
  rw [projection_mem_locus, projectOnSphere_entry, mul_ne_zero_iff]
  exact ⟨fun h => ⟨h,h⟩, And.left⟩

private theorem projectOnLines_inverse {d : ℕ} (i : Ix d) (u : Fin d → ℝ) :
    (projectOnLines (projectiveInverse i u)).val = coordinatesOf (lineProjector (insertOne i u)) := by
  change coordinatesOf (lineProjector (normalizedRepresentative i u).val) = _
  have he : (normalizedRepresentative i u).val =
      (Real.sqrt (1 + squareSum u))⁻¹ • insertOne i u := by
    funext k
    change insertOne i u k / Real.sqrt (1 + squareSum u) =
      (Real.sqrt (1 + squareSum u))⁻¹ * insertOne i u k
    ring
  rw [he, lineProjector_scale _ (inv_ne_zero (sqrt_normalizer_pos u).ne')]

private theorem projectOnLines_bijective (d : ℕ) :
    Function.Bijective (@projectOnLines d) := by
  constructor
  · intro p q h
    obtain ⟨i,hp⟩ := locus_cover p
    have hq : q ∈ projectiveLocus i :=
      (projectOnLines_locus q i).mpr (h ▸ (projectOnLines_locus p i).mp hp)
    have hr : projectiveRatios i p = projectiveRatios i q := by
      rw [projectOnLines_ratios p i hp, projectOnLines_ratios q i hq, h]
    rw [← inverse_ratios i p hp, ← inverse_ratios i q hq, hr]
  · intro A
    obtain ⟨i, hi⟩ := (chartFormulas.1 d A).2.1
    obtain ⟨hvi, hv⟩ := (chartFormulas.1 d A).2.2 i hi
    let v := normalizedColumn (matrixOf A.val) i
    let u (k : Fin d) := v (i.succAbove k)
    have he : insertOne i u = v := by
      funext k
      refine Fin.succAboveCases i ?_ (fun l => ?_) k
      · simp [insertOne, show v i = 1 from hvi]
      · simp [insertOne, u]
    refine ⟨projectiveInverse i u, Subtype.ext ?_⟩
    rw [projectOnLines_inverse, he, show lineProjector v = _ from hv, coordinatesOf_matrixOf]

private noncomputable def projectorHomeomorph (d : ℕ) :
    RealProjectiveSpace d ≃ₜ projectorSet d := by
  let e := Equiv.ofBijective projectOnLines (projectOnLines_bijective d)
  have hc : Continuous e := by
    change Continuous (@projectOnLines d)
    unfold projectOnLines
    apply Continuous.quotient_lift
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro k
    have he (v : Sphere d) :
        (projectOnSphere v).val k =
          matrixOf (projectOnSphere v).val (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
      change _ = (projectOnSphere v).val (finProdFinEquiv (finProdFinEquiv.symm k))
      rw [Equiv.apply_symm_apply]
    simp only [Function.comp_apply, he, projectOnSphere_entry]
    exact ((continuous_apply _).comp continuous_subtype_val).mul
      ((continuous_apply _).comp continuous_subtype_val)
  refine ⟨e, hc, continuous_iff_continuousAt.mpr fun A => ?_⟩
  obtain ⟨i, hi⟩ := (chartFormulas.1 d A).2.1
  let V : Set (projectorSet d) := {B | matrixOf B.val i i ≠ 0}
  have hV : IsOpen V :=
    (isClosed_eq ((continuous_apply (finProdFinEquiv (i,i))).comp continuous_subtype_val)
      continuous_const).isOpen_compl
  let u (B : projectorSet d) (k : Fin d) :=
    normalizedColumn (matrixOf B.val) i (i.succAbove k)
  have hu : ContinuousAt u A := by
    apply continuousAt_pi.mpr
    intro k
    change ContinuousAt (fun B : projectorSet d =>
      B.val (finProdFinEquiv (i.succAbove k,i)) / B.val (finProdFinEquiv (i,i))) A
    exact (((continuous_apply _).comp continuous_subtype_val).continuousAt).div
      (((continuous_apply _).comp continuous_subtype_val).continuousAt) hi
  refine ((continuous_inverse i).continuousAt.comp hu).congr ?_
  filter_upwards [hV.mem_nhds hi] with B hB
  have hl : e.symm B ∈ projectiveLocus i := (projectOnLines_locus (e.symm B) i).mpr
    (by change matrixOf (e (e.symm B)).val i i ≠ 0; rwa [e.apply_symm_apply])
  have hr := projectOnLines_ratios (e.symm B) i hl
  change projectiveRatios i (e.symm B) = _ at hr
  have he : projectOnLines (e.symm B) = B := e.apply_symm_apply B
  rw [he] at hr
  change projectiveInverse i (u B) = e.symm B
  rw [← show projectiveRatios i (e.symm B) = u B from hr, inverse_ratios i _ hl]

private def modelHomeomorph {n : ℕ} (X : Set (Point n)) :
    X ≃ₜ Specs.JointGeometry.LabeledUnion.euclidean X :=
  (coordinates n).symm.toHomeomorph.subtype fun x => by
    change x ∈ X ↔ coordinates n ((coordinates n).symm x) ∈ X
    rw [ContinuousLinearEquiv.apply_symm_apply]

theorem projective_homeomorph (d : ℕ) :
    ∃ e : RealProjectiveSpace d ≃ₜ Specs.JointGeometry.LabeledUnion.euclidean (projectorSet d),
      ∀ v : Sphere d, coordinates _ (e (projectiveProjection v)).val =
        coordinatesOf (lineProjector v.val) := by
  refine ⟨(projectorHomeomorph d).trans (modelHomeomorph (projectorSet d)), fun v => ?_⟩
  exact (coordinates _).apply_symm_apply _

private theorem padded_product_eq_zero {a b : ℕ} (h : a ≤ b) (v : Vec a) (w : Vec b)
    (hv : v ≠ 0) (hw : w ≠ 0) :
    padMatrix h (lineProjector v) * lineProjector w = 0 ↔ scalar h v w = 0 := by
  constructor
  · intro he
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by by_contra! hh; exact hv (funext hh)
    obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by by_contra! hh; exact hw (funext hh)
    have he' := congrArg (fun M : Mat b => M (padIndex h i) j) he
    change (padMatrix h (lineProjector v) * lineProjector w) (padIndex h i) j = 0 at he'
    rw [padded_product] at he'
    have ht : ∃ k, padIndex h k = padIndex h i := ⟨i, rfl⟩
    rw [dite_eq_left ht, choose_padIndex h i ht] at he'
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp he').resolve_right
      (mul_ne_zero (squareSum_pos hv).ne' (squareSum_pos hw).ne'))).resolve_left (mul_ne_zero hi hj)
  · intro he
    ext r s
    rw [padded_product, he, mul_zero, zero_div, Matrix.zero_apply]

private def projectorProductHomeomorph (a b : ℕ) :
    RealProjectiveSpace a × RealProjectiveSpace b ≃ₜ
      Specs.JointGeometry.LabeledUnion.product (projectorSet a) (projectorSet b) :=
  ((projectorHomeomorph a).prodCongr (projectorHomeomorph b)).trans
    (((Homeomorph.Set.prod (projectorSet a) (projectorSet b)).symm).trans
      ((Fin.appendHomeomorph (X := ℝ) (size a) (size b)).subtype (fun x => by
        change (x.1 ∈ projectorSet a ∧ x.2 ∈ projectorSet b) ↔
          leftBlock (Fin.append x.1 x.2) ∈ projectorSet a ∧
            rightBlock (Fin.append x.1 x.2) ∈ projectorSet b
        rw [leftBlock_append, rightBlock_append])))

private theorem projectorProduct_apply {a b : ℕ} (p : RealProjectiveSpace a × RealProjectiveSpace b) :
    (projectorProductHomeomorph a b p).val =
      Fin.append (projectOnLines p.1).val (projectOnLines p.2).val := rfl

private theorem projectorProduct_mem_iff {a b : ℕ} (h : a ≤ b)
    (p : RealProjectiveSpace a × RealProjectiveSpace b) :
    p ∈ orthogonalLines h ↔ (projectorProductHomeomorph a b p).val ∈ incidenceSet h := by
  rw [projectorProduct_apply]
  constructor
  · rintro ⟨v,w,hv,hw,ho⟩
    rw [← hv, ← hw, projectOnLines_projection, projectOnLines_projection]
    let z := Fin.append (projectOnSphere v).val (projectOnSphere w).val
    change leftBlock z ∈ projectorSet a ∧ rightBlock z ∈ projectorSet b ∧
      padMatrix h (matrixOf (leftBlock z)) * matrixOf (rightBlock z) = 0
    dsimp only [z]
    rw [leftBlock_append, rightBlock_append]
    refine ⟨(projectOnSphere v).property, (projectOnSphere w).property, ?_⟩
    simp only [projectOnSphere, matrixOf_coordinatesOf]
    exact (padded_product_eq_zero h _ _ (sphere_nonzero v) (sphere_nonzero w)).mpr ho
  · rintro hz
    obtain ⟨v, hv⟩ := (Quotient.mk_surjective (s := antipodalSetoid a)) p.1
    obtain ⟨w, hw⟩ := (Quotient.mk_surjective (s := antipodalSetoid b)) p.2
    change projectiveProjection v = p.1 at hv
    change projectiveProjection w = p.2 at hw
    refine ⟨v,w,hv,hw,?_⟩
    have hz' := hz.2.2
    let z := Fin.append (projectOnLines p.1).val (projectOnLines p.2).val
    change padMatrix h (matrixOf (leftBlock z)) * matrixOf (rightBlock z) = 0 at hz'
    dsimp only [z] at hz'
    rw [leftBlock_append, rightBlock_append, ← hv, ← hw,
      projectOnLines_projection, projectOnLines_projection] at hz'
    simp only [projectOnSphere, matrixOf_coordinatesOf] at hz'
    exact (padded_product_eq_zero h _ _ (sphere_nonzero v) (sphere_nonzero w)).mp hz'

private def incidenceHomeomorph {a b : ℕ} (h : a ≤ b) :
    orthogonalLines h ≃ₜ incidenceSet h := by
  let E := projectorProductHomeomorph a b
  let e := E.subtype (p := fun p => p ∈ orthogonalLines h)
    (q := fun z => z.val ∈ incidenceSet h) (projectorProduct_mem_iff h)
  let e' : {z : Specs.JointGeometry.LabeledUnion.product (projectorSet a) (projectorSet b) //
      z.val ∈ incidenceSet h} ≃ₜ incidenceSet h :=
    { toEquiv :=
      { toFun := fun z => ⟨z.val.val, z.property⟩
        invFun := fun z => ⟨⟨z.val, z.property.1, z.property.2.1⟩, z.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk (fun z : incidenceSet h =>
        And.intro z.property.1 z.property.2.1)).subtype_mk _ }
  exact e.trans e'

private theorem incidenceHomeomorph_apply {a b : ℕ} (h : a ≤ b) (p : orthogonalLines h) :
    (incidenceHomeomorph h p).val =
      Fin.append (projectOnLines p.val.1).val (projectOnLines p.val.2).val := rfl

open JointGeometry.Smooth (Manifold IsSmoothEmbedding)
open JointGeometry.Nash (AnalyticGraphChart IsEmbeddedAnalyticManifoldOfDim)
open _root_.SmoothManifolds.ModelData (ModelChart)
open _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.MapData
open _root_.SmoothManifolds.ProductData
open _root_.SmoothManifolds
  (manifoldContDiffAt_iff_oneChart exists_euclidean_productCoordinates exists_product_smoothManifold
    productAtlas_isContDiffAtlas subset_maximalExtension transportAtlas_isContDiffAtlas
    productChart_source productChart_val)
open _root_.SmoothManifolds.Projective (projectiveChart projectiveChart_spec projectiveManifold
  projectiveAtlas_isContDiffAtlas)
open private graphManifold graphManifold_hasGraph paramExtension paramExtension_at
  paramExtension_eventually extension_of_analyticAt from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ChartSmooth

private theorem model_embedded {n d : ℕ} {X : Set (Point n)} (hX : isAlgebraic X)
    (hreg : ∀ x : X, localDimension (evalPoint x) = (d : WithBot ℕ∞) ∧ isNonsingularAt x) :
    IsEmbeddedAnalyticManifoldOfDim (Specs.JointGeometry.LabeledUnion.euclidean X) d := by
  intro z
  let x : X := ⟨coordinates n z.val, z.property⟩
  obtain ⟨d', k, hdim, c, hc⟩ := JointGeometry.RealAffine.regularGraphChart x hX (hreg x).2
  have he : (d' : WithBot ℕ∞) = (d : WithBot ℕ∞) := hdim.symm.trans (hreg x).1
  have hd : d' = d := by exact_mod_cast he
  subst d'
  refine ⟨k, c, ?_⟩
  simpa [x] using hc

private def lineRatios {d : ℕ} (i : Ix d) (z : Point (size d)) : Point d :=
  fun k => normalizedColumn (matrixOf z) i (i.succAbove k)

private def lineParam {d : ℕ} (i : Ix d) (u : Point d) : Point (size d) :=
  coordinatesOf (lineProjector (insertOne i u))

private theorem lineRatios_analytic {d : ℕ} (i : Ix d) (z : Point (size d))
    (hz : matrixOf z i i ≠ 0) : AnalyticAt ℝ (lineRatios i) z := by
  apply analyticAt_pi_iff.mpr
  intro k
  exact ((ContinuousLinearMap.proj _ : Point (size d) →L[ℝ] ℝ).analyticAt z).div
    ((ContinuousLinearMap.proj _ : Point (size d) →L[ℝ] ℝ).analyticAt z) hz

private theorem lineParam_analytic {d : ℕ} (i : Ix d) (u : Point d) :
    AnalyticAt ℝ (lineParam i) u := by
  have ha (k : Ix d) : AnalyticAt ℝ (fun y : Point d => insertOne i y k) u := by
    refine Fin.succAboveCases i ?_ (fun l => ?_) k
    · simpa only [insertOne, Fin.insertNth_apply_same] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : Point d => (1 : ℝ)) u)
    · simp only [insertOne, Fin.insertNth_apply_succAbove]
      exact (ContinuousLinearMap.proj l : Point d →L[ℝ] ℝ).analyticAt u
  have hb : insertOne i u ≠ 0 := fun hh => by simpa [insertOne] using congrFun hh i
  have hc : AnalyticAt ℝ (fun y : Point d => ∑ k, (insertOne i y k)^2) u :=
    Finset.analyticAt_fun_sum Finset.univ fun k _ => (ha k).pow 2
  apply analyticAt_pi_iff.mpr
  intro k
  exact ((ha _).mul (ha _)).div hc (squareSum_pos hb).ne'

private def projectorModelHomeomorph (d : ℕ) :
    RealProjectiveSpace d ≃ₜ Specs.JointGeometry.LabeledUnion.euclidean (projectorSet d) :=
  (projectorHomeomorph d).trans (modelHomeomorph (projectorSet d))

private theorem projectorModel_apply (d : ℕ) (p : RealProjectiveSpace d) :
    coordinates _ (projectorModelHomeomorph d p).val = (projectOnLines p).val :=
  (coordinates _).apply_symm_apply _

private theorem projectiveChart_mem {d : ℕ} (i : Ix d) :
    projectiveChart i ∈ (projectiveManifold d).smoothStructure.val :=
  subset_maximalExtension (projectiveAtlas_isContDiffAtlas d) ⟨i, projectiveChart_spec i⟩

private theorem projectiveChart_apply {d : ℕ} (i : Ix d) (p : RealProjectiveSpace d)
    (hp : p ∈ (projectiveChart i).source) :
    (projectiveChart i p).val = projectiveRatios i p :=
  (projectiveChart_spec i).2.2.1 p hp

theorem projective_smooth_model (d : ℕ) :
    ∃ (P : Manifold d .euclidean (RealProjectiveSpace d))
      (S : Manifold d .euclidean (Specs.JointGeometry.LabeledUnion.euclidean (projectorSet d))),
      P.smoothStructure.val = maximalExtension ⊤ (projectiveAtlas d) ∧
      Specs.JointGeometry.ChartSmooth.IsGraphSmooth S ∧
      ∃ e : JointGeometry.Smooth.Diffeomorph P S, ∀ v : Sphere d,
        coordinates _ (e.toEquiv (projectiveProjection v)).val = coordinatesOf (lineProjector v.val) := by
  let P := projectiveManifold d
  have hM := model_embedded (projectorSet_isAlgebraic d) projector_regular_at
  let S := graphManifold hM
  let F := projectorModelHomeomorph d
  have hS : Specs.JointGeometry.ChartSmooth.IsGraphSmooth S := graphManifold_hasGraph hM
  have hcharts (p : RealProjectiveSpace d) :
      ∃ (i : Ix d) (k : ℕ) (c : AnalyticGraphChart _ d k) (b : ModelChart d .euclidean _),
        b ∈ S.smoothStructure.val ∧ Specs.JointGeometry.ChartSmooth.Represents c b ∧
        p ∈ (projectiveChart i).source ∧ F p ∈ b.source := by
    obtain ⟨i, hi⟩ := locus_cover p
    obtain ⟨k, c, hc⟩ := hM (F p)
    obtain ⟨b, hb, hcb⟩ := hS c ⟨_, c.fst_mem_base hc⟩
    exact ⟨i, k, c, b, hb, hcb, (projectiveChart_spec i).1.symm ▸ hi, hcb.1.symm ▸ hc⟩
  have hf : IsSmoothMap P S F := by
    intro p
    obtain ⟨i,k,c,b,hb,hcb,hp,hq⟩ := hcharts p
    let e := projectiveChart i
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ P.smoothStructure.property.1
      S.smoothStructure.property.1 F p).mpr
    refine ⟨F.continuous.continuousAt, e, projectiveChart_mem i, b, hb, hp, hq, ?_⟩
    let L := (coordinates d).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (Euclidean d) (Euclidean k) |>.comp c.split.toContinuousLinearMap)
    let K := L.comp (coordinates (size d)).symm.toContinuousLinearMap
    apply extension_of_analyticAt (x := p) (i := fun y => (e y).val)
      ((K.analyticAt _).comp (lineParam_analytic i (e p).val))
    filter_upwards [e.open_source.mem_nhds hp,
      F.continuous.continuousAt.preimage_mem_nhds (b.open_source.mem_nhds hq)] with y hy hby
    have hyi : y ∈ projectiveLocus i := (projectiveChart_spec i).1 ▸ hy
    have he : lineParam i (e y).val = coordinates _ (F y).val := by
      rw [projectorModel_apply, projectiveChart_apply i y hy]
      exact (projectOnLines_inverse i _).symm.trans
        (congrArg (fun z => (projectOnLines z).val) (inverse_ratios i y hyi))
    change L ((coordinates (size d)).symm (lineParam i (e y).val)) = (b (F y)).val
    rw [he, ContinuousLinearEquiv.symm_apply_apply, hcb.2.2.1 _ hby]
    rfl
  have hg : IsSmoothMap S P F.symm := by
    intro z
    let p := F.symm z
    obtain ⟨i,k,c,b,hb,hcb,hp,hq⟩ := hcharts p
    have hz : z ∈ b.source := by simpa [p] using hq
    let e := projectiveChart i
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
      P.smoothStructure.property.1 F.symm z).mpr
    refine ⟨F.symm.continuous.continuousAt, b, hb, e, projectiveChart_mem i, hz, hp, ?_⟩
    have h0 : paramExtension c (b z).val = z.val :=
      (paramExtension_eventually c b hcb hz).eq_of_nhds
    have hz' : matrixOf (coordinates _ z.val) i i ≠ 0 := by
      have hi : p ∈ projectiveLocus i := (projectiveChart_spec i).1 ▸ hp
      have hh := (projectOnLines_locus p i).mp hi
      rwa [← projectorModel_apply, show F p = z from F.apply_symm_apply z] at hh
    let G (u : Point d) := coordinates (size d) (paramExtension c u)
    have hG : AnalyticAt ℝ G (b z).val :=
      ((coordinates _).toContinuousLinearMap.analyticAt _).comp (paramExtension_at c b hcb hz)
    have hR : AnalyticAt ℝ (lineRatios i) (G (b z).val) := by
      apply lineRatios_analytic
      change matrixOf (coordinates _ (paramExtension c (b z).val)) i i ≠ 0
      rwa [h0]
    apply extension_of_analyticAt (x := z) (i := fun y => (b y).val) (hR.comp (f := G) hG)
    filter_upwards [paramExtension_eventually c b hcb hz,
      F.symm.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hp)] with y hy hey
    have hey' : F.symm y ∈ projectiveLocus i := (projectiveChart_spec i).1 ▸ hey
    change lineRatios i (coordinates _ (paramExtension c (b y).val)) = (projectiveChart i (F.symm y)).val
    rw [hy, projectiveChart_apply i _ hey, projectOnLines_ratios _ _ hey']
    rw [← projectorModel_apply, show F (F.symm y) = y from F.apply_symm_apply y]
    rfl
  exact ⟨P,S,rfl,hS,⟨F.toEquiv,hf,hg⟩, fun v => projectorModel_apply d (projectiveProjection v)⟩

open _root_.SmoothManifolds.RelativeManifoldApproximation (transportedManifold transportedManifold_maps)
open _root_.SmoothManifolds.SliceStructures (immersion_of_coordinate_retraction)

private def incidenceModelHomeomorph {a b : ℕ} (h : a ≤ b) :
    orthogonalLines h ≃ₜ Specs.JointGeometry.LabeledUnion.euclidean (incidenceSet h) :=
  (incidenceHomeomorph h).trans (modelHomeomorph (incidenceSet h))

private theorem incidenceModel_apply {a b : ℕ} (h : a ≤ b) (p : orthogonalLines h) :
    coordinates _ (incidenceModelHomeomorph h p).val =
      Fin.append (projectOnLines p.val.1).val (projectOnLines p.val.2).val :=
  (coordinates _).apply_symm_apply _

private theorem analyticAt_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n m : ℕ} {x : E} {f : E → Point n} {g : E → Point m}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    AnalyticAt ℝ (fun y => Fin.append (f y) (g y)) x := by
  apply analyticAt_pi_iff.mpr
  intro k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hf) i
  · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hg) j

/-- In the product of ratio charts, the inclusion is smooth and has a local
coordinate left inverse given by the two normalized projector formulas. -/
private theorem incidenceCharts {a b : ℕ} (h : a ≤ b)
    (C : ProductCoordinates a .euclidean b .euclidean .euclidean)
    {k : ℕ} (c : AnalyticGraphChart (Specs.JointGeometry.LabeledUnion.euclidean (incidenceSet h))
      (a + b - 1) k)
    (g : ModelChart (a + b - 1) .euclidean (Specs.JointGeometry.LabeledUnion.euclidean (incidenceSet h)))
    (hc : Specs.JointGeometry.ChartSmooth.Represents c g) (p : orthogonalLines h)
    (hp : incidenceModelHomeomorph h p ∈ g.source) :
    ∃ (i : Ix a) (j : Ix b),
      let f := incidenceModelHomeomorph h
      let e := f.toOpenPartialHomeomorph.trans g
      let t := productChart C (projectiveChart i) (projectiveChart j)
      p ∈ e.source ∧ p.val ∈ t.source ∧
        ChartContDiffAt ⊤ e t Subtype.val p ∧
        LocalCoordinateExtension ⊤ (fun y : orthogonalLines h => (t y.val).val)
          (fun y => (e y).val) p := by
  let F := incidenceModelHomeomorph h
  let e := F.toOpenPartialHomeomorph.trans g
  obtain ⟨i, hi⟩ := locus_cover p.val.1
  obtain ⟨j, hj⟩ := locus_cover p.val.2
  let t := productChart C (projectiveChart i) (projectiveChart j)
  have hps : p ∈ e.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨Set.mem_univ _, hp⟩
  have hpt : p.val ∈ t.source := by
    rw [show t.source = _ from productChart_source C _ _]
    exact ⟨(projectiveChart_spec i).1.symm ▸ hi, (projectiveChart_spec j).1.symm ▸ hj⟩
  refine ⟨i,j,hps,hpt,?_,?_⟩
  · let L : Point (size a + size b) →L[ℝ] Point (size a) :=
      ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.castAdd (size b) k)
    let R : Point (size a + size b) →L[ℝ] Point (size b) :=
      ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (Fin.natAdd (size a) k)
    let G (u : Point (a + b - 1)) := coordinates _ (paramExtension c u)
    have he0 : paramExtension c (e p).val = (F p).val :=
      (paramExtension_eventually c g hc hp).eq_of_nhds
    have hgl : leftBlock (G (e p).val) = (projectOnLines p.val.1).val := by
      change leftBlock (coordinates _ (paramExtension c (e p).val)) = _
      rw [he0, incidenceModel_apply, leftBlock_append]
    have hgr : rightBlock (G (e p).val) = (projectOnLines p.val.2).val := by
      change rightBlock (coordinates _ (paramExtension c (e p).val)) = _
      rw [he0, incidenceModel_apply, rightBlock_append]
    have hGa : AnalyticAt ℝ G (e p).val :=
      ((coordinates _).toContinuousLinearMap.analyticAt _).comp (paramExtension_at c g hc hp)
    have hla : AnalyticAt ℝ (lineRatios i) (L (G (e p).val)) := by
      apply lineRatios_analytic
      change matrixOf (leftBlock (G (e p).val)) i i ≠ 0
      rw [hgl]
      exact (projectOnLines_locus _ _).mp hi
    have hra : AnalyticAt ℝ (lineRatios j) (R (G (e p).val)) := by
      apply lineRatios_analytic
      change matrixOf (rightBlock (G (e p).val)) j j ≠ 0
      rw [hgr]
      exact (projectOnLines_locus _ _).mp hj
    have hLG : AnalyticAt ℝ (fun u => L (G u)) (e p).val :=
      (L.analyticAt (G (e p).val)).comp hGa
    have hRG : AnalyticAt ℝ (fun u => R (G u)) (e p).val :=
      (R.analyticAt (G (e p).val)).comp hGa
    have h1 := hla.comp (f := fun u => L (G u)) hLG
    have h2 := hra.comp (f := fun u => R (G u)) hRG
    have hA : AnalyticAt ℝ (fun u => C.linearEquiv (lineRatios i (L (G u)), lineRatios j (R (G u))))
        (e p).val :=
      (C.linearEquiv.toContinuousLinearMap.analyticAt _).comp (h1.prod h2)
    apply extension_of_analyticAt (i := fun y => (e y).val) hA
    filter_upwards [F.continuous.continuousAt.preimage_mem_nhds (paramExtension_eventually c g hc hp),
      continuous_subtype_val.continuousAt.preimage_mem_nhds (t.open_source.mem_nhds hpt)] with y hy ht
    have hy' : paramExtension c (e y).val = (F y).val := hy
    have ht' : y.val.1 ∈ (projectiveChart i).source ∧ y.val.2 ∈ (projectiveChart j).source := by
      simpa only [t, productChart_source, Set.mem_preimage, Set.mem_prod] using ht
    have hil := (projectiveChart_spec i).1 ▸ ht'.1
    have hjl := (projectiveChart_spec j).1 ▸ ht'.2
    change C.linearEquiv
      (lineRatios i (leftBlock (coordinates _ (paramExtension c (e y).val))),
       lineRatios j (rightBlock (coordinates _ (paramExtension c (e y).val)))) = (t y.val).val
    rw [hy', incidenceModel_apply, leftBlock_append, rightBlock_append, show t = _ from rfl,
      productChart_val, projectiveChart_apply i _ ht'.1, projectiveChart_apply j _ ht'.2]
    rw [projectOnLines_ratios _ _ hil, projectOnLines_ratios _ _ hjl]
    rfl
  · let L := (coordinates (a + b - 1)).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ (Euclidean (a + b - 1)) (Euclidean k) |>.comp c.split.toContinuousLinearMap)
    let K := L.comp (coordinates (size a + size b)).symm.toContinuousLinearMap
    let D₁ := (ContinuousLinearMap.fst ℝ (Point a) (Point b)).comp C.linearEquiv.symm.toContinuousLinearMap
    let D₂ := (ContinuousLinearMap.snd ℝ (Point a) (Point b)).comp C.linearEquiv.symm.toContinuousLinearMap
    let u := (t p.val).val
    have hG := analyticAt_append
      ((lineParam_analytic i (D₁ u)).comp (D₁.analyticAt u))
      ((lineParam_analytic j (D₂ u)).comp (D₂.analyticAt u))
    apply extension_of_analyticAt (i := fun y : orthogonalLines h => (t y.val).val)
      ((K.analyticAt _).comp hG)
    filter_upwards [e.open_source.mem_nhds hps,
      continuous_subtype_val.continuousAt.preimage_mem_nhds (t.open_source.mem_nhds hpt)] with y hy ht
    have hyg : F y ∈ g.source := hy.2
    have ht' : y.val.1 ∈ (projectiveChart i).source ∧ y.val.2 ∈ (projectiveChart j).source := by
      simpa only [t, productChart_source, Set.mem_preimage, Set.mem_prod] using ht
    have hil := (projectiveChart_spec i).1 ▸ ht'.1
    have hjl := (projectiveChart_spec j).1 ▸ ht'.2
    have hleft : lineParam i (projectiveRatios i y.val.1) = (projectOnLines y.val.1).val :=
      (projectOnLines_inverse i _).symm.trans
        (congrArg (fun z => (projectOnLines z).val) (inverse_ratios i _ hil))
    have hright : lineParam j (projectiveRatios j y.val.2) = (projectOnLines y.val.2).val :=
      (projectOnLines_inverse j _).symm.trans
        (congrArg (fun z => (projectOnLines z).val) (inverse_ratios j _ hjl))
    change K (Fin.append (lineParam i (C.linearEquiv.symm (t y.val).val).1)
      (lineParam j (C.linearEquiv.symm (t y.val).val).2)) = (g (F y)).val
    rw [show t = _ from rfl, productChart_val, ContinuousLinearEquiv.symm_apply_apply,
      projectiveChart_apply i _ ht'.1, projectiveChart_apply j _ ht'.2,
      hleft, hright, ← incidenceModel_apply h y]
    change L ((coordinates _).symm (coordinates _ (F y).val)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, hc.2.2.1 _ hyg]
    rfl

theorem smoothModels : SmoothModels := by
  refine ⟨projective_smooth_model, ?_⟩
  intro a b _ h
  let P := projectiveManifold a
  let Q := projectiveManifold b
  obtain ⟨C⟩ := exists_euclidean_productCoordinates a b
  obtain ⟨T, _, hT⟩ := exists_product_smoothManifold P Q C
  let F := incidenceModelHomeomorph h
  have hM := model_embedded (incidenceSet_isAlgebraic h) (incidence_regular_at h)
  let S := graphManifold hM
  let H := transportedManifold S F.symm
  have hS : Specs.JointGeometry.ChartSmooth.IsGraphSmooth S := graphManifold_hasGraph hM
  have hloc (p : orthogonalLines h) :
      ∃ e ∈ H.smoothStructure.val, ∃ t ∈ T.smoothStructure.val,
        p ∈ e.source ∧ p.val ∈ t.source ∧ ChartContDiffAt ⊤ e t Subtype.val p ∧
        LocalCoordinateExtension ⊤ (fun y : orthogonalLines h => (t y.val).val)
          (fun y => (e y).val) p := by
    obtain ⟨k,c,hc⟩ := hM (F p)
    obtain ⟨g,hg,hcg⟩ := hS c ⟨_, c.fst_mem_base hc⟩
    obtain ⟨i,j,hp,ht,hs,hr⟩ := incidenceCharts h C c g hcg p (hcg.1.symm ▸ hc)
    let e := F.toOpenPartialHomeomorph.trans g
    let t := productChart C (projectiveChart i) (projectiveChart j)
    have he : e ∈ H.smoothStructure.val :=
      subset_maximalExtension (transportAtlas_isContDiffAtlas ⊤ _ F.symm S.smoothStructure.property.1)
        ⟨g,hg,rfl⟩
    have htt : t ∈ T.smoothStructure.val := by
      rw [hT]
      exact subset_maximalExtension
        (productAtlas_isContDiffAtlas C ⊤ _ _ P.smoothStructure.property.1 Q.smoothStructure.property.1)
        ⟨_, projectiveChart_mem i, _, projectiveChart_mem j, rfl⟩
    exact ⟨e,he,t,htt,hp,ht,hs,hr⟩
  have hsm : IsSmoothMap H T Subtype.val := by
    intro p
    obtain ⟨e,he,t,ht,hp,hq,hs,_⟩ := hloc p
    exact (manifoldContDiffAt_iff_oneChart ⊤ _ _ H.smoothStructure.property.1
      T.smoothStructure.property.1 Subtype.val p).mpr
        ⟨continuous_subtype_val.continuousAt,e,he,t,ht,hp,hq,hs⟩
  have hemb : IsSmoothEmbedding H T Subtype.val := by
    refine ⟨hsm, Subtype.val_injective, ?_, ?_⟩
    · intro p
      obtain ⟨e,he,t,ht,hp,hq,_,hr⟩ := hloc p
      exact immersion_of_coordinate_retraction H T Subtype.val hsm p e t he ht hp hq hr
    · exact ⟨Topology.IsEmbedding.subtypeVal.toHomeomorph, fun _ => rfl⟩
  obtain ⟨hsf,hfs⟩ := transportedManifold_maps S F.symm
  refine ⟨P,Q,C,T,H,S,rfl,rfl,hT,hemb,hS,⟨F.toEquiv,hfs,hsf⟩, ?_⟩
  intro p v w hv hw
  change coordinates _ (incidenceModelHomeomorph h p).val = _
  rw [incidenceModel_apply, ← hv, ← hw, projectOnLines_projection, projectOnLines_projection]
  rfl

end
end JointGeometry.ProjectorModels
