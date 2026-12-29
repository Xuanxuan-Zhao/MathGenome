import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.OrderedPrism
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.IntegerFlatMetric

noncomputable section
open TopologicalSpace MeasureTheory Filter
open scoped ENNReal Topology
namespace A056.OrderedPrism
variable {N r : ℕ}

private def mix (x y : Fin (r+1) → E N) (t : ℕ) (j : Fin (r+1)) :=
  if j.val < t then x j else y j

private lemma front (x y : Fin (r+1) → E N) (i : Fin (r+1)) :
    i.castSucc.removeNth (piece x y i) = mix x y i.val := by
  funext j
  simp only [Fin.removeNth, piece, mix, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  repeat' (first | omega | (split <;> try simp only [Fin.val_castSucc, Fin.val_succ]))
  all_goals first | omega | apply congrArg _; apply Fin.ext; simp

private lemma back (x y : Fin (r+1) → E N) (i : Fin (r+1)) :
    i.succ.removeNth (piece x y i) = mix x y (i.val+1) := by
  funext j
  simp only [Fin.removeNth, piece, mix, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  repeat' (first | omega | (split <;> try simp only [Fin.val_castSucc, Fin.val_succ]))
  all_goals first | omega | apply congrArg _; apply Fin.ext; simp

private lemma sideFace (x y : Fin (r+2) → E N) (j : Fin (r+2)) (k : Fin (r+1)) :
    let i := j.succAbove k
    (i.castSucc.succAbove j).removeNth (piece x y i) =
      piece (j.removeNth x) (j.removeNth y) k := by
  dsimp only
  funext l
  simp only [Fin.removeNth, piece, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  repeat' (first | omega | (split <;> try simp only [Fin.val_castSucc, Fin.val_succ]))
  all_goals first | omega | apply congrArg _; apply Fin.ext; simp
  all_goals omega

private def rest (x y : Fin (r+1) → E N) (F : (Fin (r+1) → E N) → ℝ)
    (j i : Fin (r+1)) :=
  (-1 : ℝ)^i.val * ((-1 : ℝ)^(i.castSucc.succAbove j).val *
    F ((i.castSucc.succAbove j).removeNth (piece x y i)))

private lemma expandFaces (x y : Fin (r+1) → E N) (F : (Fin (r+1) → E N) → ℝ) :
    (∑ i : Fin (r+1), (-1 : ℝ)^i.val * ∑ l : Fin (r+2), (-1 : ℝ)^l.val *
      F (l.removeNth (piece x y i))) =
    F y - F x + ∑ j : Fin (r+1), ∑ k : Fin r, rest x y F j (j.succAbove k) := by
  have h (i : Fin (r+1)) : (-1 : ℝ)^i.val * (∑ l : Fin (r+2), (-1 : ℝ)^l.val *
      F (l.removeNth (piece x y i))) =
      F (mix x y i.val) + ∑ j, rest x y F j i := by
    rw [Fin.sum_univ_succAbove _ i.castSucc, front, Fin.val_castSucc, mul_add,
      ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul, Finset.mul_sum]
    rfl
  have g (j : Fin (r+1)) : rest x y F j j = - F (mix x y (j.val+1)) := by
    have e : j.castSucc.succAbove j = j.succ := by simp [Fin.succAbove]
    rw [rest, e, back, Fin.val_succ, pow_succ, ← mul_assoc, ← mul_assoc, ← mul_pow,
      neg_mul_neg, one_mul, one_pow, one_mul, neg_one_mul]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun i j => rest x y F j i)]
  have q (j : Fin (r+1)) : (∑ i, rest x y F j i) =
      - F (mix x y (j.val+1)) + ∑ k, rest x y F j (j.succAbove k) := by
    rw [Fin.sum_univ_succAbove _ j, g]
  simp_rw [q]
  rw [Finset.sum_add_distrib, ← add_assoc, ← Finset.sum_add_distrib]
  congr 1
  simp only [← sub_eq_add_neg]
  rw [Fin.sum_univ_eq_sum_range (fun t => F (mix x y t) - F (mix x y (t+1))),
    Finset.sum_range_sub' (fun t => F (mix x y t))]
  have e : mix x y 0 = y := by funext i; simp [mix]
  have d : mix x y (r+1) = x := by funext i; exact ite_eq_left i.isLt
  rw [e,d]

private lemma rest_eq (x y : Fin (r+2) → E N) (F : (Fin (r+2) → E N) → ℝ)
    (j : Fin (r+2)) (k : Fin (r+1)) :
    rest x y F j (j.succAbove k) = -((-1 : ℝ)^j.val * ((-1 : ℝ)^k.val *
      F (piece (j.removeNth x) (j.removeNth y) k))) := by
  rw [rest, sideFace]
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  repeat' (first | omega | (split <;> try simp only [Fin.val_castSucc, Fin.val_succ]))
  all_goals rw [pow_succ]; ring

lemma sweep_apply (x y : Fin (r+1) → E N) (α : TestForm (⊤ : Opens (E N)) ↑(r+1 : ℕ)) :
    sweep x y α = ∑ i : Fin (r+1), (-1 : ℝ)^i.val * orderedSimplex (piece x y i) α := by
  simp [sweep, zsmul_eq_mul]

lemma boundary_apply (x y : Fin (r+1) → E N) (α : TestForm (⊤ : Opens (E N)) r) :
    sweep x y (formD ⊤ r α) = orderedSimplex y α - orderedSimplex x α - sides x y α := by
  rw [sweep_apply]
  have hb (i : Fin (r+1)) := SimplexStokes.boundary (piece x y i) α
  simp_rw [hb]
  rw [expandFaces x y (fun v => orderedSimplex v α)]
  cases r with
  | zero => simp [sides]
  | succ k =>
    simp only [rest_eq, sides, sum_apply, smul_apply,
      zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, sweep_apply, Finset.mul_sum,
      Finset.sum_neg_distrib, sub_eq_add_neg]

private def stepEdges (v : Fin (r+1) → E N) (i : Fin r) :=
  v i.succ - v i.castSucc

private lemma step_eval (v : Fin (r+1) → E N) (A : E N [⋀^Fin r]→L[ℝ] ℝ) :
    A (simplexEdges v) = A (stepEdges v) := by
  let w (t : ℕ) (j : Fin r) := if j.val < t then simplexEdges v j else stepEdges v j
  have h (t : ℕ) (ht : t ≤ r) : A (w t) = A (stepEdges v) := by
    induction t with
    | zero => simp [w]
    | succ t ih =>
      rw [← ih (by omega)]
      let i : Fin r := ⟨t, ht⟩
      have hw : w t = Function.update (w (t+1)) i (stepEdges v i) := by
        funext j
        by_cases e : j = i
        · subst j; simp [w,i]
        rw [Function.update_of_ne e]
        simp only [w]
        have : j.val ≠ t := fun a => e (Fin.ext a)
        split_ifs <;> first | rfl | omega
      rw [hw]
      cases t with
      | zero =>
        have he : stepEdges v i = w 1 i := by simp [w, i, simplexEdges, stepEdges]
        rw [he, Function.update_eq_self]
      | succ t =>
        let j : Fin r := ⟨t, by omega⟩
        have hij : i ≠ j := by simp [i,j]
        have he : stepEdges v i = w (t+2) i - w (t+2) j := by
          have ej : j.succ = i.castSucc := rfl
          simp only [w, show i.val < t+2 by exact Nat.lt_succ_self _, show j.val < t+2 by
            change t < t+2; omega, ite_true, simplexEdges, stepEdges, ej]
          abel
        rw [he]
        change A.toAlternatingMap _ = A.toAlternatingMap _
        rw [AlternatingMap.map_update_sub, Function.update_eq_self,
          AlternatingMap.map_update_self _ _ hij, sub_zero]
  simpa [w, show (fun j : Fin r => if j.val < r then simplexEdges v j else stepEdges v j) =
    simplexEdges v from funext fun j => ite_eq_left j.isLt] using h r le_rfl

private lemma edge_prod (x y : Fin (r+1) → E N) (i : Fin (r+1)) (a D : ℝ)
    (ha : 0 ≤ a) (h : ∀ j, dist (x j) (y j) ≤ a)
    (hx : ∀ j k, dist (x j) (x k) ≤ D) (hy : ∀ j k, dist (y j) (y k) ≤ D) :
    ∏ j, ‖stepEdges (piece x y i) j‖ ≤ a * D^r := by
  have vert : ‖stepEdges (piece x y i) i‖ ≤ a := by
    simpa [stepEdges, piece, ← dist_eq_norm, dist_comm] using
      (show dist (y i) (x i) ≤ a from (dist_comm _ _).trans_le (h i))
  have other (j : Fin (r+1)) (hj : j ≠ i) : ‖stepEdges (piece x y i) j‖ ≤ D := by
    simp only [stepEdges, ← dist_eq_norm, piece, Fin.val_succ, Fin.val_castSucc]
    split_ifs
    · exact hx _ _
    · omega
    · omega
    · exact hy _ _
  rw [Fin.prod_univ_succAbove _ i]
  apply mul_le_mul vert _ (by positivity) ha
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun j _ => norm_nonneg _)
    (fun j _ => other _ (i.succAbove_ne j))

private def vol (r : ℕ) := ((euclideanVolume (r+1)).restrict
    (parameterSimplex (r+1))).real Set.univ

private lemma vol_nn (r : ℕ) : 0 ≤ vol r := measureReal_nonneg

private lemma piece_bound (v : Fin (r+2) → E N)
    (α : TestForm (⊤ : Opens (E N)) ↑(r+1 : ℕ)) (hα : ∀ x, comass (α x) ≤ 1) :
    ‖orderedSimplex v α‖ ≤ (∏ j, ‖stepEdges v j‖) * vol r := by
  by_cases hv : LinearIndependent ℝ (simplexEdges v)
  · rw [orderedSimplex_apply v hv]
    have hc : IsCompact (parameterSimplex (r+1)) :=
      ((Set.finite_range (EuclideanSpace.basisFun (Fin (r+1)) ℝ)).insert 0).isCompact_convexHull ℝ
    let _ : IsFiniteMeasure ((euclideanVolume (r+1)).restrict (parameterSimplex (r+1))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hc.measure_lt_top⟩
    apply norm_integral_le_of_norm_le_const
    filter_upwards with t
    let A : E N [⋀^Fin (r+1)]→L[ℝ] ℝ := α (simplexParam v t)
    change ‖A (simplexEdges v)‖ ≤ _
    rw [step_eval v A]
    have ha : ‖A‖ ≤ 1 := by simpa only [comass_eq_norm] using! hα (simplexParam v t)
    exact (A.le_opNorm _).trans (mul_le_of_le_one_left (by positivity) ha)
  · rw [orderedSimplex_degenerate v hv, zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (vol_nn r)

private def coeff (r : ℕ) : ℝ := (r+1 : ℕ) * vol r

private lemma coeff_nn (r : ℕ) : 0 ≤ coeff r := mul_nonneg (by positivity) (vol_nn r)

private lemma sweep_bound (x y : Fin (r+1) → E N) (a D : ℝ)
    (ha : 0 ≤ a) (h : ∀ j, dist (x j) (y j) ≤ a)
    (hx : ∀ j k, dist (x j) (x k) ≤ D) (hy : ∀ j k, dist (y j) (y k) ≤ D)
    (α : TestForm (⊤ : Opens (E N)) ↑(r+1 : ℕ)) (hα : ∀ z, comass (α z) ≤ 1) :
    ‖sweep x y α‖ ≤ coeff r * a * D^r := by
  rw [sweep_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (r+1), a * D^r * vol r := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact (piece_bound _ α hα).trans
        (mul_le_mul_of_nonneg_right (edge_prod x y i a D ha h hx hy) (vol_nn r))
    _ = _ := by simp [coeff]; ring

theorem mass : Spec.mass := by
  intro r
  refine ⟨coeff r + 1, by linarith [coeff_nn r], ?_⟩
  intro N x y a L d ha hL hd h hx hy
  refine iSup_le fun α => iSup_le fun _ => iSup_le fun hα => ENNReal.ofReal_le_ofReal ?_
  exact (le_abs_self _).trans ((sweep_bound x y a (L*d) ha h hx hy α hα).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ha) (by positivity)))

lemma simplex_mem (x : Fin (r+1) → E N) : orderedSimplex x ∈ polyhedralIn Set.univ r :=
  PolyhedralOperations.simplex_mem x (Set.subset_univ _)

lemma sweep_mem (x y : Fin (r+1) → E N) :
    sweep x y ∈ polyhedralIn Set.univ ((r+1 : ℕ) : ℤ) :=
  AddSubgroup.sum_mem _ fun _ _ => AddSubgroup.zsmul_mem _ (simplex_mem _) _

lemma sides_mem (x y : Fin (r+1) → E N) : sides x y ∈ polyhedralIn Set.univ r := by
  cases r with
  | zero => exact AddSubgroup.zero_mem _
  | succ k => exact AddSubgroup.sum_mem _ fun _ _ => AddSubgroup.zsmul_mem _ (sweep_mem _ _) _

theorem identity : Spec.identity := fun x y => ⟨sweep_mem x y, sides_mem x y, boundary_apply x y⟩

def simplex (x : Fin (r+1) → E N) : PolyhedralChain N r := ⟨_, simplex_mem x⟩

private lemma sides_bound (x y : Fin (r+1) → E N) (a D : ℝ)
    (ha : 0 ≤ a) (_hD : 0 ≤ D) (h : ∀ j, dist (x j) (y j) ≤ a)
    (hx : ∀ j k, dist (x j) (x k) ≤ D) (hy : ∀ j k, dist (y j) (y k) ≤ D) :
    currentMass (sides x y) ≤ ENNReal.ofReal
      ((r+1 : ℕ) * (coeff (r-1) * a * D^(r-1))) := by
  cases r with
  | zero => simp [sides, currentMass, currentMassOn]
  | succ k =>
    refine iSup_le fun α => iSup_le fun _ => iSup_le fun hα => ENNReal.ofReal_le_ofReal ?_
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    simp only [sides, sum_apply, smul_apply]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin (k+2), coeff k * a * D^k := by
        apply Finset.sum_le_sum
        intro i _
        rw [zsmul_eq_mul, norm_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow,
          norm_neg, norm_one, one_pow, one_mul]
        exact sweep_bound (i.removeNth x) (i.removeNth y) a D ha
          (fun j => h (i.succAbove j)) (fun j l => hx (i.succAbove j) (i.succAbove l))
          (fun j l => hy (i.succAbove j) (i.succAbove l)) α hα
      _ = _ := by simp; left; ring

private lemma flat_bound (x y : Fin (r+1) → E N) (a D : ℝ)
    (ha : 0 ≤ a) (hD : 0 ≤ D) (h : ∀ j, dist (x j) (y j) ≤ a)
    (hx : ∀ j k, dist (x j) (x k) ≤ D) (hy : ∀ j k, dist (y j) (y k) ≤ D) :
    polyhedralFlat (simplex y - simplex x) ≤
      ENNReal.ofReal ((r+1 : ℕ) * (coeff (r-1) * a * D^(r-1))) +
      ENNReal.ofReal (coeff r * a * D^r) := by
  refine (IntegerFlatMetric.flat_le _ ⟨_, sides_mem x y⟩ ⟨_, sweep_mem x y⟩ ?_).trans
    (add_le_add (sides_bound x y a D ha hD h hx hy) ?_)
  · intro α
    change orderedSimplex y α - orderedSimplex x α = sides x y α + sweep x y (formD ⊤ r α)
    rw [boundary_apply]; ring
  · refine iSup_le fun α => iSup_le fun _ => iSup_le fun hα => ENNReal.ofReal_le_ofReal ?_
    exact (le_abs_self _).trans (sweep_bound x y a D ha h hx hy α hα)

attribute [local fun_prop] ENNReal.continuous_ofReal

lemma flat_tendsto (x : Fin (r+1) → E N) :
    Tendsto (fun y => polyhedralFlat (simplex y - simplex x)) (𝓝 x) (𝓝 0) := by
  let D := fun y : Fin (r+1) → E N => 2 * (‖x‖ + ‖y‖)
  let f := fun y => ENNReal.ofReal ((r+1 : ℕ) * (coeff (r-1) * dist x y * D y^(r-1))) +
      ENNReal.ofReal (coeff r * dist x y * D y^r)
  have hc : Continuous f := by
    unfold f D
    fun_prop
  have ht : Tendsto f (𝓝 x) (𝓝 0) := by simpa [f] using hc.tendsto x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) (fun y => flat_bound x y _ (D y) dist_nonneg
      (by unfold D; positivity) (dist_le_pi_dist x y) ?_ ?_)
  · intro j k
    refine (dist_le_norm_add_norm _ _).trans ?_
    unfold D
    linarith [norm_le_pi_norm x j, norm_le_pi_norm x k, norm_nonneg y]
  · intro j k
    refine (dist_le_norm_add_norm _ _).trans ?_
    unfold D
    linarith [norm_le_pi_norm y j, norm_le_pi_norm y k, norm_nonneg x]

theorem flatContinuous : Spec.flatContinuous := fun _ _ => ⟨simplex, fun _ => rfl, flat_tendsto⟩

open scoped A056.IntegerFlatMetric in
theorem continuous_simplex : Continuous (simplex (N := N) (r := r)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simp only [IntegerFlatMetric.distance]
  simpa [Function.comp_def] using! (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp (flat_tendsto x)

/-- Collect incidences in the free abelian group on ordered face lists.
Coherent ordering makes the lists for a shared face literally equal. -/
def faceChain {V ι : Type} [Fintype ι] (v : ι → Fin (r+2) → V) (n : ι → ℤ) :
    (Fin (r+1) → V) →₀ ℤ :=
  ∑ t, n t • ∑ j : Fin (r+2), Finsupp.single (j.removeNth (v t)) ((-1 : ℤ)^j.val)

/-- The boundary prism factors through the collected face coefficients.
The two assignments can identify arbitrary vertices. -/
theorem complex_identity {V ι : Type} [Fintype ι] (v : ι → Fin (r+2) → V) (n : ι → ℤ)
    (x y : V → E N) (α : TestForm (⊤ : Opens (E N)) ↑(r+1 : ℕ)) :
    (∑ t, n t • sweep (x ∘ v t) (y ∘ v t)) (formD ⊤ ↑(r+1 : ℕ) α) =
      (∑ t, n t • orderedSimplex (y ∘ v t)) α -
      (∑ t, n t • orderedSimplex (x ∘ v t)) α -
      (Finsupp.linearCombination ℤ (fun w : Fin (r+1) → V => sweep (x ∘ w) (y ∘ w))
        (faceChain v n)) α := by
  simp only [faceChain, map_sum, map_zsmul, Finsupp.linearCombination_single, sum_apply,
    smul_apply, boundary_apply, sides, smul_sub, Finset.sum_sub_distrib]
  rfl

open scoped A056.IntegerFlatMetric in
theorem continuous_complex {V ι : Type} [Fintype ι] (v : ι → Fin (r+1) → V) (n : ι → ℤ) :
    Continuous (fun x : V → E N => ∑ t, n t • simplex (x ∘ v t)) := by
  apply continuous_finsetSum
  intro t _
  have hc : Continuous (fun x : V → E N => x ∘ v t) :=
    continuous_pi fun i => continuous_apply (v t i)
  exact (continuous_simplex.comp hc).const_smul (n t)

/-- Apply the mass bound directly to Lipschitz data on a base vertex list. -/
theorem mass_of_lipschitz (r : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ {m N : ℕ} (v : Fin (r+1) → E m) (x y : Fin (r+1) → E N)
      (a L d : ℝ), 0 ≤ a → 0 ≤ L → 0 ≤ d →
      (∀ i j, dist (v i) (v j) ≤ d) →
      (∀ i, dist (x i) (y i) ≤ a) →
      (∀ i j, dist (x i) (x j) ≤ L * dist (v i) (v j)) →
      (∀ i j, dist (y i) (y j) ≤ L * dist (v i) (v j)) →
      currentMass (sweep x y) ≤ ENNReal.ofReal (C * a * (L*d)^r) := by
  obtain ⟨C, hC, b⟩ := mass r
  refine ⟨C, hC, ?_⟩
  intro m N v x y a L d ha hL hd hv h hx hy
  exact b x y a L d ha hL hd h
    (fun i j => (hx i j).trans (mul_le_mul_of_nonneg_left (hv i j) hL))
    (fun i j => (hy i j).trans (mul_le_mul_of_nonneg_left (hv i j) hL))

end A056.OrderedPrism
