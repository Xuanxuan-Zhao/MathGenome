import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TorusFibre
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LatticeBases
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry

open MeasureTheory Module TopologicalSpace
open scoped ENNReal

namespace ComplexShiftLimits

noncomputable section

abbrev circleRoots := TorusFibreSpec.circleRoots
abbrev kernelHaar := @TorusFibreSpec.kernelHaar

private theorem character_mul {s : ℕ} (u : ExponentVector s) (x y : Torus s) :
    torusCharacter u (x * y) = torusCharacter u x * torusCharacter u y := by
  simp [torusCharacter, NoiseSpec.torusCharacter, mul_zpow, Finset.prod_mul_distrib]

private theorem character_add {s : ℕ} (u v : ExponentVector s) (x : Torus s) :
    torusCharacter (u + v) x = torusCharacter u x * torusCharacter v x := by
  simp [torusCharacter, NoiseSpec.torusCharacter, zpow_add, Finset.prod_mul_distrib]

private theorem character_zero {s : ℕ} (x : Torus s) : torusCharacter 0 x = 1 := by
  simp [torusCharacter, NoiseSpec.torusCharacter]

private theorem character_smul {s : ℕ} (k : ℤ) (v : ExponentVector s) (x : Torus s) :
    torusCharacter (k • v) x = torusCharacter v x ^ k := by
  simp only [torusCharacter, NoiseSpec.torusCharacter, Pi.smul_apply, zsmul_eq_mul,
    zpow_mul', Finset.prod_zpow]
  rfl

private theorem character_sum {s : ℕ} {ι : Type*} (I : Finset ι) (v : ι → ExponentVector s)
    (x : Torus s) : torusCharacter (∑ j ∈ I, v j) x = ∏ j ∈ I, torusCharacter (v j) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [character_zero]
  | insert i I hi ih => simp [hi, character_add, ih]

private theorem character_single {s : ℕ} (j : Fin s) (k : ℤ) (z : Torus s) :
    torusCharacter (Pi.single j k) z = z j ^ k := by
  unfold torusCharacter NoiseSpec.torusCharacter
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij]
  · simp

private theorem character_continuous {s : ℕ} (v : ExponentVector s) :
    Continuous (torusCharacter v) :=
  continuous_finsetProd _ fun j _ => (continuous_apply j).zpow _

private def coordinateDual {s : ℕ} (B : ExponentVector s →ₗ[ℤ] ExponentVector s)
    (z : Torus s) : Torus s :=
  fun i => torusCharacter (B (Pi.single i 1)) z

private theorem character_coordinateDual {s : ℕ}
    (B : ExponentVector s →ₗ[ℤ] ExponentVector s) (v : ExponentVector s) (z : Torus s) :
    torusCharacter v (coordinateDual B z) = torusCharacter (B v) z := by
  classical
  have hv : (∑ i : Fin s, v i • Pi.single i (1 : ℤ)) = v := by
    ext j
    simp [Pi.single_apply, zsmul_eq_mul]
  conv_rhs => rw [← hv, map_sum, character_sum]
  simp only [map_smul, character_smul]
  rfl

private def monomialEquiv {s : ℕ} (B : ExponentVector s ≃ₗ[ℤ] ExponentVector s) :
    Torus s ≃ₜ* Torus s where
  toFun := coordinateDual B.toLinearMap
  invFun := coordinateDual B.symm.toLinearMap
  left_inv z := by
    funext i
    change torusCharacter (B.symm (Pi.single i 1)) (coordinateDual B.toLinearMap z) = z i
    rw [character_coordinateDual]
    simp [character_single]
  right_inv z := by
    funext i
    change torusCharacter (B (Pi.single i 1)) (coordinateDual B.symm.toLinearMap z) = z i
    rw [character_coordinateDual]
    simp [character_single]
  map_mul' x y := funext fun i => character_mul _ _ _
  continuous_toFun := continuous_pi fun _ => character_continuous _
  continuous_invFun := continuous_pi fun _ => character_continuous _

private theorem basis_equivFun_symm_single {s : ℕ}
    (c : Basis (Fin s) ℤ (ExponentVector s)) (i : Fin s) :
    c.equivFun.symm (Pi.single i 1) = c i := by
  apply c.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  simp [Basis.equivFun_apply, Finsupp.single_eq_pi_single]

private def basisMonomial {s : ℕ} (c : Basis (Fin s) ℤ (ExponentVector s)) :
    Torus s ≃ₜ* Torus s := monomialEquiv c.equivFun.symm

private theorem basisMonomial_apply {s : ℕ} (c : Basis (Fin s) ℤ (ExponentVector s))
    (z : Torus s) (i : Fin s) : basisMonomial c z i = torusCharacter (c i) z := by
  change torusCharacter (c.equivFun.symm (Pi.single i 1)) z = _
  rw [basis_equivFun_symm_single]

private theorem character_basisMonomial {s : ℕ} (c : Basis (Fin s) ℤ (ExponentVector s))
    (u : ExponentVector s) (z : Torus s) :
    torusCharacter u (basisMonomial c z) = torusCharacter (c.equivFun.symm u) z :=
  character_coordinateDual _ _ _

theorem torusProjectionDiagonal : TorusFibreSpec.torusProjectionDiagonal := by
  classical
  intro s m L b
  obtain ⟨h, c, A, d, hd, heq⟩ := latticeDiagonalReduction b
  let r (i : Fin m) : ℕ+ := ⟨(d i).toNat, by have := hd i; omega⟩
  have hr (i : Fin m) : (r i : ℤ) = d i := Int.toNat_of_nonneg (hd i).le
  let a := (Pi.basisFun ℤ (Fin m)).map A.symm
  have ha (i : Fin m) : latticeRowMap b (a i) = (r i : ℤ) • c (Fin.castLE h i) := by
    rw [heq, hr]
    simp [a, Pi.basisFun_apply, Pi.single_apply, Finset.sum_ite_eq']
  let E := basisMonomial c
  let D := basisMonomial a
  have hproj (z : Torus s) (i : Fin m) :
      D (torusProjection b z) i = E z (Fin.castLE h i) ^ (r i : ℕ) := by
    rw [basisMonomial_apply, ← torusCharacter_latticeRowMap, ha, character_smul,
      basisMonomial_apply]
    rfl
  let roots (y : Torus m) (j : Fin s) :=
    if hj : j.val < m then ShiftLimits.LiftingSpec.rootSection (r ⟨j.val, hj⟩)
      (D y ⟨j.val, hj⟩) else 1
  let σ (y : Torus m) := E.symm (roots y)
  have hroots (y : Torus m) (i : Fin m) :
      E (σ y) (Fin.castLE h i) = ShiftLimits.LiftingSpec.rootSection (r i) (D y i) := by
    simp [σ, roots, i.isLt]
  refine ⟨h, r, c, a, E, D, σ, ha, basisMonomial_apply c, basisMonomial_apply a, hproj,
    hroots, ?_, ?_, ?_⟩
  · intro y j hj
    simp [σ, roots, not_lt.mpr hj]
  · refine E.symm.continuous.measurable.comp (measurable_pi_iff.mpr fun j => ?_)
    by_cases hj : j.val < m
    · simp only [roots, dite_eq_left hj]
      exact (ShiftLimits.LiftingSpec.measurable_rootSection _).comp
        ((measurable_pi_apply _).comp D.continuous.measurable)
    · simp only [roots, dite_eq_right hj]
      exact measurable_const
  · intro y
    apply D.injective
    funext i
    rw [hproj, hroots]
    exact ShiftLimits.rootSection_pow _ _

theorem torusProjectionSurjective : TorusFibreSpec.torusProjectionSurjective := by
  intro s m L b
  obtain ⟨_, _, _, _, _, _, σ, _, _, _, _, _, _, _, hσ⟩ := torusProjectionDiagonal b
  exact hσ.surjective


private theorem mem_kernel_iff {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    {b : Basis (Fin m) ℤ L} {h : m ≤ s} {r : Fin m → ℕ+}
    {E : Torus s ≃ₜ* Torus s} {D : Torus m ≃ₜ* Torus m}
    (hp : ∀ z i, D (torusProjection b z) i = (E z (Fin.castLE h i)) ^ (r i : ℕ))
    (z : Torus s) :
    z ∈ torusKernel b ↔ ∀ i, E z (Fin.castLE h i) ^ (r i : ℕ) = 1 := by
  change torusProjection b z = 1 ↔ _
  rw [← D.injective.eq_iff, map_one, funext_iff]
  simp only [hp, Pi.one_apply]

private def tailIndex {m s : ℕ} (h : m ≤ s) (j : Fin (s - m)) : Fin s :=
  Fin.cast (Nat.add_sub_of_le h) (Fin.natAdd m j)

private def joinTorus {s m : ℕ} (r : Fin m → ℕ+)
    (z : (∀ i, circleRoots (r i)) × Torus (s - m)) : Torus s :=
  fun j => if hj : j.val < m then (z.1 ⟨j.val, hj⟩ : Circle)
    else z.2 ⟨j.val - m, by omega⟩

private theorem joinTorus_prefix {s m : ℕ} (h : m ≤ s) {r : Fin m → ℕ+}
    (z : (∀ i, circleRoots (r i)) × Torus (s - m)) (i : Fin m) :
    joinTorus r z (Fin.castLE h i) = z.1 i := by
  simp [joinTorus, i.isLt]

private theorem joinTorus_tail {s m : ℕ} (h : m ≤ s) {r : Fin m → ℕ+}
    (z : (∀ i, circleRoots (r i)) × Torus (s - m)) (j : Fin (s - m)) :
    joinTorus r z (tailIndex h j) = z.2 j := by
  have hn : ¬ (tailIndex h j).val < m := by simp [tailIndex]
  rw [joinTorus, dite_eq_right hn]
  apply congrArg z.2
  apply Fin.ext
  simp [tailIndex]

private def kernelProductEquiv {s m : ℕ} {L : Submodule ℤ (ExponentVector s)}
    {b : Basis (Fin m) ℤ L} {h : m ≤ s} {r : Fin m → ℕ+}
    {E : Torus s ≃ₜ* Torus s} {D : Torus m ≃ₜ* Torus m}
    (hp : ∀ z i, D (torusProjection b z) i = (E z (Fin.castLE h i)) ^ (r i : ℕ)) :
    torusKernel b ≃ₜ* ((∀ i : Fin m, circleRoots (r i)) × Torus (s - m)) where
  toFun z := (fun i => ⟨E z.val (Fin.castLE h i), (mem_kernel_iff hp z.val).mp z.property i⟩,
    fun j => E z.val (tailIndex h j))
  invFun p := ⟨E.symm (joinTorus r p), (mem_kernel_iff hp _).mpr fun i => by
    rw [E.apply_symm_apply, joinTorus_prefix h]
    exact (p.1 i).property⟩
  left_inv z := by
    apply Subtype.ext
    apply E.injective
    rw [E.apply_symm_apply]
    funext j
    by_cases hj : j.val < m
    · rw [show j = Fin.castLE h ⟨j.val, hj⟩ from rfl, joinTorus_prefix]
    · let i : Fin (s - m) := ⟨j.val - m, by omega⟩
      have he : j = tailIndex h i := by
        apply Fin.ext
        change j.val = m + (j.val - m)
        omega
      simp only [he, joinTorus_tail]
  right_inv p := by
    apply Prod.ext
    · funext i
      apply Subtype.ext
      simp only [E.apply_symm_apply, joinTorus_prefix]
    · funext j
      simp only [E.apply_symm_apply, joinTorus_tail]
  map_mul' x y := by
    apply Prod.ext
    · funext i
      apply Subtype.ext
      change E (x.val * y.val) _ = E x.val _ * E y.val _
      rw [map_mul]
      rfl
    · funext j
      change E (x.val * y.val) _ = E x.val _ * E y.val _
      rw [map_mul]
      rfl
  continuous_toFun := by
    have he : Continuous (fun z : torusKernel b => E z.val) :=
      E.continuous.comp continuous_subtype_val
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      exact ((continuous_apply (Fin.castLE h i)).comp he).subtype_mk _
    · exact continuous_pi fun j => (continuous_apply (tailIndex h j)).comp he
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply E.symm.continuous.comp
    apply continuous_pi
    intro j
    by_cases hj : j.val < m
    · simp only [joinTorus, dite_eq_left hj]
      exact continuous_subtype_val.comp ((continuous_apply _).comp continuous_fst)
    · simp only [joinTorus, dite_eq_right hj]
      exact (continuous_apply _).comp continuous_snd

theorem torusKernelProduct : TorusFibreSpec.torusKernelProduct := by
  intro s m L b
  obtain ⟨h, r, c, a, E, D, _, ha, hE, _, hp, _, _, _, _⟩ := torusProjectionDiagonal b
  let F := kernelProductEquiv hp
  refine ⟨h, r, c, F, fun z i => hE _ _, fun z i => hE _ _, ?_⟩
  let a' := a.map (b.equivFun.symm)
  let snf : Basis.SmithNormalForm L (Fin s) m :=
    ⟨c, a', Fin.castLEEmb h, fun i => (r i : ℤ), fun i => by
      change (a' i : ExponentVector s) = (r i : ℤ) • c (Fin.castLE h i)
      rw [← ha]
      change _ = latticeRowMap b (a i)
      rw [latticeRowMap_eq_subtype_comp]
      rfl⟩
  rw [snf.toAddSubgroup_index_eq_ite]
  simp [snf, Ideal.span_singleton_toAddSubgroup_eq_zmultiples, Int.index_zmultiples]


private theorem character_mulSingle {s : ℕ} (u : ExponentVector s) (j : Fin s) (w : Circle) :
    torusCharacter u (Pi.mulSingle j w) = w ^ u j := by
  unfold torusCharacter NoiseSpec.torusCharacter
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.mulSingle_eq_of_ne hi]
  · simp

private theorem circle_primitive (n : ℕ) (hn : n ≠ 0) :
    IsPrimitiveRoot (↑(Circle.exp (2 * Real.pi / n)) : ℂ) n := by
  rw [Circle.coe_exp]
  push_cast
  rw [div_mul_eq_mul_div]
  exact Complex.isPrimitiveRoot_exp n hn

private theorem circle_dvd_of_roots (r : ℕ+) (k : ℤ)
    (hk : ∀ w : Circle, w ^ (r : ℕ) = 1 → w ^ k = 1) : (r : ℤ) ∣ k := by
  let w := Circle.exp (2 * Real.pi / (r : ℕ))
  have hw : IsPrimitiveRoot (w : ℂ) (r : ℕ) := circle_primitive (r : ℕ) r.ne_zero
  have hn : w ^ (r : ℕ) = 1 := Subtype.ext (by simpa using hw.pow_eq_one)
  exact (hw.zpow_eq_one_iff_dvd k).mp (by simpa using congrArg Subtype.val (hk w hn))

private theorem circle_exponent_eq_zero (k : ℤ) (hk : ∀ w : Circle, w ^ k = 1) : k = 0 := by
  let r : ℕ+ := ⟨k.natAbs + 1, Nat.succ_pos _⟩
  have hd : (r : ℤ) ∣ k := circle_dvd_of_roots r k fun w _ => hk w
  have hnat : k.natAbs + 1 ∣ k.natAbs := by
    exact Int.natAbs_dvd_natAbs.mpr hd
  by_contra hn
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hnat
  omega

theorem torusKernelAnnihilator : TorusFibreSpec.torusKernelAnnihilator := by
  classical
  intro s m L b v
  constructor
  · intro hv
    obtain ⟨h, r, c, a, E, D, _, ha, hE, _, hp, _, _, _, _⟩ := torusProjectionDiagonal b
    let u := c.equivFun v
    have hchar (x : Torus s) : torusCharacter u (E x) = torusCharacter v x := by
      have he : E x = basisMonomial c x := funext fun i =>
        (hE x i).trans (basisMonomial_apply c x i).symm
      rw [he, character_basisMonomial, LinearEquiv.symm_apply_apply]
    have htest (j : Fin s) (w : Circle)
        (hw : ∀ i, Fin.castLE h i = j → w ^ (r i : ℕ) = 1) : w ^ u j = 1 := by
      let x := E.symm (Pi.mulSingle j w)
      have hx : E x = Pi.mulSingle j w := E.apply_symm_apply _
      have hmem := (mem_kernel_iff hp x).mpr fun i => by
        rw [hx]
        by_cases hi : Fin.castLE h i = j
        · rw [hi, Pi.mulSingle_eq_same]
          exact hw i hi
        · simp [Pi.mulSingle_eq_of_ne hi]
      have he := (hchar x).trans (hv x hmem)
      rwa [hx, character_mulSingle] at he
    have hd (i : Fin m) : (r i : ℤ) ∣ u (Fin.castLE h i) := by
      apply circle_dvd_of_roots
      intro w hw
      apply htest
      intro j hj
      have he : j = i := (Fin.castLE_injective h) hj
      simpa [he] using hw
    have hf (j : Fin s) (hj : m ≤ j.val) : u j = 0 := by
      apply circle_exponent_eq_zero
      intro w
      apply htest
      intro i hi
      have he : i.val = j.val := congrArg Fin.val hi
      have := i.isLt
      omega
    choose k hk using hd
    have hsum : latticeRowMap b (a.equivFun.symm k) =
        ∑ i, k i • ((r i : ℤ) • c (Fin.castLE h i)) := by
      rw [a.equivFun_symm_apply, map_sum]
      simp only [map_smul, ha]
    have heq : latticeRowMap b (a.equivFun.symm k) = v := by
      apply c.equivFun.injective
      rw [hsum]
      funext j
      change c.equivFun (∑ i, k i • ((r i : ℤ) • c (Fin.castLE h i))) j = u j
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, Basis.equivFun_apply,
        Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
      by_cases hj : j.val < m
      · let i : Fin m := ⟨j.val, hj⟩
        have he : j = Fin.castLE h i := rfl
        rw [he, Finset.sum_eq_single i]
        · simp [hk i, mul_comm]
        · intro l _ hl
          simp [(Fin.castLE_injective h).ne hl]
        · simp
      · rw [hf j (Nat.le_of_not_lt hj)]
        apply Finset.sum_eq_zero
        intro i _
        have hn : Fin.castLE h i ≠ j := by
          intro hi
          have hval : i.val = j.val := congrArg Fin.val hi
          have := i.isLt
          omega
        simp [hn]
    rw [← latticeRowMap_range b]
    exact ⟨a.equivFun.symm k, heq⟩
  · intro hv z hz
    rw [← latticeRowMap_range b] at hv
    obtain ⟨u, rfl⟩ := hv
    change torusProjection b z = 1 at hz
    change torusCharacter (latticeRowMap b u) z = 1
    rw [torusCharacter_latticeRowMap, hz]
    simp [torusCharacter, NoiseSpec.torusCharacter]


theorem kernelHaarProbability : TorusFibreSpec.kernelHaarProbability := by
  intro s m L b
  let : CompactSpace (torusKernel b) :=
    isCompact_iff_compactSpace.mp (isClosed_torusKernel b).isCompact
  let K : PositiveCompacts (torusKernel b) := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  change (Measure.haarMeasure K).IsHaarMeasure ∧ IsProbabilityMeasure (Measure.haarMeasure K)
  exact ⟨inferInstance, ⟨Measure.haarMeasure_self⟩⟩

theorem kernelHaarNonatomic : TorusFibreSpec.kernelHaarNonatomic := by
  classical
  intro s m L b hlt
  obtain ⟨_, r, _, F, _, _, _⟩ := torusKernelProduct b
  have hI : (Set.Ioo (0 : ℝ) Real.pi).Infinite := Set.Ioo_infinite Real.pi_pos
  let : Infinite (Set.Ioo (0 : ℝ) Real.pi) := hI.to_subtype
  have hexp : Function.Injective (fun x : Set.Ioo (0 : ℝ) Real.pi => Circle.exp x.val) := by
    intro x y hxy
    apply Subtype.ext
    have hbound : Real.pi - 0 < 2 * Real.pi := by linarith [Real.pi_pos]
    exact Circle.exp_injOn_Icc hbound (Set.Ioo_subset_Icc_self x.property)
      (Set.Ioo_subset_Icc_self y.property) hxy
  let j : Fin (s - m) := ⟨0, by omega⟩
  have himb : Function.Injective
      (fun w : Circle => F.symm (1, Pi.mulSingle j w)) := by
    intro x y hxy
    have he := congrArg (fun p : (∀ i : Fin m, circleRoots (r i)) × Torus (s - m) =>
      p.2 j) (F.symm.injective hxy)
    simpa using he
  let : Infinite (torusKernel b) := Infinite.of_injective _ (himb.comp hexp)
  let μ := kernelHaar b
  let : μ.IsHaarMeasure := (kernelHaarProbability b).1
  let : IsProbabilityMeasure μ := (kernelHaarProbability b).2
  constructor
  intro z
  by_contra hn
  have htop : μ Set.univ = ∞ := Set.infinite_univ.meas_eq_top
    ⟨μ {z}, hn, fun x _ => ((Measure.haar_singleton μ z).trans (Measure.haar_singleton μ x).symm).le⟩
  simp at htop

private def circleRootEquiv (r : ℕ+) : Fin (r : ℕ) ≃ circleRoots r := by
  let e := (NoiseSymmetry.uniformRootFiber r 1).choose
  have ⟨he, hr, _⟩ := (NoiseSymmetry.uniformRootFiber r 1).choose_spec
  change Set.range e = {w | w ^ (r : ℕ) = 1} at hr
  let f (i : Fin (r : ℕ)) : circleRoots r := ⟨e i, by
    change e i ∈ {w | w ^ (r : ℕ) = 1}
    exact (Set.ext_iff.mp hr (e i)).mp (Set.mem_range_self i)⟩
  refine Equiv.ofBijective f ⟨fun i j hij => he (congrArg Subtype.val hij), ?_⟩
  intro x
  have hx : x.val ∈ Set.range e := by
    exact (Set.ext_iff.mp hr x.val).mpr x.property
  obtain ⟨i, hi⟩ := hx
  exact ⟨i, Subtype.ext hi⟩

theorem kernelHaarUniform : TorusFibreSpec.kernelHaarUniform := by
  classical
  intro s m L b hms
  subst m
  obtain ⟨_, r, _, F, _, _, hi⟩ := torusKernelProduct b
  have hindex : L.toAddSubgroup.index = ∏ i, (r i : ℕ) := by simpa using hi
  let : Unique (Torus (s - s)) := ⟨⟨1⟩, fun x => funext fun i => (Fin.cast (Nat.sub_self s) i).elim0⟩
  let e₀ : torusKernel b ≃ (∀ i : Fin s, Fin (r i : ℕ)) :=
    F.toEquiv.trans ((Equiv.prodUnique _ _).trans
      (Equiv.piCongrRight fun i => (circleRootEquiv (r i)).symm))
  let : Fintype (torusKernel b) := Fintype.ofEquiv _ e₀.symm
  have hcard : Fintype.card (torusKernel b) = L.toAddSubgroup.index := by
    rw [Fintype.card_congr e₀, Fintype.card_pi, hindex]
    simp
  let e : Fin L.toAddSubgroup.index ≃ torusKernel b :=
    (finCongr hcard.symm).trans (Fintype.equivFin _).symm
  refine ⟨e, ?_⟩
  let μ := kernelHaar b
  let : μ.IsHaarMeasure := (kernelHaarProbability b).1
  let : IsProbabilityMeasure μ := (kernelHaarProbability b).2
  apply Measure.ext_of_singleton
  intro x
  have hmass : (L.toAddSubgroup.index : ℝ≥0∞) * μ {x} = 1 := by
    calc
      _ = ∑ y : torusKernel b, μ {x} := by simp [hcard]
      _ = ∑ y : torusKernel b, μ {y} := Finset.sum_congr rfl fun y _ =>
        (Measure.haar_singleton μ x).trans (Measure.haar_singleton μ y).symm
      _ = 1 := by rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  have hn : L.toAddSubgroup.index ≠ 0 := by
    rw [← hcard]
    exact Fintype.card_ne_zero
  have hmass' : μ {x} = (L.toAddSubgroup.index : ℝ≥0∞)⁻¹ := by
    have hn' : (L.toAddSubgroup.index : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
    calc
      μ {x} = (L.toAddSubgroup.index : ℝ≥0∞)⁻¹ *
          ((L.toAddSubgroup.index : ℝ≥0∞) * μ {x}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hn' (by simp), one_mul]
      _ = _ := by rw [hmass, mul_one]
  have hdirac : (∑ j, Measure.dirac (e j)) {x} = 1 := by
    rw [Measure.finsetSum_apply]
    rw [Finset.sum_eq_single (e.symm x)]
    · simp
    · intro j _ hj
      have hne : e j ≠ x := fun he => hj (e.injective (he.trans (e.apply_symm_apply x).symm))
      simp [Measure.dirac_apply', hne]
    · simp
  rw [Measure.smul_apply, hdirac, smul_eq_mul, mul_one]
  exact hmass'


private theorem torusLaw_eq_of_fourier {s : ℕ} (μ ν : ProbabilityMeasure (Torus s))
    (h : ∀ v, torusFourierMoment μ v = torusFourierMoment ν v) : μ = ν := by
  classical
  apply (FourierTests.torusLaw_eq_iff_moments μ ν).mpr
  intro H a
  let v (i : Fin s) := if i ∈ H then a i else 0
  have hm (x : Torus s) : (torusCharacter v x : ℂ) =
      ShiftLimits.MomentsSpec.circleMonomial H a x := by
    change Circle.coeHom (∏ i, x i ^ v i) = ∏ i ∈ H, (x i : ℂ) ^ a i
    rw [map_prod]
    have hfactor (i : Fin s) : Circle.coeHom (x i ^ v i) =
        if i ∈ H then (x i : ℂ) ^ a i else 1 := by
      by_cases hi : i ∈ H <;> simp [v, hi, map_zpow]
      rfl
    simp_rw [hfactor, ← Finset.prod_filter]
    simp
  simpa only [torusFourierMoment, NoiseSpec.torusFourierMoment,
    ShiftLimits.TorusTestsSpec.moment, hm] using h v

private theorem torusFourierMoment_rotate {s : ℕ} (μ : ProbabilityMeasure (Torus s))
    (x : Torus s) (v : ExponentVector s) :
    torusFourierMoment (rotateTorusLaw x μ) v =
      (torusCharacter v x : ℂ) * torusFourierMoment μ v := by
  have hm : Measurable (fun z : Torus s => x * z) := measurable_const.mul measurable_id
  have hc : Continuous (fun z : Torus s => (torusCharacter v z : ℂ)) :=
    continuous_subtype_val.comp (character_continuous v)
  unfold torusFourierMoment NoiseSpec.torusFourierMoment rotateTorusLaw NoiseSpec.rotateTorusLaw
  rw [ProbabilityMeasure.toMeasure_map, integral_map hm.aemeasurable hc.aestronglyMeasurable]
  simp only [character_mul, Circle.coe_mul, integral_const_mul]

theorem torusStabilizerAnnihilator : TorusFibreSpec.torusStabilizerAnnihilator := by
  intro s ρ
  ext x
  change rotateTorusLaw x ρ = ρ ↔
    ∀ v ∈ Submodule.span ℤ {v | torusFourierMoment ρ v ≠ 0}, torusCharacter v x = 1
  constructor
  · intro hx v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      have he := torusFourierMoment_rotate ρ x v
      rw [hx] at he
      exact Subtype.ext ((mul_eq_right₀ (show torusFourierMoment ρ v ≠ 0 from hv)).mp he.symm)
    | zero => exact character_zero x
    | add u v _ _ hu hv => rw [character_add, hu, hv, mul_one]
    | smul k v _ hv => rw [character_smul, hv, one_zpow]
  · intro hx
    apply torusLaw_eq_of_fourier
    intro v
    rw [torusFourierMoment_rotate]
    by_cases h : torusFourierMoment ρ v = 0
    · rw [h, mul_zero]
    · rw [hx v (Submodule.subset_span h), Circle.coe_one, one_mul]

theorem torusStabilizerTrivial : TorusFibreSpec.torusStabilizerTrivial := by
  classical
  intro s ρ
  let L : Submodule ℤ (ExponentVector s) :=
    Submodule.span ℤ {v | torusFourierMoment ρ v ≠ 0}
  change torusStabilizer ρ = {1} ↔ L = ⊤
  obtain ⟨m, ⟨b⟩⟩ := finiteLatticeBasis L
  have hker : torusStabilizer ρ = (torusKernel b : Set (Torus s)) := by
    change NoiseSpec.torusStabilizer ρ = _
    rw [torusStabilizerAnnihilator]
    ext x
    constructor
    · intro hx
      change torusProjection b x = 1
      funext i
      exact hx _ (b i).property
    · intro hx v hv
      exact (torusKernelAnnihilator b v).mpr hv x hx
  rw [hker]
  constructor
  · intro h
    apply top_unique
    intro v _
    apply (torusKernelAnnihilator b v).mp
    intro x hx
    change x ∈ (torusKernel b : Set (Torus s)) at hx
    rw [h, Set.mem_singleton_iff] at hx
    simp [hx, NoiseSpec.torusCharacter]
  · intro h
    ext x
    change x ∈ torusKernel b ↔ x = 1
    constructor
    · intro hx
      funext i
      have hi : Pi.single i (1 : ℤ) ∈ L := by simp [h]
      have he := (torusKernelAnnihilator b _).mpr hi x hx
      change torusCharacter (Pi.single i 1) x = 1 at he
      simpa only [character_single, zpow_one, Pi.one_apply] using he
    · rintro rfl
      exact (torusKernel b).one_mem

end
end ComplexShiftLimits
