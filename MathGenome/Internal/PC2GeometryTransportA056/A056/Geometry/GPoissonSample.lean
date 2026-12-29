import Mathlib.MeasureTheory.Function.Floor
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GPoissonSample
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GPoissonData

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace A056
universe u
variable {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {γ : ℝ≥0}
    {η : Ω → PointConfig d} {W : Set (E d)}

private lemma poisson_second (r : ℝ≥0) :
    (∫⁻ n, (n : ℝ≥0∞) * ↑(n - 1) ∂poissonMeasure r) = (r : ℝ≥0∞)^2 := by
  have one : ∑' n : ℕ, poissonMeasure r {n} = 1 := by
    simpa using (lintegral_countable' (μ := poissonMeasure r) (fun _ => (1 : ℝ≥0∞))).symm
  rw [lintegral_countable', tsum_eq_zero_add' ENNReal.summable,
    tsum_eq_zero_add' (f := fun n : ℕ => ((↑(n+1) : ℝ≥0∞) * ↑(n+1-1)) *
      poissonMeasure r {n+1}) ENNReal.summable]
  simp only [Nat.cast_zero, zero_mul, Nat.add_sub_cancel, Nat.sub_self, mul_zero, zero_add]
  conv_rhs => rw [← mul_one ((r : ℝ≥0∞)^2), ← one, ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [poissonMeasure_singleton, poissonMeasure_singleton]
  have e : (↑(n+1+1) : ℝ) * ↑(n+1) *
      (Real.exp (-r) * (r : ℝ)^(n+1+1) / (n+1+1).factorial) =
      (r : ℝ)^2 * (Real.exp (-r) * (r : ℝ)^n / n.factorial) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    field_simp
  have h := congrArg ENNReal.ofReal e
  simp only [ENNReal.ofReal_mul (by positivity : 0 ≤ (↑(n+1+1) : ℝ) * ↑(n+1)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (↑(n+1+1) : ℝ)),
    ENNReal.ofReal_mul (by positivity : 0 ≤ (r : ℝ)^2),
    ENNReal.ofReal_pow r.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast] at h
  exact h

theorem factorial_moment (h : IsHomogeneousPoisson P γ η) {W : Set (E d)}
    (hw : MeasurableSet W) (hb : Bornology.IsBounded W) :
    (∫⁻ w, (pointCount (η w) W : ℝ≥0∞) * ↑(pointCount (η w) W - 1) ∂P) =
      ((γ : ℝ≥0∞) * euclideanVolume d W)^2 := by
  rw [(h.2.2.2.1 W hw hb).lintegral_comp
    (f := fun n => (n : ℝ≥0∞) * ↑(n-1)) (measurable_of_countable _).aemeasurable,
    poisson_second, ENNReal.coe_mul, ENNReal.coe_toNNReal hb.measure_lt_top.ne]

private lemma count_meas (h : IsHomogeneousPoisson P γ η) (hw : MeasurableSet W) :
    Measurable (fun w => pointCount (η w) W) :=
  ((Measure.measurable_coe hw).comp (measurable_subtype_coe.comp h.2.2.1)).ennreal_toReal.nat_floor

private lemma count_mass (h : IsHomogeneousPoisson P γ η)
    (hw : MeasurableSet W) (hb : Bornology.IsBounded W) (m : ℕ) :
    (P {w | pointCount (η w) W = m}).toReal =
      Real.exp (-(γ * (euclideanVolume d).real W)) *
      ((γ : ℝ) * (euclideanVolume d).real W)^m / m.factorial := by
  rw [(h.2.2.2.1 W hw hb).measure_eq (p := fun x => x = m) (measurableSet_singleton m)]
  exact poissonMeasure_real_singleton _ _

private lemma mass_pos (h : IsHomogeneousPoisson P γ η)
    (hw : MeasurableSet W) (hb : Bornology.IsBounded W)
    (hp : 0 < γ * (euclideanVolume d W).toNNReal) (m : ℕ) :
    P {w | pointCount (η w) W = m} ≠ 0 := by
  rw [(h.2.2.2.1 W hw hb).measure_eq (p := fun x => x = m) (measurableSet_singleton m)]
  exact fun he => (poissonMeasure_real_singleton_pos m hp).ne' (congrArg ENNReal.toReal he)

private lemma ratios {n : ℕ} (a : Fin n → ℝ) (k : Fin n → ℕ)
    (t g : ℝ) (ht : ∑ i, a i = t) (hp : 0 < g * t) :
    (Real.exp (-(g*t)) * (g*t)^(∑ i, k i) / (∑ i, k i).factorial)⁻¹ *
      ∏ i, (Real.exp (-(g*a i)) * (g*a i)^k i / (k i).factorial) =
      ((∑ i, k i).factorial : ℝ) * ∏ i, ((a i/t)^k i / (k i).factorial) := by
  have ht0 : t ≠ 0 := right_ne_zero_of_mul hp.ne'
  have e (i : Fin n) : g*a i = g*t*(a i/t) := by field_simp
  simp_rw [mul_div_assoc, Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ht]
  have e' (i : Fin n) : (g*a i)^k i / (k i).factorial =
      (g*t)^k i * ((a i/t)^k i / (k i).factorial) := by rw [e, mul_pow, mul_div_assoc]
  simp_rw [e', Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  field_simp

theorem conditional_multinomial (h : IsHomogeneousPoisson P γ η) {W : Set (E d)}
    (hw : MeasurableSet W) (hb : Bornology.IsBounded W)
    (hp : 0 < γ * (euclideanVolume d W).toNNReal)
    (m n : ℕ) (A : Fin n → Set (E d)) (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (hu : (⋃ i, A i) = W)
    (k : Fin n → ℕ) :
    (ProbabilityTheory.cond P {w | pointCount (η w) W = m}).real
        {w | ∀ i, pointCount (η w) (A i) = k i} =
      if ∑ i, k i = m then
        (m.factorial : ℝ) * ∏ i,
          (((euclideanVolume d).real (A i) / (euclideanVolume d).real W) ^ k i /
            (k i).factorial)
      else 0 := by
  have b (i) : Bornology.IsBounded (A i) :=
    hb.subset (hu ▸ Set.subset_iUnion A i : A i ⊆ W)
  have sum (w : Ω) (he : ∀ i, pointCount (η w) (A i) = k i) :
      pointCount (η w) W = ∑ i, k i := by
    apply Nat.cast_injective (R := ℝ≥0∞)
    rw [pointCount_cast _ hw hb, ← hu, measure_iUnion hd ha, tsum_fintype, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← he, pointCount_cast _ (ha i) (b i)]
  rw [measureReal_def, cond_apply (s := {w | pointCount (η w) W = m}) ((count_meas h hw) (measurableSet_singleton m))]
  split_ifs with hm
  · subst m
    have sub : {w | ∀ i, pointCount (η w) (A i) = k i} ⊆ {w | pointCount (η w) W = ∑ i, k i} := fun w he => sum w he
    rw [Set.inter_eq_self_of_subset_right sub,
      Set.setOf_forall, (h.2.2.2.2 n A ha b hd).meas_iInter (s := fun i => {w | pointCount (η w) (A i) = k i})
        (fun i => ⟨{k i}, measurableSet_singleton _, rfl⟩),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_prod, count_mass h hw hb]
    simp_rw [fun i => count_mass h (ha i) (b i) (k i)]
    apply ratios
    · rw [← hu, measureReal_iUnion_fintype hd ha (fun i => (b i).measure_lt_top.ne)]
    · exact (show 0 < ((γ * (euclideanVolume d W).toNNReal : ℝ≥0) : ℝ) from hp)
  · erw [Set.disjoint_iff_inter_eq_empty.mp
      (Set.disjoint_left.mpr fun w he hf => hm ((sum w hf).symm.trans he))]
    simp

private lemma restrict_meas (hw : MeasurableSet W) :
    Measurable (fun μ : Measure (E d) => μ.restrict W) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [Measure.restrict_apply hs]
  exact Measure.measurable_coe (hs.inter hw)

private lemma eval_ext (R S : Measure (Measure (E d))) [IsProbabilityMeasure R]
    [IsProbabilityMeasure S]
    (h : ∀ (ι : Type) [Fintype ι] (B : ι → Set (E d)), (∀ i, MeasurableSet (B i)) →
      R.map (fun μ i => μ (B i)) = S.map (fun μ i => μ (B i))) : R = S := by
  let C : Set (Set (Measure (E d))) := {s | ∃ (ι : Type) (_ : Fintype ι)
    (B : ι → Set (E d)), (∀ i, MeasurableSet (B i)) ∧
    ∃ t : Set (ι → ℝ≥0∞), MeasurableSet t ∧ s = (fun μ : Measure (E d) => fun i => μ (B i)) ⁻¹' t}
  refine ext_of_generate_finite C ?_ ?_ ?_ (by simp)
  · apply le_antisymm
    · apply iSup₂_le
      intro s hs
      apply Measurable.comap_le
      intro t ht
      exact MeasurableSpace.measurableSet_generateFrom
        (show _ ∈ C from ⟨Unit, inferInstance, fun _ => s, fun _ => hs,
          (fun x => x ()) ⁻¹' t, measurable_pi_apply () ht, rfl⟩)
    · apply MeasurableSpace.generateFrom_le
      rintro _ ⟨ι, _, B, hb, t, ht, rfl⟩
      exact (Measurable.of_eval fun i => Measure.measurable_coe (hb i)) ht
  · rintro _ ⟨ι, fi, B, hb, t, ht, rfl⟩ _ ⟨κ, fk, D, hd, u, hu, rfl⟩ _
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim B D, ?_,
      ((fun x i => x (Sum.inl i)) ⁻¹' t ∩ (fun x i => x (Sum.inr i)) ⁻¹' u), ?_, rfl⟩
    · rintro (i|j)
      exact hb i
      exact hd j
    · exact ((Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i)) ht).inter
        ((Measurable.of_eval fun j => measurable_pi_apply (Sum.inr j)) hu)
  · rintro _ ⟨ι, fi, B, hb, t, ht, rfl⟩
    have me : Measurable (fun μ : Measure (E d) => fun i => μ (B i)) :=
      Measurable.of_eval fun i => Measure.measurable_coe (hb i)
    rw [← Measure.map_apply me ht, ← Measure.map_apply (μ := S) me ht, h ι B hb]

theorem partition_ext (hw : MeasurableSet W)
    (R S : Measure (Measure (E d))) (hr : IsProbabilityMeasure R) (hs : IsProbabilityMeasure S)
    (h : ∀ (n : ℕ) (A : Fin n → Set (E d)), (∀ i, MeasurableSet (A i)) →
      Pairwise (Function.onFun Disjoint A) → (⋃ i, A i) = W →
      R.map (fun μ i => μ (A i)) = S.map (fun μ i => μ (A i))) :
    R.map (fun μ => μ.restrict W) = S.map (fun μ => μ.restrict W) := by
  classical
  have := (Measure.isProbabilityMeasure_map_iff (μ := R) (restrict_meas hw).aemeasurable).mpr inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := S) (restrict_meas hw).aemeasurable).mpr inferInstance
  apply eval_ext
  intro ι fi B hb
  let n := Fintype.card (ι → Bool)
  let e : Fin n ≃ (ι → Bool) := (Fintype.equivFin _).symm
  let f : E d → ι → Bool := fun x i => if x ∈ B i then true else false
  have mf : Measurable f := Measurable.of_eval fun i =>
    Measurable.ite (hb i) measurable_const measurable_const
  let A (j : Fin n) := W ∩ f ⁻¹' {e j}
  have ha (j) : MeasurableSet (A j) := hw.inter (mf (measurableSet_singleton _))
  have hd : Pairwise (Function.onFun Disjoint A) := fun i j hij =>
    Set.disjoint_left.mpr fun x hx hy => hij (e.injective
      ((show f x = e i from hx.2).symm.trans hy.2))
  have hu : (⋃ j, A j) = W := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_, hx⟩ => hx.1, fun hx => ⟨e.symm (f x), hx, (e.apply_symm_apply _).symm⟩⟩
  let g (v : Fin n → ℝ≥0∞) (i : ι) := ∑ j, if e j i then v j else 0
  have mg : Measurable g := by
    refine Measurable.of_eval fun i => Finset.measurable_fun_sum _ fun j _ => ?_
    by_cases hj : e j i = true
    · simpa only [hj, ite_true] using (measurable_pi_apply (X := fun _ : Fin n => ℝ≥0∞) j)
    · simp only [hj]; exact measurable_const
  have eq : (fun μ : Measure (E d) => fun i => μ (B i)) ∘ (fun μ : Measure (E d) => μ.restrict W) =
      g ∘ (fun μ : Measure (E d) => fun j => μ (A j)) := by
    funext μ i
    let D (j : Fin n) := if e j i then A j else ∅
    have dd (j) : D j ⊆ A j := by unfold D; split <;> simp
    have du : B i ∩ W = ⋃ j, D j := by
      ext x
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨hx, hy⟩
        refine ⟨e.symm (f x), ?_⟩
        have he : e (e.symm (f x)) i = true := by simp [f, hx]
        rw [show D _ = _ from if_pos he]
        exact ⟨hy, (e.apply_symm_apply _).symm⟩
      · rintro ⟨j, hj⟩
        obtain ⟨hy, he⟩ := dd j hj
        change f x = e j at he
        unfold D at hj
        split at hj
        next hji => exact ⟨by rw [← he] at hji; simpa [f] using hji, hy⟩
        next => contradiction
    have dis : Pairwise (Function.onFun Disjoint D) :=
      fun j k hjk => (hd hjk).mono (dd j) (dd k)
    simp only [Function.comp_apply, g, Measure.restrict_apply (hb i), du,
      measure_iUnion dis (fun j => by unfold D; split; exact ha j; exact MeasurableSet.empty),
      tsum_fintype]
    apply Finset.sum_congr rfl
    intro j _
    unfold D
    split <;> simp
  have me : Measurable (fun μ : Measure (E d) => fun i => μ (B i)) := Measurable.of_eval fun i => Measure.measurable_coe (hb i)
  have ma : Measurable (fun μ : Measure (E d) => fun i => μ (A i)) := Measurable.of_eval fun i => Measure.measurable_coe (ha i)
  rw [Measure.map_map me (restrict_meas hw), Measure.map_map me (restrict_meas hw),
    eq, ← Measure.map_map mg ma, ← Measure.map_map mg ma, h n A ha hd hu]

private def multi {n : ℕ} (p : Fin n → ℝ) (m : ℕ) (k : Fin n → ℕ) :=
  if ∑ i, k i = m then (m.factorial : ℝ) * ∏ i, p i ^ k i / (k i).factorial else 0

private def dec {n : ℕ} (k : Fin n → ℕ) (i j : Fin n) := k j - if j = i then 1 else 0

private lemma multi_succ {n : ℕ} (p : Fin n → ℝ) (m : ℕ) (k : Fin n → ℕ) :
    (∑ i, p i * (if k i = 0 then 0 else multi p m (dec k i))) = multi p (m+1) k := by
  let a (v : Fin n → ℕ) (i : Fin n) := p i ^ v i / (v i).factorial
  have step (i : Fin n) :
      p i * (if k i = 0 then 0 else multi p m (dec k i)) =
        (k i : ℝ) * (if ∑ j, k j = m+1 then (m.factorial : ℝ) * ∏ j, a k j else 0) := by
    by_cases hi : k i = 0
    · simp [hi]
    have sum : ∑ j, k j = (∑ j, dec k i j) + 1 := by
      rw [← Finset.add_sum_erase _ k (Finset.mem_univ i),
        ← Finset.add_sum_erase _ (dec k i) (Finset.mem_univ i)]
      have he : ∑ j ∈ Finset.univ.erase i, dec k i j = ∑ j ∈ Finset.univ.erase i, k j :=
        Finset.sum_congr rfl fun j hj => by simp [dec, (Finset.mem_erase.mp hj).1]
      rw [he]; simp only [dec, ↓reduceIte]; omega
    simp only [hi, ↓reduceIte, multi, sum, Nat.add_right_cancel_iff]
    split
    · change p i * (_ * ∏ j, a (dec k i) j) = _
      rw [← Finset.mul_prod_erase _ (a (dec k i)) (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (a k) (Finset.mem_univ i)]
      have he : ∏ j ∈ Finset.univ.erase i, a (dec k i) j = ∏ j ∈ Finset.univ.erase i, a k j :=
        Finset.prod_congr rfl fun j hj => by simp [a, dec, (Finset.mem_erase.mp hj).1]
      have mul : p i * a (dec k i) i = (k i : ℝ) * a k i := by
        simp only [a, dec, ↓reduceIte]
        cases hk : k i with
        | zero => contradiction
        | succ l =>
          rw [Nat.succ_sub_one, Nat.factorial_succ, pow_succ, Nat.cast_mul]
          field_simp
      rw [he]
      linear_combination (m.factorial * ∏ j ∈ Finset.univ.erase i, a k j) * mul
    · simp
  simp_rw [step, ← Finset.sum_mul, ← Nat.cast_sum]
  unfold multi
  split <;> rename_i h
  · rw [h, Nat.factorial_succ, Nat.cast_mul, mul_assoc]
  · simp

open scoped Classical in
private def occ {m : ℕ} (x : Fin m → E d) (B : Set (E d)) : ℕ :=
  ∑ j, if x j ∈ B then 1 else 0

private lemma occ_meas {m : ℕ} {B : Set (E d)} (hb : MeasurableSet B) :
    Measurable (fun x : Fin m → E d => occ x B) := by
  classical
  exact Finset.measurable_fun_sum _ fun j _ =>
    Measurable.ite (measurable_pi_apply j hb) measurable_const measurable_const

private lemma iid_multi (ν : Measure (E d)) [IsProbabilityMeasure ν]
    {n : ℕ} (A : Fin n → Set (E d)) (ha : ∀ i, MeasurableSet (A i))
    (hd : Pairwise (Function.onFun Disjoint A)) (hu : ∀ᵐ x ∂ν, x ∈ ⋃ i, A i)
    (m : ℕ) (k : Fin n → ℕ) :
    (Measure.pi (fun _ : Fin m => ν)).real {x | ∀ i, occ x (A i) = k i} =
      multi (fun i => ν.real (A i)) m k := by
  classical
  induction m generalizing k with
  | zero =>
    by_cases hk : ∀ i, k i = 0
    · simp [occ, hk, multi]
    · have h0 : ¬ ∑ i, k i = 0 := by simpa [Finset.sum_eq_zero_iff_of_nonneg] using hk
      simp [occ, multi, h0, show ¬ ∀ i, 0 = k i from fun he => hk (fun i => (he i).symm)]
  | succ m ih =>
    let R := Measure.pi (fun _ : Fin m => ν)
    let T (i : Fin n) : Set (Fin m → E d) :=
      if k i = 0 then ∅ else {x | ∀ j, occ x (A j) = dec k i j}
    have mt (i) : MeasurableSet (T i) := by
      unfold T
      split
      · exact MeasurableSet.empty
      · rw [Set.setOf_forall]
        exact MeasurableSet.iInter fun j => (occ_meas (ha j)) (measurableSet_singleton _)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => E d) 0
    have mp : MeasurePreserving e.symm (ν.prod R) (Measure.pi (fun _ => ν)) :=
      (measurePreserving_piFinSuccAbove (fun _ => ν) 0).symm
    have step (z : E d × (Fin m → E d)) (i) (hi : z.1 ∈ A i) (j) :
        occ (e.symm z) (A j) = (if j = i then 1 else 0) + occ z.2 (A j) := by
      have hx : z.1 ∈ A j ↔ j = i :=
        ⟨fun hj => by by_contra h; exact Set.disjoint_left.mp (hd h) hj hi,
          fun he => he.symm ▸ hi⟩
      simp only [occ, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_zero', Fin.sum_univ_succ, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, hx]
    have eq : e.symm ⁻¹' {x | ∀ j, occ x (A j) = k j} =ᵐ[ν.prod R]
        ⋃ i, A i ×ˢ T i := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu] with z hz
      apply propext
      rw [Set.mem_iUnion] at hz ⊢
      constructor
      · intro he
        obtain ⟨i, hi⟩ := hz
        refine ⟨i, hi, ?_⟩
        change ∀ j, occ (e.symm z) (A j) = k j at he
        simp_rw [step z i hi] at he
        have hn := he i
        simp only [↓reduceIte] at hn
        unfold T; rw [if_neg (by omega : k i ≠ 0)]
        intro j
        unfold dec
        have := he j
        omega
      · rintro ⟨i, hi, ht⟩
        unfold T at ht
        split at ht
        · contradiction
        next hn =>
          intro j
          rw [step z i hi, ht j]
          unfold dec
          by_cases hji : j = i
          · subst j; simp; omega
          · simp [hji]
    have dis : Pairwise (Function.onFun Disjoint (fun i => A i ×ˢ T i)) :=
      fun i j hij => Set.disjoint_left.mpr fun _ hi hj =>
        Set.disjoint_left.mp (hd hij) hi.1 hj.1
    rw [measureReal_def, ← mp.measure_preimage_equiv, ← measureReal_def, measureReal_congr eq,
      measureReal_iUnion_fintype dis (fun i => (ha i).prod (mt i)), ← multi_succ]
    apply Finset.sum_congr rfl
    intro i _
    rw [measureReal_prod_prod]
    unfold T
    split
    · simp
    · rw [ih]

private def empirical {m : ℕ} (x : Fin m → E d) := ∑ i, Measure.dirac (x i)

private lemma empirical_meas {m : ℕ} : Measurable (empirical (d := d) (m := m)) :=
  Finset.measurable_fun_sum _ fun i _ => Measure.measurable_dirac.comp (measurable_pi_apply i)

private lemma empirical_eval {m : ℕ} (x : Fin m → E d) (B : Set (E d)) :
    empirical x B = occ x B := by
  classical
  rw [empirical, Measure.finsetSum_apply, occ, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Measure.dirac_apply]
  by_cases hi : x i ∈ B <;> simp [hi]

private lemma empirical_restrict (hw : MeasurableSet W) (m : ℕ)
    (ν : Measure (E d)) [IsProbabilityMeasure ν] (hu : ∀ᵐ y ∂ν, y ∈ W) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin m => ν), (empirical x).restrict W = empirical x := by
  have hall : ∀ᵐ x ∂Measure.pi (fun _ : Fin m => ν), ∀ i, x i ∈ W :=
    ae_all_iff.mpr fun i => Measure.tendsto_eval_ae_ae.eventually hu
  filter_upwards [hall] with x hx
  ext s hs
  rw [Measure.restrict_apply hs, empirical_eval, empirical_eval]
  congr 1
  unfold occ
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : x j ∈ s
  · rw [if_pos (Set.mem_inter hj (hx j)), if_pos hj]
  · rw [if_neg (fun hh => hj hh.1), if_neg hj]

theorem conditional_sample (h : IsHomogeneousPoisson P γ η) {W : Set (E d)}
    (hw : MeasurableSet W) (hb : Bornology.IsBounded W)
    (hp : 0 < γ * (euclideanVolume d W).toNNReal) (m : ℕ) :
    P {w | pointCount (η w) W = m} ≠ 0 ∧
    HasLaw (fun w => (η w).val.restrict W)
      ((Measure.pi (fun _ : Fin m => ProbabilityTheory.cond (euclideanVolume d) W)).map
        (fun x => ∑ i, Measure.dirac (x i)))
      (ProbabilityTheory.cond P {w | pointCount (η w) W = m}) := by
  have hz := mass_pos h hw hb hp m
  let ν := ProbabilityTheory.cond (euclideanVolume d) W
  have hv : euclideanVolume d W ≠ 0 := by
    intro he; simp [he] at hp
  haveI : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite hv hb.measure_lt_top.ne
  haveI := h.2.1
  let R := ProbabilityTheory.cond P {w | pointCount (η w) W = m}
  haveI : IsProbabilityMeasure R := cond_isProbabilityMeasure hz
  let S := Measure.pi (fun _ : Fin m => ν)
  let Y := fun w => (η w).val
  have my : Measurable Y := measurable_subtype_coe.comp h.2.2.1
  have me : Measurable (empirical (d := d) (m := m)) := empirical_meas
  refine ⟨hz, ((restrict_meas hw).comp my).aemeasurable, ?_⟩
  change R.map ((fun μ : Measure (E d) => μ.restrict W) ∘ Y) = S.map empirical
  have eu : ∀ᵐ y ∂ν, y ∈ W := ae_cond_mem hw
  rw [← Measure.map_map (restrict_meas hw) my]
  refine (partition_ext hw _ (S.map empirical)
    ((Measure.isProbabilityMeasure_map_iff my.aemeasurable).mpr inferInstance)
    ((Measure.isProbabilityMeasure_map_iff me.aemeasurable).mpr inferInstance) ?_).trans ?_
  swap
  · rw [Measure.map_map (restrict_meas hw) me]
    exact Measure.map_congr (empirical_restrict hw m ν eu)
  intro n A ha hd hu
  have sub (i) : A i ⊆ W := hu ▸ Set.subset_iUnion A i
  let U := fun w i => pointCount (η w) (A i)
  let V := fun x : Fin m → E d => fun i => occ x (A i)
  have mu : Measurable U := Measurable.of_eval fun i => count_meas h (ha i)
  have mv : Measurable V := Measurable.of_eval fun i => occ_meas (ha i)
  have laws : R.map U = S.map V := by
    apply Measure.ext_of_singleton
    intro k
    rw [Measure.map_apply mu (measurableSet_singleton _), Measure.map_apply mv (measurableSet_singleton _)]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    have eq (i) : ν.real (A i) = (euclideanVolume d).real (A i) / (euclideanVolume d).real W := by
      rw [measureReal_def, cond_apply hw, Set.inter_eq_self_of_subset_right (sub i),
        ENNReal.toReal_mul, ENNReal.toReal_inv, mul_comm, div_eq_mul_inv]
      rfl
    have he := iid_multi ν A ha hd (by rw [hu]; exact eu) m k
    simp_rw [eq] at he
    rw [show U ⁻¹' {k} = {w | ∀ i, pointCount (η w) (A i) = k i} by ext; exact funext_iff,
        show V ⁻¹' {k} = {x : Fin m → E d | ∀ i, occ x (A i) = k i} by ext; exact funext_iff]
    exact (conditional_multinomial h hw hb hp m n A ha hd hu k).trans he.symm
  let c := fun v : Fin n → ℕ => fun i => (v i : ℝ≥0∞)
  have mc : Measurable c := measurable_of_countable _
  have ma : Measurable (fun μ : Measure (E d) => fun i => μ (A i)) :=
    Measurable.of_eval fun i => Measure.measurable_coe (ha i)
  rw [Measure.map_map ma my, Measure.map_map ma me]
  have he := congrArg (Measure.map c) laws
  rw [Measure.map_map mc mu, Measure.map_map mc mv] at he
  convert he using 2
  · funext w i; exact (pointCount_cast _ (ha i) (hb.subset (sub i))).symm
  · funext x i; exact empirical_eval x _

private lemma iid_inj (ν : Measure (E d)) [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (m : ℕ) : ∀ᵐ x ∂Measure.pi (fun _ : Fin m => ν), Function.Injective x := by
  let R := Measure.pi (fun _ : Fin m => ν)
  suffices ∀ᵐ x ∂R, ∀ i j, x i = x j → i = j from this.mono fun _ hx _ _ => hx _ _
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ => hij
  have ind : IndepFun (fun x => x i) (fun x => x j) R :=
    (iIndepFun_pi (μ := fun _ : Fin m => ν) (X := fun _ => id)
      (fun _ => aemeasurable_id)).indepFun hij
  have ev (l : Fin m) : R.map (fun x => x l) = ν :=
    (measurePreserving_eval (fun _ : Fin m => ν) l).map_eq
  have hmap := ind.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
      (measurable_pi_apply j).aemeasurable
  rw [ev, ev] at hmap
  have hzero : (ν.prod ν) (Set.diagonal (E d)) = 0 := by
    rw [Measure.prod_apply measurableSet_diagonal]
    have pre (x : E d) : Prod.mk x ⁻¹' Set.diagonal (E d) = {x} := by
      ext y; exact eq_comm
    simp [pre]
  rw [← hmap, Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    measurableSet_diagonal] at hzero
  exact (show ∀ᵐ x ∂R, x i ≠ x j from ae_iff.mpr (by simp only [not_not]; exact hzero)).mono
    fun x hx he => (hx he).elim

open TopologicalSpace Filter

private def separated (μ : Measure (E d)) : Prop :=
  ∃ n : ℕ, ∀ j : ℕ, μ (Metric.ball (denseSeq (E d) j) (1 / ((n : ℝ) + 1))) ≤ 1

private lemma separated_meas : MeasurableSet {μ : Measure (E d) | separated μ} := by
  unfold separated
  rw [Set.setOf_exists]
  apply MeasurableSet.iUnion
  intro n
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le (Measure.measurable_coe measurableSet_ball) measurable_const

private lemma empirical_sep {m : ℕ} {x : Fin m → E d} (hx : Function.Injective x) :
    separated (empirical x) := by
  classical
  have small : ∀ᶠ n : ℕ in atTop, ∀ i j, i ≠ j →
      2 * (1 / ((n : ℝ)+1)) < dist (x i) (x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    have hp := dist_pos.mpr (hx.ne hij)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hp)
    filter_upwards [eventually_ge_atTop n] with k hk _
    have le : 1 / ((k : ℝ)+1) ≤ 1 / ((n : ℝ)+1) := by gcongr
    linarith
  obtain ⟨n, hn⟩ := small.exists
  refine ⟨n, fun j => ?_⟩
  rw [empirical_eval, Nat.cast_le_one]
  simp only [occ, Finset.sum_boole, Nat.cast_id, Finset.card_le_one, Finset.mem_filter, Finset.mem_univ,
    true_and, Metric.mem_ball]
  intro i hi k hk
  by_contra he
  have ht := dist_triangle_right (x i) (x k) (denseSeq (E d) j)
  linarith [hn i k he]

private lemma separated_singleton {μ : Measure (E d)} (hs : separated μ) (x : E d) :
    μ {x} ≤ 1 := by
  obtain ⟨n, hn⟩ := hs
  obtain ⟨j, hj⟩ := (denseRange_denseSeq (E d)).exists_dist_lt x
    (show 0 < 1 / ((n : ℝ)+1) by positivity)
  exact le_trans (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball.mpr hj))) (hn j)

private lemma simple_window (h : IsHomogeneousPoisson P γ η)
    (hw : MeasurableSet W) (hb : Bornology.IsBounded W) :
    ∀ᵐ w ∂P, ∀ x ∈ W, (η w).val {x} ≤ 1 := by
  haveI := h.2.1
  rcases eq_or_lt_of_le (show 0 ≤ γ * (euclideanVolume d W).toNNReal from bot_le) with he|hp
  · have hz : ∀ᵐ w ∂P, pointCount (η w) W = 0 := by
      apply (mem_ae_iff_prob_eq_one
        (show MeasurableSet {w | pointCount (η w) W = 0} from
          count_meas h hw (measurableSet_singleton 0))).mpr
      rw [(h.2.2.2.1 W hw hb).measure_eq (p := fun x => x = 0) (measurableSet_singleton _),
        ← he]
      change poissonMeasure 0 {0} = 1
      simp [poissonMeasure_singleton]
    filter_upwards [hz] with w hw0 x hx
    apply le_trans (measure_mono (Set.singleton_subset_iff.mpr hx))
    rw [← pointCount_cast _ hw hb, hw0]
    simp
  haveI : NeZero d := ⟨Nat.ne_of_gt h.1⟩
  let ν := ProbabilityTheory.cond (euclideanVolume d) W
  have hv : euclideanVolume d W ≠ 0 := by intro he; simp [he] at hp
  haveI : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite hv hb.measure_lt_top.ne
  haveI : NullSingletonClass ν := by
    constructor
    intro x
    unfold ν; rw [cond_apply hw, measure_mono_null Set.inter_subset_right (measure_singleton x), mul_zero]
  have step (m : ℕ) : ∀ᵐ w ∂P, pointCount (η w) W = m → separated ((η w).val.restrict W) := by
    have law := (conditional_sample h hw hb hp m).2
    have hm : MeasurableSet {w | pointCount (η w) W = m} :=
      count_meas h hw (measurableSet_singleton _)
    apply (ae_restrict_iff' hm).mp
    apply (Measure.ae_ennreal_smul_measure_iff
      (ENNReal.inv_ne_zero.mpr (measure_ne_top P {w | pointCount (η w) W = m}))).mp
    apply ae_of_ae_map law.aemeasurable (p := separated)
    rw [law.map_eq]
    apply (ae_map_iff empirical_meas.aemeasurable separated_meas).mpr
    exact (iid_inj ν m).mono fun x hx => empirical_sep hx
  filter_upwards [ae_all_iff.mpr step] with w hw' x hx
  have hh := separated_singleton (hw' _ rfl) x
  rwa [Measure.restrict_apply (measurableSet_singleton _),
    Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hx)] at hh

theorem poisson_simple (h : IsHomogeneousPoisson P γ η) :
    ∀ᵐ w ∂P, ∀ x : E d, (η w).val {x} ≤ 1 := by
  have step (n : ℕ) := simple_window h
    (W := Metric.ball 0 (n : ℝ)) measurableSet_ball Metric.isBounded_ball
  filter_upwards [ae_all_iff.mpr step] with w hw x
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x 0)
  exact hw n x (Metric.mem_ball.mpr hn)

end A056
