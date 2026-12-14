import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZCount
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Analysis.SpecificLimits.Normed
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.ZCount

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory Module
open private plane quad plane_sq plane_int plane_surjective norm_one_iff_unit
  norm_eq principal_nonzero principal_mul exists_generator sixUnits sixUnits_spec
  sixUnits_residue_injective residue valuation_eq_count from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis

private def planeMap : (Fin 2 → ℝ) →ₗ[ℝ] ℂ where
  toFun x := plane (x 0) (x 1)
  map_add' x y := by simp [plane]; ring
  map_smul' r x := by simp [plane, Complex.real_smul]; ring

private def planeEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] ℂ :=
  LinearEquiv.ofBijective planeMap ⟨by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    have hn := plane_sq (x 0) (x 1)
    change plane (x 0) (x 1) = 0 at hx
    rw [hx, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hn
    unfold quad at hn
    have hs : x 0 ^ 2 + x 1 ^ 2 = 0 := by
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  , fun z => by
    obtain ⟨s, t, h⟩ := plane_surjective z
    exact ⟨![s, t], h⟩⟩

private def cellBasis : Basis (Fin 2) ℝ ℂ := (Pi.basisFun ℝ (Fin 2)).map planeEquiv

private lemma cellBasis_apply : ⇑cellBasis = ![(1 : ℂ), -omega] := by
  funext i
  fin_cases i <;> simp [cellBasis, planeEquiv, planeMap, plane, Pi.basisFun_apply]

private lemma cell_repr (s t : ℝ) : ⇑(cellBasis.repr (plane s t)) = ![s, t] := by
  change ⇑(cellBasis.repr (planeEquiv ![s, t])) = _
  simp only [cellBasis, Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

private lemma lattice_eq_span :
    lattice = (Submodule.span ℤ (Set.range cellBasis) : Set ℂ) := by
  ext z
  rw [SetLike.mem_coe, cellBasis.mem_span_iff_repr_mem ℤ]
  change (∃ x : Integer, embedding x = z) ↔ _
  constructor
  · rintro ⟨⟨m, n⟩, rfl⟩ i
    rw [show embedding (⟨m, n⟩ : Integer) = plane (m : ℝ) ((-n : ℤ) : ℝ) by
      simpa only [neg_neg] using plane_int m (-n)]
    change ∃ k : ℤ, (k : ℝ) = (cellBasis.repr _ : Fin 2 → ℝ) i
    rw [cell_repr]
    fin_cases i
    · exact ⟨m, rfl⟩
    · exact ⟨-n, rfl⟩
  · intro h
    obtain ⟨m, hm⟩ := h 0
    obtain ⟨n, hn⟩ := h 1
    refine ⟨⟨m, -n⟩, cellBasis.repr.injective ?_⟩
    rw [plane_int]
    ext i
    change (cellBasis.repr (plane (m : ℝ) (n : ℝ)) : Fin 2 → ℝ) i = _
    rw [cell_repr]
    fin_cases i
    · exact hm
    · exact hn

private def elementsInDisk (R : ℝ) : Set Integer := {x | ‖embedding x‖ ≤ R}

private lemma elementsInDisk_finite (R : ℝ) : (elementsInDisk R).Finite := by
  have h := ZSpan.setFinite_inter cellBasis
    (s := Metric.closedBall (0 : ℂ) R) Metric.isBounded_closedBall
  rw [← lattice_eq_span] at h
  apply (h.preimage (f := embedding) (show Function.Injective embedding from embedding_injective).injOn).subset
  exact fun x hx => ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using (show ‖embedding x‖ ≤ R from hx),
    ⟨x, rfl⟩⟩

private lemma norm_of_generator (I : NonzeroIdeal) {x : Integer}
    (hx : principal x = I.val) : (idealNorm I : ℝ) = ‖embedding x‖ ^ 2 := by
  have hn : x ≠ 0 := (principal_nonzero x).mp (hx.symm ▸ I.property)
  simpa [idealNorm, hx, normSquared] using Eis.norm_index x hn

theorem ideal_norm_pos (I : NonzeroIdeal) : 0 < idealNorm I := by
  obtain ⟨x, hx⟩ := exists_generator I
  have hn : x ≠ 0 := (principal_nonzero x).mp (hx.symm ▸ I.property)
  have he : embedding x ≠ 0 := fun h =>
    hn (embedding_injective (h.trans embedding.map_zero.symm))
  exact_mod_cast (show 0 < (idealNorm I : ℝ) by
    rw [norm_of_generator I hx]
    positivity)

theorem ideals_up_to_finite : ZCountSpec.finiteStatement := by
  intro Y
  have hinj : Function.Injective normalizedGenerator := by
    intro I J h
    apply Subtype.ext
    rw [← (Eis.normalized_generator_spec I).1.1, ← (Eis.normalized_generator_spec J).1.1, h]
  apply ((elementsInDisk_finite (Real.sqrt Y)).preimage hinj.injOn).subset
  intro I hI
  have he := norm_of_generator I (Eis.normalized_generator_spec I).1.1
  exact Real.le_sqrt_of_sq_le (he.symm.trans_le hI)

private def cell (x : Integer) : Set ℂ :=
  (fun z : ℂ => -embedding x + z) ⁻¹' ZSpan.fundamentalDomain cellBasis

private lemma cell_measurable (x : Integer) : MeasurableSet (cell x) :=
  (ZSpan.fundamentalDomain_measurableSet cellBasis).preimage (measurable_const.add measurable_id)

private lemma cell_measure (x : Integer) : volume.real (cell x) = Real.sqrt 3 / 2 := by
  change (volume ((fun z : ℂ => -embedding x + z) ⁻¹'
    ZSpan.fundamentalDomain cellBasis)).toReal = _
  rw [measure_preimage_add]
  change volume.real (ZSpan.fundamentalDomain cellBasis) = _
  rw [ZSpan.measureReal_fundamentalDomain cellBasis volume Complex.basisOneI]
  have h₁ : volume.real (ZSpan.fundamentalDomain Complex.basisOneI) = 1 := by
    have h := Complex.orthonormalBasisOneI.volume_parallelepiped
    change volume (parallelepiped ⇑Complex.orthonormalBasisOneI.toBasis) = 1 at h
    rw [Complex.toBasis_orthonormalBasisOneI] at h
    rw [measureReal_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped
      Complex.basisOneI volume), h, ENNReal.toReal_one]
  rw [h₁, mul_one, Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, cellBasis_apply, Complex.coe_basisOneI_repr]
  rw [omega_coordinates.2, abs_of_nonneg (by positivity)]

private lemma cell_unique {x y : Integer} {z : ℂ} (hx : z ∈ cell x) (hy : z ∈ cell y) :
    x = y := by
  have hmem (a : Integer) : -embedding a ∈ Submodule.span ℤ (Set.range cellBasis) := by
    apply Submodule.neg_mem
    rw [← SetLike.mem_coe, ← lattice_eq_span]
    exact ⟨a, rfl⟩
  let a : Submodule.span ℤ (Set.range cellBasis) := ⟨-embedding x, hmem x⟩
  let b : Submodule.span ℤ (Set.range cellBasis) := ⟨-embedding y, hmem y⟩
  have ha := (ZSpan.vadd_mem_fundamentalDomain cellBasis a z).mp hx
  have hb := (ZSpan.vadd_mem_fundamentalDomain cellBasis b z).mp hy
  have he := congrArg Subtype.val (ha.trans hb.symm)
  exact embedding_injective (neg_injective he)

private lemma cell_exists (z : ℂ) : ∃ x : Integer, z ∈ cell x := by
  obtain ⟨v, hv, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain cellBasis z
  have hn : -(v : ℂ) ∈ lattice := by
    rw [lattice_eq_span]
    exact Submodule.neg_mem _ v.property
  obtain ⟨x, hx⟩ := hn
  change (v : ℂ) + z ∈ _ at hv
  exact ⟨x, by simpa only [cell, Set.mem_preimage, hx, neg_neg] using hv⟩

private lemma cell_dist {x : Integer} {z : ℂ} (hz : z ∈ cell x) :
    ‖z - embedding x‖ ≤ 2 := by
  have h := ZSpan.norm_fract_le cellBasis (-embedding x + z)
  rw [ZSpan.fract_eq_self.mpr hz, Fin.sum_univ_two, cellBasis_apply] at h
  have ho : ‖omega‖ = 1 := by
    have hq := plane_sq 0 1
    simp [plane, quad] at hq
    rcases hq with hq | hq
    · exact hq
    · linarith [norm_nonneg omega]
  simpa [sub_eq_neg_add, ho, one_add_one_eq_two] using h


private lemma disk_real_volume (R : ℝ) (hR : 0 ≤ R) :
    (volume : Measure ℂ).real (Metric.closedBall 0 R) = Real.pi * R ^ 2 := by
  rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hR]
  simp [mul_comm]

/-- The union of cells anchored in the disk is bounded using radii shifted by two. -/
private lemma disk_count (R : ℝ) (hR : 1 ≤ R) :
    |(Nat.card (elementsInDisk R) : ℝ) * (Real.sqrt 3 / 2) - Real.pi * R ^ 2|
      ≤ 4 * Real.pi * (1 + R) := by
  classical
  let := (elementsInDisk_finite R).fintype
  let U := ⋃ x : elementsInDisk R, cell x.val
  have hup : U ⊆ Metric.closedBall 0 (R + 2) := by
    intro z hz
    obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hz
    have h := norm_add_le (z - embedding x.val) (embedding x.val)
    rw [sub_add_cancel] at h
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [cell_dist hx, (show ‖embedding x.val‖ ≤ R from x.property)]
  have hU : volume.real U = (Nat.card (elementsInDisk R) : ℝ) * (Real.sqrt 3 / 2) := by
    have hm (x : elementsInDisk R) : volume (cell x.val) ≠ ∞ := by
      change volume ((fun z : ℂ => -embedding x.val + z) ⁻¹'
        ZSpan.fundamentalDomain cellBasis) ≠ ∞
      rw [measure_preimage_add]
      exact (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
    rw [measureReal_iUnion_fintype (f := fun x : elementsInDisk R => cell x.val) ?_
      (fun x => cell_measurable x.val) hm, Nat.card_eq_fintype_card]
    · simp [cell_measure]
    · intro x y hxy
      exact Set.disjoint_left.mpr fun z hx hy => hxy (Subtype.ext (cell_unique hx hy))
  have hu := measureReal_mono (μ := volume) hup measure_closedBall_lt_top.ne
  rw [hU, disk_real_volume _ (by linarith)] at hu
  rw [abs_le]
  constructor
  · by_cases h2 : 2 ≤ R
    · have hlo : Metric.closedBall (0 : ℂ) (R - 2) ⊆ U := by
        intro z hz
        obtain ⟨x, hx⟩ := cell_exists z
        have hz' : ‖z‖ ≤ R - 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        have hn := norm_add_le (embedding x - z) z
        rw [sub_add_cancel, norm_sub_rev] at hn
        have hxR : x ∈ elementsInDisk R := by
          change ‖embedding x‖ ≤ R
          linarith [cell_dist hx]
        exact Set.mem_iUnion.mpr ⟨⟨x, hxR⟩, hx⟩
      have hl := measureReal_mono (μ := volume) hlo
        ((measure_mono hup).trans_lt measure_closedBall_lt_top).ne
      rw [hU, disk_real_volume _ (sub_nonneg.mpr h2)] at hl
      nlinarith [Real.pi_pos]
    · have hn : 0 ≤ (Nat.card (elementsInDisk R) : ℝ) * (Real.sqrt 3 / 2) := by positivity
      have hr : R ^ 2 ≤ 4 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hr Real.pi_pos.le,
        mul_nonneg Real.pi_pos.le (show 0 ≤ R by linarith)]
  · nlinarith

private lemma sixUnits_inj : Function.Injective sixUnits := by
  intro i j h
  exact sixUnits_residue_injective (congrArg residue h)

private def elementsOver (Y : ℝ) : Set Integer :=
  {x | x ≠ 0 ∧ ‖embedding x‖ ^ 2 ≤ Y}

/-- The nonzero points of the disk are partitioned into six generators per ideal. -/
private def idealDiskEquiv (Y : ℝ) : (idealsUpTo Y × Fin 6) ≃ elementsOver Y := by
  let f (p : idealsUpTo Y × Fin 6) := normalizedGenerator p.1.val * sixUnits p.2
  have hunit (i : Fin 6) : IsUnit (sixUnits i) := (sixUnits_spec _).2 ⟨i, rfl⟩
  have hgen (p : idealsUpTo Y × Fin 6) : principal (f p) = p.1.val.val := by
    dsimp only [f]
    rw [principal_mul, (Eis.normalized_generator_spec p.1.val).1.1]
    have hu : principal (sixUnits p.2) = ⊤ := Ideal.span_singleton_eq_top.mpr (hunit _)
    rw [hu, ← Ideal.one_eq_top, mul_one]
  refine Equiv.ofBijective (fun p => ⟨f p, (principal_nonzero _).mp
    ((hgen p).symm ▸ p.1.val.property), (norm_of_generator _ (hgen p)).symm ▸ p.1.property⟩) ⟨?_, ?_⟩
  · intro p q h
    have he : f p = f q := congrArg Subtype.val h
    have hi : p.1 = q.1 := by
      apply Subtype.ext
      apply Subtype.ext
      rw [← hgen p, ← hgen q, he]
    have hn : normalizedGenerator p.1.val ≠ 0 :=
      (principal_nonzero _).mp ((Eis.normalized_generator_spec p.1.val).1.1.symm ▸ p.1.val.property)
    change normalizedGenerator p.1.val * sixUnits p.2 =
      normalizedGenerator q.1.val * sixUnits q.2 at he
    rw [← hi] at he
    exact Prod.ext hi (sixUnits_inj (mul_left_cancel₀ hn he))
  · intro x
    let I : NonzeroIdeal := ⟨principal x.val, (principal_nonzero _).mpr x.property.1⟩
    have hI : I ∈ idealsUpTo Y := (norm_of_generator I rfl).trans_le x.property.2
    have hpr : principal (normalizedGenerator I) = principal x.val :=
      (Eis.normalized_generator_spec I).1.1
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hpr
    obtain ⟨i, hi⟩ := (sixUnits_spec (u : Integer)).1 u.isUnit
    refine ⟨(⟨I, hI⟩, i), Subtype.ext ?_⟩
    exact (congrArg (normalizedGenerator I * ·) hi).trans hu

private lemma disk_card (Y : ℝ) (hY : 0 ≤ Y) :
    Nat.card (elementsInDisk (Real.sqrt Y)) = 6 * Nat.card (idealsUpTo Y) + 1 := by
  classical
  let R := Real.sqrt Y
  let z : elementsInDisk R := ⟨0, by simp [elementsInDisk, R, Real.sqrt_nonneg]⟩
  let e : {x : elementsInDisk R // x ≠ z} ≃ elementsOver Y := {
    toFun x := ⟨x.val.val, fun h => x.property (Subtype.ext h), by
      have hx : ‖embedding x.val.val‖ ≤ R := x.val.property
      calc
        _ ≤ R ^ 2 := by gcongr
        _ = Y := Real.sq_sqrt hY⟩
    invFun x := ⟨⟨x.val, Real.le_sqrt_of_sq_le x.property.2⟩,
      fun h => x.property.1 (congrArg Subtype.val h)⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  let : Finite (elementsInDisk R) := (elementsInDisk_finite R).to_subtype
  rw [← Nat.card_congr (Equiv.optionSubtypeNe z), Finite.card_option, Nat.card_congr e,
    ← Nat.card_congr (idealDiskEquiv Y), Nat.card_prod, Nat.card_fin, mul_comm]

theorem ideal_count : ZCountSpec.countStatement := by
  let d : ℝ := Real.sqrt 3 / 2
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨(4 * Real.pi + d) / (6 * d), by positivity, ?_⟩
  intro Y hY
  have h0 : 0 ≤ Y := by linarith
  have hR : 1 ≤ Real.sqrt Y := Real.le_sqrt_of_sq_le (by linarith)
  have h := disk_count (Real.sqrt Y) hR
  rw [disk_card Y h0, Real.sq_sqrt h0] at h
  push_cast at h
  change |(6 * (Nat.card (idealsUpTo Y) : ℝ) + 1) * d - Real.pi * Y| ≤ _ at h
  have he : 6 * d * ((Nat.card (idealsUpTo Y) : ℝ) -
      Real.pi / (3 * Real.sqrt 3) * Y) =
      ((6 * (Nat.card (idealsUpTo Y) : ℝ) + 1) * d - Real.pi * Y) - d := by
    dsimp [d]
    field_simp
    ring
  have hb := (abs_sub _ d).trans (add_le_add_left h |d|)
  rw [← he, abs_mul, abs_of_pos (by positivity : 0 < 6 * d), abs_of_pos hd] at hb
  calc
    _ ≤ ((4 * Real.pi + d) * (1 + Real.sqrt Y)) / (6 * d) := by
      apply (le_div_iff₀ (by positivity : 0 < 6 * d)).2
      rw [mul_comm _ (6 * d)]
      exact hb.trans (by nlinarith [mul_nonneg hd.le (Real.sqrt_nonneg Y)])
    _ = _ := by ring

open UniqueFactorizationMonoid

private def normCard (I : Ideal Integer) : ℕ := Nat.card (Integer ⧸ I)

private lemma normCard_mul {I J : Ideal Integer} (hI : I ≠ 0) (hJ : J ≠ 0) :
    normCard (I * J) = normCard I * normCard J := by
  obtain ⟨x, hx⟩ := exists_generator ⟨I, hI⟩
  obtain ⟨y, hy⟩ := exists_generator ⟨J, hJ⟩
  change principal x = I at hx
  change principal y = J at hy
  have h := norm_of_generator ⟨I * J, mul_ne_zero hI hJ⟩
    ((principal_mul x y).trans (by rw [hx, hy]))
  have h₁ := norm_of_generator ⟨I, hI⟩ hx
  have h₂ := norm_of_generator ⟨J, hJ⟩ hy
  change (normCard (I * J) : ℝ) = _ at h
  change (normCard I : ℝ) = _ at h₁
  change (normCard J : ℝ) = _ at h₂
  rw [map_mul, norm_mul, mul_pow, ← h₁, ← h₂] at h
  exact_mod_cast h

private lemma normCard_one : normCard 1 = 1 := by
  have h := norm_of_generator ⟨(1 : Ideal Integer), one_ne_zero⟩
    (show principal 1 = 1 by simp [principal, Ideal.one_eq_top])
  change (normCard 1 : ℝ) = _ at h
  norm_cast at h ⊢
  simpa using h

private lemma normCard_pow {I : Ideal Integer} (hI : I ≠ 0) (n : ℕ) :
    normCard (I ^ n) = normCard I ^ n := by
  induction n with
  | zero => simpa using normCard_one
  | succ n ih => rw [pow_succ, normCard_mul (pow_ne_zero _ hI) hI, ih, pow_succ]

private lemma normCard_prod {α : Type*} (s : Finset α) (f : α → Ideal Integer)
    (hf : ∀ a ∈ s, f a ≠ 0) : normCard (∏ a ∈ s, f a) = ∏ a ∈ s, normCard (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using normCard_one
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, f b ≠ 0 := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      normCard_mul (hf a (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hs), ih hs]

private lemma prime_norm_at_least_two {P : Ideal Integer} (hp : Prime P) :
    2 ≤ normCard P := by
  let I : NonzeroIdeal := ⟨P, hp.ne_zero⟩
  have hq : 0 < normCard P := ideal_norm_pos I
  suffices normCard P ≠ 1 by omega
  intro h
  obtain ⟨x, hx⟩ := exists_generator I
  have hn := norm_of_generator I hx
  change (normCard P : ℝ) = _ at hn
  rw [h, Nat.cast_one, ← normSquared, norm_eq] at hn
  have hu : IsUnit x := (norm_one_iff_unit x).mp (by exact_mod_cast hn.symm)
  have ht : P = ⊤ := hx.symm.trans (Ideal.span_singleton_eq_top.mpr hu)
  exact hp.not_isUnit (Ideal.isUnit_iff.mpr ht)

private lemma divisorCount_product (I : NonzeroIdeal) :
    idealDivisorCount I =
      ∏ P ∈ (normalizedFactors I.val).toFinset, ((normalizedFactors I.val).count P + 1) := by
  classical
  unfold idealDivisorCount
  have h (P : Ideal Integer) : idealValuation P I = (normalizedFactors I.val).count P :=
    valuation_eq_count P I
  simp_rw [h]
  refine finprod_eq_prod_of_mulSupport_subset _ ?_
  intro P hP
  by_contra hn
  apply hP
  change Multiset.count P (normalizedFactors I.val) + 1 = 1
  rw [Multiset.count_eq_zero_of_notMem (fun h => hn (Multiset.mem_toFinset.mpr h))]

private lemma norm_product (I : NonzeroIdeal) :
    idealNorm I = ∏ P ∈ (normalizedFactors I.val).toFinset,
      normCard P ^ (normalizedFactors I.val).count P := by
  classical
  let m := normalizedFactors I.val
  have hP (P : Ideal Integer) (h : P ∈ m.toFinset) : Prime P :=
    prime_of_normalized_factor P (Multiset.mem_toFinset.mp h)
  have h := associated_iff_eq.mp (prod_normalizedFactors (show I.val ≠ 0 from I.property))
  change m.prod = I.val at h
  have hh : m.prod = ∏ P ∈ m.toFinset, P ^ m.count P := by
    simpa using Finset.prod_multiset_map_count m id
  change normCard I.val = ∏ P ∈ m.toFinset, normCard P ^ m.count P
  rw [← h, hh, normCard_prod _ _ (fun P h => pow_ne_zero _ (hP P h).ne_zero)]
  exact Finset.prod_congr rfl fun P h => normCard_pow (hP P h).ne_zero _

private lemma polynomial_le_geometric (k : ℕ) {r : ℝ} (hr : 1 < r) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ j : ℕ, ((j : ℝ) + 1) ^ k ≤ A * r ^ j := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k hr).eventually_lt_const
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  have hr0 : 0 < r := by linarith
  refine ⟨max r (((N : ℝ) + 1) ^ k), (le_max_left _ _).trans' hr.le, ?_⟩
  intro j
  by_cases hj : N ≤ j + 1
  · have hs : (((j + 1 : ℕ) : ℝ) ^ k) ≤ r ^ (j + 1) :=
      (div_lt_iff₀ (pow_pos hr0 _)).mp (hN _ hj) |>.le.trans_eq (one_mul _)
    rw [Nat.cast_add, Nat.cast_one, pow_succ, mul_comm] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hs : ((j : ℝ) + 1) ≤ (N : ℝ) + 1 := by
      have h := Nat.le_of_lt (Nat.lt_of_not_ge hj)
      exact_mod_cast Nat.le_trans h (Nat.le_succ _)
    exact (pow_le_pow_left₀ (by positivity) hs _).trans
      ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ hr.le)))

private theorem divisor_power_bound_nat (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ I : NonzeroIdeal,
      (idealDivisorCount I : ℝ) ^ k ≤ C * (idealNorm I : ℝ) ^ ε := by
  classical
  let R : ℝ := (2 : ℝ) ^ ((k : ℝ) / ε)
  obtain ⟨A, hA, hsmall⟩ := polynomial_le_geometric k
    (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hε)
  let small : Finset NonzeroIdeal := (ideals_up_to_finite R).toFinset
  let smallPrimes : Finset (Ideal Integer) := small.image Subtype.val
  refine ⟨A ^ smallPrimes.card, by positivity, ?_⟩
  intro I
  let m := normalizedFactors I.val
  rw [divisorCount_product, norm_product, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_pow,
    ← Real.finsetProd_rpow _ _ (fun P _ => by positivity)]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow]
  calc
    _ ≤ ∏ P ∈ m.toFinset,
        (if P ∈ smallPrimes then A else 1) * ((normCard P : ℝ) ^ m.count P) ^ ε := by
      apply Finset.prod_le_prod₀ (fun P _ => by positivity)
      intro P hP
      have hp := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
      have hq : (2 : ℝ) ≤ normCard P := by exact_mod_cast prime_norm_at_least_two hp
      have hq0 : 0 ≤ (normCard P : ℝ) := by positivity
      rw [← Real.rpow_pow_comm hq0]
      split_ifs with hs
      · exact (hsmall (m.count P)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hq hε.le) _) (by positivity))
      · have hbig : R ≤ (normCard P : ℝ) := by
          by_contra! hn
          exact hs (Finset.mem_image.mpr ⟨⟨P, hp.ne_zero⟩,
            (Set.Finite.mem_toFinset _).mpr hn.le, rfl⟩)
        have hbase : (2 : ℝ) ^ k ≤ (normCard P : ℝ) ^ ε := by
          refine le_trans ?_ (Real.rpow_le_rpow (by positivity : 0 ≤ R) hbig hε.le)
          rw [show R ^ ε = (2 : ℝ) ^ k by
            dsimp [R]
            rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hε.ne', Real.rpow_natCast]]
        have hlin (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
          induction n with
          | zero => norm_num
          | succ n ih =>
            rw [pow_succ, Nat.cast_succ]
            linarith [show (0 : ℝ) ≤ n by positivity]
        rw [one_mul]
        exact (pow_le_pow_left₀ (by positivity) (hlin _) _).trans
          ((pow_right_comm _ _ _).le.trans (pow_le_pow_left₀ (by positivity) hbase _))
    _ = (∏ P ∈ m.toFinset, if P ∈ smallPrimes then A else 1) *
        (∏ P ∈ m.toFinset, ((normCard P : ℝ) ^ m.count P) ^ ε) :=
      Finset.prod_mul_distrib
    _ ≤ _ := by
      rw [← Finset.prod_filter, Finset.prod_const]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hA (Finset.card_le_card (fun P h => (Finset.mem_filter.mp h).2)))
        (Finset.prod_nonneg fun P _ => by positivity)


theorem divisor_power_bound : ZCountSpec.divisorPowerStatement := by
  intro k ε _ hε
  let n := ⌈k⌉₊
  obtain ⟨C, hC, hc⟩ := divisor_power_bound_nat n ε hε
  refine ⟨C, hC, fun I => ?_⟩
  have hτ : 1 ≤ (idealDivisorCount I : ℝ) := by
    have hp : idealDivisorCount I ≠ 0 := by
      rw [divisorCount_product]
      exact Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have h := Real.rpow_le_rpow_of_exponent_le hτ (Nat.le_ceil k)
  rw [Real.rpow_natCast] at h
  exact h.trans (hc I)

private def idealFinset (Y : ℝ) : Finset NonzeroIdeal := (ideals_up_to_finite Y).toFinset

@[simp] private lemma mem_idealFinset {Y : ℝ} {I : NonzeroIdeal} :
    I ∈ idealFinset Y ↔ (idealNorm I : ℝ) ≤ Y := Set.Finite.mem_toFinset _

private lemma idealFinset_sum (Y : ℝ) (f : NonzeroIdeal → ℝ) :
    (∑ᶠ I : idealsUpTo Y, f I.val) = ∑ I ∈ idealFinset Y, f I := by
  classical
  let := (ideals_up_to_finite Y).fintype
  rw [finsum_eq_sum_of_fintype, Finset.sum_subtype (idealFinset Y)
    (fun _ => Set.Finite.mem_toFinset _) f]

private lemma idealFinset_linear_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y → ((idealFinset Y).card : ℝ) ≤ C * Y := by
  obtain ⟨C, hC, hc⟩ := ideal_count
  let a := Real.pi / (3 * Real.sqrt 3)
  refine ⟨a + 2 * C, by positivity, ?_⟩
  intro Y hY
  have hr : Real.sqrt Y ≤ Y := Real.sqrt_le_self_iff.mpr (Or.inr hY)
  have h := (le_abs_self _).trans (hc Y hY)
  have he : (idealFinset Y).card = Nat.card (idealsUpTo Y) := by
    let := (ideals_up_to_finite Y).fintype
    rw [Nat.card_eq_fintype_card]
    exact Set.Finite.card_toFinset (ideals_up_to_finite Y)
  rw [he]
  change (Nat.card (idealsUpTo Y) : ℝ) - a * Y ≤ _ at h
  nlinarith [mul_le_mul_of_nonneg_left hr hC.le, mul_le_mul_of_nonneg_left hY hC.le]

private def reciprocalSum (Y : ℝ) : ℝ :=
  ∑ I ∈ idealFinset Y, (idealNorm I : ℝ)⁻¹

private lemma reciprocalSum_mono : Monotone reciprocalSum := by
  intro X Y h
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun I hI => mem_idealFinset.mpr ((mem_idealFinset.mp hI).trans h))
    (fun _ _ _ => by positivity)

theorem reciprocal_sum_bound : ZCountSpec.reciprocalSumStatement := by
  classical
  obtain ⟨C, hC, hc⟩ := idealFinset_linear_bound
  have hdyadic (n : ℕ) : reciprocalSum ((2 : ℝ) ^ n) ≤ C * (1 + 2 * n) := by
    induction n with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, mul_zero, add_zero, mul_one]
      calc
        reciprocalSum 1 ≤ ∑ I ∈ idealFinset 1, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro I _
          have hp : (1 : ℝ) ≤ idealNorm I := by exact_mod_cast ideal_norm_pos I
          exact inv_le_one_of_one_le₀ hp
        _ ≤ C := by simpa using hc 1 le_rfl
    | succ n ih =>
      let X : ℝ := (2 : ℝ) ^ n
      have hX : 1 ≤ X := one_le_pow₀ (by norm_num)
      let s := idealFinset (2 * X) \ idealFinset X
      have hsub : idealFinset X ⊆ idealFinset (2 * X) := fun I hI =>
        mem_idealFinset.mpr ((mem_idealFinset.mp hI).trans (by linarith))
      have hs : (∑ I ∈ s, (idealNorm I : ℝ)⁻¹) ≤ 2 * C := by
        calc
          _ ≤ ∑ I ∈ s, X⁻¹ := by
            apply Finset.sum_le_sum
            intro I hi
            exact inv_anti₀ (by linarith) (le_of_not_ge fun h =>
              (Finset.mem_sdiff.mp hi).2 (mem_idealFinset.mpr h))
          _ = (s.card : ℝ) * X⁻¹ := by simp
          _ ≤ (2 * X * C) * X⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hcard : (s.card : ℝ) ≤ (idealFinset (2 * X)).card := by
              exact_mod_cast Finset.card_le_card Finset.sdiff_subset
            exact hcard.trans (by simpa [mul_comm] using hc (2 * X) (by linarith))
          _ = 2 * C := by field_simp
      have he : (∑ I ∈ s, (idealNorm I : ℝ)⁻¹) + reciprocalSum X = reciprocalSum (2 * X) :=
        Finset.sum_sdiff hsub
      rw [pow_succ, mul_comm _ (2 : ℝ), Nat.cast_succ, ← he]
      change _ ≤ _ at ih
      linarith
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨5 * C / Real.log 2, by positivity, ?_⟩
  intro Y hY
  rw [idealFinset_sum Y (fun I => (idealNorm I : ℝ)⁻¹)]
  change reciprocalSum Y ≤ _
  let t := Real.log Y / Real.log 2
  have ht : 0 ≤ t := div_nonneg (Real.log_nonneg hY) hl.le
  let n := ⌈t⌉₊
  have hle : Y ≤ (2 : ℝ) ^ n := (Real.le_pow_iff_log_le (by linarith) (by norm_num)).mpr
    ((div_le_iff₀ hl).mp (Nat.le_ceil t))
  have hn : (n : ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one ht).le
  have hlog : Real.log 2 ≤ Real.log (2 + Y) := Real.log_le_log (by norm_num) (by linarith)
  have hlogY : Real.log Y ≤ Real.log (2 + Y) := Real.log_le_log (by linarith) (by linarith)
  refine ((reciprocalSum_mono hle).trans (hdyadic n)).trans ?_
  have he : t * Real.log 2 = Real.log Y := div_mul_cancel₀ _ hl.ne'
  have hnn := mul_le_mul_of_nonneg_right hn hl.le
  rw [add_mul, he, one_mul] at hnn
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hl).mpr
  nlinarith [mul_le_mul_of_nonneg_left hnn hC.le,
    mul_le_mul_of_nonneg_left hlog hC.le, mul_le_mul_of_nonneg_left hlogY hC.le]


private def idealMul (p : NonzeroIdeal × NonzeroIdeal) : NonzeroIdeal :=
  ⟨p.1.val * p.2.val, mul_ne_zero p.1.property p.2.property⟩

private lemma idealNorm_mul (p : NonzeroIdeal × NonzeroIdeal) :
    idealNorm (idealMul p) = idealNorm p.1 * idealNorm p.2 :=
  normCard_mul p.1.property p.2.property

private lemma ideal_factors_mul (p : NonzeroIdeal × NonzeroIdeal) :
    normalizedFactors (idealMul p).val =
      normalizedFactors p.1.val + normalizedFactors p.2.val :=
  normalizedFactors_mul p.1.property p.2.property

private lemma ideal_from_factors {I J : NonzeroIdeal}
    (h : normalizedFactors I.val = normalizedFactors J.val) : I = J := by
  apply Subtype.ext
  exact (associated_iff_eq.mp (prod_normalizedFactors (show I.val ≠ 0 from I.property))).symm.trans
    ((congrArg Multiset.prod h).trans
      (associated_iff_eq.mp (prod_normalizedFactors (show J.val ≠ 0 from J.property))))

/-- A factor pair is determined by choosing the multiplicity of each prime in its first factor. -/
private def exponentsEquiv (I : NonzeroIdeal) :
    {p : NonzeroIdeal × NonzeroIdeal // idealMul p = I} ≃
    (∀ P : (normalizedFactors I.val).toFinset, Fin ((normalizedFactors I.val).count P.val + 1)) := by
  classical
  let m := normalizedFactors I.val
  let s := m.toFinset
  have he (p : {p // idealMul p = I}) :
      normalizedFactors p.val.1.val + normalizedFactors p.val.2.val = m := by
    rw [← ideal_factors_mul, p.property]
  let f (p : {p // idealMul p = I}) (P : s) : Fin (m.count P.val + 1) :=
    ⟨(normalizedFactors p.val.1.val).count P.val,
      Nat.lt_succ_of_le (Multiset.le_iff_count.mp (le_of_le_of_eq
        (Multiset.le_add_right _ _) (he p)) _)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro p q h
    have hl : normalizedFactors p.val.1.val = normalizedFactors q.val.1.val := by
      ext P
      by_cases hp : P ∈ s
      · exact congrArg Fin.val (congrFun h ⟨P, hp⟩)
      · have hz := Multiset.count_eq_zero_of_notMem (fun h => hp (Multiset.mem_toFinset.mpr h))
        have h₁ := Multiset.le_iff_count.mp
          (le_of_le_of_eq (Multiset.le_add_right _ _) (he p)) P
        have h₂ := Multiset.le_iff_count.mp
          (le_of_le_of_eq (Multiset.le_add_right _ _) (he q)) P
        omega
    have hr : normalizedFactors p.val.2.val = normalizedFactors q.val.2.val :=
      add_left_cancel ((he p).trans ((he q).symm.trans (congrArg (· + _) hl.symm)))
    exact Subtype.ext (Prod.ext (ideal_from_factors hl) (ideal_from_factors hr))
  · intro j
    let r := ∑ P : s, Multiset.replicate (j P).val P.val
    have hcount (P : s) : r.count P.val = (j P).val := by
      dsimp only [r]
      rw [Multiset.count_sum', Finset.sum_eq_single P]
      · exact Multiset.count_replicate_self _ _
      · intro Q _ hQ
        have hn : Q.val ≠ P.val := fun h => hQ (Subtype.ext h)
        simp [Multiset.count_replicate, hn]
      · simp
    have hzero (P : Ideal Integer) (hP : P ∉ s) : r.count P = 0 := by
      dsimp only [r]
      rw [Multiset.count_sum']
      apply Finset.sum_eq_zero
      intro Q _
      have hn : Q.val ≠ P := fun h => hP (h ▸ Q.property)
      simp [Multiset.count_replicate, hn]
    have hle : r ≤ m := Multiset.le_iff_count.mpr fun P => by
      by_cases hP : P ∈ s
      · have hj := (j ⟨P, hP⟩).isLt
        change ↑(j ⟨P, hP⟩) < m.count P + 1 at hj
        have h := hcount ⟨P, hP⟩
        change r.count P = ↑(j ⟨P, hP⟩) at h
        omega
      · rw [hzero P hP]
        exact Nat.zero_le _
    have hprime (t : Multiset (Ideal Integer)) (ht : t ≤ m) :
        ∀ P ∈ t, Prime P := fun P hP =>
      prime_of_normalized_factor P (Multiset.mem_of_le ht hP)
    let J : NonzeroIdeal := ⟨r.prod, r.prod_ne_zero_of_prime (hprime r hle)⟩
    let K : NonzeroIdeal := ⟨(m - r).prod, (m - r).prod_ne_zero_of_prime
      (hprime (m - r) (Multiset.sub_le_self m r))⟩
    have hp : idealMul (J, K) = I := by
      apply Subtype.ext
      change r.prod * (m - r).prod = I.val
      rw [← Multiset.prod_add, add_comm r, Multiset.sub_add_cancel hle]
      exact associated_iff_eq.mp (prod_normalizedFactors (show I.val ≠ 0 from I.property))
    refine ⟨⟨(J, K), hp⟩, funext fun P => Fin.ext ?_⟩
    change (normalizedFactors r.prod).count P.val = _
    rw [normalizedFactors_prod_of_prime (hprime r hle)]
    exact hcount P

private lemma factor_pairs_card (I : NonzeroIdeal) :
    Nat.card {p : NonzeroIdeal × NonzeroIdeal // idealMul p = I} = idealDivisorCount I := by
  classical
  rw [Nat.card_congr (exponentsEquiv I), Nat.card_pi, divisorCount_product]
  simp only [Nat.card_fin]
  exact Finset.prod_coe_sort (normalizedFactors I.val).toFinset
    (fun P : Ideal Integer => (normalizedFactors I.val).count P + 1)

private lemma factor_mem {Y : ℝ} {I : NonzeroIdeal} (hI : I ∈ idealFinset Y)
    {p : NonzeroIdeal × NonzeroIdeal} (hp : idealMul p = I) :
    p ∈ (idealFinset Y) ×ˢ (idealFinset Y) := by
  have h := mem_idealFinset.mp hI
  rw [← hp, idealNorm_mul, Nat.cast_mul] at h
  have h₁ : (1 : ℝ) ≤ idealNorm p.1 := by exact_mod_cast ideal_norm_pos p.1
  have h₂ : (1 : ℝ) ≤ idealNorm p.2 := by exact_mod_cast ideal_norm_pos p.2
  exact Finset.mem_product.mpr ⟨mem_idealFinset.mpr
    ((le_mul_of_one_le_right (by positivity) h₂).trans h), mem_idealFinset.mpr
    ((le_mul_of_one_le_left (by positivity) h₁).trans h)⟩

theorem divisor_reciprocal_sum_bound : ZCountSpec.divisorReciprocalSumStatement := by
  classical
  obtain ⟨C, hC, hc⟩ := reciprocal_sum_bound
  refine ⟨C ^ 2, by positivity, ?_⟩
  intro Y hY
  let s := idealFinset Y
  let w (I : NonzeroIdeal) := (idealNorm I : ℝ)⁻¹
  let S := s ×ˢ s
  rw [idealFinset_sum Y (fun I => (idealDivisorCount I : ℝ) / idealNorm I)]
  have hcard (I : NonzeroIdeal) (hI : I ∈ s) :
      (S.filter fun p => idealMul p = I).card = idealDivisorCount I := by
    let e : (S.filter fun p => idealMul p = I) ≃
        {p : NonzeroIdeal × NonzeroIdeal // idealMul p = I} :=
      Equiv.subtypeEquivRight (fun _ => ⟨fun h => (Finset.mem_filter.mp h).2,
        fun h => Finset.mem_filter.mpr ⟨factor_mem hI h, h⟩⟩)
    rw [← factor_pairs_card, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  calc
    _ = ∑ I ∈ s, ∑ p ∈ S.filter (fun p => idealMul p = I), w (idealMul p) := by
      apply Finset.sum_congr rfl
      intro I hI
      have he : ∑ p ∈ S.filter (fun p => idealMul p = I), w (idealMul p) =
          ∑ _p ∈ S.filter (fun p => idealMul p = I), w I :=
        Finset.sum_congr rfl fun p hp => congrArg w (Finset.mem_filter.mp hp).2
      rw [he, Finset.sum_const, nsmul_eq_mul, hcard I hI, div_eq_mul_inv]
    _ = ∑ p ∈ S.filter (fun p => idealMul p ∈ s), w (idealMul p) :=
      Finset.sum_fiberwise_eq_sum_filter S s idealMul _
    _ ≤ ∑ p ∈ S, w p.1 * w p.2 := by
      have he (p : NonzeroIdeal × NonzeroIdeal) : w (idealMul p) = w p.1 * w p.2 := by
        simp [w, idealNorm_mul, mul_inv_rev, mul_comm]
      simp_rw [he]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        mul_nonneg (by dsimp [w]; positivity) (by dsimp [w]; positivity)
    _ = reciprocalSum Y ^ 2 := by
      change (∑ p ∈ s ×ˢ s, w p.1 * w p.2) = (∑ I ∈ s, w I) ^ 2
      rw [pow_two, Finset.sum_mul_sum, Finset.sum_product]
    _ ≤ _ := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
      simpa only [idealFinset_sum Y w, w, reciprocalSum] using hc Y hY

end
end LocalUniformity.Eisenstein.ZCount
