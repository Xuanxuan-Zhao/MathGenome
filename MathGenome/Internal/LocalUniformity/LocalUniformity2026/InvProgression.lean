import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvProgression

open scoped BigOperators InnerProductSpace
open Module MeasureTheory

namespace LocalUniformity.InvProgression

open InvProgressionSpec

noncomputable section

private abbrev standard (D : ℕ) := EuclideanSpace.basisFun (Fin D) ℝ

private abbrev integerLattice (D : ℕ) : Submodule ℤ (Coordinates D) :=
  Submodule.span ℤ (Set.range (standard D).toBasis)

private theorem mem_integerLattice {D : ℕ} {x : Coordinates D} :
    x ∈ integerLattice D ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = x i := by
  exact (standard D).toBasis.mem_span_iff_repr_mem ℤ x

private theorem integerLattice_le {D M : ℕ} (ℓ : Fin D → ℤ) :
    integerLattice D ≤ cyclicLattice M ℓ := by
  intro x hx
  choose z hz using mem_integerLattice.mp hx
  exact ⟨0, z, fun i => by simp [hz]⟩

private theorem coordinate_mul {D M : ℕ} {ℓ : Fin D → ℤ} {j : Fin D} (hj : ℓ j = 1)
    (hM : 0 < M) {x : Coordinates D} {k : ℤ} {z : Fin D → ℤ}
    (hx : ∀ i, x i = (z i : ℝ) + (k : ℝ) * ((ℓ i : ℝ) / M)) :
    (M : ℝ) * x j = ((M : ℤ) * z j + k : ℤ) := by
  rw [hx, hj]
  push_cast
  field_simp

private def cyclicClass {D M : ℕ} (ℓ : Fin D → ℤ) (j : Fin D) (hj : ℓ j = 1) (hM : 0 < M) :
    cyclicLattice M ℓ →+ ZMod M where
  toFun x := (round ((M : ℝ) * (x : Coordinates D) j) : ZMod M)
  map_zero' := by simp
  map_add' x y := by
    obtain ⟨k, z, hx⟩ := x.property
    obtain ⟨l, w, hy⟩ := y.property
    change (round ((M : ℝ) * ((x : Coordinates D) j + (y : Coordinates D) j)) : ZMod M) = _
    rw [mul_add, coordinate_mul hj hM hx, coordinate_mul hj hM hy, ← Int.cast_add, round_intCast,
      round_intCast, round_intCast, Int.cast_add]

private theorem cyclicClass_of_rep {D M : ℕ} {ℓ : Fin D → ℤ} {j : Fin D} (hj : ℓ j = 1)
    (hM : 0 < M) {x : cyclicLattice M ℓ} {k : ℤ} {z : Fin D → ℤ}
    (hx : ∀ i, (x : Coordinates D) i = (z i : ℝ) + (k : ℝ) * ((ℓ i : ℝ) / M)) :
    cyclicClass ℓ j hj hM x = (k : ZMod M) := by
  change (round ((M : ℝ) * (x : Coordinates D) j) : ZMod M) = _
  rw [coordinate_mul hj hM hx, round_intCast]
  simp

private theorem cyclicClass_lifts {D M : ℕ} {ℓ : Fin D → ℤ} {j : Fin D} (hj : ℓ j = 1)
    (hM : 0 < M) (x : cyclicLattice M ℓ) :
    IsLift ℓ (cyclicClass ℓ j hj hM x) x := by
  obtain ⟨k, z, hx⟩ := x.property
  exact ⟨k, z, (cyclicClass_of_rep hj hM hx).symm, hx⟩

private theorem cyclicClass_surjective {D M : ℕ} {ℓ : Fin D → ℤ} {j : Fin D} (hj : ℓ j = 1)
    (hM : 0 < M) : Function.Surjective (cyclicClass ℓ j hj hM) := by
  let _ : NeZero M := ⟨hM.ne'⟩
  intro u
  let k : ℤ := u.val
  let x : Coordinates D := WithLp.toLp 2 (fun i => (k : ℝ) * ((ℓ i : ℝ) / M))
  have hx : ∀ i, x i = ((0 : Fin D → ℤ) i : ℝ) + (k : ℝ) * ((ℓ i : ℝ) / M) :=
    fun i => by simp [x]
  refine ⟨⟨x, k, 0, hx⟩, ?_⟩
  rw [cyclicClass_of_rep hj hM hx]
  simp [k]

private theorem cyclicClass_eq_zero {D M : ℕ} {ℓ : Fin D → ℤ} {j : Fin D} (hj : ℓ j = 1)
    (hM : 0 < M) (x : cyclicLattice M ℓ) :
    cyclicClass ℓ j hj hM x = 0 ↔ (x : Coordinates D) ∈ integerLattice D := by
  constructor
  · obtain ⟨k, z, hx⟩ := x.property
    rw [cyclicClass_of_rep hj hM hx, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨m, rfl⟩
    apply mem_integerLattice.mpr
    intro i
    refine ⟨z i + m * ℓ i, ?_⟩
    rw [hx]
    push_cast
    have hm : (M : ℝ) ≠ 0 := by positivity
    field_simp
  · intro h
    choose z hz using mem_integerLattice.mp h
    have hx : ∀ i, (x : Coordinates D) i = (z i : ℝ) + ((0 : ℤ) : ℝ) * ((ℓ i : ℝ) / M) :=
      fun i => by simp [hz]
    rw [cyclicClass_of_rep hj hM hx, Int.cast_zero]

private theorem cyclicLattice_discrete {D M : ℕ} (ℓ : Fin D → ℤ) (hM : 0 < M) :
    DiscreteTopology (cyclicLattice M ℓ) := by
  let g : cyclicLattice M ℓ → integerLattice D := fun x =>
    ⟨(M : ℝ) • (x : Coordinates D), by
      obtain ⟨k, z, hx⟩ := x.property
      apply mem_integerLattice.mpr
      intro i
      refine ⟨(M : ℤ) * z i + k * ℓ i, ?_⟩
      change _ = (M : ℝ) * (x : Coordinates D) i
      rw [hx]
      push_cast
      have hm : (M : ℝ) ≠ 0 := by positivity
      field_simp⟩
  apply DiscreteTopology.of_continuous_injective (f := g)
  · exact ((continuous_const (y := (M : ℝ))).smul (continuous_subtype_val : Continuous
      (fun x : cyclicLattice M ℓ => (x : Coordinates D)))).subtype_mk _
  · intro x y h
    apply Subtype.ext
    have hxy : (M : ℝ) • (x : Coordinates D) = (M : ℝ) • (y : Coordinates D) :=
      congrArg Subtype.val h
    exact (smul_right_injective _ (by positivity : (M : ℝ) ≠ 0)) hxy

theorem cyclicCovolume : cyclicCovolumeStatement := by
  intro D M ℓ hM ⟨j, hj⟩
  let _ : DiscreteTopology (cyclicLattice M ℓ) := cyclicLattice_discrete ℓ hM
  let _ : IsZLattice ℝ (cyclicLattice M ℓ) := ⟨by
    have h := Submodule.span_mono (R := ℝ) (integerLattice_le (M := M) ℓ)
    rw [ZSpan.span_top (standard D).toBasis] at h
    exact top_unique h⟩
  refine ⟨inferInstance, inferInstance, ?_⟩
  let _ : NeZero M := ⟨hM.ne'⟩
  have hindex : (integerLattice D).toAddSubgroup.relIndex (cyclicLattice M ℓ).toAddSubgroup = M := by
    let g := cyclicClass ℓ j hj hM
    have hker : (integerLattice D).toAddSubgroup.addSubgroupOf (cyclicLattice M ℓ).toAddSubgroup =
        g.ker := by
      ext x
      exact (cyclicClass_eq_zero hj hM x).symm
    rw [AddSubgroup.relIndex, hker, AddSubgroup.index_ker,
      AddMonoidHom.range_eq_top.mpr (cyclicClass_surjective hj hM)]
    exact (Nat.card_congr AddSubgroup.topEquiv.toEquiv).trans (by simp [Nat.card_eq_fintype_card, ZMod.card])
  have hcov : ZLattice.covolume (integerLattice D) = 1 := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _
      (ZSpan.isAddFundamentalDomain (standard D).toBasis volume)]
    rw [MeasureTheory.measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ _)]
    simp [MeasureTheory.measureReal_def, (standard D).volume_parallelepiped]
  have hh := ZLattice.covolume_div_covolume_eq_relIndex' _ _ (integerLattice_le (M := M) ℓ)
  rw [hindex, hcov] at hh
  have hpos := ZLattice.covolume_pos (cyclicLattice M ℓ) volume
  have hm : (M : ℝ) ≠ 0 := by positivity
  field_simp at hh ⊢
  linarith

private theorem coefficientBox_card_bound {D : ℕ} (x : Fin D → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∏ i, x i) ≤ (Fintype.card (CoefficientBox (fun i => ⌊x i⌋)) : ℝ) := by
  rw [Fintype.card_pi, Nat.cast_prod]
  apply Finset.prod_le_prod₀ (fun i _ => hx i)
  intro i _
  have hc : ((Finset.Icc (-⌊x i⌋) ⌊x i⌋).card : ℤ) = ⌊x i⌋ + 1 - (-⌊x i⌋) :=
    Int.card_Icc_of_le _ _ (by have h := Int.floor_nonneg.mpr (hx i); omega)
  rw [Fintype.card_coe]
  have hc' := congrArg (fun z : ℤ => (z : ℝ)) hc
  push_cast at hc'
  rw [hc']
  have h := Int.lt_floor_add_one (x i)
  have hn : 0 ≤ (⌊x i⌋ : ℝ) := by exact_mod_cast Int.floor_nonneg.mpr (hx i)
  linarith

theorem controlledSize : controlledSizeStatement := by
  intro p q
  refine ⟨2*p+q+2, ?_⟩
  intro A D ρ hA hD hρ _ hDc hρc
  change (D : ℝ) ≤ A^p at hDc
  change ρ⁻¹ ≤ Real.exp (A^q) at hρc
  change (Real.exp (A^(2*p+q+2)))⁻¹ ≤ _
  have hA₁ : 1 ≤ A := by linarith
  have hD₀ : 0 ≤ (D : ℝ) := by positivity
  have hρ₀ : 0 ≤ ρ⁻¹ := by positivity
  have h2D : 2 * (D : ℝ) ≤ Real.exp (2 * D) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hbase : 2 * (D : ℝ) * ρ⁻¹ ≤ Real.exp (2 * D + A^q) := by
    rw [Real.exp_add]
    exact mul_le_mul h2D hρc hρ₀ (Real.exp_nonneg _)
  have htwo : (2 : ℝ) ≤ Real.exp 1 := by
    convert Real.add_one_le_exp (1 : ℝ) using 1; norm_num
  have hbound :
      (2 * (D : ℝ) * ρ⁻¹)^D * (2 : ℝ)^(D^2) ≤
        Real.exp ((2 * D + A^q) * D + (D : ℝ)^2) := by
    rw [Real.exp_add, mul_comm (2 * (D : ℝ) + A^q), Real.exp_nat_mul]
    have he : (D : ℝ)^2 = ((D^2 : ℕ) : ℝ) * 1 := by push_cast; ring
    rw [he, Real.exp_nat_mul]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hbase _) (pow_le_pow_left₀ (by norm_num) htwo _)
      (by positivity) (by positivity)
  have hsq : (D : ℝ)^2 ≤ A^(2*p+q) := calc
    (D : ℝ)^2 ≤ (A^p)^2 := pow_le_pow_left₀ hD₀ hDc _
    _ = A^(p*2) := (pow_mul ..).symm
    _ ≤ A^(2*p+q) := pow_le_pow_right₀ hA₁ (by omega)
  have hcross : A^q * D ≤ A^(2*p+q) := calc
    _ ≤ A^q * A^p := mul_le_mul_of_nonneg_left hDc (by positivity)
    _ = A^(q+p) := (pow_add ..).symm
    _ ≤ A^(2*p+q) := pow_le_pow_right₀ hA₁ (by omega)
  have hsum : (2 * D + A^q) * D + (D : ℝ)^2 ≤ A^(2*p+q+2) := by
    rw [pow_add]
    have hA₂ : (4 : ℝ) ≤ A^2 := by nlinarith
    have h := mul_le_mul_of_nonneg_left hA₂ (by positivity : 0 ≤ A^(2*p+q))
    nlinarith
  have hi := inv_anti₀ (by positivity : 0 < (2 * (D : ℝ) * ρ⁻¹)^D * (2 : ℝ)^(D^2))
    (hbound.trans (Real.exp_le_exp.mpr hsum))
  simpa [mul_inv_rev, ← inv_pow, div_eq_mul_inv, mul_comm ρ, mul_comm (2⁻¹ ^ (D^2) : ℝ)] using hi

section EuclideanLattice

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem exists_shortest (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (h : 0 < finrank ℝ E) :
    ∃ v : L, (v : E) ≠ 0 ∧ ∀ w : L, (w : E) ≠ 0 → ‖(v : E)‖ ≤ ‖(w : E)‖ := by
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  let _ : Module.Free ℤ L := ZLattice.module_free ℝ L
  let _ : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  let b := Module.Free.chooseBasis ℤ L
  have hc : finrank ℤ L = Fintype.card (Module.Free.ChooseBasisIndex ℤ L) :=
    finrank_eq_card_basis b
  rw [ZLattice.rank ℝ L] at hc
  have hcard : 0 < Fintype.card (Module.Free.ChooseBasisIndex ℤ L) := hc ▸ h
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hcard
  let a : E := b i
  have ha : a ≠ 0 := fun he => b.ne_zero i (Subtype.ext he)
  let S : Set E := (Metric.closedBall 0 ‖a‖ ∩ (L : Set E)) \ {0}
  have hS : S.Finite := by
    have hf := ZSpan.setFinite_inter (b.ofZLatticeBasis ℝ L)
      (s := Metric.closedBall 0 ‖a‖) Metric.isBounded_closedBall
    rw [Basis.ofZLatticeBasis_span] at hf
    exact hf.subset Set.sdiff_subset
  obtain ⟨v, hv, hmin⟩ := Set.exists_min_image S norm hS
    ⟨a, ⟨⟨by simp, (b i).property⟩, ha⟩⟩
  refine ⟨⟨v, hv.1.2⟩, hv.2, fun w hw => ?_⟩
  by_cases hw' : ‖(w : E)‖ ≤ ‖a‖
  · exact hmin _ ⟨⟨by simpa using hw', w.property⟩, hw⟩
  · exact (hmin a ⟨⟨by simp, (b i).property⟩, ha⟩).trans (le_of_not_ge hw')

omit [FiniteDimensional ℝ E] in
private theorem rounded_lift (L : Submodule ℤ E) (v : L) (y : L) :
    let F := (ℝ ∙ (v : E))ᗮ
    let P := F.orthogonalProjectionOnto
    ∃ k : ℤ, let z : L := y - k • v
      P z = P y ∧ ‖(z : E) - (P y : E)‖ ≤ ‖(v : E)‖ / 2 := by
  dsimp only
  let W := ℝ ∙ (v : E)
  let P := Wᗮ.orthogonalProjectionOnto
  change ∃ k : ℤ, let z : L := y - k • v
      P z = P y ∧ ‖(z : E) - (P y : E)‖ ≤ ‖(v : E)‖ / 2
  have hm : W.starProjection (y : E) ∈ W := (W.orthogonalProjectionOnto (y : E)).property
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hm
  have he : (y : E) - (P y : E) = a • (v : E) := by
    simp only [P, Submodule.orthogonalProjectionOnto_orthogonal, Submodule.coe_mk,
      sub_sub_cancel]
    exact ha.symm
  have hv : P v = 0 := Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero _
  refine ⟨round a, ?_, ?_⟩
  · change P ((y : E) - round a • (v : E)) = _
    simp [hv]
  · change ‖(y : E) - round a • (v : E) - (P y : E)‖ ≤ _
    rw [sub_right_comm, he, ← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_right (abs_sub_round a) (norm_nonneg (v : E))]

private theorem discrete_of_separated {F : Type} [NormedAddCommGroup F] (L : Submodule ℤ F)
    {r : ℝ} (hr : 0 < r) (h : ∀ x : L, (x : F) ≠ 0 → r ≤ ‖(x : F)‖) :
    DiscreteTopology L := by
  rw [discreteTopology_iff_isOpen_singleton_zero, isOpen_induced_iff]
  refine ⟨Metric.ball 0 r, Metric.isOpen_ball, ?_⟩
  ext x
  simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, Set.mem_singleton_iff]
  constructor
  · intro hx
    exact Subtype.ext (by by_contra hn; exact (not_lt_of_ge (h x hn)) hx)
  · rintro rfl
    simpa using hr

private theorem covolume_eq_abs_det [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {ι : Type} [Fintype ι]
    [DecidableEq ι] (b : Basis ι ℤ L) (u : OrthonormalBasis ι ℝ E) :
    ZLattice.covolume L = |u.toBasis.det (fun i => (b i : E))| := by
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume b u.toBasis,
    measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ _)]
  simp [MeasureTheory.measureReal_def, u.volume_parallelepiped, Function.comp_def]

private theorem covolume_projection [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {n : ℕ} (hE : finrank ℝ E = n+1) (v : E) (hv : v ≠ 0)
    (K : Submodule ℤ ((ℝ ∙ v)ᗮ)) [DiscreteTopology K] [IsZLattice ℝ K]
    (b : Basis (Fin (n+1)) ℤ L) (c : Basis (Fin n) ℤ K)
    (hb : (b 0 : E) = v)
    (hc : ∀ i, (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (b i.succ : E) = c i) :
    ZLattice.covolume L = ‖v‖ * ZLattice.covolume K := by
  classical
  let _ : Fact (finrank ℝ E = n+1) := ⟨hE⟩
  let u := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n hv
  let w : Fin (n+1) → E := Fin.cons (‖v‖⁻¹ • v) (fun i => (u i : E))
  have horth (i : Fin n) : ⟪v, (u i : E)⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (u i).property
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
    · have hnorm : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      simp only [w, Fin.cons_zero, ite_true, real_inner_self_eq_norm_sq, hnorm, one_pow]
    · simp [w, real_inner_smul_left, horth, (Fin.succ_ne_zero j).symm]
    · have h' : ⟪(u i : E), v⟫_ℝ = 0 := (real_inner_comm _ _).trans (horth i)
      simp [w, real_inner_smul_right, h']
    · simpa [w] using (orthonormal_iff_ite.mp u.orthonormal i j)
  let U := OrthonormalBasis.mk hw
    (hw.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hE])).ge
  have hU (i : Fin (n+1)) : U i = w i := congrFun (OrthonormalBasis.coe_mk _ _) i
  rw [covolume_eq_abs_det L b U, covolume_eq_abs_det K c u,
    Basis.det_apply, Basis.det_apply]
  let A := U.toBasis.toMatrix (fun i => (b i : E))
  let B := u.toBasis.toMatrix (fun i => (c i : (ℝ ∙ v)ᗮ))
  have hA (i j : Fin (n+1)) : A i j = ⟪U i, (b j : E)⟫_ℝ := by
    exact U.repr_apply_apply _ _
  have hB (i j : Fin n) : B i j = ⟪u i, (c j : (ℝ ∙ v)ᗮ)⟫_ℝ := by
    exact u.repr_apply_apply _ _
  have h00 : A 0 0 = ‖v‖ := by
    rw [hA, hb, hU, show w 0 = ‖v‖⁻¹ • v from rfl, real_inner_smul_left,
      real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv),
      one_mul]
  have hi0 (i : Fin n) : A i.succ 0 = 0 := by
    rw [hA, hb, hU, show w i.succ = (u i : E) from rfl, real_inner_comm]
    exact horth i
  have hsub : A.submatrix Fin.succ Fin.succ = B := by
    ext i j
    rw [Matrix.submatrix_apply, hA, hB, hU, show w i.succ = (u i : E) from rfl, ← hc,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  change |A.det| = ‖v‖ * |B.det|
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ, h00]
  simp [hi0, hsub, abs_mul]

private theorem latticeBasisAtRank (n : ℕ) :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E)
      [DiscreteTopology L] [IsZLattice ℝ L], finrank ℝ E = n →
      ∃ b : Basis (Fin n) ℤ L, (∏ i, ‖(b i : E)‖) ≤ (2 : ℝ)^(n^2) * ZLattice.covolume L := by
  induction n with
  | zero =>
    intro E _ _ _ _ _ L _ _ h
    let _ : Module.Free ℤ L := ZLattice.module_free ℝ L
    let _ : Module.Finite ℤ L := ZLattice.module_finite ℝ L
    let b := (Module.Free.chooseBasis ℤ L).reindex
      (Fintype.equivFinOfCardEq ((finrank_eq_card_basis (Module.Free.chooseBasis ℤ L)).symm.trans
        ((ZLattice.rank ℝ L).trans h)))
    let u := (stdOrthonormalBasis ℝ E).reindex (finCongr h)
    exact ⟨b, by simp [covolume_eq_abs_det L b u]⟩
  | succ n ih =>
    intro E _ _ _ _ _ L _ _ hE
    obtain ⟨v, hv, hmin⟩ := exists_shortest L (by omega)
    let W := ℝ ∙ (v : E)
    let F := Wᗮ
    let P : E →ₗ[ℝ] F := F.orthogonalProjectionOnto.toLinearMap
    let K : Submodule ℤ F := L.map (P.restrictScalars ℤ)
    have hvpos := norm_pos_iff.mpr hv
    have hpv : P v = 0 := Submodule.orthogonalProjectionOnto_orthogonalComplement_singleton_eq_zero _
    have hsurj : Function.Surjective P := fun y =>
      ⟨y, F.orthogonalProjectionOnto_mem_subspace_eq_self y⟩
    have hlift (y : K) :
        ∃ z : L, P z = y ∧ ‖(z : E) - (y.val : E)‖ ≤ ‖(v : E)‖ / 2 := by
      obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp y.property
      obtain ⟨k, hp, hnorm⟩ := rounded_lift L v ⟨x, hx⟩
      change P ((⟨x, hx⟩ - k • v : L) : E) = P x at hp
      change ‖((⟨x, hx⟩ - k • v : L) : E) - (P x : E)‖ ≤ ‖(v : E)‖ / 2 at hnorm
      rw [show P x = y.val from hxy] at hp hnorm
      exact ⟨⟨x, hx⟩ - k • v, hp, hnorm⟩
    have hker (z : L) (hz : P z = 0) : ∃ k : ℤ, z = k • v := by
      obtain ⟨k, _, hk⟩ := rounded_lift L v z
      have hk' : ‖(z - k • v : L).val‖ ≤ ‖(v : E)‖ / 2 := by
        change ‖(z - k • v : L).val - (P z : E)‖ ≤ ‖(v : E)‖ / 2 at hk
        simpa [hz] using hk
      have hzero : (z - k • v : L).val = 0 := by
        by_contra hc
        have := hmin (z - k • v) hc
        linarith
      exact ⟨k, sub_eq_zero.mp (Subtype.ext hzero)⟩
    have hlower (y : K) (hy : (y : F) ≠ 0) : ‖(v : E)‖ / 2 ≤ ‖(y : F)‖ := by
      obtain ⟨z, hz, he⟩ := hlift y
      have hz0 : (z : E) ≠ 0 := by
        intro hz0
        apply hy
        rw [← hz, hz0, map_zero]
      have hle : ‖(z : E)‖ ≤ ‖(z : E) - (y.val : E)‖ + ‖(y : F)‖ := by
        simpa using norm_add_le ((z : E) - (y.val : E)) (y.val : E)
      linarith [hmin z hz0]
    let _ : DiscreteTopology K := discrete_of_separated K (by positivity) hlower
    let _ : IsZLattice ℝ K := ⟨by
      have hle : Submodule.span ℝ (L : Set E) ≤ (Submodule.span ℝ (K : Set F)).comap P :=
        Submodule.span_le.mpr fun x hx => Submodule.subset_span (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
      rw [IsZLattice.span_top (K := ℝ) (L := L)] at hle
      apply top_unique
      intro y _
      obtain ⟨x, rfl⟩ := hsurj y
      exact hle (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ E))⟩
    let _ : Fact (finrank ℝ E = n+1) := ⟨hE⟩
    have hF : finrank ℝ F = n := Submodule.finrank_orthogonal_span_singleton hv
    obtain ⟨c, hc⟩ := ih F K hF
    choose w hw hwr using fun i => hlift (c i)
    let a : Fin (n+1) → L := Fin.cons v w
    have hspan : ⊤ ≤ Submodule.span ℤ (Set.range a) := by
      intro z _
      let y : K := ⟨P z, Submodule.mem_map.mpr ⟨z, z.property, rfl⟩⟩
      let t : L := ∑ i, c.repr y i • w i
      have hpt : P t = P z := by
        change P ((∑ i, c.repr y i • w i : L).val) = _
        simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_zsmul, hw]
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using
          congrArg Subtype.val (c.sum_repr y)
      have hdiff : P ((z-t : L).val) = 0 := by
        change P ((z : E) - (t : E)) = _
        rw [map_sub, hpt, sub_self]
      obtain ⟨k, hk⟩ := hker (z-t) hdiff
      have ht : t ∈ Submodule.span ℤ (Set.range a) :=
        Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.succ, rfl⟩)
      have hkv : k • v ∈ Submodule.span ℤ (Set.range a) :=
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      have hz : z = k • v + t := by rw [← hk, sub_add_cancel]
      rw [hz]
      exact Submodule.add_mem _ hkv ht
    let b := basisOfTopLeSpanOfCardEqFinrank a hspan
      (by simp [ZLattice.rank ℝ L, hE])
    have hb (i : Fin (n+1)) : b i = a i := congrFun (coe_basisOfTopLeSpanOfCardEqFinrank ..) i
    have hcov := covolume_projection L hE (v : E) hv K b c
      (by rw [hb]; rfl) (fun i => by rw [hb]; exact hw i)
    refine ⟨b, ?_⟩
    simp only [hb, Fin.prod_univ_succ, a, Fin.cons_zero, Fin.cons_succ]
    have hwle (i : Fin n) : ‖(w i : E)‖ ≤ 2 * ‖(c i : F)‖ := by
      have hnorm : ‖(w i : E)‖ ≤ ‖(w i : E) - ((c i : F) : E)‖ + ‖(c i : F)‖ := by
        simpa using norm_add_le ((w i : E) - ((c i : F) : E)) ((c i : F) : E)
      have hne : (c i : F) ≠ 0 := fun h => c.ne_zero i (Subtype.ext h)
      linarith [hlower (c i) hne, hwr i]
    have hprod : (∏ i, ‖(w i : E)‖) ≤ (2 : ℝ)^n * (∏ i, ‖(c i : F)‖) := by
      simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        using (Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (w i : E))
          (fun i _ => hwle i))
    calc
      _ ≤ ‖(v : E)‖ * ((2 : ℝ)^n * (∏ i, ‖(c i : F)‖)) :=
        mul_le_mul_of_nonneg_left hprod hvpos.le
      _ ≤ ‖(v : E)‖ * ((2 : ℝ)^n * ((2 : ℝ)^(n^2) * ZLattice.covolume K volume)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity)) hvpos.le
      _ = (2 : ℝ)^(n+n^2) * ZLattice.covolume L volume := by rw [hcov, pow_add]; ring
      (2 : ℝ)^(n+n^2) * ZLattice.covolume L volume ≤ _ := by
        have he : n + n^2 ≤ (n+1)^2 := by nlinarith
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) he)
          (ZLattice.covolume_pos L volume).le

end EuclideanLattice

theorem latticeBasis : latticeBasisStatement := by
  intro E _ _ _ _ _ L _ _
  exact latticeBasisAtRank (finrank ℝ E) E L rfl

theorem progression : progressionStatement := by
  classical
  intro D M ℓ ρ hM ⟨j, hj⟩ hρ hρ'
  have hD : 0 < D := Nat.zero_lt_of_lt j.isLt
  obtain ⟨hdis, hfull, hcov⟩ := cyclicCovolume D M ℓ hM ⟨j, hj⟩
  let _ : DiscreteTopology (cyclicLattice M ℓ) := hdis
  let _ : IsZLattice ℝ (cyclicLattice M ℓ) := hfull
  obtain ⟨b, hb⟩ := latticeBasisAtRank D (Coordinates D) (cyclicLattice M ℓ)
    finrank_euclideanSpace_fin
  rw [hcov, mul_one_div] at hb
  let x (i : Fin D) : ℝ := ρ / (2 * D * ‖(b i : Coordinates D)‖)
  let R (i : Fin D) : ℤ := ⌊x i⌋
  let g := cyclicClass ℓ j hj hM
  let B (n : Fin D → ℤ) : cyclicLattice M ℓ := ∑ i, n i • b i
  have hn (i : Fin D) : 0 < ‖(b i : Coordinates D)‖ :=
    norm_pos_iff.mpr (fun h => b.ne_zero i (Subtype.ext h))
  have hx (i : Fin D) : 0 < x i := by have := hn i; dsimp [x]; positivity
  have hR (i : Fin D) : 0 ≤ R i := Int.floor_nonneg.mpr (hx i).le
  have hbox (n : Fin D → ℤ) (h : ∀ i, |n i| ≤ R i) :
      ‖(B n : Coordinates D)‖ ≤ ρ/2 := by
    have hterm (i : Fin D) : ‖n i • (b i : Coordinates D)‖ ≤ ρ / (2 * D) := by
      have h' : ((|n i| : ℤ) : ℝ) ≤ x i := by
        exact (Int.cast_le.mpr (h i)).trans (Int.floor_le (x i))
      rw [← Int.cast_smul_eq_zsmul ℝ, norm_smul, Real.norm_eq_abs, ← Int.cast_abs]
      calc
        _ ≤ x i * ‖(b i : Coordinates D)‖ := mul_le_mul_of_nonneg_right h' (hn i).le
        _ = _ := by
          dsimp [x]
          rw [← div_div, div_mul_cancel₀ _ (hn i).ne']
    change ‖(∑ i, n i • b i : cyclicLattice M ℓ).val‖ ≤ _
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    calc
      _ ≤ ∑ i, ‖n i • (b i : Coordinates D)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin D, ρ / (2 * D) := Finset.sum_le_sum fun i _ => hterm i
      _ = _ := by simp; field_simp
  have hmem (v : cyclicLattice M ℓ) (hv : ‖(v : Coordinates D)‖ ≤ ρ) :
      g v ∈ bohrSet M ℓ ρ := by
    refine ⟨v, cyclicClass_lifts hj hM v, fun i => ?_⟩
    exact (PiLp.norm_apply_le (v : Coordinates D) i).trans hv
  have hcoeff (n : CoefficientBox R) (i : Fin D) : |(n i : ℤ)| ≤ R i :=
    abs_le.mpr (Finset.mem_Icc.mp (n i).property)
  have hsmall (n : CoefficientBox R) : ‖(B fun i => (n i : ℤ) : Coordinates D)‖ ≤ ρ/2 :=
    hbox _ (hcoeff n)
  have hcount :
      (ρ / (2 * (D : ℝ))) ^ D * (2 : ℝ)⁻¹ ^ (D ^ 2) * M ≤
        (Fintype.card (CoefficientBox R) : ℝ) := by
    apply le_trans _ (coefficientBox_card_bound x (fun i => (hx i).le))
    have hp : 0 < ∏ i, ‖(b i : Coordinates D)‖ := Finset.prod_pos (fun i _ => hn i)
    have hi := inv_anti₀ hp hb
    have hp' : (2 : ℝ)⁻¹ ^ (D^2) * (M : ℝ) ≤ (∏ i, ‖(b i : Coordinates D)‖)⁻¹ := by
      simpa [div_eq_mul_inv, mul_inv_rev, ← inv_pow, mul_comm] using hi
    have he : ∏ i, x i = (ρ / (2 * (D : ℝ)))^D / (∏ i, ‖(b i : Coordinates D)‖) := by
      simp only [x, ← div_div, Finset.prod_div_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, div_pow]
    rw [he, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left hp' (by positivity)
  have hlift (n : CoefficientBox R) : liftedVector b n = (B fun i => (n i : ℤ) : Coordinates D) := by
    simp [liftedVector, B]
  refine ⟨b, R, g, fun i => rfl, hcount, cyclicClass_lifts hj hM, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m heq
    let a := B (fun i => (n i : ℤ))
    let c := B (fun i => (m i : ℤ))
    have hz : g (a-c) = 0 := by rw [map_sub, sub_eq_zero.mpr heq]
    have hintegral := mem_integerLattice.mp ((cyclicClass_eq_zero hj hM (a-c)).mp hz)
    have hnorm : ‖(a-c : cyclicLattice M ℓ).val‖ ≤ ρ :=
      (norm_sub_le _ _).trans (by have h₁ := hsmall n; have h₂ := hsmall m; linarith)
    have hac : a = c := by
      suffices a-c = 0 from sub_eq_zero.mp this
      apply Subtype.ext
      ext i
      obtain ⟨z, hz⟩ := hintegral i
      have h : |(z : ℝ)| ≤ ρ := hz ▸ (PiLp.norm_apply_le _ i).trans hnorm
      have h' : |z| < 1 := by exact_mod_cast (show |(z : ℝ)| < 1 by linarith)
      have hz0 : z = 0 := by have := abs_lt.mp h'; omega
      simpa [hz0] using hz.symm
    funext i
    apply Subtype.ext
    have hh (w : Fin D → ℤ) : b.repr (B w) i = w i := by
      simp [B, Finsupp.finsetSum_apply, Finsupp.single_apply]
    exact (hh _).symm.trans ((congrArg (fun v => b.repr v i) hac).trans (hh _))
  · intro n i
    rw [hlift]
    exact (PiLp.norm_apply_le _ i).trans (hsmall n)
  · intro n
    exact hmem _ ((hsmall n).trans (by linarith))
  · intro n m
    rw [← map_sub]
    apply hmem
    exact (norm_sub_le _ _).trans (by have h₁ := hsmall n; have h₂ := hsmall m; linarith)
  · intro d f hadd
    have hBohr (n : Fin D → ℤ) (h : ∀ i, |n i| ≤ R i) :
        g (B n) ∈ bohrSet M ℓ ρ := hmem _ ((hbox n h).trans (by linarith))
    have hzero : (0 : ZMod M) ∈ bohrSet M ℓ ρ := by
      simpa [B] using hBohr 0 (fun i => by simpa using hR i)
    have hf0 : f 0 = 0 := by
      have h := hadd 0 0 hzero hzero (by simpa using hzero)
      simpa using h
    have hmultiple (i : Fin D) (z : ℤ) (hz : |z| ≤ R i) :
        f (g (z • b i)) = (z : ℝ) • f (g (b i)) := by
      have hm (a : ℤ) (ha : |a| ≤ R i) : g (a • b i) ∈ bohrSet M ℓ ρ := by
        let w : Fin D → ℤ := Function.update 0 i a
        have hw (k : Fin D) : |w k| ≤ R k := by
          by_cases hki : k = i
          · simpa [w, hki] using ha
          · simpa [w, Function.update_of_ne hki] using hR k
        simpa [B, w, Function.update_apply, apply_ite (fun a : ℤ => a • b _)] using hBohr w hw
      have hnat (a : ℕ) (ha : (a : ℤ) ≤ R i) :
          f (g ((a : ℤ) • b i)) = (a : ℝ) • f (g (b i)) := by
        induction a with
        | zero => simp [hf0]
        | succ a ih =>
          have h1 : (1 : ℤ) ≤ R i := by omega
          have ha' : (a : ℤ) ≤ R i := by omega
          have hsum : g ((a : ℤ) • b i) + g (b i) = g (((a+1 : ℕ) : ℤ) • b i) := by
            simp [Nat.cast_succ, add_smul]
          have hadd' := hadd (g ((a : ℤ) • b i)) (g (b i))
            (hm _ (by simpa using ha')) (by simpa using hm 1 (by simpa using h1))
            (hsum ▸ hm ((a+1 : ℕ) : ℤ) (by rw [abs_of_nonneg (by positivity)]; exact ha))
          rw [hsum, ih ha'] at hadd'
          rw [hadd', Nat.cast_succ, add_smul, one_smul]
      cases z with
      | ofNat a =>
        exact hnat a (by simpa using hz)
      | negSucc a =>
        let t := a+1
        have hneg : Int.negSucc a = -(t : ℤ) := rfl
        have ht : (t : ℤ) ≤ R i := by simpa only [hneg, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (t : ℤ))] using hz
        have hsum : g ((t : ℤ) • b i) + g (Int.negSucc a • b i) = 0 := by simp [hneg]
        have h := hadd _ _ (hm (t : ℤ) (by rw [abs_of_nonneg (by positivity)]; exact ht))
          (hm _ hz) (by rw [hsum]; exact hzero)
        rw [hsum, hf0, hnat t ht] at h
        rw [show (Int.negSucc a : ℝ) = -(t : ℝ) by exact_mod_cast hneg, neg_smul]
        exact eq_neg_of_add_eq_zero_right h.symm
    let T : Coordinates D →ₗ[ℝ] (Fin d → ℝ) :=
      (b.ofZLatticeBasis ℝ (cyclicLattice M ℓ)).constr ℝ (fun i => f (g (b i)))
    refine ⟨T, fun n => ?_⟩
    have hpartial (s : Finset (Fin D)) :
        g (∑ i ∈ s, (n i : ℤ) • b i) ∈ bohrSet M ℓ ρ := by
      let w (i : Fin D) : ℤ := if i ∈ s then n i else 0
      have hw (i : Fin D) : |w i| ≤ R i := by
        by_cases hi : i ∈ s
        · simpa [w, hi] using hcoeff n i
        · simpa [w, hi] using hR i
      simpa [B, w, ite_smul, Finset.sum_filter] using hBohr w hw
    have hf (s : Finset (Fin D)) :
        f (g (∑ i ∈ s, (n i : ℤ) • b i)) = ∑ i ∈ s, (n i : ℤ) • f (g (b i)) := by
      induction s using Finset.induction_on with
      | empty => simp [hf0]
      | insert i s hi ih =>
        have hs := hpartial (insert i s)
        simp only [Finset.sum_insert hi, map_add] at hs ⊢
        have hsingle := hpartial {i}
        simp only [Finset.sum_singleton] at hsingle
        rw [hadd _ _ hsingle (hpartial s) hs, ih, hmultiple i _ (hcoeff n i)]
        simp [← Int.cast_smul_eq_zsmul ℝ]
    change f (g (∑ i, (n i : ℤ) • b i)) = _
    rw [hf, liftedVector, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ, map_smul]
    congr 1
    rw [← Basis.ofZLatticeBasis_apply ℝ (cyclicLattice M ℓ) b i]
    exact ((b.ofZLatticeBasis ℝ _).constr_basis ℝ (fun j => f (g (b j))) i).symm

/-- A coefficient box with the explicit progression bound has at least `M / Q`
elements under the common size convention. -/
theorem controlledProgressionCard (p q : ℕ) :
    ∃ C : ℕ, ∀ (A : ℝ) (D M : ℕ) (ρ : ℝ) (R : Fin D → ℤ),
      2 ≤ A → 0 < D → 0 < ρ → ρ ≤ 1 / 4 →
      InvSizeSpec.ControlledCount A p D → ρ⁻¹ ≤ InvSizeSpec.Q A q →
      (ρ / (2 * (D : ℝ))) ^ D * (2 : ℝ)⁻¹ ^ (D ^ 2) * M ≤
        (Fintype.card (CoefficientBox R) : ℝ) →
      (M : ℝ) / InvSizeSpec.Q A C ≤ (Fintype.card (CoefficientBox R) : ℝ) := by
  obtain ⟨C, hC⟩ := controlledSize p q
  refine ⟨C, fun A D M ρ R hA hD hρ hρ' hd hr hcard => ?_⟩
  rw [div_eq_inv_mul]
  exact (mul_le_mul_of_nonneg_right (hC A D ρ hA hD hρ hρ' hd hr) (by positivity)).trans hcard

end

end LocalUniformity.InvProgression
