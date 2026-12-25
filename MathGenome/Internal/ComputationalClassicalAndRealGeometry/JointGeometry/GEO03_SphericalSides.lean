import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SphericalSides
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_SphericalTriangle
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_RoundMinimizers

set_option autoImplicit false

noncomputable section

namespace JointGeometry.SphericalSides

open JointGeometry.SpaceFormSpecs JointGeometry.RoundModelSpecs
open JointGeometry.SphericalTriangle
open JointGeometry.SphericalTriangleSpecs (dualNormal dualNormal_dot)
open P202.SpaceFormData (E EuclideanModel SphericalModel)
open P202.GeodesicData (Phase)
open scoped RealInnerProductSpace BigOperators

private theorem point_norm (p : Sphere 2) : ‖p.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp p.property

private theorem point_inner_self (p : Sphere 2) : ⟪p.val, p.val⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, point_norm, one_pow]

private theorem unit_inner_bounds {u v : E 3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    -1 ≤ ⟪u, v⟫ ∧ ⟪u, v⟫ ≤ 1 := by
  have h := abs_real_inner_le_norm u v
  rw [hu, hv, mul_one] at h
  exact abs_le.mp h

private theorem unit_arccos_bounds {u v : E 3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : u ≠ v) (hneg : u ≠ -v) :
    0 < Real.arccos ⟪u, v⟫ ∧ Real.arccos ⟪u, v⟫ < Real.pi := by
  obtain ⟨hl, hr⟩ := unit_inner_bounds hu hv
  refine ⟨Real.arccos_pos.mpr (hr.lt_of_ne ?_), Real.arccos_lt_pi.mpr (hl.lt_of_ne ?_)⟩
  · intro h
    apply hne
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hs := norm_sub_sq_real u v
    rw [hu, hv, h] at hs
    nlinarith [norm_nonneg (u - v)]
  · intro h
    apply hneg
    apply eq_neg_of_add_eq_zero_left
    apply norm_eq_zero.mp
    have hs := norm_add_sq_real u v
    rw [hu, hv, ← h] at hs
    nlinarith [norm_nonneg (u + v)]

theorem open_hemisphere (T : Triangle) :
    ∃ w : E 3, ‖w‖ = 1 ∧
      (∀ i, 0 < sphereDot (n := 2) w (T.vertex i).val) ∧
      ∀ x ∈ region T, 0 < sphereDot (n := 2) w x.val := by
  let v := ∑ i, dualNormal T i
  have hv (i : Fin 3) : ⟪v, (T.vertex i).val⟫ = 1 := by
    change ⟪∑ k, dualNormal T k, (T.vertex i).val⟫ = 1
    rw [sum_inner]
    change (∑ k, sphereDot (dualNormal T k) (T.vertex i).val) = 1
    simp [dualNormal_dot, eq_comm]
  have hv₀ : ‖v‖ ≠ 0 := by
    intro h
    simpa [norm_eq_zero.mp h] using hv 0
  let w := ‖v‖⁻¹ • v
  have hw (i : Fin 3) : ⟪w, (T.vertex i).val⟫ = ‖v‖⁻¹ := by
    simp [w, real_inner_smul_left, hv]
  have hpos : 0 < ‖v‖⁻¹ := inv_pos.mpr (lt_of_le_of_ne (norm_nonneg v) hv₀.symm)
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_cancel₀ hv₀]
  · intro i
    change 0 < ⟪w, (T.vertex i).val⟫
    rwa [hw]
  · intro x hx
    obtain ⟨c, hc, hx⟩ := hx
    have hsome : ∃ i, 0 < c i := by
      by_contra! h
      have hzero i : c i = 0 := (hc i).antisymm' (h i)
      have hz : x.val = 0 := by simpa [hzero] using hx
      simpa [hz] using point_norm x
    obtain ⟨i, hi⟩ := hsome
    change 0 < ⟪w, x.val⟫
    rw [hx, inner_sum]
    simp only [real_inner_smul_right, hw]
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hc j) hpos.le)
      ⟨i, Finset.mem_univ _, mul_pos hi hpos⟩

private theorem vertex_arccos_bounds (T : Triangle) {i j : Fin 3} (hij : i ≠ j) :
    let θ := Real.arccos ⟪(T.vertex i).val, (T.vertex j).val⟫
    0 < θ ∧ θ < Real.pi := by
  apply unit_arccos_bounds (point_norm _) (point_norm _)
  · intro h
    have hd := congrArg (sphereDot (n := 2) (dualNormal T i)) h
    simp [dualNormal_dot, hij] at hd
  · intro h
    have hd := congrArg (fun x : E 3 => ⟪dualNormal T i, x⟫) h
    rw [inner_neg_right] at hd
    change sphereDot (dualNormal T i) (T.vertex i).val =
      -sphereDot (dualNormal T i) (T.vertex j).val at hd
    simp [dualNormal_dot, hij] at hd

theorem sideLength_bounds (T : Triangle) (i : Fin 3) :
    0 < sideLength T i ∧ sideLength T i < Real.pi :=
  vertex_arccos_bounds T (by omega : i + 1 ≠ i + 2)

private theorem tangent_dual (T : Triangle) {i j : Fin 3} (k : Fin 3)
    (hki : k ≠ i) :
    ⟪dualNormal T k, sideTangent T i j⟫ =
      ‖sideProjection T i j‖⁻¹ * (if k = j then 1 else 0) := by
  change ⟪dualNormal T k, ‖sideProjection T i j‖⁻¹ • ((T.vertex j).val -
    ⟪(T.vertex i).val, (T.vertex j).val⟫ • (T.vertex i).val)⟫ = _
  simp only [real_inner_smul_right, inner_sub_right]
  change ‖sideProjection T i j‖⁻¹ * (sphereDot (dualNormal T k) (T.vertex j).val -
    ⟪(T.vertex i).val, (T.vertex j).val⟫ * sphereDot (dualNormal T k) (T.vertex i).val) = _
  simp [dualNormal_dot, hki]

theorem angle_bounds (T : Triangle) (i : Fin 3) :
    0 < angle T i ∧ angle T i < Real.pi := by
  have hi₁ : i ≠ i + 1 := by omega
  have hi₂ : i ≠ i + 2 := by omega
  have h₁₂ : i + 1 ≠ i + 2 := by omega
  have h₁ := (sideTangent_unit T i (i + 1) hi₁).2
  have h₂ := (sideTangent_unit T i (i + 2) hi₂).2
  change 0 < Real.arccos ⟪sideTangent T i (i + 1), sideTangent T i (i + 2)⟫ ∧ _
  have hpos : ‖sideProjection T i (i + 1)‖⁻¹ ≠ 0 := by
    intro h
    change ‖‖sideProjection T i (i + 1)‖⁻¹ • sideProjection T i (i + 1)‖ = 1 at h₁
    simp [h] at h₁
  have hl := tangent_dual T (j := i + 1) (i + 1) hi₁.symm
  have hr := tangent_dual T (j := i + 2) (i + 1) hi₁.symm
  simp at hl
  simp [h₁₂] at hr
  refine unit_arccos_bounds h₁ h₂ ?_ ?_
  · intro h
    apply hpos
    rw [← hl, h, hr]
  · intro h
    apply hpos
    rw [← hl, h, inner_neg_right, hr, neg_zero]

private theorem cos_vertex_arccos (p q : Sphere 2) :
    Real.cos (Real.arccos ⟪p.val, q.val⟫) = ⟪p.val, q.val⟫ :=
  let h := unit_inner_bounds (point_norm p) (point_norm q)
  Real.cos_arccos h.1 h.2

theorem sideTangent_formula (T : Triangle) (i j : Fin 3) (hij : i ≠ j) :
    let θ := Real.arccos (sphereDot (n := 2) (T.vertex i).val (T.vertex j).val)
    sideTangent T i j =
      (Real.sin θ)⁻¹ • ((T.vertex j).val - Real.cos θ • (T.vertex i).val) := by
  let p := T.vertex i
  let q := T.vertex j
  let θ := Real.arccos ⟪p.val, q.val⟫
  have hcos : Real.cos θ = ⟪p.val, q.val⟫ := cos_vertex_arccos p q
  have hcos' : ⟪q.val, p.val⟫ = Real.cos θ := (real_inner_comm _ _).trans hcos.symm
  have hs := vertex_arccos_bounds T hij
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hs.1 hs.2
  have hsq : ‖q.val - Real.cos θ • p.val‖ ^ 2 = (Real.sin θ) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, point_norm, point_norm,
      mul_one, sq_abs, real_inner_smul_right, hcos']
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hnorm : ‖q.val - Real.cos θ • p.val‖ = Real.sin θ := by
    nlinarith [norm_nonneg (q.val - Real.cos θ • p.val)]
  change ‖q.val - ⟪p.val, q.val⟫ • p.val‖⁻¹ • (q.val - ⟪p.val, q.val⟫ • p.val) =
    (Real.sin θ)⁻¹ • (q.val - Real.cos θ • p.val)
  rw [← hcos, hnorm]

private theorem circle_cone (p q x : Sphere 2) (e : E 3) (L : ℝ)
    (hL : 0 < L) (hπ : L < Real.pi) (he : ⟪p.val, e⟫ = 0) (hen : ‖e‖ = 1)
    (hq : q.val = Real.cos L • p.val + Real.sin L • e) :
    (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x.val = a • p.val + b • q.val) ↔
      ∃ t ∈ Set.Icc 0 L, x.val = Real.cos t • p.val + Real.sin t • e := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hL hπ
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, ha, hb, hx⟩
    let c := a + b * Real.cos L
    let d := b * Real.sin L
    have hxd : x.val = c • p.val + d • e := by
      rw [hx, hq]
      dsimp [c, d]
      module
    have he' : ⟪e, p.val⟫ = 0 := (real_inner_comm _ _).trans he
    have hee : ⟪e, e⟫ = 1 := by simp [hen]
    have hsq : c ^ 2 + d ^ 2 = 1 := by
      have h := point_inner_self x
      rw [hxd] at h
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        he, he', point_inner_self, hee, mul_one, mul_zero, zero_add, add_zero] at h
      simpa only [pow_two] using h
    let z : ℂ := ⟨c, d⟩
    have hzsq : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa only [z, pow_two] using hsq
    have hz : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
    let t := z.arg
    have ht0 : 0 ≤ t := Complex.arg_nonneg_iff.mpr (mul_nonneg hb hs.le)
    have htπ : t ≤ Real.pi := Complex.arg_le_pi z
    have htc : Real.cos t = c := by simp [t, Complex.cos_arg hz0, hz, z]
    have hts : Real.sin t = d := by simp [t, Complex.sin_arg, hz, z]
    have hdiff : Real.sin (L - t) = a * Real.sin L := by
      rw [Real.sin_sub, htc, hts]
      dsimp [c, d]
      ring
    have htL : t ≤ L := by
      by_contra! h
      have hn := Real.sin_neg_of_neg_of_neg_pi_lt (x := L - t) (by linarith) (by linarith)
      rw [hdiff] at hn
      exact hn.not_ge (mul_nonneg ha hs.le)
    exact ⟨t, ⟨ht0, htL⟩, by rw [htc, hts, hxd]⟩
  · rintro ⟨t, ⟨ht0, htL⟩, hx⟩
    have ha := Real.sin_nonneg_of_nonneg_of_le_pi (x := L - t) (by linarith) (by linarith)
    have hb := Real.sin_nonneg_of_nonneg_of_le_pi ht0 (htL.trans hπ.le)
    refine ⟨Real.sin (L - t) / Real.sin L, Real.sin t / Real.sin L,
      div_nonneg ha hs.le, div_nonneg hb hs.le, ?_⟩
    have hcoeff : Real.sin (L - t) / Real.sin L +
        Real.sin t / Real.sin L * Real.cos L = Real.cos t := by
      rw [Real.sin_sub]
      field_simp
      ring
    rw [hx, hq, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, hcoeff,
      div_mul_cancel₀ _ hs.ne']

theorem side_is_minor_arc {A : EuclideanModel 3} {B : SphericalModel 2 1 A} (h : IsRound B)
    (T : Triangle) (i : Fin 3) :
    let p := T.vertex (i + 1)
    let q := T.vertex (i + 2)
    let L := sideLength T i
    ∃ γ : ℝ → Phase B.manifold,
      IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection γ ∧
      IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p q L γ ∧
      B.ambientVector (γ 0).1 (γ 0).2 = sideTangent T (i + 1) (i + 2) ∧
      side T i = (fun t => (γ t).1) '' Set.Icc 0 L := by
  intro p q L
  let e := sideTangent T (i + 1) (i + 2)
  have hne : i + 1 ≠ i + 2 := by omega
  have hd : lengthDistance (sphereMetric B) p q = L := h.distance _ _
  obtain ⟨h0, hπ⟩ := sideLength_bounds T i
  have h0' : 0 < lengthDistance (sphereMetric B) p q := hd.symm ▸ h0
  have hπ' : lengthDistance (sphereMetric B) p q < Real.pi := hd.symm ▸ hπ
  have hdir : e = (Real.sin (lengthDistance (sphereMetric B) p q))⁻¹ •
      (q.val - Real.cos (lengthDistance (sphereMetric B) p q) • p.val) := by
    rw [hd]
    exact sideTangent_formula T _ _ hne
  obtain ⟨γ, hγ, hp, hq, he⟩ := (RoundMinimizers.minor_direction h p q h0' hπ' e).mpr hdir
  rw [hd] at hq
  have hOn : IsUnitSpeedGeodesicOn (sphereMetric B) B.connection (Set.Icc 0 L) γ :=
    ⟨hγ.1, fun t _ => hγ.2.1 t (Set.mem_univ _), fun t _ => hγ.2.2 t (Set.mem_univ _)⟩
  obtain ⟨het, hen, hform⟩ := h.geodesic_formula γ hγ
  have hform' (t : ℝ) : (γ t).1.val = Real.cos t • p.val + Real.sin t • e := by
    simpa only [hp, he] using hform t
  have he' : ⟪p.val, e⟫ = 0 := (sideTangent_unit T _ _ hne).1
  have hen' : ‖e‖ = 1 := (sideTangent_unit T _ _ hne).2
  have hq' : q.val = Real.cos L • p.val + Real.sin L • e := by
    simpa only [hq] using hform' L
  refine ⟨γ, hγ, ⟨h0.le, hp, hq, hOn, hd.symm⟩, he, ?_⟩
  ext x
  change (∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x.val = a • p.val + b • q.val) ↔
    ∃ t ∈ Set.Icc 0 L, (γ t).1 = x
  rw [circle_cone p q x e L h0 hπ he' hen' hq']
  constructor
  · rintro ⟨t, ht, hx⟩
    exact ⟨t, ht, Subtype.ext ((hform' t).trans hx.symm)⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, hform' t⟩

private theorem cos_sideLength (T : Triangle) (i : Fin 3) :
    Real.cos (sideLength T i) = ⟪(T.vertex (i + 1)).val, (T.vertex (i + 2)).val⟫ :=
  cos_vertex_arccos _ _

private theorem cos_angle (T : Triangle) (i : Fin 3) :
    Real.cos (angle T i) = ⟪sideTangent T i (i + 1), sideTangent T i (i + 2)⟫ := by
  have h := unit_inner_bounds (sideTangent_unit T i (i + 1) (by omega)).2
    (sideTangent_unit T i (i + 2) (by omega)).2
  exact Real.cos_arccos h.1 h.2

private theorem vertex_decomp (T : Triangle) {i j : Fin 3} (hij : i ≠ j) :
    let θ := Real.arccos ⟪(T.vertex i).val, (T.vertex j).val⟫
    (T.vertex j).val = Real.cos θ • (T.vertex i).val + Real.sin θ • sideTangent T i j := by
  intro θ
  have hb := vertex_arccos_bounds T hij
  have hs : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hb.1 hb.2).ne'
  have ht : sideTangent T i j = (Real.sin θ)⁻¹ •
      ((T.vertex j).val - Real.cos θ • (T.vertex i).val) := sideTangent_formula T i j hij
  rw [ht, smul_smul, mul_inv_cancel₀ hs, one_smul]
  abel

private theorem sideLength_next (T : Triangle) (i : Fin 3) :
    sideLength T (i + 1) = Real.arccos ⟪(T.vertex i).val, (T.vertex (i + 2)).val⟫ := by
  change Real.arccos ⟪(T.vertex (i + 1 + 1)).val, (T.vertex (i + 1 + 2)).val⟫ = _
  rw [show i + 1 + 1 = i + 2 by omega, show i + 1 + 2 = i by omega, real_inner_comm]

private theorem sideLength_prev (T : Triangle) (i : Fin 3) :
    sideLength T (i + 2) = Real.arccos ⟪(T.vertex i).val, (T.vertex (i + 1)).val⟫ := by
  change Real.arccos ⟪(T.vertex (i + 2 + 1)).val, (T.vertex (i + 2 + 2)).val⟫ = _
  rw [show i + 2 + 1 = i by omega, show i + 2 + 2 = i + 1 by omega]

theorem side_cosine_law (T : Triangle) (i : Fin 3) :
    Real.cos (sideLength T i) =
      Real.cos (sideLength T (i + 1)) * Real.cos (sideLength T (i + 2)) +
      Real.sin (sideLength T (i + 1)) * Real.sin (sideLength T (i + 2)) *
        Real.cos (angle T i) := by
  have h₁ : i ≠ i + 1 := by omega
  have h₂ : i ≠ i + 2 := by omega
  have hq : (T.vertex (i + 1)).val = Real.cos (sideLength T (i + 2)) • (T.vertex i).val +
      Real.sin (sideLength T (i + 2)) • sideTangent T i (i + 1) := by
    rw [sideLength_prev]
    exact vertex_decomp T h₁
  have hr : (T.vertex (i + 2)).val = Real.cos (sideLength T (i + 1)) • (T.vertex i).val +
      Real.sin (sideLength T (i + 1)) • sideTangent T i (i + 2) := by
    rw [sideLength_next]
    exact vertex_decomp T h₂
  have hu : ⟪sideTangent T i (i + 1), (T.vertex i).val⟫ = 0 :=
    (real_inner_comm _ _).trans (sideTangent_unit T _ _ h₁).1
  have hv : ⟪(T.vertex i).val, sideTangent T i (i + 2)⟫ = 0 :=
    (sideTangent_unit T _ _ h₂).1
  rw [cos_sideLength, hq, hr, cos_angle]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hu, hv, point_inner_self, mul_zero, mul_one, zero_add, add_zero]
  ring

private theorem det_sq_gram (p q r : E 3) :
    (Matrix.det (Matrix.of ![fun k => p k, fun k => q k, fun k => r k])) ^ 2 =
      ⟪p, p⟫ * ⟪q, q⟫ * ⟪r, r⟫ + 2 * ⟪p, q⟫ * ⟪p, r⟫ * ⟪q, r⟫ -
        ⟪p, p⟫ * ⟪q, r⟫ ^ 2 - ⟪q, q⟫ * ⟪p, r⟫ ^ 2 - ⟪r, r⟫ * ⟪p, q⟫ ^ 2 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

private theorem det_vertex_cyclic (T : Triangle) (i : Fin 3) :
    Matrix.det (Matrix.of (fun j k => (T.vertex j).val k)) =
      Matrix.det (Matrix.of ![fun k => (T.vertex i).val k, fun k => (T.vertex (i + 1)).val k,
        fun k => (T.vertex (i + 2)).val k]) := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  fin_cases i <;> simp [Fin.add_def] <;> ring

private theorem sin_side_pos (T : Triangle) (i : Fin 3) :
    0 < Real.sin (sideLength T i) :=
  Real.sin_pos_of_pos_of_lt_pi (sideLength_bounds T i).1 (sideLength_bounds T i).2

theorem determinant_sine (T : Triangle) (i : Fin 3) :
    |Matrix.det (fun j k => (T.vertex j).val k)| =
      Real.sin (sideLength T (i + 1)) * Real.sin (sideLength T (i + 2)) *
        Real.sin (angle T i) := by
  let a := sideLength T i
  let b := sideLength T (i + 1)
  let c := sideLength T (i + 2)
  let A := angle T i
  let D := Matrix.det (fun j k => (T.vertex j).val k)
  have hpq : ⟪(T.vertex i).val, (T.vertex (i + 1)).val⟫ = Real.cos c := by
    change _ = Real.cos (sideLength T (i + 2))
    rw [sideLength_prev, cos_vertex_arccos]
  have hpr : ⟪(T.vertex i).val, (T.vertex (i + 2)).val⟫ = Real.cos b := by
    change _ = Real.cos (sideLength T (i + 1))
    rw [sideLength_next, cos_vertex_arccos]
  have hqr : ⟪(T.vertex (i + 1)).val, (T.vertex (i + 2)).val⟫ = Real.cos a :=
    (cos_sideLength T i).symm
  have hcos : Real.cos a - Real.cos b * Real.cos c = Real.sin b * Real.sin c * Real.cos A :=
    sub_eq_of_eq_add' (side_cosine_law T i)
  have hb : 1 - Real.cos b ^ 2 = Real.sin b ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq b]
  have hc : 1 - Real.cos c ^ 2 = Real.sin c ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq c]
  have hA : 1 - Real.cos A ^ 2 = Real.sin A ^ 2 := by
    linarith only [Real.sin_sq_add_cos_sq A]
  have hsq : D ^ 2 = (Real.sin b * Real.sin c * Real.sin A) ^ 2 := calc
    D ^ 2 = (1 - Real.cos b ^ 2) * (1 - Real.cos c ^ 2) -
        (Real.cos a - Real.cos b * Real.cos c) ^ 2 := by
      change (Matrix.det (Matrix.of (fun j k => (T.vertex j).val k))) ^ 2 = _
      rw [det_vertex_cyclic T i, det_sq_gram, point_inner_self, point_inner_self,
        point_inner_self, hpq, hpr, hqr]
      ring
    _ = (Real.sin b * Real.sin c) ^ 2 * (1 - Real.cos A ^ 2) := by
      rw [hb, hc, hcos]
      ring
    _ = _ := by rw [hA]; ring
  have hsA : 0 < Real.sin A :=
    Real.sin_pos_of_pos_of_lt_pi (angle_bounds T i).1 (angle_bounds T i).2
  have hprod : 0 ≤ Real.sin b * Real.sin c * Real.sin A :=
    (mul_pos (mul_pos (sin_side_pos T (i + 1)) (sin_side_pos T (i + 2))) hsA).le
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq |>.trans (abs_of_nonneg hprod)

private theorem sin_product_cycle (T : Triangle) (i : Fin 3) :
    Real.sin (sideLength T (i + 1)) * Real.sin (sideLength T (i + 2)) *
      Real.sin (sideLength T i) =
    Real.sin (sideLength T 0) * Real.sin (sideLength T 1) * Real.sin (sideLength T 2) := by
  fin_cases i <;> simp [Fin.add_def] <;> ring

theorem sine_law (T : Triangle) (i j : Fin 3) :
    Real.sin (angle T i) / Real.sin (sideLength T i) =
      Real.sin (angle T j) / Real.sin (sideLength T j) := by
  let D := |Matrix.det (fun j k => (T.vertex j).val k)|
  let P := Real.sin (sideLength T 0) * Real.sin (sideLength T 1) * Real.sin (sideLength T 2)
  have hP : P ≠ 0 := (mul_pos (mul_pos (sin_side_pos T 0) (sin_side_pos T 1))
    (sin_side_pos T 2)).ne'
  have h (k : Fin 3) : Real.sin (angle T k) / Real.sin (sideLength T k) = D / P := by
    apply (div_eq_div_iff (sin_side_pos T k).ne' hP).mpr
    rw [show P = _ from (sin_product_cycle T k).symm, show D = _ from determinant_sine T k]
    ring
  exact (h i).trans (h j).symm

end JointGeometry.SphericalSides
