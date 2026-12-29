import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C03_CONE_TRICHOTOMY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.DirectionTrichotomy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ConeEvents
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.UniformSphere

noncomputable section
open MeasureTheory Metric Filter Set Module
open scoped ENNReal Topology RealInnerProductSpace InnerProductSpace
namespace A056
open ConeEvents
namespace ConeProof
variable {n m d : ℕ}
private lemma flag (V : G n d) (v : E n) (hv : v ∈ planeSubspace V) (hu : ‖v‖ = 1) :
    ∃ W : G n (d-1), v ∈ (planeSubspace W)ᗮ ∧
      planeSubspace V = planeSubspace W ⊔ ℝ ∙ v := by
  let L := ℝ ∙ v
  let U := planeSubspace V ⊓ Lᗮ
  have hl : L ≤ planeSubspace V := (Submodule.span_singleton_le_iff_mem _ _).mpr hv
  have ho : U ⟂ L := inf_le_right
  have he : planeSubspace V = U ⊔ L := by
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left hl)
    exact Submodule.mem_sup.mpr ⟨x - L.starProjection x,
      ⟨(planeSubspace V).sub_mem hx (hl (L.starProjection_apply_mem x)),
        Submodule.sub_starProjection_mem_orthogonal x⟩, L.starProjection x,
        L.starProjection_apply_mem x, sub_add_cancel _ _⟩
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U L
  have hn : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  have hL : finrank ℝ L = 1 := finrank_span_singleton hn
  rw [← he, ho.disjoint.eq_bot, finrank_bot, hL,
    show finrank ℝ (planeSubspace V) = d from V.property.2] at hd
  obtain ⟨W, hw⟩ := plane_exists U (show finrank ℝ U = d-1 by omega)
  refine ⟨W, ?_⟩
  rw [hw]
  exact ⟨ho.symm (Submodule.mem_span_singleton_self v), he⟩

private lemma residual (V : G n d) (W : G n (d-1))
    (e : ↥(planeSubspace W)ᗮ) (hu : ‖e‖ = 1)
    (he : planeSubspace V = planeSubspace W ⊔ ℝ ∙ (e : E n)) (v : E n) :
    perpProj V v = perpProj W v - ⟪(e : E n), v⟫_ℝ • (e : E n) := by
  let U := planeSubspace W
  let L := ℝ ∙ (e : E n)
  have h : (U ⊔ L).starProjection v = U.starProjection v + L.starProjection v := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · exact Submodule.mem_sup.mpr ⟨_, U.starProjection_apply_mem v, _,
        L.starProjection_apply_mem v, rfl⟩
    have ho : L ⟂ U := (Submodule.span_singleton_le_iff_mem _ _).mpr e.property
    rw [← Submodule.inf_orthogonal, Submodule.mem_inf, ← sub_sub]
    refine ⟨Uᗮ.sub_mem (Submodule.sub_starProjection_mem_orthogonal v)
      (ho (L.starProjection_apply_mem v)), ?_⟩
    rw [sub_right_comm]
    exact Lᗮ.sub_mem (Submodule.sub_starProjection_mem_orthogonal v)
      (ho.symm (U.starProjection_apply_mem v))
  rw [plane_perp_projection, plane_perp_projection, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_orthogonal_val, he, h, ← sub_sub,
    Submodule.starProjection_unit_singleton ℝ (show ‖(e : E n)‖ = 1 from hu)]

private lemma rotate_perp (V : G n d) (g : O n) (v : E n) :
    perpProj (rotatePlane V g) (g v) = g (perpProj V v) := by
  rw [perpProj, perpProj, sub_apply, sub_apply,
    one_apply_eq_self, one_apply_eq_self, map_sub,
    plane_projection V]
  change g v - ((planeSubspace V).map g.toLinearEquiv.toLinearMap).starProjection (g v) = _
  rw [Submodule.starProjection_map_apply, g.symm_apply_apply]

private lemma norm_formula (V : G n d) (W : G n (d-1))
    (e : ↥(planeSubspace W)ᗮ) (hu : ‖e‖ = 1)
    (he : planeSubspace V = planeSubspace W ⊔ ℝ ∙ (e : E n))
    (h : O n) (k : Orthogonal ↥(planeSubspace W)ᗮ) (v : E n) :
    let g := h * extendRotation (planeSubspace W) k
    let y := (planeSubspace W)ᗮ.orthogonalProjectionOnto v
    ‖perpProj (rotatePlane V g) (h v)‖ = ‖y - ⟪k e, y⟫_ℝ • k e‖ ∧
    ‖perpProj (rotatePlane W g) (h v)‖ = ‖y‖ := by
  intro g y
  let U := planeSubspace W
  let a := extendRotation U k
  obtain ⟨w,rfl⟩ := a.surjective v
  have hy : y = k (Uᗮ.orthogonalProjectionOnto w) := by
    apply Subtype.ext
    change Uᗮ.starProjection (a w) = _
    rw [Submodule.starProjection_orthogonal_val]
    have hw : U.starProjection (a w) = U.starProjection w := by
      apply Submodule.eq_starProjection_of_mem_orthogonal (U.starProjection_apply_mem w)
      unfold a
      rw [extendRotation_apply, add_sub_cancel_left]
      exact Subtype.property _
    rw [hw]
    unfold a
    rw [extendRotation_apply, add_sub_cancel_left]
  change ‖perpProj (rotatePlane V g) (g w)‖ = _ ∧ ‖perpProj (rotatePlane W g) (g w)‖ = _
  rw [rotate_perp, rotate_perp, g.norm_map, g.norm_map, hy, k.inner_map_map,
    ← map_smul, ← map_sub, k.norm_map, k.norm_map, residual V W e hu he,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, plane_perp_projection W]
  exact ⟨rfl,rfl⟩

private lemma mass_iso (h : O n) (B : Set (E n)) :
    H m (h '' B) = H m B := by
  rw [H, Measure.smul_apply, Measure.smul_apply,
    h.isometry.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m))]

private def good (m : ℕ) (A : Set (E n)) (δ : ℝ) (x : E n)
    (V : G n d) (W : G n (d-1)) (g : O n) : Prop :=
  let u := coneUpper m ((H m).restrict A) δ x
    (projectedCone x (rotatePlane V g) (rotatePlane W g))
  u = 0 ∨ u = ∞ ∨ secondPoint A δ x (rotatePlane V g)

private lemma each_rotation (hm : 0 < m) (hmn : m < n)
    {A : Set (E n)} (hA : IsCompact A) (hf : H m A < ∞)
    (x : E n) {δ : ℝ} (hd : 0 < δ) (V : G n (n-m)) (W : G n (n-m-1))
    (e : ↥(planeSubspace W)ᗮ) (hu : ‖e‖ = 1)
    (he : planeSubspace V = planeSubspace W ⊔ ℝ ∙ (e : E n)) (h : O n) :
    ∀ᵐ k ∂orthogonalHaar ↥(planeSubspace W)ᗮ,
      good m A δ x V W (h * extendRotation (planeSubspace W) k) := by
  let U := planeSubspace W
  have dim : finrank ℝ ↥Uᗮ = m+1 := by
    have ht := U.finrank_add_finrank_orthogonal
    rw [show finrank ℝ U = n-m-1 from W.property.2, show finrank ℝ (E n) = n from finrank_euclideanSpace_fin] at ht
    omega
  let B := h.symm '' A
  have hb : h '' B = A := by simp [B, image_image]
  have hB := hA.image h.symm.continuous
  have hfB : H m B < ∞ := by rw [← mass_iso h B, hb]; exact hf
  obtain ⟨p,rfl⟩ := h.surjective x
  let y := fun z => Uᗮ.orthogonalProjectionOnto (z - p)
  let b : sphere (0 : ↥Uᗮ) 1 := ⟨e, by simpa using hu⟩
  have ht := directionTrichotomy hm hmn B hB hfB p δ hd U dim
  dsimp only at ht
  rw [← uniformComplementSphere U dim b] at ht
  have hc : Continuous (fun k : Orthogonal ↥Uᗮ =>
      (⟨k b.val, by simp⟩ : sphere (0 : ↥Uᗮ) 1)) :=
    ((continuous_orthogonal_operator ↥Uᗮ).clm_apply (continuous_const (y := b.val))).subtype_mk _
  filter_upwards [ae_of_ae_map hc.measurable.aemeasurable ht] with k hk
  let g := h * extendRotation U k
  let C := projectedCone (h p) (rotatePlane V g) (rotatePlane W g)
  have eq (r s : ℝ) :
      ((H m).restrict A) (ball (h p) r ∩ C s) =
      H m {z ∈ B ∩ ball p r | ‖y z - ⟪k e, y z⟫_ℝ • k e‖ < s * ‖y z‖} := by
    rw [Measure.restrict_apply' hA.measurableSet]
    conv_rhs => rw [← mass_iso h]
    congr 1
    ext w
    obtain ⟨z,rfl⟩ := h.surjective w
    rw [← hb, h.injective.mem_set_image, mem_inter_iff, mem_inter_iff,
      h.injective.mem_set_image, mem_ball, h.isometry.dist_eq]
    change (_ ∧ ‖perpProj (rotatePlane V g) (h z - h p)‖ <
      s * ‖perpProj (rotatePlane W g) (h z - h p)‖) ∧ z ∈ B ↔
      (z ∈ B ∧ dist z p < r) ∧ _
    rw [← map_sub, (norm_formula V W e hu he h k (z-p)).1,
      (norm_formula V W e hu he h k (z-p)).2]
    exact ⟨fun ⟨⟨a,c⟩,d⟩ => ⟨⟨d,a⟩,c⟩, fun ⟨⟨d,a⟩,c⟩ => ⟨⟨a,c⟩,d⟩⟩
  rcases hk with hk | ⟨z,⟨hz,hr⟩,hne,a,ha⟩
  · have hupp : coneUpper m ((H m).restrict A) δ (h p) C ∈ ({0,∞} : Set ℝ≥0∞) := by
      unfold coneUpper
      simp_rw [eq]
      have heq (s : ℝ) (r : ℝ) (hr : r ∈ Ioo 0 δ) :
          ENNReal.ofReal (r*s) = ENNReal.ofReal r * ENNReal.ofReal s :=
        ENNReal.ofReal_mul hr.1.le
      have heq2 (s : ℝ) : (⨆ r ∈ Ioo 0 δ, H m {z ∈ B ∩ ball p r | ‖y z - ⟪k e, y z⟫_ℝ • k e‖ < s * ‖y z‖} / ENNReal.ofReal (r*s)^m) = (⨆ r ∈ Ioo 0 δ, H m {z ∈ B ∩ ball p r | ‖y z - ⟪k e, y z⟫_ℝ • k e‖ < s * ‖y z‖} / (ENNReal.ofReal r * ENNReal.ofReal s)^m) := by
        apply iSup_congr; intro r; apply iSup_congr; intro hr; rw [heq s r hr]
      simp_rw [heq2]
      exact hk
    rcases hupp with hz|hi
    · exact Or.inl hz
    · exact Or.inr (Or.inl hi)
  · refine Or.inr (Or.inr ⟨h z, hb ▸ mem_image_of_mem h hz, h.injective.ne hne,
      by simpa [mem_ball, h.isometry.dist_eq] using hr, ?_⟩)
    rw [← map_sub, rotatePlane_subspace]
    refine ⟨U.starProjection (z-p) + a • (e : E n), ?_, ?_⟩
    · rw [he]
      exact Submodule.mem_sup.mpr ⟨_, U.starProjection_apply_mem _, _,
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), rfl⟩
    change h (extendRotation U k _) = h _
    congr 1
    have hk' := (stabilizer_geometry U).1 k
    rw [map_add, map_smul, show extendRotation U k (U.starProjection (z-p)) =
      U.starProjection (z-p) from hk'.1 (U.orthogonalProjectionOnto _), hk'.2 e]
    change y z = a • k e at ha
    have hv := congrArg (fun u : ↥Uᗮ => (u : E n)) ha
    change Uᗮ.starProjection (z-p) = a • (k e : E n) at hv
    rw [← hv, U.starProjection_add_starProjection_orthogonal]

private lemma ambient (hm : 0 < m) (hmn : m < n)
    {A : Set (E n)} (hA : IsCompact A) (hf : H m A < ∞)
    (x : E n) {δ : ℝ} (hd : 0 < δ) (V : G n (n-m)) (W : G n (n-m-1))
    (e : ↥(planeSubspace W)ᗮ) (hu : ‖e‖ = 1)
    (he : planeSubspace V = planeSubspace W ⊔ ℝ ∙ (e : E n)) :
    ∀ᵐ g ∂orthogonalHaar (E n), good m A δ x V W g := by
  let U := planeSubspace W
  let P := good m A δ x V W
  have hp : MeasurableSet {g | P g} :=
    (measurable_const (a := x) |>.prodMk
      ((continuous_rotatePlane V).measurable.prodMk (continuous_rotatePlane W).measurable))
      (projected hm hmn hA hf hd).2.2
  have hj : MeasurableSet {p : O n × Orthogonal ↥Uᗮ | P (p.1 * extendRotation U p.2)} :=
    (continuous_fst.mul ((continuous_extendRotation U).comp continuous_snd)).measurable hp
  have ht : ∀ᵐ k ∂orthogonalHaar ↥Uᗮ, ∀ᵐ h ∂orthogonalHaar (E n),
      P (h * extendRotation U k) :=
    (Measure.ae_ae_comm (p := fun h k => P (h * extendRotation U k)) hj).mp
      (Eventually.of_forall (each_rotation hm hmn hA hf x hd V W e hu he))
  obtain ⟨k,hk⟩ := ht.exists
  have ha := (ae_map_iff (measurable_mul_const (extendRotation U k)).aemeasurable hp).mpr hk
  rw [((haar_geometry (E n)).2.2 _).2] at ha
  exact ha

private lemma cover {ι : Type} [Fintype ι] [Nonempty ι] (V : G n d)
    (b : OrthonormalBasis ι ℝ (planeSubspace V)) (W : ι → G n (d-1))
    (hw : ∀ i, (b i : E n) ∈ (planeSubspace (W i))ᗮ)
    (g : O n) (x : E n) (s : ℝ) (hs : 0 < s) (hs' : s < 1/2) :
    X x (rotatePlane V g) s ⊆ ⋃ i, projectedCone x (rotatePlane V g)
      (rotatePlane (W i) g) (2 * (Fintype.card ι : ℝ) * s) := by
  intro z hz
  obtain ⟨v,hv⟩ := g.surjective (z-x)
  have h := hz.2
  rw [← hv, rotate_perp, g.norm_map, g.norm_map] at h
  let u := (planeSubspace V).orthogonalProjectionOnto v
  have htri : ‖v‖ ≤ ‖u‖ + ‖perpProj V v‖ := by
    rw [plane_perp_projection]
    have t := norm_add_le ((planeSubspace V).starProjection v)
      ((planeSubspace V)ᗮ.starProjection v)
    rw [Submodule.starProjection_add_starProjection_orthogonal] at t
    exact t
  have hsmall : ‖v‖ ≤ 2 * ‖u‖ := by
    linarith [mul_le_mul_of_nonneg_right hs'.le (norm_nonneg v)]
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖perpProj (W i) v‖) Finset.univ_nonempty
  have hbound : ‖u‖ ≤ (Fintype.card ι : ℝ) * ‖perpProj (W j) v‖ := by
    calc
      ‖u‖ = ‖∑ i, (b.repr u) i • b i‖ := by rw [b.sum_repr]
      _ ≤ ∑ i, ‖(b.repr u) i • b i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, ‖perpProj (W j) v‖ := by
        refine Finset.sum_le_sum fun i hi => le_trans ?_ (hj i hi)
        let e : ↥(planeSubspace (W i))ᗮ := ⟨b i, hw i⟩
        have he : ‖e‖ = 1 := b.orthonormal.1 i
        rw [norm_smul, b.orthonormal.1 i, mul_one, b.repr_apply_apply,
          Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, plane_perp_projection]
        have t := norm_inner_le_norm (𝕜 := ℝ) e ((planeSubspace (W i))ᗮ.orthogonalProjectionOnto v)
        rw [he, one_mul, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at t
        exact t
      _ = _ := by simp
  apply mem_iUnion.mpr
  refine ⟨j, ?_⟩
  change ‖perpProj (rotatePlane V g) (z-x)‖ < _ * ‖perpProj (rotatePlane (W j) g) (z-x)‖
  rw [← hv, rotate_perp, rotate_perp, g.norm_map, g.norm_map]
  refine h.trans_le ?_
  calc
    _ ≤ s * (2 * ((Fintype.card ι : ℝ) * ‖perpProj (W j) v‖)) :=
      mul_le_mul_of_nonneg_left (hsmall.trans (by linarith)) hs.le
    _ = _ := by ring

private lemma small_cone (V : G n d) (W : G n (d-1)) (x : E n)
    {s : ℝ} (hs : 0 < s) : projectedCone x V W s ⊆ X x V s := by
  intro z hz
  change ‖perpProj V (z-x)‖ < s * ‖perpProj W (z-x)‖ at hz
  refine ⟨?_, hz.trans_le (mul_le_mul_of_nonneg_left ?_ hs.le)⟩
  · rintro rfl
    simp at hz
  · rw [plane_perp_projection]
    exact Submodule.norm_starProjection_apply_le _ _

private def ratio (m : ℕ) (μ : Measure (E n)) (δ : ℝ) (x : E n)
    (C : ℝ → Set (E n)) (s : ℝ) : ℝ≥0∞ :=
  ⨆ r ∈ Ioo 0 δ, μ (ball x r ∩ C s) / ENNReal.ofReal (r*s)^m

private lemma zero_cover {ι : Type} [Fintype ι] (m : ℕ) (μ : Measure (E n))
    (δ : ℝ) (x : E n) (C : ℝ → Set (E n)) (D : ι → ℝ → Set (E n))
    (c : ℝ) (hc : 0 < c) (h : ∀ s : ℝ, 0 < s → s < 1/2 → C s ⊆ ⋃ i, D i (c*s))
    (hz : ∀ i, coneUpper m μ δ x (D i) = 0) :
    coneUpper m μ δ x C = 0 := by
  let a := ENNReal.ofReal c ^ m
  have ha : a ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have h0 : a ≠ 0 := by unfold a; positivity
  have ht : Tendsto (fun s : ℝ => c*s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (continuous_const.mul continuous_id |>.tendsto (0 : ℝ)) : Tendsto
        (fun s : ℝ => c*s) (𝓝[>] 0) (𝓝 (c*0)))
    · exact eventually_mem_nhdsWithin.mono fun s hs => mul_pos hc hs
  have ht' (i : ι) : Tendsto (fun s => a * ratio m μ δ x (D i) (c*s))
      (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (ratio m μ δ x (D i)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_le_liminf_of_limsup_le bot_le (hz i).le
    simpa only [mul_zero, Function.comp_def] using
      ENNReal.Tendsto.const_mul (a := a) (hi.comp ht) (.inr ha)
  have hs := tendsto_finsetSum (a := fun _ : ι => (0 : ℝ≥0∞))
    (f := fun i s => a * ratio m μ δ x (D i) (c*s)) Finset.univ (fun i _ => ht' i)
  rw [Finset.sum_const_zero] at hs
  change limsup (ratio m μ δ x C) (𝓝[>] 0) = 0
  refine le_antisymm ((limsup_le_limsup ?_).trans hs.limsup_eq.le) bot_le
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))] with s hp hq
  refine iSup₂_le fun r hr => ?_
  have hb : ball x r ∩ C s ⊆ ⋃ i, ball x r ∩ D i (c*s) := by
    rw [← inter_iUnion]
    exact inter_subset_inter_right _ (h s hp hq)
  refine (ENNReal.div_le_div_right ((measure_mono hb).trans
    (measure_iUnion_fintype_le μ _)) _).trans ?_
  rw [ENNReal.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (mul_le_mul_right (le_iSup₂_of_le r hr le_rfl) a)
  rw [show r * (c*s) = c * (r*s) by ring, ENNReal.ofReal_mul hc.le, mul_pow,
    div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (.inl h0) (.inl ha),
    mul_left_comm a, ← mul_assoc a, ENNReal.mul_inv_cancel h0 ha, one_mul]

private lemma infinite_mono (m : ℕ) (μ : Measure (E n)) (δ : ℝ) (x : E n)
    (C D : ℝ → Set (E n)) (h : ∀ s : ℝ, 0 < s → D s ⊆ C s)
    (hi : coneUpper m μ δ x D = ∞) : coneUpper m μ δ x C = ∞ := by
  apply top_unique
  refine hi.ge.trans (limsup_le_limsup ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact iSup₂_mono fun r _ => ENNReal.div_le_div_right
    (measure_mono (inter_subset_inter_right _ (h s hs))) _

end ConeProof
open ConeProof

theorem coneTrichotomy : coneTrichotomySpec := by
  intro n m hm hmn A hA hf x δ hd V
  let b := (stdOrthonormalBasis ℝ (planeSubspace V)).reindex
    (finCongr (show finrank ℝ (planeSubspace V) = n-m from V.property.2))
  haveI : NeZero (n-m) := ⟨by omega⟩
  choose W hw he using fun i : Fin (n-m) =>
    flag V (b i) (b i).property (b.orthonormal.1 i)
  have ht : ∀ᵐ g ∂orthogonalHaar (E n), ∀ i, good m A δ x V (W i) g :=
    ae_all_iff.mpr fun i => ambient hm hmn hA hf x hd V (W i)
      ⟨b i, hw i⟩ (b.orthonormal.1 i) (he i)
  have hb := (measurable_const (a := x) |>.prodMk
    (measurable_id (α := G n (n-m)))) (full hm hmn hA hf hd).2.2
  apply (ae_map_iff (continuous_rotatePlane V).measurable.aemeasurable hb).mpr
  filter_upwards [ht] with g hg
  let D := fun i => projectedCone x (rotatePlane V g) (rotatePlane (W i) g)
  by_cases hz : ∀ i, coneUpper m ((H m).restrict A) δ x (D i) = 0
  · exact Or.inl (zero_cover m _ δ x _ D (2 * (Fintype.card (Fin (n-m)) : ℝ))
      (by positivity) (cover V b W hw g x) hz)
  push Not at hz
  obtain ⟨i,hi⟩ := hz
  rcases (hg i).resolve_left hi with hinf | hsecond
  · exact Or.inr (Or.inl (infinite_mono m _ δ x _ (D i)
      (fun _ hs => small_cone _ _ x hs) hinf))
  · exact Or.inr (Or.inr hsecond)

end A056
