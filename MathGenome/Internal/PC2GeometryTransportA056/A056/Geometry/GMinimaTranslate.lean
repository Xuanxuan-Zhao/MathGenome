import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GMinimaTranslate
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GAttainMinima
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GOrthogonalSlices
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GVolumeInterior

noncomputable section
open MeasureTheory Set Module Filter
open scoped Pointwise ENNReal InnerProductSpace Topology
namespace A056.Geometry
open GLattice
variable {n : ℕ}

-- In a nonempty slice choose a point of S and translate the entire union
-- of sections by the same vector. Only the transverse variable is rescaled.
private theorem stretch (U : Submodule ℝ (E n)) (Q S : Set (E n)) (c : E n)
    (hQ : ∀ p ∈ Q, c - p ∈ U) (ho : IsOpen S) (hs : Convex ℝ S)
    (a : ℝ) (ha : 1 ≤ a) :
    ENNReal.ofReal a ^ finrank ℝ Uᗮ * volume (Q + S) ≤ volume (Q + a • S) := by
  have hp : 0 < a := zero_lt_one.trans_le ha
  let f := fun y : Uᗮ => volume {x : U | c + ((y : E n) + (x : E n)) ∈ Q + S}
  have hf : Measurable f := by
    let g : Uᗮ × U → E n := fun z => c + ((z.1 : E n) + (z.2 : E n))
    have hg : Continuous g := by unfold g; fun_prop
    exact measurable_measure_prodMk_left ((ho.add_left (s := Q)).measurableSet.preimage hg.measurable)
  rw [GOrthogonalSlices.volume_sections U c _ ho.add_left.measurableSet.nullMeasurableSet,
      GOrthogonalSlices.volume_sections U c _ (ho.smul₀ hp.ne').add_left.measurableSet.nullMeasurableSet]
  have he : (∫⁻ y : Uᗮ, f (a⁻¹ • y)) =
      ENNReal.ofReal a ^ finrank ℝ Uᗮ * ∫⁻ y, f y := by
    rw [← lintegral_map (g := fun y : Uᗮ => a⁻¹ • y) hf (by fun_prop),
      Measure.map_addHaar_smul _ (inv_ne_zero hp.ne'), inv_pow, inv_inv,
      abs_of_pos (pow_pos hp _), ENNReal.ofReal_pow hp.le, lintegral_smul_measure, smul_eq_mul]
  refine he.ge.trans (lintegral_mono fun y => ?_)
  let z : Uᗮ := a⁻¹ • y
  let A := {x : U | c + ((z : E n) + (x : E n)) ∈ Q + S}
  change volume A ≤ _
  by_cases h : A.Nonempty
  · obtain ⟨x₀,p,hpQ,s,hS,heq⟩ := h
    let w : U := x₀ + ⟨c - p, hQ p hpQ⟩
    change p + s = _ at heq
    have es : s = (z : E n) + (w : E n) := by
      simp only [w, Submodule.coe_add]
      rw [← add_left_cancel_iff (a := p), heq]
      abel
    rw [← measure_vadd volume ((a - 1) • w) A]
    apply measure_mono
    rintro _ ⟨x, ⟨q,hq,t,ht,et⟩,rfl⟩
    refine ⟨q,hq,_,⟨a⁻¹ • t + (1 - a⁻¹) • s,
      hs ht hS (inv_nonneg.mpr hp.le) (sub_nonneg.mpr (inv_le_one_of_one_le₀ ha)) (by ring), rfl⟩,?_⟩
    have ey : (y : E n) = a • (z : E n) := (smul_inv_smul₀ hp.ne' (y : E n)).symm
    change q + t = _ at et
    have et' : t = c + ((z : E n) + (x : E n)) - q := by rw [← et]; abel
    change q + a • _ = c + ((y : E n) + (((a - 1) • w + x : U) : E n))
    rw [smul_add, smul_smul, mul_inv_cancel₀ hp.ne', one_smul, smul_smul,
      mul_sub, mul_one, mul_inv_cancel₀ hp.ne', es, et', ey, Submodule.coe_add ((a - 1) • w) x, Submodule.coe_smul_of_tower]
    rw [smul_add, sub_smul, one_smul]
    abel
  · rw [not_nonempty_iff_eq_empty.mp h, measure_empty]
    exact bot_le

-- Group the centers by their classes modulo U. Only the enlarged groups
-- need to be disjoint.
private theorem grouped (U : Submodule ℝ (E n)) (Q S : Set (E n)) (hf : Q.Finite)
    (ho : IsOpen S) (hs : Convex ℝ S) (a : ℝ) (ha : 1 ≤ a)
    (hd : ∀ p ∈ Q, ∀ q ∈ Q, ∀ x ∈ a • S, ∀ y ∈ a • S,
      p + x = q + y → p - q ∈ U) :
    ENNReal.ofReal a ^ finrank ℝ Uᗮ * volume (Q + S) ≤ volume (Q + a • S) := by
  classical
  let f : E n → E n ⧸ U := U.mkQ
  let I := (hf.image f).toFinset
  let C := fun z => {p ∈ Q | f p = z}
  have eq (T : Set (E n)) : Q + T = ⋃ z ∈ I, C z + T := by
    ext x
    simp only [mem_iUnion, Set.mem_add, C, mem_ofPred_eq]
    constructor
    · rintro ⟨p,hp,t,ht,rfl⟩
      exact ⟨f p, (hf.image f).mem_toFinset.mpr ⟨p,hp,rfl⟩, p, ⟨hp,rfl⟩,t,ht,rfl⟩
    · rintro ⟨z,_,p,⟨hp,_⟩,t,ht,rfl⟩
      exact ⟨p,hp,t,ht,rfl⟩
  have dis : (I : Set (E n ⧸ U)).PairwiseDisjoint (fun z => C z + a • S) := by
    intro z _ w _ h
    apply Set.disjoint_left.mpr
    rintro _ ⟨p,⟨hp,hpz⟩,x,hx,rfl⟩ ⟨q,⟨hq,hqw⟩,y,hy,he⟩
    exact h (hpz.symm.trans (((Submodule.Quotient.eq U).mpr
      (hd p hp q hq x hx y hy he.symm)).trans hqw))
  rw [eq S, eq (a • S), measure_biUnion_finset dis
    (fun _ _ => (ho.smul₀ (zero_lt_one.trans_le ha).ne').add_left.measurableSet)]
  refine (mul_le_mul_of_nonneg_left (measure_biUnion_finset_le I (fun z => C z + S)) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨c,_,hc⟩ := (hf.image f).mem_toFinset.mp hz
  exact stretch U (C z) S c (fun p h => (Submodule.Quotient.eq U).mp
    (hc.trans h.2.symm)) ho hs a ha

private theorem openVolume (Q S : Set (E n)) (hf : Q.Finite) (hs : Convex ℝ S) :
    volume (Q + S) = volume (Q + interior S) := by
  have h : ∀ᶠ x in ae (volume : Measure (E n)), ∀ p ∈ Q, x - p ∈ interior S ↔ x - p ∈ S := by
    rw [hf.eventually_all]
    intro p _
    have H := (measurePreserving_add_right (volume : Measure (E n)) (-p)).quasiMeasurePreserving
      |>.ae (interior_ae_eq_of_null_frontier (hs.addHaar_frontier volume))
    filter_upwards [H] with x hx
    rw [sub_eq_add_neg]
    exact Iff.of_eq hx
  apply measure_congr
  filter_upwards [h] with x hx
  apply propext
  constructor
  · rintro ⟨p,hp,s,hs',rfl⟩
    exact ⟨p,hp,s,(by simpa using (hx p hp).mpr (by simpa using hs')),rfl⟩
  · rintro ⟨p,hp,s,hs',rfl⟩
    exact ⟨p,hp,s,interior_subset hs',rfl⟩

private theorem overlap (K : ConvexBody (E n)) (hs : -(K : Set (E n)) = (K : Set (E n)))
    {r : ℝ} (hr : 0 < r) {p q x y : E n}
    (hx : x ∈ interior ((r/2) • (K : Set (E n))))
    (hy : y ∈ interior ((r/2) • (K : Set (E n)))) (he : p + x = q + y) :
    ∀ᶠ t in 𝓝 r, p - q ∈ t • (K : Set (E n)) := by
  have hn : (r/2) ≠ 0 := by positivity
  rw [interior_smul₀ hn] at hx hy
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  have hu' : -u ∈ interior (K : Set (E n)) := by
    apply mem_interior_iff_mem_nhds.mpr
    rw [← hs]
    exact continuous_neg.continuousAt.preimage_mem_nhds
      (by simpa only [neg_neg] using mem_interior_iff_mem_nhds.mp hu)
  have hm := K.convex.interior.midpoint_mem hv hu'
  have e : p - q = r • midpoint ℝ v (-u) := by
    rw [midpoint_eq_smul_add, invOf_eq_inv]
    have e' : p = q + (r/2) • v - (r/2) • u := eq_sub_of_add_eq he
    rw [e']
    module
  have hc : ContinuousAt (fun t : ℝ => t⁻¹ • (p - q)) r := by fun_prop (disch := positivity)
  have hi : r⁻¹ • (p - q) ∈ interior (K : Set (E n)) := by
    rw [e, inv_smul_smul₀ hr.ne']
    exact hm
  filter_upwards [hc (mem_interior_iff_mem_nhds.mp hi), lt_mem_nhds hr] with t ht hpos
  exact ⟨_,ht,smul_inv_smul₀ (ne_of_gt hpos) _⟩

-- Just below the next minimum the lattice span contains U and cannot
-- have larger dimension. An interior overlap persists at these levels.
private theorem separated (K : ConvexBody (E n)) (L : Submodule ℤ (E n))
    (hs : -(K : Set (E n)) = (K : Set (E n))) (j : Fin n)
    (hj : 0 < successiveMinimum K L j) (U : Submodule ℝ (E n))
    (hd : finrank ℝ U = j.val)
    (hu : ∀ᶠ t in 𝓝 (successiveMinimum K L j),
      U ≤ Submodule.span ℝ ((L : Set (E n)) ∩ t • (K : Set (E n))))
    {p q x y : E n} (hp : p ∈ L) (hq : q ∈ L)
    (hx : x ∈ interior ((successiveMinimum K L j / 2) • (K : Set (E n))))
    (hy : y ∈ interior ((successiveMinimum K L j / 2) • (K : Set (E n))))
    (he : p + x = q + y) : p - q ∈ U := by
  have h := (hu.and ((overlap K hs hj hx hy he).and (lt_mem_nhds hj)))
  obtain ⟨t,⟨hle,hm,ht⟩,hlt⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[<] (successiveMinimum K L j), t < successiveMinimum K L j)).exists
  have eq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [hd]
    by_contra! hbad
    exact hlt.not_ge (show successiveMinimum K L j ≤ t from
      csInf_le ⟨0,fun _ h => h.1.le⟩ ⟨ht,hbad⟩))
  rw [eq]
  exact Submodule.subset_span ⟨L.sub_mem hp hq,hm⟩

private theorem box (q : ℕ) :
    ∃ F : Finset (E n), (F : Set (E n)) =
      integerGrid ∩ {x | ∀ k, x k ∈ Set.Icc (-(q : ℝ)) q} ∧
      F.card = (2*q+1)^n := by
  classical
  let D := Set.Icc (-(q : ℤ)) (q : ℤ)
  let f : (Fin n → D) → E n := fun z => WithLp.toLp 2 (fun i => ((z i : ℤ) : ℝ))
  have inj : Function.Injective f := by
    intro z w he
    funext i
    apply Subtype.ext
    have e : ((z i : ℤ) : ℝ) = ((w i : ℤ) : ℝ) := congrArg (fun x : E n => x i) he
    exact_mod_cast e
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.coe_image, Finset.coe_univ, image_univ]
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      refine ⟨fun i => ⟨(z i).val, rfl⟩, fun i => ?_⟩
      change -(q : ℝ) ≤ ((z i : ℤ) : ℝ) ∧ ((z i : ℤ) : ℝ) ≤ (q : ℝ)
      exact_mod_cast (show -(q : ℤ) ≤ (z i).val ∧ (z i).val ≤ (q : ℤ) from (z i).property)
    · rintro ⟨hg,hb⟩
      change ∀ i, ∃ z : ℤ, (z : ℝ) = x i at hg
      choose z hz using hg
      have h (i : Fin n) : z i ∈ D := by
        have hi := hb i
        rw [← hz i, mem_Icc] at hi
        change -(q : ℤ) ≤ z i ∧ z i ≤ (q : ℤ)
        rw [← Int.cast_le (R := ℝ), ← Int.cast_le (R := ℝ) (m := z i)]
        push_cast
        exact hi
      refine ⟨fun i => ⟨z i,h i⟩, ?_⟩
      ext i
      exact hz i
  · rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_Icc, Int.card_Icc]
    congr 1
    omega

private theorem baseVolume [NeZero n] (K : ConvexBody (E n)) (L : Submodule ℤ (E n))
    (hs : -(K : Set (E n)) = (K : Set (E n))) (hp : 0 < successiveMinimum K L 0)
    (F : Finset (E n)) (hF : ∀ p ∈ F, p ∈ L) :
    volume ((F : Set (E n)) + (successiveMinimum K L 0 / 2) • (K : Set (E n))) =
      F.card * ENNReal.ofReal (successiveMinimum K L 0 / 2)^n * volume (K : Set (E n)) := by
  let r := successiveMinimum K L 0 / 2
  let S := interior (r • (K : Set (E n)))
  have eq : (F : Set (E n)) + S = ⋃ p ∈ F, p +ᵥ S := by
    ext x
    simp only [Set.mem_add, mem_iUnion, Finset.mem_coe]
    constructor
    · rintro ⟨p,hp,s,hs,rfl⟩
      exact ⟨p,hp,s,hs,rfl⟩
    · rintro ⟨p,hp,s,hs,rfl⟩
      exact ⟨p,hp,s,hs,rfl⟩
  have hd : (F : Set (E n)).PairwiseDisjoint (fun p => p +ᵥ S) := by
    intro p hp' q hq hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have h := separated K L hs 0 hp ⊥ (by simp) (Eventually.of_forall fun _ => bot_le)
      (hF p hp') (hF q hq) hx hy he.symm
    exact hne (sub_eq_zero.mp (Submodule.mem_bot ℝ |>.mp h))
  rw [openVolume _ _ F.finite_toSet (K.convex.smul r), eq,
    measure_biUnion_finset hd (fun p _ => (isOpen_interior.vadd p).measurableSet)]
  simp only [measure_vadd, Finset.sum_const, nsmul_eq_mul]
  unfold S
  rw [measure_congr (interior_ae_eq_of_null_frontier ((K.convex.smul r).addHaar_frontier volume)),
    Measure.addHaar_smul_of_nonneg _ (show 0 ≤ r by unfold r; positivity),
    finrank_euclideanSpace_fin, ENNReal.ofReal_pow (show 0 ≤ r by unfold r; positivity), mul_assoc]

private theorem stepVolume (K : ConvexBody (E n)) (L : Submodule ℤ (E n))
    (hs : -(K : Set (E n)) = (K : Set (E n))) (h0 : (0 : E n) ∈ (K : Set (E n)))
    (hp : ∀ i, 0 < successiveMinimum K L i) (hm : Monotone (successiveMinimum K L))
    (u : Fin n → E n) (hu : LinearIndependent ℝ u)
    (hv : ∀ i, u i ∈ L ∧ u i ∈ successiveMinimum K L i • (K : Set (E n)))
    (F : Finset (E n)) (hF : ∀ p ∈ F, p ∈ L) (i j : Fin n) (hij : j.val = i.val + 1) :
    let m := successiveMinimum K L
    ENNReal.ofReal (m j / m i)^(n - j.val) *
      volume ((F : Set (E n)) + (m i / 2) • (K : Set (E n))) ≤
      volume ((F : Set (E n)) + (m j / 2) • (K : Set (E n))) := by
  intro m
  have hi : 0 < m i := hp i
  have hj : 0 < m j := hp j
  rcases (hm (show i ≤ j by omega)).eq_or_lt with e|hlt
  · change m i = m j at e
    rw [e, div_self hj.ne']
    simp
  let f := Fin.castLE j.isLt.le
  let U := Submodule.span ℝ (range (u ∘ f))
  have hd : finrank ℝ U = j.val := by
    unfold U
    rw [finrank_span_eq_card (hu.comp f (Fin.castLE_injective _)), Fintype.card_fin]
  have hd' : finrank ℝ Uᗮ = n - j.val := by
    have h := U.finrank_add_finrank_orthogonal
    rw [hd, finrank_euclideanSpace_fin] at h
    omega
  have hU : ∀ᶠ t in 𝓝 (m j), U ≤ Submodule.span ℝ ((L : Set (E n)) ∩ t • (K : Set (E n))) := by
    filter_upwards [lt_mem_nhds hlt] with t ht
    apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    have hk : f k ≤ i := by change k.val ≤ i.val; omega
    obtain ⟨hl,x,hx,he⟩ := hv (f k)
    have ht' : 0 < t := hi.trans ht
    refine ⟨hl, (m (f k) / t) • x, (K.convex.starConvex h0).smul_mem hx
      (div_nonneg (hp _).le ht'.le) ((div_le_one ht').mpr ((hm hk).trans ht.le)), ?_⟩
    change t • ((m (f k) / t) • x) = u (f k)
    rw [smul_smul, mul_div_cancel₀ _ ht'.ne']
    exact he
  let a := m j / m i
  have ha : 1 ≤ a := (one_le_div hi).mpr hlt.le
  have he : a • interior ((m i / 2) • (K : Set (E n))) =
      interior ((m j / 2) • (K : Set (E n))) := by
    rw [← interior_smul₀ (zero_lt_one.trans_le ha).ne', smul_smul,
      show a * (m i / 2) = m j / 2 by unfold a; field_simp]
  rw [openVolume _ _ F.finite_toSet (K.convex.smul (m i / 2)),
    openVolume (F : Set (E n)) _ F.finite_toSet (K.convex.smul (m j / 2)), ← hd', ← he]
  apply grouped U _ _ F.finite_toSet isOpen_interior (K.convex.smul _).interior a ha
  rw [he]
  intro p hP q hQ x hx y hy eq
  exact separated K L hs j hj U hd hU (hF p hP) (hF q hQ) hx hy eq

theorem minimaTranslate :
  ∀ {n : ℕ} [NeZero n] (K : ConvexBody (E n)),
    -(K : Set (E n)) = (K : Set (E n)) →
    (interior (K : Set (E n))).Nonempty →
    ∀ q : ℕ, 0 < q →
    let Q : Set (E n) := integerGrid ∩ {x | ∀ k, x k ∈ Set.Icc (-(q : ℝ)) q}
    let m := successiveMinimum K (lattice (LinearEquiv.refl ℝ (E n)))
    let V := fun i => volume (Q + (m i / 2) • (K : Set (E n)))
    V 0 = (2 * (q : ℝ≥0∞) + 1)^n * ENNReal.ofReal (m 0 / 2)^n * volume (K : Set (E n)) ∧
    ∀ i j : Fin n, j.val = i.val + 1 →
      ENNReal.ofReal (m j / m i)^(n - j.val) * V i ≤ V j := by
  intro n _ K hs hi q _ Q m V
  let L := lattice (LinearEquiv.refl ℝ (E n))
  obtain ⟨hp,hm,u,hu,hv⟩ := attainMinima K L ⟨_,rfl⟩ hs hi
  obtain ⟨F,hF,hcard⟩ := box (n := n) q
  change (F : Set (E n)) = Q at hF
  have hL : ∀ p ∈ F, p ∈ L := by
    intro p h
    change p ∈ (L : Set (E n))
    rw [show (L : Set (E n)) = integerGrid by unfold L; rw [lattice_eq_image]; exact Set.image_id _]
    exact (hF ▸ (show p ∈ (F : Set (E n)) from h) : p ∈ Q).1
  have h0 : (0 : E n) ∈ (K : Set (E n)) := by
    obtain ⟨x,hx⟩ := K.nonempty
    have hy : -x ∈ (K : Set (E n)) := by rw [← hs]; exact (show - -x ∈ (K : Set (E n)) by simpa)
    simpa only [midpoint_self_neg] using K.convex.midpoint_mem hx hy
  constructor
  · have h := baseVolume K L hs (hp 0) F hL
    rw [hF, hcard] at h
    push_cast at h
    exact h
  · intro i j hij
    have h := stepVolume K L hs h0 hp hm u hu hv F hL i j hij
    dsimp only at h
    rw [hF] at h
    exact h

end A056.Geometry
