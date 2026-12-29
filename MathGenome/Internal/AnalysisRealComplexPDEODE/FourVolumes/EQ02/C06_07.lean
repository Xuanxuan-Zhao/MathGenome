import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C06_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Cone
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Barrier
import Mathlib.MeasureTheory.Integral.Prod
open Set MeasureTheory Filter
open scoped Topology
namespace FourVolumes.EQ02
theorem linearPositivity : Specs.FourVolumes.EQ02.linearPositivityType := cone

variable {n : ℕ}
local notation "V" => Fin n → ℝ

private theorem propagate {s t : ℝ} (hst : s < t)
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (w : ℝ → V)
    (hi : ∀ i j, IntegrableOn (fun r => A r i j) (Icc s t))
    (ho : ∀ r ∈ Icc s t, ∀ i j, i ≠ j → 0 ≤ A r i j)
    (hc : ∀ r ∈ Ioo s t, ∀ j i, Relation.ReflTransGen
      (fun a b => b ≠ a ∧ 0 < A r b a) j i)
    (ha : LocallyACOn (Icc s t) w)
    (hd : ∀ r ∈ Ioo s t, HasDerivAt w ((A r).mulVec (w r)) r)
    (hw : 0 ≤ w s) (hp : ∃ j, 0 < w s j) : ∀ i, 0 < w t i := by
  have aeO : ∀ᵐ r ∂volume.restrict (Icc s t), ∀ i j, i ≠ j → 0 ≤ A r i j :=
    (ae_restrict_mem measurableSet_Icc).mono ho
  have aeD : ∀ᵐ r ∂volume.restrict (Icc s t), (A r).mulVec (w r) ≤ deriv w r := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (hd r hr).deriv.ge
  have stay := cone (A := A) (x := w) (ordConnected_Icc) (left_mem_Icc.mpr hst.le)
    (fun i j => (hi i j).locallyIntegrableOn) aeO ha hw aeD
  obtain ⟨r, hr⟩ := exists_between hst
  have hr' := Ioo_subset_Icc_self hr
  have nn := (stay r hr' hr.1.le).1
  obtain ⟨j, hj⟩ := hp
  intro i
  apply (cone (A := A) (x := w) ordConnected_Icc hr'
    (fun a b => (hi a b).locallyIntegrableOn) aeO ha nn aeD t
    (right_mem_Icc.mpr hst.le) hr.2.le).2 i
  induction hc r hr j i with
  | refl => exact (stay r hr' hr.1.le).2 j hj
  | @tail a b _ edge ih =>
    by_contra! h
    have hz : w r b = 0 := le_antisymm h (nn b)
    have hm : ∀ᶠ q in 𝓝 r, 0 ≤ w q b := by
      filter_upwards [Icc_mem_nhds hr.1 hr.2] with q hq
      exact (stay q hq hq.1).1 b
    have dz := ACRules.zeroAtMin (x := fun q => w q b) hm hz (hasDerivAt_pi.mp (hd r hr) b)
    have pos : 0 < ∑ k, A r b k * w r k := by
      apply Finset.sum_pos'
      · intro k _
        by_cases e : b = k
        · subst k
          simp [hz]
        exact mul_nonneg (ho r hr' b k e) (nn k)
      · exact ⟨a, Finset.mem_univ _, mul_pos edge.2 ih⟩
    exact pos.ne dz.symm

private theorem classicalAC {s t : ℝ} {w v : ℝ → V}
    (cw : ContinuousOn w (Icc s t)) (cv : ContinuousOn v (Icc s t))
    (d : ∀ r ∈ Ioo s t, HasDerivAt w (v r) r) : LocallyACOn (Icc s t) w := by
  have prim : PrimitiveOn (Icc s t) w v := by
    have aux (a : ℝ) (ha : a ∈ Icc s t) (b : ℝ) (hb : b ∈ Icc s t) (ab : a ≤ b) :
        (∫ r in a..b, v r) = w b - w a := by
      have sub := Icc_subset_Icc ha.1 hb.2
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab (cw.mono sub)
      · exact fun r hr => d r ⟨ha.1.trans_lt hr.1, hr.2.trans_le hb.2⟩
      · exact (cv.mono (by rwa [uIcc_of_le ab])).intervalIntegrable
    intro a ha b hb
    refine ⟨(cv.mono (ordConnected_Icc.uIcc_subset ha hb)).intervalIntegrable, ?_⟩
    rcases le_total a b with ab|ba
    · rw [aux a ha b hb ab, add_sub_cancel]
    · rw [intervalIntegral.integral_symm, aux b hb a ha ba, neg_sub, add_sub_cancel]
  exact (ACVector.primitive_local prim (Subset.refl _)).2

private theorem expandRow (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (v : V) (i : Fin n) :
    L v i = ∑ j, L (Pi.single j 1) i * v j := by
  have e : ∑ j, v j • (Pi.single j (1 : ℝ) : V) = v := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = L (∑ j, v j • (Pi.single j (1 : ℝ) : V)) i := by rw [e]
    _ = _ := by simp [map_sum, Finset.sum_apply, mul_comm]

theorem strictComparison : Specs.FourVolumes.EQ02.strictComparisonType := by
  intro n D f hD hconv hf off conn I J x y hx hy s hs le ne t ht st
  have sx : Icc s t ⊆ I := hx.1.1.out hs.1 ht.1
  have sy : Icc s t ⊆ J := hy.1.1.out hs.2 ht.2
  let w := fun r => y r - x r
  let v := fun r => f (y r) - f (x r)
  have cx := hx.2.2.1.mono sx
  have cy := hy.2.2.1.mono sy
  have cw : ContinuousOn w (Icc s t) := cy.sub cx
  have cv : ContinuousOn v (Icc s t) :=
    (hy.2.2.2.1.mono sy).sub (hx.2.2.2.1.mono sx)
  have dw (r : ℝ) (hr : r ∈ Ioo s t) : HasDerivAt w (v r) r := by
    have m := Icc_mem_nhds hr.1 hr.2
    have h := Ioo_subset_Icc_self hr
    exact ((hy.2.2.2.2 r (sy h)).hasDerivAt (mem_of_superset m sy)).sub
      ((hx.2.2.2.2 r (sx h)).hasDerivAt (mem_of_superset m sx))
  let p := fun r (u : ℝ) => x r + u • w r
  have mx (r) (hr : r ∈ Icc s t) : x r ∈ D := (hx.2.1 r (sx hr)).2
  have mp (r) (hr : r ∈ Icc s t) (u) (hu : u ∈ Icc (0 : ℝ) 1) : p r u ∈ D :=
    hconv.add_smul_sub_mem (mx r hr) (hy.2.1 r (sy hr)).2 hu
  let g := fun (i j : Fin n) r u => fderiv ℝ f (p r u) (Pi.single j 1) i
  let A : ℝ → Matrix (Fin n) (Fin n) ℝ := fun r i j => ∫ u in (0 : ℝ)..1, g i j r u
  let S := Icc s t ×ˢ Icc (0 : ℝ) 1
  have cp : ContinuousOn (fun z : ℝ × ℝ => p z.1 z.2) S :=
    (cx.comp continuous_fst.continuousOn (fun _ hz => hz.1)).add
      (continuous_snd.continuousOn.smul (cw.comp continuous_fst.continuousOn (fun _ hz => hz.1)))
  have cg (i j : Fin n) : ContinuousOn (fun z : ℝ × ℝ => g i j z.1 z.2) S := by
    have c := (hf.continuousOn_fderiv_of_isOpen hD le_rfl).comp cp
      (fun z hz => mp z.1 hz.1 z.2 hz.2)
    exact continuousOn_pi.mp (c.clm_apply (continuousOn_const (c := Pi.single j 1))) i
  have cg' (i j : Fin n) (r) (hr : r ∈ Icc s t) :
      ContinuousOn (g i j r) (Icc 0 1) :=
    (cg i j).comp (f := fun u => (r,u)) (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hu => ⟨hr, hu⟩)
  have ai (i j : Fin n) : IntegrableOn (fun r => A r i j) (Icc s t) := by
    have h : Integrable (fun z : ℝ × ℝ => g i j z.1 z.2)
        ((volume.restrict (Icc s t)).prod (volume.restrict (Icc 0 1))) := by
      rw [Measure.prod_restrict]
      exact (cg i j).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    simpa only [A, intervalIntegral.integral_of_le zero_le_one,
      Measure.restrict_congr_set Ioc_ae_eq_Icc, IntegrableOn] using h.integral_prod_left
  have gn (r) (hr : r ∈ Icc s t) (i j) (e : i ≠ j) (u) (hu : u ∈ Icc (0 : ℝ) 1) :
      0 ≤ g i j r u := off _ (mp r hr u hu) i j e
  have ao (r) (hr : r ∈ Icc s t) (i j) (e : i ≠ j) : 0 ≤ A r i j :=
    intervalIntegral.integral_nonneg zero_le_one (gn r hr i j e)
  have ac (r) (hr : r ∈ Ioo s t) (j i : Fin n) : Relation.ReflTransGen
      (fun a b => b ≠ a ∧ 0 < A r b a) j i := by
    have m := Ioo_subset_Icc_self hr
    induction conn _ (mx r m) j i with
    | refl => exact .refl
    | @tail a b _ edge ih =>
      refine ih.tail ⟨edge.1, intervalIntegral.integral_pos zero_lt_one (cg' b a r m)
        (fun u hu => gn r m b a edge.1 u (Ioc_subset_Icc_self hu)) ⟨0, by simp, ?_⟩⟩
      simpa [g, p] using edge.2
  have eq (r) (hr : r ∈ Icc s t) : (A r).mulVec (w r) = v r := by
    ext i
    let q := fun j u => g i j r u * w r j
    have qi (j) : IntervalIntegrable (q j) volume 0 1 :=
      ((cg' i j r hr).mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
    change (∑ j, (∫ u in (0 : ℝ)..1, g i j r u) * w r j) = _
    simp_rw [← intervalIntegral.integral_mul_const]
    rw [← intervalIntegral.integral_finsetSum (f := q) (fun j _ => qi j)]
    have d (u) (hu : u ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt (fun z => f (p r z) i) (∑ j, q j u) u := by
      rw [uIcc_of_le zero_le_one] at hu
      have dp : HasDerivAt (p r) (w r) u := by
        simpa only [one_smul] using ((hasDerivAt_id' u).smul_const (w r)).const_add (x r)
      have df := ((hf.differentiableOn one_ne_zero _ (mp r hr u hu)).differentiableAt
        (hD.mem_nhds (mp r hr u hu))).hasFDerivAt
      have di := hasDerivAt_pi.mp (df.comp_hasDerivAt u dp) i
      rw [expandRow] at di
      exact di
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
      (by simpa only [← Finset.sum_apply] using IntervalIntegrable.sum Finset.univ (f := q) (fun j _ => qi j))]
    simp [p, w, v]
  have hp : ∃ j, 0 < w s j := by
    by_contra! h
    apply ne
    exact funext fun i => le_antisymm (le i) (sub_nonpos.mp (h i))
  have pos := propagate st A w ai ao ac (classicalAC cw cv dw)
    (fun r hr => by rw [eq r (Ioo_subset_Icc_self hr)]; exact dw r hr)
    (sub_nonneg.mpr le) hp
  exact fun i => sub_pos.mp (pos i)

end FourVolumes.EQ02
