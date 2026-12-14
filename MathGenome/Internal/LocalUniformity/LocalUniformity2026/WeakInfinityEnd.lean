import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.WeakInfinityEnd
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuotient
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace LocalUniformity.Eisenstein.WeakInfinityEnd

open Matrix Set Filter Topology TopologicalSpace MeasureTheory
open Hyperbolic ZSeriesSpec ZQuotientSpec ZEnergySpec ZEnergyCuspMeasureSpec WeakInfinityEndSpec
open KubSpec (Group upperShear)
open scoped Matrix ContDiff ENNReal

open private act_upper act_mul act_one project_eq project_open normSq_ge_one
  height_le_of_c_ne_zero height_of_triangular high_c_eq_zero det_entries
  cuspLattice cusp_lattice_at cusp_coordinates cusp_eq_of_overlap cusp_open
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuotient

noncomputable section

private theorem translate_height_lt (p : Upper) (g : Group) {B : ℝ}
    (hy : p.val 2 < B) (hi : 1 / p.val 2 < B) :
    integralAction g p.val 2 < B := by
  by_cases hc : g 1 0 = 0
  · rwa [height_of_triangular hc p.property]
  · refine (height_le_of_c_ne_zero p.property hc).trans_lt (?_ : _ < B)
    exact (div_le_div_of_nonneg_left zero_le_one p.property
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (normSq_ge_one hc) p.property.le)).trans_lt hi

/-- All lifts of points of a compact set have uniformly bounded height.
In fact the same bound holds after applying any integral matrix to a lift. -/
private theorem compact_height_bound {H : Subgroup Group} {K : Set (OrbitSpace H)}
    (hK : IsCompact K) :
    ∃ B : ℝ, ∀ p : Upper, project H p ∈ K → ∀ g : Group, integralAction g p.val 2 < B := by
  let y (p : Upper) := p.val 2
  have hy : Continuous y := (continuous_apply 2).comp continuous_subtype_val
  have hrec : Continuous (fun p : Upper => 1 / y p) :=
    continuous_const.div hy (fun p => ne_of_gt p.property)
  let U (n : ℕ) := {p : Upper | y p < (n : ℝ) ∧ 1 / y p < (n : ℝ)}
  let V (n : ℕ) := project H '' U n
  have hopen (n : ℕ) : IsOpen (V n) :=
    (project_open H).isOpenMap _ ((isOpen_lt hy continuous_const).inter
      (isOpen_lt hrec continuous_const))
  have hcover : K ⊆ ⋃ n, V n := by
    intro x _
    obtain ⟨p, rfl⟩ := Quot.exists_rep x
    obtain ⟨n, hn⟩ := exists_nat_gt (max (y p) (1 / y p))
    exact mem_iUnion.mpr ⟨n, p, ⟨(le_max_left _ _).trans_lt hn,
      (le_max_right _ _).trans_lt hn⟩, rfl⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hopen hcover
  refine ⟨((s.sup id : ℕ) : ℝ), ?_⟩
  intro p hp g
  obtain ⟨n, hn, q, hq, he⟩ := mem_iUnion₂.mp (hs hp)
  obtain ⟨h, _, hh⟩ := project_eq.mp he
  rw [← hh, ← act_mul g h q.property]
  have hle : (n : ℝ) ≤ (s.sup id : ℕ) := by
    exact_mod_cast (Finset.le_sup (f := id) hn)
  exact (translate_height_lt q (g * h) hq.1 hq.2).trans_le hle

private theorem meets_end {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : Ends H m T) (hT : 2 ≤ T) (g : Group) :
    ∃ i, (cuspRegion H (e.endAt i).representative T ∩ cuspRegion H g T).Nonempty := by
  obtain ⟨B, hB⟩ := compact_height_bound e.compact_core
  let Y := max B T + 1
  have hY : T < Y := by dsimp [Y]; linarith [le_max_right B T]
  let p : Upper := ⟨fun _ => Y, by
    change 0 < Y
    linarith⟩
  let q : Upper := ⟨integralAction g p.val, act_upper g p.property⟩
  have hq : project H q ∈ ⋃ i, cuspRegion H (e.endAt i).representative T := by
    by_contra he
    have hk := hB q he g⁻¹
    change integralAction g⁻¹ (integralAction g p.val) 2 < B at hk
    rw [← act_mul _ _ p.property, inv_mul_cancel, act_one p.property] at hk
    change Y < B at hk
    linarith [le_max_left B T]
  obtain ⟨i, hi⟩ := mem_iUnion.mp hq
  exact ⟨i, project H q, hi, p, hY, q, rfl, rfl⟩

private theorem triangular_shear (b : Group) (hc : b 1 0 = 0) (t : Integer) :
    b * upperShear (b 1 1 * b 1 1 * t) = upperShear t * b := by
  have hd := det_entries b
  rw [hc, mul_zero, sub_zero] at hd
  apply SpecialLinearGroup.ext
  intro i j
  simp only [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [upperShear, hc]
  linear_combination (b 1 1 * t) * hd

/-- Transport the available periods through a high overlap to any representative. -/
private theorem all_periods {H : Subgroup Group} {m : Integer} {T : ℝ}
    (e : Ends H m T) (hT : 2 ≤ T) (t : Integer) (ht : m ∣ t) (g : Group) :
    g * upperShear t * g⁻¹ ∈ H := by
  obtain ⟨i, x, ⟨p, hp, q, hq, hqx⟩, ⟨p', hp', q', hq', hqx'⟩⟩ := meets_end e hT g
  let a := (e.endAt i).representative
  obtain ⟨k, hk, he⟩ := project_eq.mp (hqx.trans hqx'.symm)
  let b := g⁻¹ * k * a
  have hb : integralAction b p.val = p'.val := by
    dsimp [b]
    rw [mul_assoc, act_mul _ _ p.property, act_mul _ _ p.property, ← hq, he, hq',
      ← act_mul _ _ p'.property, inv_mul_cancel, act_one p'.property]
  have hc := high_c_eq_zero (hT.trans_lt hp) (hT.trans_lt hp') hb
  let s := b 1 1 * b 1 1 * t
  have hs : m ∣ s := dvd_mul_of_dvd_right ht _
  have hlat := (e.endAt i).lattice_at
  obtain ⟨u, hu, hmem⟩ := (hlat.2.2.1 _).mp (hlat.2.2.2 s hs)
  have hus : u = s := embedding_injective hu
  rw [hus] at hmem
  have hconj : k * (a * upperShear s * a⁻¹) * k⁻¹ ∈ H :=
    H.mul_mem (H.mul_mem hk hmem) (H.inv_mem hk)
  rw [show g * upperShear t * g⁻¹ = k * (a * upperShear s * a⁻¹) * k⁻¹ from
    calc
      _ = g * (upperShear t * b) * (k * a)⁻¹ := by dsimp [b]; group
      _ = g * (b * upperShear s) * (k * a)⁻¹ := by rw [triangular_shear b hc t]
      _ = _ := by dsimp [b]; group]
  exact hconj

theorem has_infinity_end : hasInfinityEndStatement := by
  classical
  intro H m T geom hm hT
  obtain ⟨e⟩ := ZEnergy.ends H m geom T hT
  obtain ⟨i, hi⟩ := meets_end e hT (1 : Group)
  have hregion := cusp_eq_of_overlap hT hi
  let Λ := cuspLattice H 1
  have lat : LatticeAt H m 1 Λ := cusp_lattice_at hm (all_periods e hT) 1
  obtain ⟨coord, hcoord⟩ := cusp_coordinates geom.2.2.2.1 1 hT
  let : CompactSpace (ℂ ⧸ Λ) := lat.2.1
  let : MeasurableSpace (ℂ ⧸ Λ) := borel _
  let : BorelSpace (ℂ ⧸ Λ) := ⟨rfl⟩
  let K : PositiveCompacts (ℂ ⧸ Λ) := ⊤
  let μ : Measure (ℂ ⧸ Λ) := Measure.addHaarMeasure K
  have hμ : μ.IsAddHaarMeasure := by
    dsimp only [μ]
    infer_instance
  have hprob : μ univ = 1 := by
    simpa only [K, μ, ← PositiveCompacts.coe_top] using (Measure.addHaarMeasure_self (K₀ := K))
  let infinity : End H m T := ⟨1, Λ, lat, cusp_open H 1 T, coord, hcoord, μ, hμ, hprob⟩
  let ends := Function.update e.endAt i infinity
  have hregions (j : Fin e.count) :
      cuspRegion H (ends j).representative T = cuspRegion H (e.endAt j).representative T := by
    by_cases hj : j = i
    · subst j
      simpa only [ends, Function.update_self] using hregion.symm
    · simp only [ends, Function.update_of_ne hj]
  refine ⟨⟨e.count, ends, ?_, ?_⟩, i, ?_⟩
  · intro j k hjk
    simpa only [hregions] using e.disjoint hjk
  · simpa only [hregions] using e.compact_core
  · simp only [ends, Function.update_self, infinity]

theorem positive_height_band : positiveHeightBandStatement := by
  intro T hT
  let c := 2 * T + 2
  let f : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, ?_, ?_⟩
  · rw [f.tsupport_eq, Real.closedBall_eq_Icc]
    intro x hx
    have hx' : c - 1 ≤ x := hx.1
    change 2 * T < x
    dsimp [c] at hx'
    linarith
  · let A : Set (Ioi T) := Subtype.val ⁻¹' Metric.ball c 1
    have hA : A ⊆ {y : Ioi T | f y.val ≠ 0} :=
      fun y hy => (f.pos_of_mem_ball hy).ne'
    apply frequently_ae_iff.mpr
    apply ne_of_gt
    apply lt_of_lt_of_le ?_ (measure_mono hA)
    let ν : Measure (Ioi T) := Measure.comap Subtype.val volume
    have hd : Measurable (fun y : Ioi T => ENNReal.ofReal (1 / y.val ^ 3)) := by
      fun_prop
    have hν : ν A ≠ 0 := by
      dsimp [ν, A]
      rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply,
        image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr]
      · rw [Real.ball_eq_Ioo, Real.volume_Ioo]
        norm_num
      · rw [Real.ball_eq_Ioo]
        intro x hx
        have hx' : c - 1 < x := hx.1
        change T < x
        dsimp [c] at hx'
        linarith
    by_contra! hz
    have hz' : (heightVolume T) A = 0 := le_antisymm hz bot_le
    have ha : ∀ᵐ y ∂heightVolume T, y ∉ A := ae_iff.mpr (by simpa using hz')
    have ha' := (ae_withDensity_iff hd).mp ha
    have hnull : ∀ᵐ y ∂ν, y ∉ A := by
      filter_upwards [ha'] with y hy
      have hypos : 0 < y.val := (show T < y.val from y.property).trans' (by linarith)
      exact hy (ENNReal.ofReal_pos.mpr (one_div_pos.mpr (pow_pos hypos _))).ne'
    exact hν (by simpa using ae_iff.mp hnull)

end

end LocalUniformity.Eisenstein.WeakInfinityEnd
