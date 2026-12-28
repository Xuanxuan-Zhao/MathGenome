import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.LocalVanishing
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.WholeSobolev
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.SobolevCutoff
import MathGenome.Internal.RealAnalysis.D11.Ch10.ElementaryNormInterpolation

noncomputable section
open TopologicalSpace MeasureTheory VariationalNotes.Sobolev Filter Metric
open scoped ENNReal NNReal Topology
namespace FourVolumeAnalysis.AN17.LocalVanishing
open WholeSobolev
variable {d : ℕ}

set_option maxHeartbeats 800000

theorem q_range (hd : 1 ≤ d) : admissible d (q d) ∧ 2 < s₀ d := by
  by_cases h : 3 ≤ d
  · have he : q d = critical d := by simp [q, show d ≠ 1 by omega, show d ≠ 2 by omega]
    have hp : (0 : ℝ) < d := by positivity
    have ht := theta_critical h
    unfold theta at ht
    have hi : (critical d).toReal⁻¹ < 1 / 2 := by
      by_contra! hn
      nlinarith
    have hc : (critical d).toReal ≠ 0 := by
      intro hz
      rw [hz, inv_zero] at ht
      have : (3 : ℝ) ≤ d := by exact_mod_cast h
      linarith
    have h2 : 2 ≤ (critical d).toReal := by
      rw [← one_div, div_lt_div_iff₀ (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hc))
        (by norm_num)] at hi
      linarith
    rw [s₀, he, div_eq_mul_inv (4 : ℝ)]
    refine ⟨⟨?_, fun hh => by omega, fun _ => le_rfl⟩, by linarith⟩
    exact (ENNReal.toReal_le_toReal (by simp) (by simp [critical])).mp (by simpa using h2)
  have : d = 1 ∨ d = 2 := by omega
  rcases this with rfl | rfl <;> norm_num [admissible, q, s₀, ENNReal.toReal_ofNat]

private theorem two : Exponent.two.ennreal = 2 := by norm_num [Exponent.two, Exponent.ennreal]

private theorem scalar_mem (u : Space d) : MemLp (scalar d u) 2 volume := by
  have h := Lp.memLp (scalar d u)
  simp only [Opens.coe_top, Measure.restrict_univ] at h
  simp only [two] at h
  exact h

private theorem interp {μ : Measure (Domain d)} (hd : 1 ≤ d) (u : Space d)
    (h₂ : MemLp (scalar d u) 2 μ) (hq : MemLp (scalar d u) (q d) μ) :
    MemLp (scalar d u) (ENNReal.ofReal (s₀ d)) μ ∧
    (eLpNorm (scalar d u) (ENNReal.ofReal (s₀ d)) μ).toReal ^ s₀ d ≤
    (eLpNorm (scalar d u) 2 μ).toReal ^ (s₀ d - 2) *
      (eLpNorm (scalar d u) (q d) μ).toReal ^ 2 := by
  obtain ⟨had, hs⟩ := q_range hd
  have hp : 0 < s₀ d := by linarith
  let a := 2 / s₀ d
  have ha : 0 < a := by unfold a; positivity
  have hb : a < 1 := (div_lt_one hp).mpr hs
  have hc := sub_pos.mpr hb
  have hn : q d ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) had.1).ne'
  have he : (ENNReal.ofReal (s₀ d))⁻¹ =
      ENNReal.ofReal a / q d + ENNReal.ofReal (1-a) / 2 := by
    have hqf := ENNReal.div_ne_top (ENNReal.ofReal_ne_top (r := a)) hn
    have htf := ENNReal.div_ne_top (ENNReal.ofReal_ne_top (r := 1-a)) (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_ne_zero_iff.mpr hp)) (ENNReal.add_ne_top.mpr ⟨hqf, htf⟩)).mp
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_add hqf htf,
      ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_ofReal ha.le,
      ENNReal.toReal_ofReal hc.le, ENNReal.toReal_ofNat, div_eq_mul_inv a]
    have h : s₀ d = 4 - 4 * (q d).toReal⁻¹ := by rw [s₀, div_eq_mul_inv]
    unfold a
    field_simp
    rw [div_eq_mul_inv]; linarith
  have hi := D11.Ch10.ElementaryNormInterpolation.eLpNorm_interpolation μ _ _ _ a
    (scalar d u) ha hb he (Lp.stronglyMeasurable _).measurable
  have hf := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ha.le hq.eLpNorm_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hc.le h₂.eLpNorm_ne_top)
  refine ⟨hi.trans_lt (lt_top_iff_ne_top.mpr hf), ?_⟩
  have hr := ENNReal.toReal_mono hf hi
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hr
  refine (Real.rpow_le_rpow ENNReal.toReal_nonneg hr hp.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ENNReal.toReal_nonneg,
    ← Real.rpow_mul ENNReal.toReal_nonneg, sub_mul, one_mul,
    show a * s₀ d = 2 from div_mul_cancel₀ _ hp.ne', Real.rpow_two, mul_comm]

theorem interpolate : Spec.Interpolate := by
  intro d hd u k
  obtain ⟨_, _, h⟩ := embedding d hd _ (q_range hd).1
  exact interp hd u ((scalar_mem u).restrict _) ((h u).1.restrict _)


private theorem power_integral {E : Type} [NormedAddCommGroup E] {μ : Measure (Domain d)}
    {f : Domain d → E} {s : ℝ} (hs : 0 < s) (hf : MemLp f (ENNReal.ofReal s) μ) :
    (eLpNorm f (ENNReal.ofReal s) μ).toReal ^ s = ∫ x, ‖f x‖ ^ s ∂μ := by
  have hn : 0 ≤ ∫ x, ‖f x‖ ^ s ∂μ := integral_nonneg fun _ => by positivity
  rw [hf.eLpNorm_eq_integral_rpow_norm (by positivity) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hs.le, ENNReal.toReal_ofReal (by positivity),
    Real.rpow_inv_rpow hn hs.ne']

private theorem sq_integral {E : Type} [NormedAddCommGroup E] {μ : Measure (Domain d)}
    {f : Domain d → E} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  simpa using power_integral (by norm_num : (0 : ℝ) < 2) (f := f) (μ := μ) (by simpa)

private theorem int_sq {E : Type} [NormedAddCommGroup E] {μ : Measure (Domain d)}
    {f : Domain d → E} (hf : MemLp f 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
  MemLp.integrable_norm_pow (by simpa using hf) (by decide)

private theorem grad_mem (u : Space d) : MemLp (grad d u) 2 volume := by
  have h := Lp.memLp (grad d u)
  simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ] at h
  simp only [two] at h
  exact h

private theorem coord (u : Space d) :
    ∀ᵐ x ∂volume, scalar d u x = value ⊤ 1 Exponent.two u x 0 := by
  have h := coordinateLp_ae ⊤ Exponent.two 0 (value ⊤ 1 Exponent.two u)
  simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ] at h
  exact h

private theorem energy_int (u : Space d) : Integrable (energy u) :=
  (int_sq (scalar_mem u)).add (int_sq (grad_mem u))

private theorem energy_eq (u : Space d) : (∫ x, energy u x) = ‖u‖ ^ 2 := by
  let v := value ⊤ 1 Exponent.two u
  have hv := Lp.memLp v
  simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ] at hv
  simp only [two] at hv
  have he : (∫ x, ‖scalar d u x‖ ^ 2) = ∫ x, ‖v x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [coord u] with x hx
    rw [hx, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  unfold energy
  rw [integral_add (int_sq (scalar_mem u)) (int_sq (grad_mem u)), he,
    ← sq_integral hv, ← sq_integral (grad_mem u), Sobolev.norm_eq]
  have ht : Exponent.two.real = 2 := by norm_num [Exponent.two, Exponent.real]
  rw [ht, Real.rpow_two, Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  change _ = ‖v‖ ^ 2 + ‖grad d u‖ ^ 2
  simp only [Lp.norm_def, domainMeasure, Opens.coe_top, Measure.restrict_univ, two]

private theorem cube_meas (k : Index d) : MeasurableSet (cube k) := by
  have ht : Measurable (tile (d := d)) :=
    Measurable.of_eval fun i => (show Continuous (fun x : Domain d => x i) by fun_prop).measurable.floor
  exact ht (measurableSet_singleton k)

private theorem cube_disj : Pairwise (Function.onFun Disjoint (cube (d := d))) := by
  intro i j h
  exact Set.disjoint_left.mpr fun x hi hj => h ((show tile x = i from hi).symm.trans hj)

private theorem tile_sum {f : Domain d → ℝ} (hf : Integrable f) :
    HasSum (fun k : Index d => ∫ x in cube k, f x) (∫ x, f x) := by
  have he : (⋃ k : Index d, cube k) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨tile x, rfl⟩
  simpa only [he, Measure.restrict_univ] using
    hasSum_integral_iUnion cube_meas cube_disj (hf.integrableOn (s := ⋃ k : Index d, cube k))

private theorem triple_sum (u : Space d) :
    HasSum (fun k : Index d => ∫ x in triple k, energy u x)
      ((Fintype.card (Fin d → Fin 3) : ℝ) * ‖u‖ ^ 2) := by
  have hi (a : Fin d → Fin 3) :
      HasSum (fun k : Index d => ∫ x in cube (k + offset a), energy u x) (‖u‖ ^ 2) := by
    rw [← energy_eq]
    exact (Equiv.addRight (offset a)).hasSum_iff.mpr (tile_sum (energy_int u))
  have he (k : Index d) : (∫ x in triple k, energy u x) =
      ∑ a : Fin d → Fin 3, ∫ x in cube (k + offset a), energy u x := by
    have hin : Function.Injective (fun a : Fin d → Fin 3 => k + offset a) := by
      intro a b h
      funext i
      have hh := congrFun (add_left_cancel h) i
      simp [offset] at hh
      exact Fin.ext hh
    rw [triple, integral_iUnion (fun a => cube_meas (k + offset a))
      (fun _ _ h => cube_disj (hin.ne h)) (energy_int u).integrableOn, tsum_fintype]
  simp_rw [he]
  simpa using hasSum_sum (s := Finset.univ) (fun a _ => hi a)

private def corner (k : Index d) : Domain d := WithLp.toLp 2 (fun i => (k i : ℝ))

private theorem near (k : Index d) {x : Domain d} (hx : infDist x (cube k) < 1) :
    x ∈ triple k := by
  have hn : (cube k).Nonempty := by
    refine ⟨corner k, show tile (corner k) = k from ?_⟩
    funext i
    exact Int.floor_intCast _
  obtain ⟨y, hy, hxy⟩ := (infDist_lt_iff hn).mp hx
  have hb (i : Fin d) : ∃ j : Fin 3, tile x i = k i + ((j.val : ℤ) - 1) := by
    have hh := (PiLp.norm_apply_le (x-y) i).trans_lt (show ‖x-y‖ < 1 by rwa [← dist_eq_norm])
    change ‖x i - y i‖ < 1 at hh
    rw [Real.norm_eq_abs, abs_lt] at hh
    have h1 := Int.floor_mono (show y i - 1 ≤ x i by linarith)
    have h2 := Int.floor_mono (show x i ≤ y i + 1 by linarith)
    have he : ⌊y i⌋ = k i := congrFun (show tile y = k from hy) i
    rw [Int.floor_sub_one, he] at h1
    rw [Int.floor_add_one, he] at h2
    refine ⟨⟨(⌊x i⌋ - k i + 1).toNat, by omega⟩, ?_⟩
    unfold tile
    dsimp
    omega
  choose a ha using hb
  exact Set.mem_iUnion.mpr ⟨a, show tile x = k + offset a from funext ha⟩

private theorem cutoff (k : Index d) :
    ∃ η : Domain d → ℝ, LipschitzWith 2 η ∧ (∀ x, ‖η x‖ ≤ 1) ∧
      (∀ x ∈ cube k, η x = 1) ∧ ∀ x ∉ triple k, η =ᶠ[𝓝 x] fun _ => 0 := by
  let r := fun x => infDist x (cube k)
  have hr : LipschitzWith 1 r := lipschitz_infDist_pt _
  refine ⟨fun x => max 0 (1 - r x - r x), ?_, ?_, ?_, ?_⟩
  · simpa [one_add_one_eq_two] using
      (LipschitzWith.const (0 : ℝ)).max (((LipschitzWith.const 1).sub hr).sub hr)
  · intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (by have : 0 ≤ r x := infDist_nonneg; linarith)
  · intro x hx
    simp [r, infDist_zero_of_mem hx]
  · intro x hx
    have h : 1 ≤ r x := le_of_not_gt (fun ht => hx (near k ht))
    filter_upwards [hr.continuous.continuousAt.eventually
      (lt_mem_nhds (show 1/2 < r x by linarith))] with y hy
    exact max_eq_left (by change 1/2 < r y at hy; linarith)

private theorem in_ball (k : Index d) : cube k ⊆ ball (corner k) (d + 1 : ℝ) := by
  intro x hx
  rw [mem_ball, dist_eq_norm]
  have hh : ‖x - corner k‖ ^ 2 ≤ (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _i : Fin d, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        change ‖x i - (k i : ℝ)‖ ^ 2 ≤ 1
        rw [← show ⌊x i⌋ = k i from congrFun (show tile x = k from hx) i,
          Real.norm_eq_abs, sq_abs]
        nlinarith [Int.floor_le (x i), Int.lt_floor_add_one (x i)]
      _ = _ := by simp
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

private theorem prod_sq (a b c e : ℝ) (ha : ‖a‖ ≤ 1) (he : ‖e‖ ≤ 2) :
    ‖a*b + c*e‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + 8 * ‖c‖ ^ 2 := by
  have h1 : (a*b)^2 ≤ b^2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _)
      (show ‖a*b‖ ≤ ‖b‖ by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) ha) 2
  have h2 : (c*e)^2 ≤ (‖c‖*2)^2 := by
    have h : ‖c*e‖ ≤ ‖c‖*2 := by rw [norm_mul]; gcongr
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) h 2
  simp only [Real.norm_eq_abs, mul_pow, sq_abs] at h2 ⊢
  nlinarith [sq_nonneg (a*b - c*e)]

private theorem localized (u : Space d) (k : Index d) :
    ∃ v : Space d, (scalar d v : Domain d → ℝ) =ᵐ[volume.restrict (cube k)] scalar d u ∧
      ‖v‖ ^ 2 ≤ (3 + 8 * (d : ℝ)) * ∫ x in triple k, energy u x := by
  obtain ⟨η, hl, hb, hone, hz⟩ := cutoff k
  obtain ⟨v, hv⟩ := SobolevCutoff.multiplier ⊤ Exponent.two
    (by norm_num [Exponent.two, Exponent.real]) η 2 hl.lipschitzOnWith 1 (fun x _ => hb x) u
  simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ, NNReal.coe_ofNat] at hv
  have he : ∀ᵐ x ∂volume, scalar d v x = η x * scalar d u x := by
    filter_upwards [coord u, coord v, hv] with x hu hv' h
    rw [hv', h.2.2.1, hu]
    rfl
  refine ⟨v, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae he, ae_restrict_mem (cube_meas k)] with x hx hm
    rw [hx, hone x hm, one_mul]
  have hm : MeasurableSet (triple k) := MeasurableSet.iUnion fun _ => cube_meas _
  rw [← energy_eq, ← integral_indicator hm, ← integral_const_mul]
  apply integral_mono_ae (energy_int v) (((energy_int u).indicator hm).const_mul _)
  filter_upwards [he, hv, coord u] with x hx h hu
  have hg (j : Fin d) : grad d v x (0,j) =
      η x * grad d u x (0,j) + scalar d u x * fderiv ℝ η x (P102.U4.coordinateVector d j) := by
    rw [hu]
    exact h.2.2.2 0 j
  by_cases ht : x ∈ triple k
  · rw [Set.indicator_of_mem ht]
    have hs : ‖scalar d v x‖ ≤ ‖scalar d u x‖ := by
      rw [hx, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb x)
    have hgrad : ‖grad d v x‖ ^ 2 ≤ 2 * ‖grad d u x‖ ^ 2 +
        d * (8 * ‖scalar d u x‖ ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
        Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_one]
      calc
        _ ≤ ∑ j : Fin d, (2 * ‖grad d u x (0,j)‖ ^ 2 + 8 * ‖scalar d u x‖ ^ 2) := by
          apply Finset.sum_le_sum
          intro j _
          rw [hg]
          apply prod_sq _ _ _ _ (hb x)
          refine ((fderiv ℝ η x).le_of_opNorm_le h.2.1 _).trans ?_
          rw [show ‖P102.U4.coordinateVector d j‖ = 1 from
            (EuclideanSpace.basisFun (Fin d) ℝ).norm_eq_one j, mul_one]
        _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
    unfold energy
    nlinarith only [hgrad, pow_le_pow_left₀ (norm_nonneg _) hs 2,
      sq_nonneg ‖grad d u x‖, sq_nonneg ‖scalar d u x‖,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sq_nonneg ‖grad d u x‖)]
  · have hη := hz x ht
    have hg0 : grad d v x = 0 := by
      ext ⟨i,j⟩
      rw [Subsingleton.elim i 0, hg, hη.eq_of_nhds, hη.fderiv_eq]
      simp
    rw [Set.indicator_of_notMem ht, energy, hx, hη.eq_of_nhds, hg0]
    simp

theorem cube_bound : Spec.CubeBound := by
  intro d hd
  obtain ⟨C, hc, h⟩ := embedding d hd _ (q_range hd).1
  refine ⟨C ^ 2 * (3 + 8 * (d : ℝ)), by positivity, fun u k => ?_⟩
  obtain ⟨v, he, hv⟩ := localized u k
  refine ⟨(h u).1.restrict _, ?_⟩
  have hl : localNorm u k (q d) ≤ C * ‖v‖ := by
    unfold localNorm
    rw [← eLpNorm_congr_ae he]
    exact (ENNReal.toReal_mono (h v).1.eLpNorm_ne_top
      (eLpNorm_mono_measure _ Measure.restrict_le_self)).trans (h v).2
  refine (pow_le_pow_left₀ ENNReal.toReal_nonneg hl 2).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hv (sq_nonneg _)

private theorem mass_bound (u : Space d) (k : Index d) :
    localNorm u k 2 ^ 2 ≤ mass (d + 1 : ℝ) u := by
  let f := fun x => ‖scalar d u x‖ ^ 2
  have hi : Integrable f := int_sq (scalar_mem u)
  have hn (x) : 0 ≤ f x := sq_nonneg _
  unfold localNorm mass
  rw [sq_integral ((scalar_mem u).restrict _)]
  refine le_trans (setIntegral_mono_set hi.integrableOn
    (ae_of_all _ hn) (Filter.Eventually.of_forall (in_ball k))) ?_
  apply le_ciSup (f := fun y : Domain d => ∫ x in ball y (d + 1 : ℝ), f x)
  refine ⟨∫ x, f x, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact setIntegral_le_integral hi (ae_of_all _ hn)

theorem power_bound : Spec.PowerBound := by
  intro d hd
  obtain ⟨C, hc, h⟩ := cube_bound d hd
  let N := (Fintype.card (Fin d → Fin 3) : ℝ)
  have hn : 0 < N := by unfold N; positivity
  refine ⟨C*N, d+1, by positivity, by positivity, fun u => ?_⟩
  obtain ⟨_, _, hb⟩ := embedding d hd _ (q_range hd).1
  have hm := (interp hd u (scalar_mem u) (hb u).1).1
  have hs := (q_range hd).2
  have hp : 0 < s₀ d := by linarith
  have hi : Integrable (fun x => ‖scalar d u x‖ ^ s₀ d) := by
    simpa only [ENNReal.toReal_ofReal hp.le] using
      hm.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
  refine ⟨hm, ?_⟩
  rw [power_integral hp hm]
  let A := mass (d + 1 : ℝ) u ^ ((s₀ d - 2) / 2)
  have ha : 0 ≤ A := Real.rpow_nonneg ((sq_nonneg _).trans (mass_bound u 0)) _
  refine le_trans (hasSum_le ?_ (tile_sum hi) ((triple_sum u).mul_left (A*C))) ?_
  · intro k
    rw [← power_integral hp (hm.restrict _), mul_assoc]
    refine (interpolate d hd u k).2.trans (mul_le_mul ?_ (h u k).2 (sq_nonneg _) ha)
    calc
      _ = (localNorm u k 2 ^ 2) ^ ((s₀ d - 2) / 2) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (show 0 ≤ localNorm u k 2 from ENNReal.toReal_nonneg),
          mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      _ ≤ A := Real.rpow_le_rpow (sq_nonneg _) (mass_bound u k) (by linarith)
  · change A * C * (N * ‖u‖ ^ 2) ≤ C * N * A * ‖u‖ ^ 2
    exact le_of_eq (by ring)

end FourVolumeAnalysis.AN17.LocalVanishing
