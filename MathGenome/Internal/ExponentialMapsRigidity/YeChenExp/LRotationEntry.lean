import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRotationEntry
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LIntermediate
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTimeSum
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LRotationDensity
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LReturns
import Mathlib.Analysis.Complex.AbsMax

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LIntermediate
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MTimeSum
noncomputable section

open Filter Set Metric Function
open scoped Topology BigOperators Uniformity

namespace YeChenExp

open Specs.YeChenExp.LRotationEntry
open Specs.YeChenExp.MTimeSum
open Specs.YeChenExp.LIntermediate

private theorem tendsto_apply_locallyUniformly {ι : Type*} {A : Set ℂ} {l : Filter ι}
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {z : ι → ℂ} {i : ι → ℕ} {l₀ : Filter ℕ} {v : ℂ} (hA : IsOpen A) (hv : v ∈ A)
    (hf : ContinuousOn f A) (hF : TendstoLocallyUniformlyOn F f l₀ A)
    (hi : Tendsto i l l₀) (hz : Tendsto z l (𝓝 v)) :
    Tendsto (fun n => F (i n) (z n)) l (𝓝 (f v)) := by
  have hpair := (hA.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hF v hv).comp
    (hi.prodMk hz)
  have hmem := hz.eventually (hA.mem_nhds hv)
  have hval := (hf v hv).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hz, hmem⟩)
  exact hval.congr_uniformity hpair

private theorem locallyUniformly_comp_return {A : Set ℂ} {l : Filter ℕ}
    {F G : ℕ → ℂ → ℂ} {f g : ℂ → ℂ} (hA : IsOpen A)
    (hf : ContinuousOn f A) (hg : ContinuousOn g A) (hmap : MapsTo g A A)
    (hF : TendstoLocallyUniformlyOn F f l A) (hG : TendstoLocallyUniformlyOn G g l A) :
    TendstoLocallyUniformlyOn (fun n => F n ∘ G n) (f ∘ g) l A := by
  apply hA.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro z hz
  have hInner := tendsto_apply_locallyUniformly hA hz hg hG tendsto_fst tendsto_snd
  have hOuter := tendsto_apply_locallyUniformly hA (hmap hz) hf hF tendsto_fst hInner
  have hContinuous : ContinuousOn (f ∘ g) A := hf.comp hg hmap
  have hLimit := (hContinuous z hz).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_snd, tendsto_snd.eventually (hA.mem_nhds hz)⟩ :
      Tendsto (Prod.snd : ℕ × ℂ → ℂ) (l ×ˢ 𝓝 z) (𝓝[A] z))
  have hBoth := hLimit.prodMk hOuter
  rw [← nhds_prod_eq] at hBoth
  exact hBoth.mono_right (nhds_le_uniformity _)

private theorem effective_mul_time (hsum : sum_mem_effectiveTimes_type)
    {c μ U r h} (hreg : Specs.YeChenExp.MRegime.MRegime c μ) (hr : IsScale U r)
    (hh : h ∈ Specs.YeChenExp.Scales.effectiveTimes c U r) (m : ℕ) :
    (fun n => m * h n) ∈ Specs.YeChenExp.Scales.effectiveTimes c U r := by
  simpa using hsum c μ U r hreg hr m (fun _ => h) (fun _ => hh)

private theorem rescaled_mul_time_converges {c U r h A} {H : Aut A}
    (hr : IsScale U r) (hA : IsOpen A)
    (hh : TendstoLocallyUniformlyOn (rescaledIterate c r h) (Aut.toPlaneMap H) (freeFilter U) A)
    (m : ℕ) :
    TendstoLocallyUniformlyOn (rescaledIterate c r (fun n => m * h n))
      (Aut.toPlaneMap (H ^ m)) (freeFilter U) A := by
  induction m with
  | zero =>
    apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact Eventually.of_forall fun n z hz => by
      rw [pow_zero, Aut.one_apply hz, show (fun n => 0 * h n) = (fun _ => 0) from by simp,
        rescaledIterate_zero_time c r n (hr.1 n).ne', id_eq, dist_self]
      exact hε
  | succ m ih =>
    have hH := Aut.biholomorphicPair hA H
    have hHm := Aut.biholomorphicPair hA (H ^ m)
    have hcomp := locallyUniformly_comp_return hA
      (fun z hz => (hH.1.2 z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hHm.1.2 z hz).continuousAt.continuousWithinAt) hHm.2.2.1 hh ih
    refine (hcomp.congr ?_).congr_right ?_
    · intro n z _
      have he : (fun n => (m + 1) * h n) = (fun n => h n + m * h n) := by
        funext n
        rw [Nat.succ_mul, Nat.add_comm]
      rw [he, rescaledIterate_add c r h (fun n => m * h n) n (hr.1 n).ne']
    · intro z hz
      rw [pow_succ', Aut.mul_apply H (H ^ m) hz]
      rfl

private theorem rotation_pow_apply {A : Set ℂ} {P Q : ℂ → ℂ} {H : Aut A} {u : ℂ}
    (hP : D12Complex.BiholomorphicPair Specs.YeChenExp.Base.unitDisk A P Q)
    (hu : ‖u‖ = 1)
    (hH : EqOn (Q ∘ Aut.toPlaneMap H ∘ P) (fun z => u * z) Specs.YeChenExp.Base.unitDisk)
    (m : ℕ) {z : ℂ} (hz : z ∈ Specs.YeChenExp.Base.unitDisk) :
    Aut.toPlaneMap (H ^ m) (P z) = P (u ^ m * z) := by
  have hnorm (j : ℕ) : ‖u ^ j * z‖ = ‖z‖ := by simp [norm_pow, hu]
  have hmem (j : ℕ) : u ^ j * z ∈ Specs.YeChenExp.Base.unitDisk := by
    simpa only [Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk,
      mem_ball_zero_iff, hnorm] using hz
  have hstep {v} (hv : v ∈ Specs.YeChenExp.Base.unitDisk) :
      Aut.toPlaneMap H (P v) = P (u * v) := by
    have h := congrArg P (hH hv)
    exact (hP.2.2.2.2.2 ((Aut.biholomorphicPair hP.2.1.1 H).2.2.1 (hP.2.2.1 hv))).symm.trans h
  induction m with
  | zero => simp [Aut.one_apply (hP.2.2.1 hz)]
  | succ m ih =>
    rw [pow_succ', Aut.mul_apply H (H ^ m) (hP.2.2.1 hz), ih, hstep (hmem m),
      pow_succ', mul_assoc]

theorem positive_return_rotation_irrational_conditional (hsum : sum_mem_effectiveTimes_type) :
    positive_return_rotation_irrational_type := by
  intro c μ U r d a P Q t H θ hdata
  dsimp only
  intro hchart ht hrot
  rcases hdata with ⟨hreg, hr, _, _, ha, _, _, _, _, _, _, _, _, hno⟩
  rcases ht with ⟨h, _, hhpos, hheff, hhlim⟩
  have hA := (returnComponent_isDomain ha).2.1
  by_contra! hrat
  obtain ⟨q, hq⟩ : ∃ q : ℚ, (q : ℝ) = θ / (2 * Real.pi) := by
    simpa [Irrational] using hrat
  have hden : 0 < q.den := q.den_pos
  have hangle : (q.den : ℝ) * θ = (q.num : ℝ) * (2 * Real.pi) := by
    rw [Rat.cast_def] at hq
    have he := (div_eq_div_iff (by positivity : (q.den : ℝ) ≠ 0)
      (by positivity : 2 * Real.pi ≠ 0)).mp hq
    linarith
  have hp : (Circle.exp θ : ℂ) ^ q.den = 1 := by
    have he : Circle.exp θ ^ q.den = 1 := by
      rw [← Circle.exp_natCast_mul, Circle.exp_eq_one]
      exact ⟨q.num, hangle⟩
    simpa only [Circle.coe_pow, Circle.coe_one] using congrArg (fun z : Circle => (z : ℂ)) he
  have hH : H ^ q.den = 1 := by
    apply (Aut.ext_iff _ _).mpr
    intro w hw
    have h := rotation_pow_apply hchart.1 (Circle.norm_coe _) hrot q.den (hchart.1.2.2.2.1 hw)
    rw [hp, one_mul, hchart.1.2.2.2.2.2 hw] at h
    rw [Aut.one_apply hw]
    exact h
  apply hno (signedOfNat U (fun n => q.den * h n))
  refine ⟨_, rfl, hhpos.mono (fun _ hn => Nat.mul_pos hden hn),
    effective_mul_time hsum hreg hr hheff _, ?_⟩
  have hl := rescaled_mul_time_converges hr hA hhlim q.den
  rw [hH] at hl
  exact hl


private theorem exists_lower_boundary_modulus {A : Set ℂ} {P Q : ℂ → ℂ} {w : ℂ} {ρ : ℝ}
    (hP : D12Complex.BiholomorphicPair Specs.YeChenExp.Base.unitDisk A P Q)
    (hzero : (0 : ℂ) ∉ A) (hw : w ∈ A) (hρw : ‖Q w‖ < ρ) (hρ : ρ < 1) :
    ∃ Z ∈ sphere (0 : ℂ) ρ, ‖P Z‖ < ‖w‖ := by
  have hρpos : 0 < ρ := (norm_nonneg _).trans_lt hρw
  have hm : closedBall (0 : ℂ) ρ ⊆ Specs.YeChenExp.Base.unitDisk := by
    intro z hz
    exact mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hρ)
  have hne {z} (hz : z ∈ Specs.YeChenExp.Base.unitDisk) : P z ≠ 0 :=
    fun he => hzero (he ▸ hP.2.2.1 hz)
  have hd : DifferentiableOn ℂ (fun z => (P z)⁻¹) (closedBall 0 ρ) :=
    fun z hz => ((hP.1.2 z (hm hz)).inv (hne (hm hz))).differentiableWithinAt
  have hdiff : DiffContOnCl ℂ (fun z => (P z)⁻¹) (ball 0 ρ) :=
    hd.diffContOnCl_ball subset_rfl
  have hqw : Q w ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.mpr hρw
  by_contra! hn
  have hwb : ∀ z ∈ ball (0 : ℂ) ρ, ‖(P z)⁻¹‖ ≤ ‖(P (Q w))⁻¹‖ := by
    intro z hz
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff ?_ (subset_closure hz)
    intro v hv
    rw [frontier_ball (0 : ℂ) (ne_of_gt hρpos)] at hv
    rw [norm_inv, norm_inv, hP.2.2.2.2.2 hw]
    exact (inv_le_inv₀ (norm_pos_iff.mpr (hne (hm (sphere_subset_closedBall hv))))
      (norm_pos_iff.mpr (fun he => hzero (he ▸ hw)))).mpr (hn v hv)
  have hconst := Complex.eq_const_of_exists_max hdiff.differentiableOn hqw hwb
  obtain ⟨v, hv, hvne⟩ : ∃ v ∈ ball (0 : ℂ) ρ, v ≠ Q w := by
    by_cases hq : Q w = 0
    · refine ⟨(ρ / 2 : ℝ), ?_, ?_⟩
      · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρpos)]
        linarith
      · rw [hq, Complex.ofReal_ne_zero]
        exact (half_pos hρpos).ne'
    · exact ⟨0, mem_ball_self hρpos, Ne.symm hq⟩
  have heq : P v = P (Q w) := inv_injective (hconst hv)
  exact hvne (hP.2.2.2.2.1.injOn (hm (ball_subset_closedBall hv))
    (hm (ball_subset_closedBall hqw)) heq)

private theorem normalizedOrbit_advance {c r x n i j} (hr : r n ≠ 0) :
    rescaledIterate c r j n (normalizedOrbit c r x n i) =
      normalizedOrbit c r x n (i + j n) := by
  have hr' : (r n : ℂ) ≠ 0 := by exact_mod_cast hr
  simp only [normalizedOrbit, rescaledIterate, mul_div_cancel₀ _ hr',
    Function.iterate_add_apply, Nat.add_comm i (j n)]
  rfl

private theorem exists_positive_rotation_return {c U r A}
    (hG : ¬ DiscreteTopology (returnGroup c U r A)) :
    ∃ t H, PositiveReturnLimit c U r A t H := by
  by_contra! hn
  have he : {H : Aut A | ∃ t, PositiveReturnLimit c U r A t H} = ∅ := by
    ext H
    simp [hn]
  apply hG
  unfold returnGroup Specs.YeChenExp.LReturns.returnGroup
  rw [he, Subgroup.closure_empty]
  exact Subsingleton.discreteTopology

theorem rotation_first_entry_conditional (hint : intermediateIterate_returnLimit_type)
    (hle : mem_effectiveTimes_of_le_type) (hsum : sum_mem_effectiveTimes_type) :
    rotation_first_entry_type := by
  intro c μ U r d a P Q x w ρ k hdata
  dsimp only
  intro hchart _ hw hterminal hrecord hρw hρ
  let A := returnComponent c U r d a
  have ⟨hreg, hr, _, _, ha, _, _, _, hzA, _, hG, _, _, _⟩ := hdata
  let : NeBot (freeFilter U) := U.1.neBot
  have hA := hchart.1.2.1.1
  have hρpos : 0 < ρ := (norm_nonneg _).trans_lt hρw
  have hmem {z : ℂ} (hz : ‖z‖ ≤ ρ) : z ∈ Specs.YeChenExp.Base.unitDisk :=
    mem_ball_zero_iff.mpr (hz.trans_lt hρ)
  have havoids : ∀ i : ℕ → ℕ, (∀ᶠ n in freeFilter U, i n ≤ k n) →
      ∀ Z ∈ sphere (0 : ℂ) ρ,
        ¬ Tendsto (fun n => normalizedOrbit c r x n (i n)) (freeFilter U) (𝓝 (P Z)) := by
    intro i hik Z hZ hi
    have hZn := mem_sphere_zero_iff_norm.mp hZ
    have hZD := hmem hZn.le
    obtain ⟨t, H, hh⟩ := exists_positive_rotation_return hG
    have hHG : H ∈ returnGroup c U r A := Subgroup.subset_closure ⟨t, hh⟩
    obtain ⟨u, hu, hrot⟩ := hchart.2 ⟨H, hHG⟩
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
    have hθu : (Circle.exp θ : ℂ) = u := congrArg Subtype.val hθ
    have hirr := positive_return_rotation_irrational_conditional hsum (θ := θ) hdata hchart hh
      (by simpa only [hθu] using hrot)
    obtain ⟨h, _, hhpos, hheff, hhlim⟩ := hh
    let j : ℕ → ℕ := fun n => k n - i n
    by_cases hshort : ∃ m : ℕ, ∀ᶠ n in freeFilter U, j n ≤ m * h n
    · obtain ⟨m, hm⟩ := hshort
      have hjeff := hle c U r j _ hm (effective_mul_time hsum hreg hr hheff m)
      have hcomp : Tendsto (fun n => rescaledIterate c r j n (normalizedOrbit c r x n (i n)))
          (freeFilter U) (𝓝 w) := hterminal.congr' (hik.mono fun n hn => by
        dsimp only
        rw [normalizedOrbit_advance (hr.1 n).ne']
        simp only [j, Nat.add_sub_of_le hn])
      obtain ⟨J, hJ⟩ := hint hdata hjeff (hchart.1.2.2.1 hZD) hw hi hcomp
      have hlim := tendsto_apply_locallyUniformly hA (hchart.1.2.2.1 hZD)
        (fun z hz => ((Aut.biholomorphicPair hA (J : Aut A)).1.2 z hz).continuousAt.continuousWithinAt)
        hJ tendsto_id hi
      have heq := tendsto_nhds_unique hcomp hlim
      obtain ⟨v, hv, hrotJ⟩ := hchart.2 J
      have hq : Q w = v * Z := by rw [heq]; exact hrotJ hZD
      rw [hq, norm_mul, hv, one_mul, hZn] at hρw
      exact (lt_irrefl _) hρw
    · obtain ⟨V, hV, hlow⟩ := exists_lower_boundary_modulus hchart.1 hzA hw hρw hρ
      let B : Set ℂ := {z | ∃ m : ℕ, 0 < m ∧ z = (Circle.exp θ : ℂ) ^ m * Z}
      have hclosure : V ∈ closure B := by
        rw [show closure B = sphere (0 : ℂ) ‖Z‖ from irrationalRotationOrbitDense θ Z hirr, hZn]
        exact hV
      have hnear : {z | ‖P z‖ < ‖w‖} ∈ 𝓝 V := by
        have hc := (hchart.1.1.2 V (hmem (mem_sphere_zero_iff_norm.mp hV).le)).continuousAt.norm
        exact hc.tendsto.eventually (Iio_mem_nhds hlow)
      obtain ⟨_, hmlow, ⟨m, hm, rfl⟩⟩ := mem_closure_iff_nhds.mp hclosure _ hnear
      rw [hθu] at hmlow
      have hlater : ∀ᶠ n in freeFilter U, i n + m * h n ≤ k n := by
        have hn : ¬ ∀ᶠ n in freeFilter U, j n ≤ m * h n := fun hbound => hshort ⟨m, hbound⟩
        have hstrict : ∀ᶠ n in freeFilter U, m * h n < j n := by
          have hnot := Ultrafilter.eventually_not.mpr hn
          exact hnot.mono fun _ hh => Nat.lt_of_not_ge hh
        filter_upwards [hik, hstrict] with n hkn hmn
        dsimp [j] at hmn
        omega
      have hpowlim := rescaled_mul_time_converges hr hA hhlim m
      have hlimit := tendsto_apply_locallyUniformly hA (hchart.1.2.2.1 hZD)
        (fun z hz => ((Aut.biholomorphicPair hA (H ^ m)).1.2 z hz).continuousAt.continuousWithinAt)
        hpowlim tendsto_id hi
      rw [rotation_pow_apply hchart.1 hu hrot m hZD] at hlimit
      have hlate : Tendsto (fun n => normalizedOrbit c r x n (i n + m * h n))
          (freeFilter U) (𝓝 (P (u ^ m * Z))) := hlimit.congr' (Eventually.of_forall fun n =>
        normalizedOrbit_advance (hr.1 n).ne')
      have heps : 0 < ‖w‖ - ‖P (u ^ m * Z)‖ := sub_pos.mpr hmlow
      have hupper := hlate.norm.eventually_lt_const
        (show ‖P (u ^ m * Z)‖ < ‖w‖ - (‖w‖ - ‖P (u ^ m * Z)‖) / 2 by linarith)
      have hfalse : ∀ᶠ n in freeFilter U, False := by
        filter_upwards [hlater, hrecord _ (half_pos heps), hupper] with n hn hlow' hu'
        exact (not_lt_of_ge (hlow' _ hn)) hu'
      exact hfalse.exists.elim fun _ hf => hf
  refine ⟨havoids, ?_⟩
  -- Take the first visit to the chart disk, then use compactness in disk coordinates.
  have hQ : ContinuousAt Q w := (hchart.1.2.1.2 w hw).continuousAt
  have hinside : ∀ᶠ n in freeFilter U, normalizedOrbit c r x n (k n) ∈ P '' ball 0 ρ := by
    filter_upwards [hterminal.eventually (hA.mem_nhds hw),
      (hQ.tendsto.comp hterminal).eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hρw))]
      with n hn hnQ
    exact ⟨_, hnQ, hchart.1.2.2.2.2.2 hn⟩
  classical
  let visit (n j : ℕ) := normalizedOrbit c r x n j ∈ P '' ball 0 ρ
  let s (n : ℕ) := if h : ∃ j, visit n j then Nat.find h else 0
  have hs : ∀ᶠ n in freeFilter U, s n ≤ k n ∧ (∀ j < s n, ¬ visit n j) ∧ visit n (s n) := by
    filter_upwards [hinside] with n hn
    have he : ∃ j, visit n j := ⟨k n, hn⟩
    simpa only [s, dite_eq_left he] using
      And.intro (Nat.find_min' he hn) ⟨fun _ hj => Nat.find_min he hj, Nat.find_spec he⟩
  let p (n : ℕ) := Q (normalizedOrbit c r x n (s n))
  have hp : ∀ᶠ n in freeFilter U, p n ∈ ball (0 : ℂ) ρ := hs.mono fun n hn => by
    obtain ⟨v, hv, hvn⟩ := hn.2.2
    have hvD := hmem (mem_ball_zero_iff.mp hv).le
    simpa only [p, ← hvn, hchart.1.2.2.2.2.1 hvD] using hv
  obtain ⟨Z, hZ, hplim⟩ := (isCompact_closedBall (0 : ℂ) ρ).ultrafilter_le_nhds'
    (U.1.map p) (hp.mono fun _ hn => ball_subset_closedBall hn)
  have hplim' : Tendsto p (freeFilter U) (𝓝 Z) := hplim
  have hz : ‖Z‖ ≤ ρ := mem_closedBall_zero_iff.mp hZ
  have hzlim : Tendsto (fun n => normalizedOrbit c r x n (s n)) (freeFilter U) (𝓝 (P Z)) :=
    ((hchart.1.1.2 Z (hmem hz)).continuousAt.tendsto.comp hplim').congr'
      (hs.mono fun n hn => by
        obtain ⟨v, hv, hvn⟩ := hn.2.2
        simp only [Function.comp_apply, p, ← hvn, hchart.1.2.2.2.2.1 (hmem (mem_ball_zero_iff.mp hv).le)])
  have hzlt : ‖Z‖ < ρ := lt_of_le_of_ne hz (fun he =>
    havoids s (hs.mono fun _ hn => hn.1) Z (mem_sphere_zero_iff_norm.mpr he) hzlim)
  let R := (‖Z‖ + ρ) / 2
  have hZR : ‖Z‖ < R := by dsimp [R]; linarith
  refine ⟨s, R, (norm_nonneg _).trans_lt hZR, by dsimp [R]; linarith, ?_⟩
  filter_upwards [hs, hplim'.eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hZR))]
      with n hn hnR
  refine ⟨hn.1, hn.2.1, p n, ball_subset_closedBall hnR, ?_⟩
  obtain ⟨v, hv, hvn⟩ := hn.2.2
  simp only [p, ← hvn, hchart.1.2.2.2.2.1 (hmem (mem_ball_zero_iff.mp hv).le)]

end YeChenExp

theorem _root_.«YeChenExp».«positive_return_rotation_irrational» : _root_.«Specs».«YeChenExp».«LRotationEntry».«positive_return_rotation_irrational_type» :=
  @_root_.«YeChenExp».«positive_return_rotation_irrational_conditional» (@_root_.«YeChenExp».«sum_mem_effectiveTimes»)
theorem _root_.«YeChenExp».«rotation_first_entry» : _root_.«Specs».«YeChenExp».«LRotationEntry».«rotation_first_entry_type» :=
  @_root_.«YeChenExp».«rotation_first_entry_conditional» (@_root_.«YeChenExp».«intermediateIterate_returnLimit») (@_root_.«YeChenExp».«mem_effectiveTimes_of_le») (@_root_.«YeChenExp».«sum_mem_effectiveTimes»)
