import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CocycleCharacters
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeIncrements
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.DilationErgodic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Analysis.Normed.Group.AddCircle
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ArithmeticShiftLaws.CocycleCharacters

open ResidueSpecs PartialDilationsSpec RealUnitInvarianceSpec
open OrbitCoordinatesSpec PrimeIncrementsSpec UnitCocycleSpec CocycleCharactersSpec
open private unit_haar from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RealUnitInvariance
open private valuationsUnitMul from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.UnitValuations
open private fiber_subset_of_mem_nhds from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws

noncomputable section

private abbrev window (C : ℝ) : Set Space := univ ×ˢ Ioo 0 C
private abbrev law (C : ℝ) : Measure Space := ambientMeasure.restrict (window C)
private abbrev bound (r : ℝ) : ℝ := min 1 r⁻¹

private theorem window_measurable (C : ℝ) : MeasurableSet (window C) :=
  MeasurableSet.univ.prod measurableSet_Ioo

private theorem window_mass {C : ℝ} (_hC : 0 ≤ C) :
    ambientMeasure (window C) = ENNReal.ofReal C := by
  rw [ambientMeasure, Measure.prod_prod, measure_univ, one_mul, Real.volume_Ioo, sub_zero]

private theorem law_ne_zero {C : ℝ} (hC : 0 < C) : law C ≠ 0 := by
  intro h
  have hv : law C univ = ENNReal.ofReal C := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, window_mass hC.le]
  rw [h, Measure.coe_zero, Pi.zero_apply] at hv
  exact (ENNReal.ofReal_pos.mpr hC).ne hv

private theorem ae_point {C : ℝ} (hC : 0 < C) {P : Space → Prop}
    (h : ∀ᵐ x ∂law C, P x) : ∃ x, P x := by
  have : NeBot (ae (law C)) := ae_neBot.2 (law_ne_zero hC)
  exact h.exists

private theorem unit_qmp (a : profiniteIntValueˣ) {r : ℝ} (hr : 0 < r) :
    QuasiMeasurePreserving (unitDilation a r) ambientMeasure ambientMeasure :=
  (unit_haar a).quasiMeasurePreserving.prodMap
    (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hr.ne')

private theorem divides_unit_mul (a : profiniteIntValueˣ) (d : ℕ) [NeZero d]
    (z : profiniteIntValue) :
    dividesValue d ((a : profiniteIntValue) * z) ↔ dividesValue d z := by
  change residueValue d ((a : profiniteIntValue) * z) = 0 ↔ residueValue d z = 0
  rw [map_mul]
  let v := Units.map (residueValue d).toMonoidHom a
  change (v : ZMod d) * residueValue d z = 0 ↔ residueValue d z = 0
  constructor
  · intro he
    simpa [← mul_assoc] using congrArg (fun y => (↑v⁻¹ : ZMod d) * y) he
  · intro he
    rw [he, mul_zero]

private theorem unit_mem_domain (a : profiniteIntValueˣ) {r : ℝ} (hr : 0 < r)
    (c d : ℕ) [NeZero d] :
    MapsTo (unitDilation a r) (domain c d (bound r)) (domain c d 1) := by
  intro x hx
  have hd : dividesValue d x.1 := hx.1
  have h := hx.2
  change 0 < x.2 ∧ x.2 < bound r ∧ ratio c d * x.2 < bound r at h
  have hmul {v : ℝ} (hv : v < bound r) : r * v < 1 := by
    calc
      r * v < r * r⁻¹ := mul_lt_mul_of_pos_left
        (hv.trans_le (min_le_right ..)) hr
      _ = 1 := mul_inv_cancel₀ hr.ne'
  refine ⟨(divides_unit_mul a d x.1).mpr hd, mul_pos hr h.1, hmul h.2.1, ?_⟩
  change ratio c d * (r * x.2) < 1
  rw [mul_left_comm]
  exact hmul h.2.2

private theorem dilation_commutes (c d : ℕ) [NeZero d] (a : profiniteIntValueˣ)
    (r : ℝ) (x : Space) (hx : dividesValue d x.1) :
    dilation c d (unitDilation a r x) = unitDilation a r (dilation c d x) := by
  have hax : dividesValue d ((a : profiniteIntValue) * x.1) :=
    (divides_unit_mul a d x.1).mpr hx
  classical
  apply Prod.ext
  · change (if h : dividesValue d ((a : profiniteIntValue) * x.1) then
      ResidueQuotientSpec.rescale c d ⟨(a : profiniteIntValue) * x.1, h⟩ else 0) =
      (a : profiniteIntValue) * (if h : dividesValue d x.1 then
        ResidueQuotientSpec.rescale c d ⟨x.1, h⟩ else 0)
    rw [dite_eq_left hax, dite_eq_left hx]
    let z : ResidueQuotientSpec.Divisible d := ⟨x.1, hx⟩
    let az : ResidueQuotientSpec.Divisible d := ⟨(a : profiniteIntValue) * x.1, hax⟩
    have he : ResidueQuotientSpec.divide d az =
        (a : profiniteIntValue) * ResidueQuotientSpec.divide d z := by
      apply (OrdinaryV89.ApDivision.image d).2.1
      change (d : profiniteIntValue) * ResidueQuotientSpec.divide d az =
        (d : profiniteIntValue) * ((a : profiniteIntValue) * ResidueQuotientSpec.divide d z)
      rw [ResidueQuotient.divideMul d az, mul_left_comm, ResidueQuotient.divideMul d z]
    change ResidueQuotientSpec.rescale c d az =
      (a : profiniteIntValue) * ResidueQuotientSpec.rescale c d z
    rw [ResidueQuotientSpec.rescale, ResidueQuotientSpec.rescale, he, mul_left_comm]
  · exact mul_left_comm _ _ _

private theorem increment_invariant {D : Type*} [CommRing D] [TopologicalSpace D]
    {K : Subgroup Dˣ} {a b : ℕ}
    (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)) (A : PrimePowerLabels D)
    (c d : ℕ) [NeZero d] (u : profiniteIntValueˣ) (r : ℝ)
    (x : Space) (hx : dividesValue d x.1) :
    additiveIncrement e A c d (unitDilation u r x).1 = additiveIncrement e A c d x.1 := by
  have hz (z : Space) :
      (dilation c d (z.1, 0)).1 = (dilation c d z).1 := rfl
  have h₁ := congrArg Prod.fst (dilation_commutes c d u r x hx)
  change (dilation c d (unitDilation u r x)).1 =
    (u : profiniteIntValue) * (dilation c d x).1 at h₁
  unfold additiveIncrement
  simp only [hz, h₁]
  apply Finset.sum_congr rfl
  intro p _
  have hval (z : profiniteIntValue) :
      valuationValue (p : Nat.Primes) ((u : profiniteIntValue) * z) = valuationValue p z :=
    congrFun (valuationsUnitMul u z) p
  change unitClass e (A.val p (valuationValue p ((u : profiniteIntValue) * (dilation c d x).1))) -
    unitClass e (A.val p (valuationValue p ((u : profiniteIntValue) * x.1))) = _
  rw [hval, hval]

private theorem constant_increment {D : Type*} [CommRing D] [TopologicalSpace D]
    {K : Subgroup Dˣ} {a b : ℕ}
    (e : Dˣ ⧸ K ≃ₜ* Multiplicative (GStar a b)) (A : PrimePowerLabels D)
    (f : Space → GStar a b) (hf : Measurable f) (he : SatisfiesAdditiveRescaling e A f)
    (u : profiniteIntValueˣ) {r : ℝ} (hr : 0 < r) :
    ∃ k : GStar a b, ∀ᵐ x ∂law (bound r), f (unitDilation u r x) - f x = k := by
  let g (x : Space) := f (unitDilation u r x) - f x
  have hC : 0 < bound r := lt_min one_pos (inv_pos.mpr hr)
  refine DilationErgodic.standardBorelErgodicity (bound r) hC g
    ((hf.comp (unit_qmp u hr).measurable).sub hf) ?_
  intro c d hc hd hcd
  have hdom : domain c d (bound r) ⊆ domain c d 1 :=
    fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1.trans_le (min_le_left ..),
      hx.2.2.2.trans_le (min_le_left ..)⟩
  have hm : MeasurableSet (domain c d (bound r)) :=
    ((OrdinaryV89.ProfiniteInt.continuous_residue d).measurable (measurableSet_singleton 0)).prod
      ((measurableSet_lt measurable_const measurable_id).inter
        ((measurableSet_lt measurable_id measurable_const).inter
          (measurableSet_lt (measurable_const_mul _) measurable_const)))
  have h₁ := ae_mono (Measure.restrict_mono hdom le_rfl) (he c d hcd)
  have h₂ := ((unit_qmp u hr).restrict (unit_mem_domain u hr c d)).ae (he c d hcd)
  filter_upwards [h₁, h₂, ae_restrict_mem hm] with x h₁ h₂ hx
  have hdiv : dividesValue d x.1 := hx.1
  change f (dilation c d (unitDilation u r x)) - f (unitDilation u r x) = _ at h₂
  rw [dilation_commutes c d u r x hdiv, increment_invariant e A c d u r x hdiv] at h₂
  change f (unitDilation u r x) - f x =
    f (unitDilation u r (dilation c d x)) - f (dilation c d x)
  exact (sub_eq_sub_iff_sub_eq_sub.mp (h₂.trans h₁.symm)).symm

private theorem unit_dilation_comp (u v : profiniteIntValueˣ) (r s : ℝ) (x : Space) :
    unitDilation u r (unitDilation v s x) = unitDilation (u * v) (r * s) x := by
  simp only [unitDilation, Units.val_mul, mul_assoc]

private theorem bound_pos {r : ℝ} (hr : 0 < r) : 0 < bound r :=
  lt_min one_pos (inv_pos.mpr hr)

private theorem increment_mul {G : Type*} [AddCommGroup G] (f : Space → G)
    (k : profiniteIntValueˣ → ℝ → G)
    (hk : ∀ u r, 0 < r → ∀ᵐ x ∂law (bound r), f (unitDilation u r x) - f x = k u r)
    (u v : profiniteIntValueˣ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    k (u * v) (r * s) = k u r + k v s := by
  let C := min (bound (r * s)) (min (bound s) (bound r / s))
  have hC : 0 < C := lt_min (bound_pos (mul_pos hr hs))
    (lt_min (bound_pos hs) (div_pos (bound_pos hr) hs))
  have h₁ : ∀ᵐ x ∂law C, f (unitDilation (u * v) (r * s) x) - f x = k (u * v) (r * s) :=
    ae_mono (Measure.restrict_mono
    (show window C ⊆ window (bound (r * s)) from
      fun x hx => ⟨mem_univ _, hx.2.1, hx.2.2.trans_le (min_le_left ..)⟩)
    le_rfl) (hk (u * v) (r * s) (mul_pos hr hs))
  have h₂ : ∀ᵐ x ∂law C, f (unitDilation v s x) - f x = k v s :=
    ae_mono (Measure.restrict_mono
    (show window C ⊆ window (bound s) from
      fun x hx => ⟨mem_univ _, hx.2.1,
        hx.2.2.trans_le ((min_le_right ..).trans (min_le_left ..))⟩)
    le_rfl) (hk v s hs)
  have hmaps : MapsTo (unitDilation v s) (window C) (window (bound r)) := by
    intro x hx
    refine ⟨mem_univ _, mul_pos hs hx.2.1, ?_⟩
    exact (lt_div_iff₀' hs).mp
      (hx.2.2.trans_le ((min_le_right ..).trans (min_le_right ..)))
  have h₃ := ((unit_qmp v hs).restrict hmaps).ae (hk u r hr)
  obtain ⟨x, hx, hy, hz⟩ := ae_point hC (h₁.and (h₂.and h₃))
  rw [← hx, ← hy, ← hz, ← unit_dilation_comp]
  abel

private theorem continuous_action :
    Continuous (fun y : (profiniteIntValueˣ × ℝ) × Space =>
      unitDilation y.1.1 y.1.2 y.2) :=
  ((Units.continuous_val.comp continuous_fst.fst).mul continuous_snd.fst).prodMk
    (continuous_fst.snd.mul continuous_snd.snd)

private theorem ambient_action_map (u : profiniteIntValueˣ) {r : ℝ} (hr : 0 < r) :
    Measure.map (unitDilation u r) ambientMeasure = ENNReal.ofReal r⁻¹ • ambientMeasure := by
  change Measure.map (Prod.map _ (fun v : ℝ => r * v)) _ = _
  rw [ambientMeasure, ← Measure.map_prod_map _ _ (unit_haar u).measurable
    (measurable_const_mul _), (unit_haar u).map_eq, Real.map_volume_mul_left hr.ne',
    abs_of_pos (inv_pos.mpr hr), Measure.prod_smul_right]

/-- Find a compact set of positive mass on which the values of the observable
lie in a single ball. Small changes of coordinates return some of this mass
to the same compact set. -/
private theorem increment_tendsto {G : Type*} [NormedAddCommGroup G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (f : Space → G) (hf : Measurable f) (k : profiniteIntValueˣ → ℝ → G)
    (hk : ∀ u r, 0 < r → ∀ᵐ x ∂law (bound r), f (unitDilation u r x) - f x = k u r) :
    Tendsto (fun y : profiniteIntValueˣ × ℝ => k y.1 y.2) (𝓝 (1, 1)) (𝓝 0) := by
  classical
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨S, hS, hcover⟩ := countable_cover_nhds
    (fun v : G => Metric.ball_mem_nhds v (show 0 < ε / 2 by positivity))
  let : Countable S := hS.to_subtype
  let E (v : S) := window 1 ∩ f ⁻¹' Metric.ball v.val (ε / 2)
  have hcover' : window 1 ⊆ ⋃ v : S, E v := by
    intro x hx
    have hm : f x ∈ ⋃ v ∈ S, Metric.ball v (ε / 2) := hcover ▸ mem_univ _
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hm
    exact mem_iUnion.mpr ⟨⟨v, hv⟩, hx, hxv⟩
  have hpos : ∃ v : S, 0 < ambientMeasure (E v) := by
    by_contra! h
    have hz : ambientMeasure (⋃ v : S, E v) = 0 :=
      measure_iUnion_null fun v => nonpos_iff_eq_zero.mp (h v)
    have hz' := measure_mono_null hcover' hz
    rw [window_mass zero_le_one, ENNReal.ofReal_one] at hz'
    exact one_ne_zero hz'
  obtain ⟨v, hv⟩ := hpos
  have hE : MeasurableSet (E v) :=
    (window_measurable 1).inter (hf measurableSet_ball)
  have hEfin : ambientMeasure (E v) ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono inter_subset_left)
      (by rw [window_mass zero_le_one]; exact ENNReal.ofReal_lt_top)).ne
  obtain ⟨J, hJE, hJ, hmass⟩ := hE.exists_lt_isCompact_of_ne_top hEfin hv
  have hJm := hJ.measurableSet
  have hJwin : J ⊆ window 1 := hJE.trans inter_subset_left
  have hJfin : ambientMeasure J ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono hJE) hEfin.lt_top).ne
  have hδ : 0 < ambientMeasure J / 2 := ENNReal.div_pos_iff.mpr ⟨hmass.ne', by simp⟩
  let : IsLocallyFiniteMeasure ambientMeasure := by
    unfold ambientMeasure
    infer_instance
  obtain ⟨O, hJO, hO, hsmall⟩ :=
    hJm.exists_isOpen_sdiff_lt hJfin hδ.ne'
  have htube : ∀ᶠ y : profiniteIntValueˣ × ℝ in 𝓝 (1, 1),
      MapsTo (unitDilation y.1 y.2) J O := by
    apply hJ.eventually_forall_of_forall_eventually
    intro x hx
    apply continuous_action.continuousAt.eventually
    exact hO.mem_nhds (by simpa [unitDilation] using hJO hx)
  have hnear : ∀ᶠ y : profiniteIntValueˣ × ℝ in 𝓝 (1, 1), (1 / 2 : ℝ) < y.2 :=
    continuous_snd.continuousAt (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) ∈ Ioi (1 / 2)))
  filter_upwards [htube, hnear] with y hy hy'
  let T := unitDilation y.1 y.2
  have hr : 0 < y.2 := by linarith
  have hT := (unit_qmp y.1 hr).measurable
  have hOdiff := hO.measurableSet.diff hJm
  have hpre : ambientMeasure (T ⁻¹' (O \ J)) < ambientMeasure J := by
    rw [← Measure.map_apply hT hOdiff, ambient_action_map y.1 hr, Measure.smul_apply,
      smul_eq_mul]
    have hbound : ENNReal.ofReal y.2⁻¹ ≤ 2 := by
      rw [← ENNReal.ofReal_ofNat]
      exact ENNReal.ofReal_le_ofReal (by rw [inv_le_iff_one_le_mul₀ hr]; linarith)
    calc
      _ ≤ 2 * ambientMeasure (O \ J) := mul_le_mul' hbound le_rfl
      _ < 2 * (ambientMeasure J / 2) :=
        by simpa only [mul_comm] using
          ENNReal.mul_lt_mul_left (a := 2) (by norm_num) (by norm_num) hsmall.2
      _ = ambientMeasure J := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  let I := J ∩ T ⁻¹' J
  have hI : MeasurableSet I := hJm.inter (hT hJm)
  have hIpos : 0 < ambientMeasure I := by
    by_contra! h
    have hsub : J ⊆ T ⁻¹' (O \ J) ∪ I := by
      intro x hx
      by_cases ht : T x ∈ J
      · exact Or.inr ⟨hx, ht⟩
      · exact Or.inl ⟨hy hx, ht⟩
    have hle := (measure_mono (μ := ambientMeasure) hsub).trans (measure_union_le (T ⁻¹' (O \ J)) I)
    rw [nonpos_iff_eq_zero.mp h, add_zero] at hle
    exact (hpre.not_ge hle)
  have hsub : I ⊆ window (bound y.2) := by
    intro x hx
    have hx₁ := (hJwin hx.1).2
    have hx₂ := (hJwin hx.2).2.2
    refine ⟨mem_univ _, hx₁.1, lt_min hx₁.2 ?_⟩
    apply (mul_lt_mul_iff_right₀ hr).mp
    rw [mul_inv_cancel₀ hr.ne']
    exact hx₂
  have hAE := ae_mono (Measure.restrict_mono hsub le_rfl) (hk y.1 y.2 hr)
  have hin : ∀ᵐ x ∂ambientMeasure.restrict I, x ∈ I := ae_restrict_mem hI
  have hn : ambientMeasure.restrict I ≠ 0 := by
    intro he
    have hm := congrArg (fun μ : Measure Space => μ univ) he
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.coe_zero, Pi.zero_apply] at hm
    exact hIpos.ne' hm
  have : NeBot (ae (ambientMeasure.restrict I)) := ae_neBot.2 hn
  obtain ⟨x, hx, he⟩ := (hin.and hAE).exists
  rw [← he, dist_zero_right, ← dist_eq_norm]
  exact (dist_triangle _ v.val _).trans_lt
    (by
      have h₁ := (hJE hx.2).2
      have h₂ := (hJE hx.1).2
      change dist (f (T x)) v.val < ε / 2 at h₁
      change dist (f x) v.val < ε / 2 at h₂
      rw [dist_comm v.val]
      linarith)

private theorem residue_units_surjective (m : ℕ) [NeZero m] :
    Function.Surjective (Units.map (residueValue m).toMonoidHom) := by
  classical
  intro v
  let n := (v : ZMod m).val
  have hcop : n.Coprime m := by
    apply (ZMod.isUnit_iff_coprime n m).mp
    rw [ZMod.natCast_zmod_val]
    exact v.isUnit
  let localUnit (p : Nat.Primes) : (OrdinaryV89.PrimeIntegers p)ˣ :=
    if hp : p.val ∣ m then
      ((PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
        ((Nat.Coprime.coprime_dvd_left hp hcop.symm)))) :
        IsUnit (n : OrdinaryV89.PrimeIntegers p)).unit
    else 1
  refine ⟨MulEquiv.piUnits.symm localUnit, Units.ext ?_⟩
  change residueValue m ((MulEquiv.piUnits.symm localUnit : profiniteIntValueˣ) :
    profiniteIntValue) = (v : ZMod m)
  rw [← ZMod.natCast_zmod_val (v : ZMod m), ← map_natCast (residueValue m)]
  apply (OrdinaryV89.ProfiniteInt.crt m).injective
  rw [show residueValue m = OrdinaryV89.ProfiniteInt.residue m from rfl]
  have hcrt (z : profiniteIntValue) :
      OrdinaryV89.ProfiniteInt.crt m (OrdinaryV89.ProfiniteInt.residue m z) =
        OrdinaryV89.ProfiniteInt.localResidues m z :=
    (OrdinaryV89.ProfiniteInt.crt m).apply_symm_apply _
  rw [hcrt, hcrt]
  funext j
  let p := OrdinaryV89.ProfiniteInt.primeIndex j
  change LocalUniformity.Compatible.residue p.val (m.factorization p.val) _ =
    LocalUniformity.Compatible.residue p.val (m.factorization p.val) (n : OrdinaryV89.PrimeIntegers p)
  congr 1
  have hp : p.val ∣ m := Nat.dvd_of_mem_primeFactors j.property
  change (localUnit p : OrdinaryV89.PrimeIntegers p) = (n : OrdinaryV89.PrimeIntegers p)
  dsimp only [localUnit]
  rw [dite_eq_left hp, IsUnit.unit_spec]

private theorem congruence_in_nhds {V : Set profiniteIntValueˣ} (hV : V ∈ 𝓝 1) :
    ∃ (m : ℕ) (hm : NeZero m),
      let := hm
      (Units.map (residueValue m).toMonoidHom).ker.carrier ⊆ V := by
  have hind : IsInducing ((↑) : profiniteIntValueˣ → profiniteIntValue) :=
    (Units.continuous_val.isClosedEmbedding Units.val_injective).isEmbedding.isInducing
  rw [hind.nhds_eq_comap, Filter.mem_comap] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  obtain ⟨m, hm⟩ := fiber_subset_of_mem_nhds hW
  let : NeZero m.val := ⟨m.property⟩
  refine ⟨m.val, inferInstance, fun u hu => hWV (hm ?_)⟩
  have he := congrArg Units.val (MonoidHom.mem_ker.mp hu)
  change residueValue m.val (u : profiniteIntValue) = 1 at he
  simpa using he

private abbrev Period := 2 * Real.pi

private theorem angular_multiple (y : AddCircle Period) (hy : y ≠ 0)
    (hsmall : ‖y‖ < Real.pi / 2) :
    ∃ n : ℕ, Real.pi / 2 ≤ ‖n • y‖ := by
  let : Fact (0 < Period) := ⟨by dsimp [Period]; positivity⟩
  let t : ℝ := (AddCircle.equivIoc Period (-Real.pi) y).val
  have ht : (t : AddCircle Period) = y := AddCircle.coe_equivIoc ..
  have htr := (AddCircle.equivIoc Period (-Real.pi) y).property
  have habs : |t| ≤ Real.pi := abs_le.mpr ⟨htr.1.le, by
    have h := htr.2
    change t ≤ -Real.pi + 2 * Real.pi at h
    linarith⟩
  have hne : Period ≠ 0 := by dsimp [Period]; positivity
  have hnorm (z : ℝ) (hz : |z| ≤ Real.pi) : ‖(z : AddCircle Period)‖ = |z| := by
    apply (AddCircle.norm_coe_eq_abs_iff _ hne).mpr
    rwa [abs_of_pos (show 0 < Period from Fact.out), show Period / 2 = Real.pi by
      dsimp [Period]; ring]
  have ht0 : 0 < |t| := abs_pos.mpr (by
    intro he
    apply hy
    rw [← ht, he, AddCircle.coe_zero])
  have hts : |t| < Real.pi / 2 := by rwa [← ht, hnorm t habs] at hsmall
  let n := ⌈(Real.pi / 2) / |t|⌉₊
  have h₁ : Real.pi / 2 ≤ (n : ℝ) * |t| :=
    (div_le_iff₀ ht0).mp (Nat.le_ceil _)
  have h₂ : (n : ℝ) * |t| < Real.pi := by
    calc
      _ < ((Real.pi / 2) / |t| + 1) * |t| :=
        mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity)) ht0
      _ = Real.pi / 2 + |t| := by rw [add_mul, div_mul_cancel₀ _ ht0.ne', one_mul]
      _ < Real.pi := by linarith
  refine ⟨n, ?_⟩
  have hnabs : |(n : ℝ) * t| = (n : ℝ) * |t| := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  rw [← ht, ← AddCircle.coe_nsmul, nsmul_eq_mul, hnorm _ (hnabs ▸ h₂.le), hnabs]
  exact h₁

private theorem trivial_small_multiples {a b : ℕ} (x : GStar a b)
    (hx : ∀ n : ℕ, ‖n • x‖ < min 1 (Real.pi / 2)) : x = 0 := by
  apply Prod.ext
  · funext i
    change x.1 i = 0
    by_contra h
    have hp : 0 < ‖x.1 i‖ := norm_pos_iff.mpr h
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ‖x.1 i‖)
    have h₁ := (div_lt_iff₀ hp).mp hn
    have h₂ := (norm_le_pi_norm (n • x).1 i).trans (norm_fst_le (n • x))
    change ‖n • x.1 i‖ ≤ ‖n • x‖ at h₂
    rw [nsmul_eq_mul, norm_mul, Real.norm_natCast] at h₂
    exact ((h₁.trans_le h₂).trans (hx n)).not_ge (min_le_left ..)
  · funext j
    change x.2 j = 0
    by_contra hj
    have hn (n : ℕ) : ‖n • x.2 j‖ < Real.pi / 2 :=
      ((norm_le_pi_norm (n • x).2 j).trans_lt
        ((norm_snd_le (n • x)).trans_lt (hx n))).trans_le (min_le_right ..)
    obtain ⟨n, hn'⟩ := angular_multiple _ hj (by simpa using hn 1)
    exact (hn n).not_ge hn'

private theorem continuous_unit_factors {a b : ℕ}
    (ψ : profiniteIntValueˣ →* Multiplicative (GStar a b)) (hψ : Continuous ψ) :
    FactorsThroughResidue ψ := by
  let δ := min 1 (Real.pi / 2)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  let V := (fun u => (ψ u).toAdd) ⁻¹' Metric.ball 0 δ
  have hV : V ∈ 𝓝 (1 : profiniteIntValueˣ) := by
    have ht : ContinuousAt (fun u => (ψ u).toAdd) 1 := hψ.continuousAt
    apply ht
    change Metric.ball 0 δ ∈ 𝓝 ((ψ 1).toAdd)
    rw [map_one, toAdd_one]
    exact Metric.ball_mem_nhds _ hδ
  obtain ⟨m, hm, hker⟩ := congruence_in_nhds hV
  let := hm
  let R := Units.map (residueValue m).toMonoidHom
  have hle : R.ker ≤ ψ.ker := by
    intro u hu
    apply MonoidHom.mem_ker.mpr
    change (ψ u).toAdd = 0
    apply trivial_small_multiples
    intro n
    have h := hker (R.ker.pow_mem hu n)
    change dist (ψ (u ^ n)).toAdd 0 < δ at h
    simpa only [dist_zero_right, map_pow, toAdd_pow] using h
  refine ⟨m, hm, R.liftOfSurjective (residue_units_surjective m) ⟨ψ, hle⟩, ?_⟩
  exact (R.liftOfRightInverse_comp _ _ ⟨ψ, hle⟩).symm

private theorem real_linear (f : ℝ →+ ℝ) (hf : Continuous f) (x : ℝ) :
    f x = f 1 * x := by
  have he := (f.toRealLinearMap hf).map_smul x (1 : ℝ)
  simpa only [AddMonoidHom.coe_toRealLinearMap, smul_eq_mul, mul_one, one_mul, mul_comm x] using he

private theorem angular_linear (f : ℝ →+ AddCircle Period) (hf : Continuous f) :
    ∃ t : ℝ, ∀ x : ℝ, f x = ((t * x : ℝ) : AddCircle Period) := by
  obtain ⟨F, ⟨hF0, hF⟩, huniq⟩ :=
    IsCoveringMap.existsUnique_continuousMap_lifts (AddCircle.isCoveringMap_coe Period)
      (⟨f, hf⟩ : C(ℝ, AddCircle Period)) 0 0 (by simp)
  have hF' (x : ℝ) : (F x : AddCircle Period) = f x := congrFun hF x
  have hadd (x y : ℝ) : F (x + y) = F x + F y := by
    let H : C(ℝ, ℝ) := ⟨fun z => F (z + y) - F y,
      (F.continuous.comp (continuous_id.add continuous_const)).sub continuous_const⟩
    have hHe : H = F := huniq H ⟨by simp [H], funext fun z => by
      change ((F (z + y) - F y : ℝ) : AddCircle Period) = f z
      rw [AddCircle.coe_sub, hF', hF', map_add, add_sub_cancel_right]⟩
    exact sub_eq_iff_eq_add.mp (congrFun (congrArg DFunLike.coe hHe) x)
  let L : ℝ →+ ℝ := ⟨⟨F, hF0⟩, hadd⟩
  refine ⟨L 1, fun x => ?_⟩
  rw [← hF' x, ← real_linear L F.continuous x]
  rfl

private theorem coordinate_linearity {a b : ℕ} (γ : ℝ →+ GStar a b)
    (hγ : Continuous γ) :
    ∃ (s : Fin a → ℝ) (t : Fin b → ℝ), ∀ x : ℝ,
      γ x = (fun i => s i * x, fun j => ((t j * x : ℝ) : AddCircle Period)) := by
  let F (i : Fin a) : ℝ →+ ℝ := ⟨⟨fun x => (γ x).1 i, by simp⟩, by simp⟩
  let H (j : Fin b) : ℝ →+ AddCircle Period := ⟨⟨fun x => (γ x).2 j, by simp⟩, by simp⟩
  have hF (i : Fin a) : Continuous (F i) := (continuous_apply i).comp hγ.fst
  have hH (j : Fin b) : Continuous (H j) := (continuous_apply j).comp hγ.snd
  choose t ht using fun j => angular_linear (H j) (hH j)
  exact ⟨fun i => F i 1, t, fun x => Prod.ext
    (funext fun i => real_linear (F i) (hF i) x) (funext fun j => ht j x)⟩

theorem characters : charactersStatement := by
  intro D _ _ K a b e A f hf hsol
  classical
  have hex (u : profiniteIntValueˣ) (r : ℝ) :
      ∃ k : GStar a b, 0 < r →
        ∀ᵐ x ∂law (bound r), f (unitDilation u r x) - f x = k := by
    by_cases hr : 0 < r
    · obtain ⟨k, hk⟩ := constant_increment e A f hf hsol u hr
      exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => (hr h).elim⟩
  choose k hk using hex
  have hm := increment_mul f k hk
  have h₀ : k 1 1 = 0 := by
    have h := hm 1 1 one_pos one_pos
    simp only [one_mul] at h
    exact (add_eq_left.mp h.symm)
  let γ : ℝ →+ GStar a b :=
    ⟨⟨fun x => k 1 (Real.exp x), by simpa using h₀⟩, fun x y => by
      change k 1 (Real.exp (x + y)) = k 1 (Real.exp x) + k 1 (Real.exp y)
      rw [Real.exp_add]
      simpa only [one_mul] using hm 1 1 (Real.exp_pos x) (Real.exp_pos y)⟩
  let ψ : profiniteIntValueˣ →* Multiplicative (GStar a b) :=
    ⟨⟨fun u => Multiplicative.ofAdd (k u 1), congrArg Multiplicative.ofAdd h₀⟩,
      fun u v => by
        change k (u * v) 1 = k u 1 + k v 1
        simpa only [one_mul] using hm u v one_pos one_pos⟩
  have hc := increment_tendsto f hf k hk
  have hγ : Continuous γ := by
    apply continuous_of_continuousAt_zero
    have ht : Tendsto (fun x : ℝ => ((1 : profiniteIntValueˣ), Real.exp x)) (𝓝 0) (𝓝 (1, 1)) := by
      have hcont : Continuous (fun x : ℝ => ((1 : profiniteIntValueˣ), Real.exp x)) :=
        continuous_const.prodMk Real.continuous_exp
      have hh := hcont.continuousAt (x := (0 : ℝ))
      change Tendsto _ _ (𝓝 ((1 : profiniteIntValueˣ), Real.exp 0)) at hh
      rwa [Real.exp_zero] at hh
    change Tendsto (fun x : ℝ => k 1 (Real.exp x)) (𝓝 0) (𝓝 (γ 0))
    rw [map_zero]
    exact hc.comp ht
  have hψ : Continuous ψ := by
    apply continuous_of_continuousAt_one
    have ht : Tendsto (fun u : profiniteIntValueˣ => (u, (1 : ℝ))) (𝓝 1) (𝓝 (1, 1)) :=
      (continuous_id.prodMk continuous_const).continuousAt
    change Tendsto (fun u : profiniteIntValueˣ => k u 1) (𝓝 1) (𝓝 (k 1 1))
    rw [h₀]
    exact hc.comp ht
  refine ⟨γ, ψ, hγ, hψ, continuous_unit_factors ψ hψ, ?_, ?_, coordinate_linearity γ hγ⟩
  · intro r hr
    change ∀ᵐ x ∂law (bound r), f (unitDilation 1 r x) - f x = k 1 (Real.exp (Real.log r))
    rw [Real.exp_log hr]
    exact hk 1 r hr
  · intro u
    change ∀ᵐ x ∂law 1, f (unitDilation u 1 x) - f x = k u 1
    simpa only [bound, inv_one, min_self] using hk u 1 one_pos

end

end ArithmeticShiftLaws.CocycleCharacters
