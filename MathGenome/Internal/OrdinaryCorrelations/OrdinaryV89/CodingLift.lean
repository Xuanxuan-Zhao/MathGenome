import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingLift
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMessage
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTransport
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingWeight
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace OrdinaryV89.CodingLift

open CodingModelSpec CodingObservableSpec CodingTestsSpec CodingTableSpec
open CodingBackgroundSpec (initialInformation internalPrimes longCutoff samplePhase)
open CodingLiftSpec (sampleLawStatement jointLawStatement dominationStatement coordinatesStatement
  lettersStatement indexBoundStatement segmentCoverageStatement coprimeStatement rowStatement
  backgroundStatement conditionalPhasesStatement)

noncomputable section

abbrev shortCutoff := @CodingLiftSpec.shortCutoff
abbrev segmentCount := @CodingLiftSpec.segmentCount
abbrev liftedSample := @CodingLiftSpec.liftedSample
abbrev liftedIndex := @CodingLiftSpec.liftedIndex
abbrev fixedIndexLaw := @CodingLiftSpec.fixedIndexLaw
abbrev jointLaw := @CodingLiftSpec.jointLaw
abbrev sourceInformation := @CodingLiftSpec.sourceInformation

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem shift_add (M : PrefixModel Ω) (i j : ℤ) (x : Ω) :
    shift M (i + j) x = shift M i (shift M j x) := by
  simp only [shift, zpow_add, Equiv.Perm.mul_apply]

private theorem shift_zero (M : PrefixModel Ω) (x : Ω) : shift M 0 x = x := by
  simp [shift]

private theorem shift_one (M : PrefixModel Ω) (x : Ω) : shift M 1 x = M.S x := by
  simp [shift]

private theorem shift_z_nat (M : PrefixModel Ω) (n : ℕ) (x : Ω) :
    M.z (shift M (n : ℤ) x) = M.z x + (n : ProfiniteInt) := by
  induction n with
  | zero => simp [shift_zero]
  | succ n ih =>
      rw [Nat.cast_succ, add_comm (n : ℤ) 1, shift_add, shift_one, M.shift_z, ih]
      push_cast
      ring

private theorem shift_z_neg (M : PrefixModel Ω) (n : ℕ) (x : Ω) :
    M.z (shift M (-(n : ℤ)) x) = M.z x - (n : ProfiniteInt) := by
  apply eq_sub_of_add_eq
  rw [← shift_z_nat, ← shift_add, add_neg_cancel, shift_zero]

private theorem dilate_shift_nat (M : PrefixModel Ω) (a : ℕ+) (n : ℕ) (x : Ω) :
    M.D a (shift M (n : ℤ) x) = shift M ((a.val : ℤ) * n) (M.D a x) := by
  have h (y : Ω) : M.D a (M.S y) = shift M (a.val : ℤ) (M.D a y) := by
    have h := congrFun (M.dilate_shift a) y
    simpa only [Function.comp_apply, shift, zpow_natCast, Equiv.Perm.coe_pow,
      MeasurableEquiv.coe_toEquiv] using h
  induction n with
  | zero => simp [shift_zero]
  | succ n ih =>
      rw [Nat.cast_succ, add_comm (n : ℤ) 1, shift_add, shift_one, h, ih, ← shift_add]
      congr 2
      ring

private theorem dilate_shift_neg (M : PrefixModel Ω) (a : ℕ+) (n : ℕ) (x : Ω) :
    M.D a (shift M (-(n : ℤ)) x) = shift M (-((a.val : ℤ) * n)) (M.D a x) := by
  apply (M.S.toEquiv ^ ((a.val : ℤ) * n) : Equiv.Perm Ω).injective
  change shift M ((a.val : ℤ) * n) (M.D a (shift M (-(n : ℤ)) x)) =
    shift M ((a.val : ℤ) * n) (shift M (-((a.val : ℤ) * n)) (M.D a x))
  rw [← dilate_shift_nat, ← shift_add, add_neg_cancel, shift_zero, ← shift_add,
    add_neg_cancel, shift_zero]

private theorem lifted_z (M : PrefixModel Ω) {κ : ℝ} {N : ℕ} (b : Table κ N)
    (a : ℕ+) (α j : ℕ) (x : Ω) :
    M.z (liftedSample M b a α j x) =
      (a.val : ProfiniteInt) *
        (M.z x - (j * starredLength (scale b) N : ℕ)) - (α : ProfiniteInt) := by
  simp only [CodingLiftSpec.liftedSample, shift_z_neg, M.dilate_z]

theorem coordinates : coordinatesStatement := by
  intro Ω _ M κ N b a α j n x
  dsimp only
  let : NeZero a.val := ⟨a.property.ne'⟩
  have hz : M.z (liftedSample M b a α.val j x) + (liftedIndex b a α.val j n : ProfiniteInt) =
      (a.val : ProfiniteInt) * (M.z x + (n : ProfiniteInt)) := by
    rw [lifted_z]
    unfold liftedIndex CodingLiftSpec.liftedIndex
    push_cast
    ring
  refine ⟨?_, ?_, hz, by rw [hz]; exact CodingWeight.quotient_mul a _⟩
  · apply Fin.ext
    change (-ProfiniteInt.residue a.val (M.z (liftedSample M b a α.val j x))).val = α.val
    rw [lifted_z, map_sub, map_mul, map_natCast, ZMod.natCast_self, zero_mul, zero_sub,
      neg_neg, map_natCast, ZMod.val_natCast_of_lt α.isLt]
  · unfold CodingLiftSpec.liftedSample
    rw [← shift_add, dilate_shift_neg, ← shift_add]
    rw [dilate_shift_nat M a n x]
    congr 1
    unfold CodingLiftSpec.liftedIndex
    push_cast
    ring

theorem letters : lettersStatement := by
  intro Ω _ M V κ N b a
  have h (n : ℕ) : ∀ᵐ x ∂M.M (shortCutoff b),
      V.V (M.D a (shift M (n : ℤ) x)) =
        V.χ a * V.V (shift M (n : ℤ) x) :=
    ((CodingObservable.shift_preserves M (n : ℤ)).1 _).quasiMeasurePreserving.ae
      ((CodingModel.prefix_absolutelyContinuous M.toPrefixData _).ae_le (V.dilate a))
  filter_upwards [ae_all_iff.mpr h] with x hx α j n
  change V.V (shift M (liftedIndex b a α.val j n : ℤ) (liftedSample M b a α.val j x)) = _
  rw [(coordinates M b a α j n x).2.1]
  exact hx n

theorem indexBound : indexBoundStatement := by
  intro κ N b a α j n
  have hsum : j.val * starredLength (scale b) N + n.val <
      (j.val + 1) * starredLength (scale b) N := by
    rw [Nat.add_mul, one_mul]
    exact Nat.add_lt_add_left n.isLt _
  have hseg : j.val * starredLength (scale b) N + n.val <
      segmentCount b a * starredLength (scale b) N :=
    hsum.trans_le (Nat.mul_le_mul_right _ j.isLt)
  calc
    liftedIndex b a α.val j.val n.val < a.val * (segmentCount b a * starredLength (scale b) N) := by
      unfold liftedIndex CodingLiftSpec.liftedIndex
      rw [add_comm]
      calc
        _ < a.val * (j.val * starredLength (scale b) N + n.val) + a.val :=
          Nat.add_lt_add_left α.isLt _
        _ = a.val * ((j.val * starredLength (scale b) N + n.val) + 1) := by simp only [Nat.mul_add, mul_one]
        _ ≤ _ := Nat.mul_le_mul_left _ hseg
    _ = segmentCount b a * (a.val * starredLength (scale b) N) := by ac_rfl
    _ ≤ _ := Nat.div_mul_le_self _ _

theorem segmentCoverage : segmentCoverageStatement := by
  intro Ω _ M κ length D hlength
  filter_upwards [hlength.eventually (eventually_ge_atTop 4)] with l hN b a ha
  let N := (length l).val
  let L := starredLength (scale b) N
  let c := a.val * L
  let m := N * scale b
  have hP : 0 < scale b := by unfold scale; positivity
  have hpow : a.val ^ 4 ≤ N := by
    have hb := ((D l).support_bounds a ha).2.2
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (a.val : ℝ)) hb 4
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (N : ℝ))] at h
    norm_num at h
    exact_mod_cast h
  have hsqrt : 2 * a.val ≤ N.sqrt := Nat.le_sqrt'.mpr (by
    by_cases h : a.val = 1
    · simpa [h] using hN
    · have ha₂ : 2 ≤ a.val := by have hp : 0 < a.val := a.property; omega
      have hsq : 2 * a.val ≤ a.val ^ 2 := by
        simpa [pow_two] using Nat.mul_le_mul_right a.val ha₂
      exact (pow_le_pow_left' hsq 2).trans (by rwa [← pow_mul] ))
  have hcpos : 0 < c := Nat.mul_pos a.property (Nat.mul_pos hP (Nat.sqrt_pos.mpr (length l).property))
  have hc : 2 * c ≤ m := by
    calc
      2 * c = (2 * a.val) * N.sqrt * scale b := by unfold c L starredLength; ac_rfl
      _ ≤ (N.sqrt * N.sqrt) * scale b := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsqrt)
      _ ≤ m := Nat.mul_le_mul_right _ (Nat.sqrt_le N)
  have hdiv : m / c * c + m % c = m := Nat.div_add_mod' _ _
  have hmod : m % c < c := Nat.mod_lt _ hcpos
  have hJ : 0 < m / c := Nat.div_pos (by omega) hcpos
  change 0 < m / c ∧ m ≤ 2 * (a.val * (m / c) * L)
  rw [show a.val * (m / c) * L = m / c * c by unfold c; ac_rfl]
  exact ⟨hJ, by omega⟩

theorem coprime : coprimeStatement := by
  intro Ω _ M κ hκ hκ₁ B hB E hE length D hD
  let K := ∑ d ∈ E, d
  have hs := hD.1.eventually (CodingFamilies.separation κ hκ hκ₁ B hB)
  filter_upwards [hs, hD.2.1 K] with l hsep hpr b a ha F d hd v hv
  by_contra h
  obtain ⟨p, hprime, hpa, hp⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  let q : Nat.Primes := ⟨p, hprime⟩
  have hq := (D l).uses_primes a ha q hpa
  rcases hprime.dvd_mul.mp hp with hpd | hpv
  · have hdK : d ≤ max 1 K := by
      cases F with
      | q => exact (Finset.mem_singleton.mp hd).le.trans (le_max_left _ _)
      | r =>
          exact (Finset.single_le_sum (f := fun n : ℕ => n) (fun _ _ => Nat.zero_le _)
            (show d ∈ E from hd)).trans (le_max_right _ _)
      | tst => exact (Finset.mem_singleton.mp hd).le.trans (le_max_left _ _)
    have hdpos : 0 < d := by
      cases F with
      | q => rw [Finset.mem_singleton.mp hd]; decide
      | r => exact hE.2 d hd
      | tst => rw [Finset.mem_singleton.mp hd]; decide
    have hle := (Nat.le_of_dvd hdpos hpd).trans hdK
    have hlt : K < p := hpr q hq
    have hp₂ := hprime.two_le
    omega
  · have heq : p = v.val := (Nat.prime_dvd_prime_iff_eq hprime v.property).mp hpv
    have hbig := (hsep b).2 (.inr (.inr F)) v hv
    have hn : (length l).val ≤ (2 * (length l).val)^3 :=
      (show (length l).val ≤ 2 * (length l).val by omega).trans (Nat.le_self_pow (by decide) _)
    have hsmall : p ≤ (length l).val := (D l).primes_le q hq
    omega

theorem row : rowStatement := by
  intro Ω _ M κ N b a s α j n x hcop
  let : NeZero s.val := ⟨s.property.ne'⟩
  rw [(coordinates M b a α j n x).2.2.1]
  simp only [ProfiniteInt.Divides, map_mul, map_natCast]
  rw [← ZMod.coe_unitOfCoprime a.val hcop, Units.mul_right_eq_zero]

theorem domination : dominationStatement := by
  intro Ω _ M κ N D b a ha
  let s := scaleCutoff a (shortCutoff b)
  let t := longCutoff b D.T
  obtain ⟨hlo, hhi, _⟩ := D.support_bounds a ha
  have hP : 0 < (scale b : ℝ) := by unfold scale; positivity
  have hst : s.val ≤ t.val := by
    change (a.val : ℝ) * ((scale b : ℝ) / 2) ≤ (scale b : ℝ) * D.T.val
    nlinarith [mul_le_mul_of_nonneg_right hhi hP.le]
  have hratio : t.val / s.val ≤ 2 := by
    apply (div_le_iff₀ s.property).mpr
    change (scale b : ℝ) * D.T.val ≤ 2 * ((a.val : ℝ) * ((scale b : ℝ) / 2))
    nlinarith [mul_le_mul_of_nonneg_left hlo hP.le]
  rw [CodingRaw.prefixDensity M.toPrefixData s t hst]
  have ht' : ENNReal.ofReal (t.val / s.val) ≤ (2 : ℝ≥0∞) := by
    simpa using ENNReal.ofReal_le_ofReal hratio
  intro A
  simp only [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul' ht' (Measure.restrict_le_self (s := M.cutoffEvent s) (μ := M.M t) A)

theorem conditionalPhases : conditionalPhasesStatement := by
  intro κ hκ hκ₁ B hB
  filter_upwards [CodingMessage.conditionalPhases κ hκ hκ₁ B hB] with N h b Ω mΩ M
  let t : Cutoff := ⟨1 / 2, by norm_num⟩
  have ht : longCutoff b t = shortCutoff b := Subtype.ext (by
    change (scale b : ℝ) * (1 / 2) = (scale b : ℝ) / 2
    ring)
  change CodingInvariantSpec.ConstantConditionalLaw (M.M (shortCutoff b))
    (initialInformation M b) _ _
  simpa only [ht] using h b M t

open private phase_mass from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
open private iterate_phase from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingTransport

theorem sampleLaw : sampleLawStatement := by
  intro Ω _ M κ N b a j
  let t := shortCutoff b
  let T := scaleCutoff a t
  let μ := M.M T
  let Q := M.toPrefixData
  let : NeZero a.val := ⟨a.property.ne'⟩
  let E (α : Fin a.val) := {x | CodingInvariantSpec.stepPhase Q a.val x = (α.val : ZMod a.val)}
  have hcast (α β : Fin a.val) (h : (α.val : ZMod a.val) = (β.val : ZMod a.val)) : α = β :=
    Fin.ext (by simpa only [ZMod.val_natCast_of_lt α.isLt, ZMod.val_natCast_of_lt β.isLt]
      using congrArg ZMod.val h)
  have hpair : Pairwise (fun α β => Disjoint (E α) (E β)) := by
    intro α β hne
    refine Set.disjoint_left.mpr fun x hx hxb => hne (hcast α β ?_)
    exact hx.symm.trans hxb
  have hunion : ⋃ α, E α = univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let r := CodingInvariantSpec.stepPhase Q a.val x
    exact ⟨⟨r.val, ZMod.val_lt r⟩, (ZMod.natCast_zmod_val r).symm⟩
  have hpre (α : Fin a.val) : shift M (α.val : ℤ) ⁻¹' Q.phase a = E α := by
    ext x
    change shift M (α.val : ℤ) x ∈ Q.phase a ↔ CodingInvariantSpec.stepPhase Q a.val x = _
    simpa only [shift, zpow_natCast, Equiv.Perm.coe_pow, MeasurableEquiv.coe_toEquiv]
      using iterate_phase Q a α.val x
  have hE (α : Fin a.val) : MeasurableSet (E α) := by
    rw [← hpre]
    exact (CodingObservable.shift_preserves M (α.val : ℤ)).1 T |>.measurable
      (CodingModel.measurable_phase Q a)
  have hmass (α : Fin a.val) : μ (E α) = (a.val : ℝ≥0∞)⁻¹ := by
    rw [← hpre, ((CodingObservable.shift_preserves M (α.val : ℤ)).1 T).measure_preimage
      (CodingModel.measurable_phase Q a).nullMeasurableSet]
    exact phase_mass Q a T
  have hmap (α : Fin a.val) :
      (M.M t).map (liftedSample M b a α.val j) = cond μ (E α) := by
    let u := shift M (-(j * starredLength (scale b) N : ℕ) : ℤ)
    let v := shift M (-(α.val : ℤ))
    let w := shift M (α.val : ℤ)
    have hu := (CodingObservable.shift_preserves M (-(j * starredLength (scale b) N : ℕ) : ℤ)).1 t
    have hv := ((CodingObservable.shift_preserves M (-(α.val : ℤ))).1 T).measurable
    have hw := (CodingTransport.phaseDescent M a t α.val α.isLt).1
    have hw' : MeasurePreserving w (cond μ (E α)) (cond μ (Q.phase a)) := by
      simpa only [w, shift, zpow_natCast, Equiv.Perm.coe_pow, MeasurableEquiv.coe_toEquiv] using hw
    have hcomp : v ∘ w = id := by
      funext x
      change shift M (-(α.val : ℤ)) (shift M (α.val : ℤ) x) = x
      rw [← shift_add, neg_add_cancel, shift_zero]
    change (M.M t).map ((v ∘ M.D a) ∘ u) = _
    rw [← Measure.map_map (hv.comp (M.measurable_D a)) hu.measurable, hu.map_eq,
      ← Measure.map_map hv (M.measurable_D a), M.dilation_law a t,
      ← hw'.map_eq, Measure.map_map hv hw'.measurable, hcomp, Measure.map_id]
  change ∑ α : Fin a.val, (a.val : ℝ≥0∞)⁻¹ • (M.M t).map (liftedSample M b a α.val j) = μ
  have hcoeff : (a.val : ℝ≥0∞)⁻¹ * ((a.val : ℝ≥0∞)⁻¹)⁻¹ = 1 := by
    rw [inv_inv]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast a.property.ne') (by simp)
  simp_rw [hmap, ProbabilityTheory.cond, hmass, smul_smul, hcoeff, one_smul]
  rw [← Measure.sum_fintype, ← Measure.restrict_iUnion hpair hE, hunion, Measure.restrict_univ]

theorem jointDistribution : jointLawStatement := by
  intro Ω _ M κ N b a
  let ν := M.M (scaleCutoff a (shortCutoff b))
  let : IsProbabilityMeasure ν := M.probability _
  let J := segmentCount b a
  have hunif : uniformOn (univ : Set (Fin J)) =
      Measure.sum (fun j : Fin J => (J : ℝ≥0∞)⁻¹ • Measure.dirac j) := by
    apply Measure.ext_of_singleton
    intro j
    rw [Measure.sum_apply _ (measurableSet_singleton _), tsum_fintype, Finset.sum_eq_single j]
    · simp [uniformOn_univ]
    · intro k _ hkj
      simp [hkj]
    · simp
  change ∑ j : Fin J, (J : ℝ≥0∞)⁻¹ •
    (Measure.dirac j).prod (fixedIndexLaw M b a j.val) = _
  have h (j : Fin J) : fixedIndexLaw M b a j.val = ν := sampleLaw M b a j.val
  simp only [h]
  change _ = (uniformOn (univ : Set (Fin J))).prod ν
  rw [hunif, Measure.prod_sum_left, Measure.sum_fintype]
  simp only [Measure.prod_smul_left]

theorem background : backgroundStatement := by
  intro Ω mΩ M κ N b a α j
  let Q := M.toPrefixData
  let L := @PrefixData.lowPrimeInformation Ω mΩ Q (N : ℝ)
  let U := @sourceInformation Ω mΩ κ N Q b
  let f := @liftedSample Ω mΩ κ N M b a α j
  let r : ℤ := -((j * starredLength (scale b) N : ℕ) : ℤ)
  let _ : MeasurableSpace Ω := mΩ
  have hL : L.comap (M.D a) ≤ L := by
    have h : @CodingTransportSpec.aeClosure Ω mΩ Q.reference (L.comap (M.D a)) = L :=
      (CodingTransport.dilationInformation M a N).2.1
    intro A hA
    rw [← h]
    exact ⟨A, hA, Filter.EventuallyEq.rfl⟩
  have hshift (i : ℤ) : L.comap (shift M i) = L :=
    (CodingTransport.shiftInformation Q i N).2
  have hlow : L.comap f ≤ U := by
    change L.comap ((shift M (-(α : ℤ)) ∘ M.D a) ∘ shift M r) ≤ U
    rw [← MeasurableSpace.comap_comp, ← MeasurableSpace.comap_comp, hshift]
    exact (MeasurableSpace.comap_mono hL).trans ((hshift r).le.trans le_sup_left)
  change (initialInformation Q b).comap f ≤ U
  unfold initialInformation
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup]
  refine sup_le hlow (iSup_le fun p => ?_)
  let s : ℕ+ := ⟨p.val.val, p.val.property.pos⟩
  let : NeZero s.val := ⟨s.property.ne'⟩
  let c : Fin s.val → Fin s.val := fun r =>
    ⟨((a.val : ZMod s.val) * ((r.val : ZMod s.val) + (j * starredLength (scale b) N : ℕ)) + (α : ZMod s.val)).val,
      ZMod.val_lt _⟩
  have hphase : samplePhase Q s ∘ f = c ∘ samplePhase Q s := by
    funext x
    apply Fin.ext
    change (-ProfiniteInt.residue s.val (M.z (f x))).val =
      ((a.val : ZMod s.val) *
        (((samplePhase Q s x).val : ZMod s.val) + (j * starredLength (scale b) N : ℕ)) +
        (α : ZMod s.val)).val
    rw [lifted_z, map_sub, map_mul, map_sub, map_natCast, map_natCast, map_natCast]
    change _ = ((a.val : ZMod s.val) *
        (((-ProfiniteInt.residue s.val (M.z x)).val : ZMod s.val) +
        (j * starredLength (scale b) N : ℕ)) + (α : ZMod s.val)).val
    rw [ZMod.natCast_zmod_val]
    congr 1
    ring
  change (MeasurableSpace.comap (samplePhase Q s) inferInstance).comap f ≤ U
  rw [MeasurableSpace.comap_comp, hphase]
  apply measurable_iff_comap_le.mp
  exact (measurable_of_countable c).comp (Measurable.of_comap_le
    (le_sup_of_le_right (le_iSup (fun p : ↥(internalPrimes b) =>
      MeasurableSpace.comap (samplePhase Q ⟨p.val.val, p.val.property.pos⟩) inferInstance) p)))

abbrev Auxiliary := @CodingLiftSpec.Auxiliary
abbrev auxiliaryLaw := @CodingLiftSpec.auxiliaryLaw

theorem auxiliaryProbability : CodingLiftSpec.auxiliaryProbabilityStatement := by
  intro κ N b π h
  constructor
  unfold CodingLiftSpec.auxiliaryLaw
  rw [← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [Fintype.sum_sigma]
  have hsum (a : ↥π.mass.support) :
      ∑ x : Fin a.val.val × Fin (segmentCount b a.val),
        ENNReal.ofReal (π.mass a.val) * (a.val.val : ℝ≥0∞)⁻¹ *
          (segmentCount b a.val : ℝ≥0∞)⁻¹ = ENNReal.ofReal (π.mass a.val) := by
    have ha : (a.val.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast a.val.property.ne'
    have hj : (segmentCount b a.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast (h a.val a.property).ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul]
    calc
      _ = ENNReal.ofReal (π.mass a.val) * ((a.val.val : ℝ≥0∞) * (a.val.val : ℝ≥0∞)⁻¹) *
          ((segmentCount b a.val : ℝ≥0∞) * (segmentCount b a.val : ℝ≥0∞)⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel ha (by simp), ENNReal.mul_inv_cancel hj (by simp),
                        mul_one, mul_one]
  simp_rw [hsum]
  rw [show (∑ a : ↥π.mass.support, ENNReal.ofReal (π.mass a.val)) =
    ∑ a ∈ π.mass.support, ENNReal.ofReal (π.mass a) from by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach π.mass.support (fun a => ENNReal.ofReal (π.mass a))]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => π.nonneg a), π.total, ENNReal.ofReal_one]

/-- Appending a finite independent draw preserves a constant conditional law. -/
private theorem conditionalLawWithTags {Ω I K : Type*} [mΩ : MeasurableSpace Ω]
    [Fintype I] [mI : MeasurableSpace I] [MeasurableSingletonClass I]
    [mK : MeasurableSpace K] (μ : Measure Ω) [IsFiniteMeasure μ]
    (m : MeasurableSpace Ω) (W : Ω → K) (ν : Measure K) (mass : I → ℝ≥0∞)
    (hW : @Measurable Ω K mΩ mK W)
    (h : @CodingInvariantSpec.ConstantConditionalLaw Ω mΩ K mK μ m W ν) :
    @CodingInvariantSpec.ConstantConditionalLaw (I × Ω) (mI.prod mΩ) K mK
      (@Measure.prod I Ω mI mΩ (∑ i : I, mass i • Measure.dirac i) μ)
      (MeasurableSpace.prod ⊤ m) (W ∘ (Prod.snd : I × Ω → Ω)) ν := by
  intro A hA
  let _ : MeasurableSpace Ω := mΩ
  let Aᵢ (i : I) := Prod.mk i ⁻¹' A
  have hAi (i : I) : MeasurableSet[m] (Aᵢ i) :=
    (@measurable_prodMk_left I Ω ⊤ m i) hA
  have hprod : (∑ i : I, mass i • Measure.dirac i).prod μ =
      Measure.sum (fun i : I => mass i • μ.map (Prod.mk i)) := by
    rw [← Measure.sum_fintype, Measure.prod_sum_left]
    simp_rw [Measure.prod_smul_left, Measure.dirac_prod]
  have hmap (i : I) : Measure.map (W ∘ (Prod.snd : I × Ω → Ω))
      ((μ.map (Prod.mk i)).restrict A) = μ (Aᵢ i) • ν := by
    rw [(measurableEmbedding_prodMk_left i).restrict_map,
      Measure.map_map (hW.comp measurable_snd) measurable_prodMk_left]
    exact h (Aᵢ i) (hAi i)
  rw [hprod, Measure.restrict_sum_of_countable, Measure.map_sum (hW.comp measurable_snd).aemeasurable]
  simp_rw [Measure.restrict_smul, Measure.map_smul _ (hW.comp measurable_snd).aemeasurable, hmap,
    smul_smul, Measure.sum_apply_of_countable, Measure.smul_apply, smul_eq_mul,
    (measurableEmbedding_prodMk_left _).map_apply]
  ext S hS
  simp only [Measure.sum_apply _ hS, Measure.smul_apply, smul_eq_mul, ENNReal.tsum_mul_right]
  rfl

theorem conditionalPhasesWithAuxiliary : CodingLiftSpec.conditionalPhasesWithAuxiliaryStatement := by
  intro κ hκ hκ₁ B hB
  filter_upwards [conditionalPhases κ hκ hκ₁ B hB] with N h b Ω mΩ M π
  let μ := M.M (shortCutoff b)
  let : IsProbabilityMeasure μ := M.probability _
  have hW : Measurable (CodingMessageSpec.testPhases M B b) := by
    apply Measurable.of_eval
    intro p
    let : NeZero p.val.val := ⟨p.val.property.ne_zero⟩
    exact (measurable_of_countable (fun r : ZMod p.val.val =>
      (⟨(-r).val, ZMod.val_lt _⟩ : Fin p.val.val))).comp
        ((ProfiniteInt.continuous_residue p.val.val).measurable.comp M.measurable_z)
  exact conditionalLawWithTags μ (sourceInformation M b) _ _
    (fun t : Auxiliary b π => ENNReal.ofReal (π.mass t.1.val) *
      (t.1.val.val : ℝ≥0∞)⁻¹ * (segmentCount b t.1.val : ℝ≥0∞)⁻¹) hW (h b M)

/-- With all auxiliary draws recorded, the lifted background is readable on the
product of the auxiliary space and the short background. -/
theorem backgroundWithAuxiliary {Ω : Type*} [mΩ : MeasurableSpace Ω] (M : PrefixModel Ω)
    {κ : ℝ} {N : ℕ} (b : Table κ N) (π : CodingWeightSpec.DivisorLaw) :
    @Measurable (Auxiliary b π × Ω) Ω
      (MeasurableSpace.prod ⊤ (sourceInformation M.toPrefixData b))
      (initialInformation M.toPrefixData b)
      (fun x => liftedSample M b x.1.1.val x.1.2.1.val x.1.2.2.val x.2) := by
  let τ := Auxiliary b π
  have : @MeasurableSingletonClass τ ⊤ := ⟨fun _ => trivial⟩
  apply measurable_from_prod_countable_right
  intro t
  apply Measurable.of_comap_le
  exact background M b t.1.val t.2.1.val t.2.2.val

end
end OrdinaryV89.CodingLift
