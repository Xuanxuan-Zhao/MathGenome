import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.HaarDisplacement
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueHaar
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Radial
import Mathlib.Probability.Kernel.CompProdEqIff

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.HaarDisplacement

open HaarDisplacementSpec ResidueSpec RadialSpec
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)
open OrdinaryV89.ProfiniteInt (continuous_residue)

private theorem measurable_translate (h : ℤ) : Measurable (translate h) :=
  measurable_id.add measurable_const

theorem displacementInvariant : DisplacementInvariant := by
  intro Ω _ μ T Z₁ Z₂ h₁ h₂
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  rw [hx₁, hx₂]
  exact add_sub_add_right_eq_sub _ _ _

theorem conditionalHaar : ConditionalHaar := by
  intro Ω V _ _ _ μ hμ T Z v hT hZ hv hstep hinv
  let κ := condDistrib Z v μ
  let f := fun x => (v x, Z x)
  have hf : AEMeasurable f μ := hv.prodMk hZ
  have hg : Measurable (Prod.map (id : V → V) (translate 1)) :=
    measurable_id.prodMap (measurable_translate 1)
  have hjoint : (μ.map f).map (Prod.map id (translate 1)) = μ.map f := by
    rw [hg.aemeasurable.map_map_of_aemeasurable hf]
    calc
      μ.map (Prod.map id (translate 1) ∘ f) = μ.map (f ∘ T) := by
        apply Measure.map_congr
        filter_upwards [hstep, hinv] with x hx₁ hx₂
        exact Prod.ext hx₂.symm hx₁.symm
      _ = μ.map f := by
        have hfT : AEMeasurable f (μ.map T) := hT.map_eq.symm ▸ hf
        rw [← hfT.map_map_of_aemeasurable hT.measurable.aemeasurable, hT.map_eq]
  have hk : μ.map v ⊗ₘ κ = μ.map f := compProd_map_condDistrib hv hZ
  have hκstep : μ.map v ⊗ₘ κ.map (translate 1) = μ.map v ⊗ₘ κ := by
    rw [Measure.compProd_map (measurable_translate 1), hk, hjoint]
  have hκinv := Kernel.ae_eq_of_compProd_eq hκstep
  have hHaar : κ =ᵐ[μ.map v] Kernel.const V residueHaar := by
    filter_upwards [hκinv] with b hb
    rw [Kernel.const_apply]
    refine ResidueHaar.translationOneUnique (κ b) inferInstance
      ⟨measurable_translate 1, ?_⟩
    rw [← Kernel.map_apply _ (measurable_translate 1), hb]
  exact (Measure.compProd_congr hHaar.symm).trans hk

theorem displacementConditionalHaar : DisplacementConditionalHaar := by
  intro Ω V _ _ _ μ hμ T Z₁ Z₂ v hT hZ₁ hZ₂ hv h₁ h₂ hi
  apply conditionalHaar μ T Z₁ _ hT hZ₁ ((hZ₂.sub hZ₁).prodMk hv) h₁
  filter_upwards [displacementInvariant μ T Z₁ Z₂ h₁ h₂, hi] with x hx hy
  exact Prod.ext hx hy

private theorem prime_residue_eq_of_coordinate_eq (p : Nat.Primes) {a b : ProfiniteInt}
    (h : a p = b p) : residue p.val a = residue p.val b := by
  have ha := OrdinaryV89.ProfiniteInt.residue_at_prime_power p 1 a
  have hb := OrdinaryV89.ProfiniteInt.residue_at_prime_power p 1 b
  rw [h] at ha
  have transport (q : ℕ) [NeZero q] (hq : q = p.val)
      (he : residue q a = residue q b) : residue p.val a = residue p.val b := by
    subst q
    exact he
  exact transport (p.val ^ 1) (pow_one _) (ha.trans hb.symm)

theorem primeDivisibility : PrimeDivisibility := by
  intro p a
  constructor
  · intro ha
    have hker : a ∈ (RingHom.ker (residue p.val) : Set ProfiniteInt) :=
      RingHom.mem_ker.mpr ha
    rw [ResidueCRT.residueKernel p.val] at hker
    obtain ⟨b, hb⟩ := hker
    exact ⟨b p, (congrFun hb p).symm⟩
  · rintro ⟨b, hb⟩
    let z : ProfiniteInt := fun q => if h : q = p then h.symm ▸ b else 0
    have hz : z p = b := by simp [z]
    calc
      residue p.val a = residue p.val ((p.val : ProfiniteInt) * z) :=
        prime_residue_eq_of_coordinate_eq p (by change a p = (p.val : OrdinaryV89.PrimeIntegers p) * z p; rw [hz, hb])
      _ = 0 := by rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

private theorem live_iff_mask_one (B : Set Nat.Primes) (z : ProfiniteInt) :
    z ∈ radialLiveSet B ↔ radialMask B z = 1 := by
  by_cases hz : z ∈ radialLiveSet B <;> simp [RadialSpec.radialMask, hz]

private def residueFiber (p : Nat.Primes) (r : ZMod p.val) : Set ProfiniteInt :=
  {z | residue p.val z = r}

private theorem measurable_residueFiber (p : Nat.Primes) (r : ZMod p.val) :
    MeasurableSet (residueFiber p r) :=
  (continuous_residue p.val).measurable (measurableSet_singleton r)

private theorem live_translate_iff (B : Set Nat.Primes) (t z : ProfiniteInt)
    (ht : ∀ p : B, residue p.val.val t = 0) :
    t + z ∈ radialLiveSet B ↔ z ∈ radialLiveSet B := by
  change (∀ p : B, residue p.val.val (t + z) ≠ 0) ↔ _
  simp only [map_add, ht, zero_add]
  rfl

private theorem live_fiber_mass (B : Set Nat.Primes) (p : Nat.Primes) (r s : ZMod p.val) :
    residueHaar (radialLiveSet (B \ {p}) ∩ residueFiber p r) =
      residueHaar (radialLiveSet (B \ {p}) ∩ residueFiber p s) := by
  classical
  let d : ProfiniteInt := ((s - r).val : ProfiniteInt)
  let t := Function.update (0 : ProfiniteInt) p (d p)
  have hp : residue p.val t = s - r := by
    rw [prime_residue_eq_of_coordinate_eq p (show t p = d p by simp [t])]
    rw [show d = ((s-r).val : ProfiniteInt) from rfl, map_natCast, ZMod.natCast_zmod_val]
  have ht (q : (B \ {p} : Set Nat.Primes)) : residue q.val.val t = 0 := by
    have hqp : q.val ≠ p := q.property.2
    rw [prime_residue_eq_of_coordinate_eq q.val (b := 0) (by simp [t, hqp]), map_zero]
  have m := ResidueHaar.translationInvariant t
  have hpre : (fun z => t + z) ⁻¹' (radialLiveSet (B \ {p}) ∩ residueFiber p s) =
      radialLiveSet (B \ {p}) ∩ residueFiber p r := by
    ext z
    change (t + z ∈ radialLiveSet _ ∧ residue p.val (t + z) = s) ↔
      (z ∈ radialLiveSet _ ∧ residue p.val z = r)
    rw [live_translate_iff _ t z ht, map_add, hp]
    exact and_congr_right fun _ =>
      ⟨fun h => add_left_cancel (h.trans (sub_add_cancel s r).symm),
        fun h => h ▸ sub_add_cancel s r⟩
  rw [← hpre, ← Measure.map_apply m.measurable
    ((ComplexShiftLimits.measurableRadialLiveSet _).inter (measurable_residueFiber p s)), m.map_eq]

private theorem live_fiber_positive (B : Set Nat.Primes) (hB : 0 < residueHaar (radialLiveSet B))
    (p : Nat.Primes) (r : ZMod p.val) :
    0 < residueHaar (radialLiveSet B ∩ residueFiber p r) ↔ (p ∉ B ∨ r ≠ 0) := by
  classical
  let F := fun s => radialLiveSet (B \ {p}) ∩ residueFiber p s
  have hcover : radialLiveSet (B \ {p}) = ⋃ s, F s := by
    ext z
    simp only [F, mem_iUnion, mem_inter_iff]
    exact ⟨fun hz => ⟨residue p.val z, hz, rfl⟩, fun ⟨_, hz, _⟩ => hz⟩
  have hmono : radialLiveSet B ⊆ radialLiveSet (B \ {p}) :=
    fun _ hz q => hz ⟨q.val, q.property.1⟩
  have hF : 0 < residueHaar (F r) := by
    by_contra! hr
    have hzero (s : ZMod p.val) : residueHaar (F s) = 0 :=
      (live_fiber_mass B p s r).trans (nonpos_iff_eq_zero.mp hr)
    have hpos := hB.trans_le (measure_mono (μ := residueHaar) hmono)
    rw [hcover, measure_iUnion_null hzero] at hpos
    exact (lt_irrefl _ hpos)
  constructor
  · intro h
    by_contra! hbad
    have hempty : radialLiveSet B ∩ residueFiber p r = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨hz, hzr⟩
      exact hz ⟨p, hbad.1⟩ (hzr.trans hbad.2)
    simp [hempty] at h
  · intro ha
    have heq : radialLiveSet B ∩ residueFiber p r = F r := by
      ext z
      constructor
      · rintro ⟨hz, hr⟩
        exact ⟨hmono hz, hr⟩
      · rintro ⟨hz, hr⟩
        refine ⟨fun q => ?_, hr⟩
        by_cases hqp : q.val = p
        · have hpB : p ∈ B := hqp ▸ q.property
          have hr0 : r ≠ 0 := ha.resolve_left (not_not_intro hpB)
          change residue q.val.val z ≠ 0
          rw [hqp]
          exact (show residue p.val z = r from hr).trans_ne hr0
        · exact hz ⟨q.val, q.property, hqp⟩
    exact heq ▸ hF

private theorem compare_live_masks (B₁ B₂ : Set Nat.Primes)
    (hb₁ : 0 < residueHaar (radialLiveSet B₁)) (hb₂ : 0 < residueHaar (radialLiveSet B₂))
    (a : ProfiniteInt)
    (h : ∀ᵐ z ∂residueHaar, radialMask B₁ z = radialMask B₂ (a + z)) :
    B₁ = B₂ ∧ ∀ p : B₁, residue p.val.val a = 0 := by
  have hmass (p : Nat.Primes) (r : ZMod p.val) :
      residueHaar (radialLiveSet B₁ ∩ residueFiber p r) =
        residueHaar (radialLiveSet B₂ ∩ residueFiber p (residue p.val a + r)) := by
    let S := radialLiveSet B₂ ∩ residueFiber p (residue p.val a + r)
    let m := ResidueHaar.translationInvariant a
    calc
      residueHaar (radialLiveSet B₁ ∩ residueFiber p r) =
          residueHaar ((fun z => a + z) ⁻¹' S) := by
        apply measure_congr
        filter_upwards [h] with z hz
        apply propext
        change (z ∈ radialLiveSet B₁ ∧ residue p.val z = r) ↔
          (a + z ∈ radialLiveSet B₂ ∧ residue p.val (a + z) = residue p.val a + r)
        rw [map_add, add_right_inj, live_iff_mask_one, live_iff_mask_one, hz]
      _ = (residueHaar.map (fun z => a + z)) S :=
        (Measure.map_apply m.measurable
          ((ComplexShiftLimits.measurableRadialLiveSet _).inter (measurable_residueFiber _ _))).symm
      _ = residueHaar S := congrArg (fun ν : Measure ProfiniteInt => ν S) m.map_eq
  have hall (p : Nat.Primes) (r : ZMod p.val) :
      (p ∉ B₁ ∨ r ≠ 0) ↔ (p ∉ B₂ ∨ residue p.val a + r ≠ 0) := by
    rw [← live_fiber_positive B₁ hb₁, ← live_fiber_positive B₂ hb₂, hmass]
  have hsets : B₁ = B₂ := by
    ext p
    constructor
    · intro hp
      by_contra hnot
      simpa [hp] using (hall p 0).mpr (Or.inl hnot)
    · intro hp
      by_contra hnot
      simpa [hp] using (hall p (-residue p.val a)).mp (Or.inl hnot)
  refine ⟨hsets, fun p => ?_⟩
  have hp₂ : p.val ∈ B₂ := hsets ▸ p.property
  by_contra hn
  have hz := (hall p.val 0).mpr (Or.inr (by simpa only [add_zero] using hn))
  simp [p.property] at hz

theorem maskAtOrigin : MaskAtOrigin := by
  intro Ω _ μ hμ T Z₁ Z₂ B₁ B₂ hT hZ₁ hZ₂ h₁ h₂ hb₁ hb₂ hm
  let a := fun x => Z₂ x - Z₁ x
  have ha : AEMeasurable a μ := hZ₂.sub hZ₁
  have hH := conditionalHaar μ T Z₁ a hT hZ₁ ha h₁
    (displacementInvariant μ T Z₁ Z₂ h₁ h₂)
  unfold Disintegrates at hH
  let good : ProfiniteInt × ProfiniteInt → Prop :=
    fun y => radialMask B₁ y.2 = radialMask B₂ (y.1 + y.2)
  have hg : MeasurableSet {y | good y} :=
    measurableSet_eq_fun ((ComplexShiftLimits.measurableRadialMask _).comp measurable_snd)
      ((ComplexShiftLimits.measurableRadialMask _).comp (measurable_fst.add measurable_snd))
  have hjoin : ∀ᵐ y ∂((μ.map a) ⊗ₘ Kernel.const ProfiniteInt residueHaar), good y := by
    rw [hH]
    apply (ae_map_iff (ha.prodMk hZ₁) hg).2
    filter_upwards [hm] with x hx
    simpa only [good, a, sub_add_cancel] using hx
  have hsections := Measure.ae_ae_of_ae_compProd hjoin
  have hcompare : ∀ᵐ d ∂μ.map a, B₁ = B₂ ∧ ∀ p : B₁, residue p.val.val d = 0 := by
    filter_upwards [hsections] with d hd
    exact compare_live_masks B₁ B₂ hb₁ hb₂ d hd
  have hresult := ae_of_ae_map ha hcompare
  exact ⟨(hresult.exists.choose_spec).1, hresult.mono fun _ hx => hx.2⟩

theorem maskAtAllSites : MaskAtAllSites := by
  intro Ω _ μ hμ T Z₁ Z₂ B₁ B₂ hT hZ₁ hZ₂ h₁ h₂ hb₁ hb₂
  constructor
  · intro h
    apply maskAtOrigin μ T Z₁ Z₂ B₁ B₂ hT hZ₁ hZ₂ h₁ h₂ hb₁ hb₂
    filter_upwards [h] with x hx
    simpa [ResidueSpec.translate, ResidueSpec.diagonal] using hx 0
  · rintro ⟨rfl, h⟩
    filter_upwards [h] with x hx i
    have ht : (Z₂ x - Z₁ x) + ResidueSpec.translate i (Z₁ x) =
        ResidueSpec.translate i (Z₂ x) := by
      unfold ResidueSpec.translate
      rw [← add_assoc, sub_add_cancel]
    have hl := live_translate_iff B₁ (Z₂ x - Z₁ x) (ResidueSpec.translate i (Z₁ x)) hx
    rw [ht] at hl
    by_cases hz : ResidueSpec.translate i (Z₁ x) ∈ radialLiveSet B₁
    · simp [RadialSpec.radialMask, hz, hl.mpr hz]
    · have hz₂ : ResidueSpec.translate i (Z₂ x) ∉ radialLiveSet B₁ := fun hy => hz (hl.mp hy)
      simp [RadialSpec.radialMask, hz, hz₂]

end ComplexShiftLimits.HaarDisplacement
