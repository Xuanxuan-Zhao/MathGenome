import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingLastWeight
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingFamilySampling
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSame
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPhase
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPropagation
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ProbabilityTheory BigOperators

namespace OrdinaryV89.CodingLastWeight

open CodingModelSpec CodingCodeSpec CodingObservableSpec CodingPropagationSpec
open CodingTableSpec CodingTestsSpec CodingBackgroundSpec CodingLastWeightSpec
open CodingPhaseSpec (ReadableWord finalFamily)
open CodingFamilySamplingSpec (rowScale RowStep supports deviation decodedDifference samplingWeight)
open CodingDescentSpec (background rowWord)
open CodingRowErrorSpec (rowWeightedError)
open CodingRowsSpec

open private blockWeight_congr real_version rowWord_bound shared_real measurePreserving_uncomplete from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSample
open private rowWord_aemeasurable integral_comp_eq from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowError
open private avg avg_congr avg_mono avg_const avg_add avg_sub avg_mul avg_comm
  integral_avg integrable_avg measurable_avg avg_abs measurable_weight integrable_bounded row_eq_avg interval_eq_avg weight_eq_avg
  Ud hit
  Ud_pos Ud_le measurable_Ud Ud_shift measurable_internal_hit final_eq lastLevel_ne
  aemeasurable_information from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPhase
open private extendCoords measurable_extendCoords from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBounds
open private weight_nonneg_bound weight_measurable from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSame

noncomputable section

set_option maxHeartbeats 700000
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false

universe u

private theorem integral_conditional_pair {Ω : Type u} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    {ν : @Measure (Ω × Ω) (mΩ.prod mΩ)} (hν : @ConditionalPair Ω mΩ μ G ν)
    (hfst : @MeasurePreserving (Ω × Ω) Ω (mΩ.prod mΩ) mΩ Prod.fst ν μ)
    (hsnd : @MeasurePreserving (Ω × Ω) Ω (mΩ.prod mΩ) mΩ Prod.snd ν μ)
    (g : Ω → ℝ) (hg : @AEMeasurable Ω ℝ _ mΩ g μ) {R : ℝ}
    (hg₀ : ∀ x, 0 ≤ g x) (hgR : ∀ x, g x ≤ R) (hR : 0 ≤ R) :
    ∃ H : Ω → ℝ, Measurable[G] H ∧ (∀ x, 0 ≤ H x) ∧ (∀ x, H x ≤ R) ∧
      ∀ (f : Ω → ℝ), @AEMeasurable Ω ℝ _ mΩ f μ → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
        (∫ x, f x.1 * g x.2 ∂ν) = ∫ x, f x * H x ∂μ := by
  classical
  obtain ⟨m, hm, _, hInfo, k, hk, hdiag, hpair⟩ := hν
  letI : MeasurableSpace Ω := mΩ
  let clamp (v : ℝ) := max 0 (min R v)
  have clamp_eq {v : ℝ} (hv₀ : 0 ≤ v) (hvR : v ≤ R) : clamp v = v := by
    simp [clamp, min_eq_right hvR, max_eq_right hv₀]
  let g₀ := fun x => clamp (hg.mk g x)
  have mg₀ : Measurable g₀ := measurable_const.max (measurable_const.min hg.measurable_mk)
  have g₀_pos (x : Ω) : 0 ≤ g₀ x := le_max_left _ _
  have g₀_le (x : Ω) : g₀ x ≤ R := max_le hR (min_le_left _ _)
  have eg : g =ᵐ[μ] g₀ := by
    filter_upwards [hg.ae_eq_mk] with x hx
    simp only [g₀, ← hx, clamp_eq (hg₀ x) (hgR x)]
  let H₀ := fun x => ∫ y, g₀ y ∂k x
  have mH₀ : Measurable[m] H₀ := (mg₀.stronglyMeasurable.integral_kernel (κ := k)).measurable
  have H₀_pos x : 0 ≤ H₀ x := integral_nonneg g₀_pos
  have H₀_le x : H₀ x ≤ R := by
    have hgi : Integrable g₀ (k x) :=
      integrable_bounded mg₀.aemeasurable (fun y => by rw [abs_of_nonneg (g₀_pos y)]; apply g₀_le)
    simpa [H₀] using integral_mono hgi (integrable_const R) g₀_le
  obtain ⟨H', mH', eH⟩ := real_version μ G H₀ (fun _ hs => hInfo _ (mH₀ hs))
  let H := fun x => clamp (H' x)
  have eHH : H₀ =ᵐ[μ] H := by
    filter_upwards [eH] with x hx
    simp only [H, ← hx, clamp_eq (H₀_pos x) (H₀_le x)]
  refine ⟨H, measurable_const.max (measurable_const.min mH'), fun _ => le_max_left _ _,
    fun _ => max_le hR (min_le_left _ _), ?_⟩
  intro f mf ⟨C, hC⟩
  let C' := max 0 C
  have hC' : 0 ≤ C' := le_max_left _ _
  have hC'C : C ≤ C' := le_max_right _ _
  let f₀ := fun x => max (-C') (min C' (mf.mk f x))
  have mf₀ : Measurable f₀ := measurable_const.max (measurable_const.min mf.measurable_mk)
  have f₀_bound (x : Ω) : |f₀ x| ≤ C' :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have ef : f =ᵐ[μ] f₀ := by
    filter_upwards [mf.ae_eq_mk] with x hx
    obtain ⟨hl, hu⟩ := abs_le.mp ((hC x).trans hC'C)
    simp only [f₀, ← hx, min_eq_right hu, max_eq_right hl]
  have hleft : (fun x : Ω × Ω => f x.1 * g x.2) =ᵐ[ν] fun x => f₀ x.1 * g₀ x.2 :=
    (hfst.quasiMeasurePreserving.ae_eq_comp ef).mul (hsnd.quasiMeasurePreserving.ae_eq_comp eg)
  have hright : (fun x => f x * H x) =ᵐ[μ] fun x => f₀ x * H₀ x := ef.mul eHH.symm
  rw [integral_congr_ae hleft, integral_congr_ae hright]
  let ρ := μ.trim hm
  let F : Ω × Ω → ℝ := fun x => f₀ x.1 * g₀ x.2
  let J : Ω × Ω → ℝ := fun x => H₀ x.1 * f₀ x.2
  have mF : Measurable F := (mf₀.comp measurable_fst).mul (mg₀.comp measurable_snd)
  have mJ : Measurable[m.prod mΩ] J :=
    (mH₀.comp (@measurable_fst Ω Ω m mΩ)).mul (mf₀.comp (@measurable_snd Ω Ω m mΩ))
  have md : @Measurable Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag :=
    (measurable_id.mono le_rfl hm).prodMk measurable_id
  have iF : @Integrable ℝ _ _ (Ω × (Ω × Ω)) (m.prod (mΩ.prod mΩ))
      (F ∘ Prod.snd) (ρ ⊗ₘ (k ×ₖ k)) := by
    apply @integrable_bounded _ (m.prod (mΩ.prod mΩ)) _ _ _ (mF.comp (@measurable_snd Ω (Ω × Ω) m _)).aemeasurable
    intro x
    rw [Function.comp_apply, show F x.2 = f₀ x.2.1 * g₀ x.2.2 from rfl,
      abs_mul, abs_of_nonneg (g₀_pos x.2.2)]
    exact mul_le_mul (f₀_bound _) (g₀_le _) (g₀_pos _) hC'
  have iJ : @Integrable ℝ _ _ (Ω × Ω) (m.prod mΩ) J (ρ ⊗ₘ k) := by
    apply @integrable_bounded _ (m.prod mΩ) _ _ _ mJ.aemeasurable
    intro x
    rw [show J x = H₀ x.1 * f₀ x.2 from rfl, abs_mul, abs_of_nonneg (H₀_pos _)]
    exact mul_le_mul (H₀_le _) (f₀_bound _) (abs_nonneg _) hR
  calc
    (∫ x, f₀ x.1 * g₀ x.2 ∂ν) =
        @integral _ ℝ _ _ (m.prod (mΩ.prod mΩ)) (ρ ⊗ₘ (k ×ₖ k)) (F ∘ Prod.snd) := by
      rw [← hpair]
      exact integral_map (@measurable_snd Ω (Ω × Ω) m _).aemeasurable mF.aestronglyMeasurable
    _ = @integral Ω ℝ _ _ m ρ (fun b => ∫ x, F x ∂(k ×ₖ k) b) := Measure.integral_compProd iF
    _ = @integral Ω ℝ _ _ m ρ (fun b => ∫ x, J (b, x) ∂k b) := by
      apply integral_congr_ae
      filter_upwards with b
      rw [Kernel.prod_apply, integral_prod_mul]
      change _ = ∫ x, H₀ b * f₀ x ∂k b
      rw [integral_const_mul]
      exact mul_comm _ _
    _ = @integral _ ℝ _ _ (m.prod mΩ) (ρ ⊗ₘ k) J := (Measure.integral_compProd iJ).symm
    _ = ∫ x, f₀ x * H₀ x ∂μ := by
      rw [hdiag]
      have mj : @AEStronglyMeasurable (Ω × Ω) ℝ _ (m.prod mΩ) (m.prod mΩ) J
          (@Measure.map Ω (Ω × Ω) mΩ (m.prod mΩ) Function.diag μ) :=
        mJ.stronglyMeasurable.aestronglyMeasurable
      refine (@integral_map Ω ℝ _ _ mΩ μ (Ω × Ω) (m.prod mΩ) Function.diag
        ⟨Function.diag, md, EventuallyEq.rfl⟩ J mj).trans ?_
      apply integral_congr_ae
      filter_upwards with x
      exact mul_comm _ _

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}
  {N : ℕ+} {κ : ℝ} {a : Table κ N.val}

private def primeStep (p : Nat.Primes) : ℕ+ := ⟨p.val, p.property.pos⟩

private def position (a : Table κ N.val) (i : Fin (N.val * scale a)) (y : Ω) : ProfiniteInt :=
  P.z y + (i.val : ProfiniteInt)

private theorem weight_readable (L : Block P N) (O : Observable P) (hk : 0 < κ)
    (a : Table κ N.val) (i : Fin (N.val * scale a)) :
    Measurable[information O a hk] (fun y => blockWeight L (position (P := P) a i y)) := by
  let r (y : Ω) (q : L.primes) := position (P := P) a i y q.val
  have hr : Measurable[information O a hk] r := by
    refine @Measurable.of_eval Ω L.primes _ (information O a hk) _ r ?_
    intro q
    let j : {q : Nat.Primes // (q.val : ℝ) ≤ N.val} :=
      ⟨q.val, by exact_mod_cast L.primes_le q.val q.property⟩
    have hcoord : Measurable[information O a hk] (fun y => P.z y q.val) :=
      Measurable.of_comap_le ((le_iSup (fun j : {q : Nat.Primes // (q.val : ℝ) ≤ N.val} =>
        MeasurableSpace.comap (fun y => P.z y j.val) inferInstance) j).trans
        (le_sup_right.trans (le_sup_left.trans le_sup_left)))
    exact hcoord.add measurable_const
  have hm := ((CodingWeight.measurable_weight L.law L.w₀).comp
    (measurable_extendCoords L.primes)).comp hr
  convert hm using 1
  funext y
  exact blockWeight_congr L (fun q hq => by simp [extendCoords, hq, r])

private theorem weight_of_nonempty {F : Finset Nat.Primes} (hF : F.Nonempty) :
    CodingAveragedWeightsSpec.weight F = primeWeight ℝ F hF := by
  funext z
  simp [CodingAveragedWeightsSpec.weight, primeWeight, div_eq_inv_mul]

private def rowLetterError (a : Table κ N.val) (L : Block P N) (O : Observable P)
    (p : Nat.Primes) (i : Fin (N.val * scale a)) (y : Ω) : ℝ :=
  |word O _ y i - rowWord L O (rowScale a) (primeStep p) y i|

private theorem letterError_bounds (L : Block P N) (O : Observable P) (p : Nat.Primes)
    (i : Fin (N.val * scale a)) (y : Ω) :
    0 ≤ rowLetterError a L O p i y ∧ rowLetterError a L O p i y ≤ 2 := by
  refine ⟨abs_nonneg _, (abs_sub _ _).trans ?_⟩
  have hv := (CodingObservable.word_properties O (N.val * scale a)).2.2 y i
  have hd := rowWord_bound L O (rowScale a) (primeStep p) y i
  linarith

private theorem letterError_aemeasurable (L : Block P N) (O : Observable P) (p : Nat.Primes)
    (hp : scale a ≤ p.val) (i : Fin (N.val * scale a)) :
    AEMeasurable (rowLetterError a L O p i) (longMeasure (P := P) a L.T) := by
  have hw := ((measurable_pi_apply i).comp_aemeasurable
    (CodingObservable.word_properties O _).1.aemeasurable).mono_ac
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData (longCutoff a L.T))
  exact continuous_abs.measurable.comp_aemeasurable
    (hw.sub (rowWord_aemeasurable L O (rowScale a) (primeStep p) hp i))

private def rowFactor (a : Table κ N.val) (L : Block P N)
    (p : Nat.Primes) (i : Fin (N.val * scale a)) (y : Ω) : ℝ :=
  Ud p.val (position (P := P) a i y) * blockWeight L (position (P := P) a i y)

private theorem rowFactor_readable (L : Block P N) (O : Observable P) (hk : 0 < κ)
    (p : Nat.Primes) (hp : p ∈ internalPrimes a) (i : Fin (N.val * scale a)) :
    Measurable[information O a hk] (rowFactor a L p i) :=
  ((measurable_internal_hit P.toPrefixData a ⟨p, hp⟩ i.val).mono le_sup_left le_rfl).mul
    (weight_readable L O hk a i)

private theorem rowFactor_borel (L : Block P N) (p : Nat.Primes) (i : Fin (N.val * scale a)) :
    Measurable (rowFactor a L p i) := by
  have hz : Measurable (position (P := P) a i) := P.toPrefixData.measurable_z.add_const _
  exact ((measurable_Ud p.val).comp hz).mul ((CodingWeight.measurable_weight L.law L.w₀).comp hz)

private theorem rowFactor_bounds (L : Block P N) (p : Nat.Primes)
    (i : Fin (N.val * scale a)) (y : Ω) :
    0 ≤ rowFactor a L p i y ∧ rowFactor a L p i y ≤ p.val * L.M := by
  have hU := CodingCode.weight_nonneg L (position (P := P) a i y)
  exact ⟨mul_nonneg (Ud_pos _ _) hU,
    mul_le_mul (Ud_le _ _) (L.weight_le _) hU (Nat.cast_nonneg _)⟩

private theorem integral_mul_bounded {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f g : X → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {C D : ℝ} (hC : 0 ≤ C) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    Integrable (fun x => f x * g x) μ :=
  integrable_bounded (hf.mul hg) (fun x => by
    rw [abs_mul]
    exact mul_le_mul (bf x) (bg x) (abs_nonneg _) hC)

private theorem position_measurable (a : Table κ N.val) (i : Fin (N.val * scale a)) :
    Measurable (position (P := P) a i) := P.toPrefixData.measurable_z.add_const _

private theorem mixed_error {hk : 0 < κ} (hk' : κ < 1) (L : Block P N) (O : Observable P)
    {ν : Measure (Ω × Ω)} (hν : TableCoupling O a hk L.T ν)
    (hfst : MeasurePreserving Prod.fst ν (longMeasure (P := P) a L.T))
    (hsnd : MeasurePreserving Prod.snd ν (longMeasure (P := P) a L.T))
    (hshare : ∀ S : Set Ω, MeasurableSet[information O a hk] S →
      (Prod.fst ⁻¹' S) =ᵐ[ν] (Prod.snd ⁻¹' S))
    (B : ℕ) (A : TestFamily) (hA : (CodingPhaseSpec.FamilyAt B a A).Nonempty)
    (hD : (D a (lastLevel hk)).Nonempty)
    (hstep : ∀ p : D a (lastLevel hk), scale a ≤ p.val.val)
    (ε : ℝ)
    (hphase : ∀ F : CodingPhaseSpec.Word a Ω, ReadableWord O a hk F →
      (∀ y i, |F y i| ≤ 2 * blockWeight L (position (P := P) a i y) *
        primeWeight ℝ (finalFamily a) ((final_eq hk hk' a) ▸ hD) (position (P := P) a i y)) →
      (∫ y, avg (fun i =>
        (primeWeight ℝ (CodingPhaseSpec.FamilyAt B a A) hA (position (P := P) a i y) - 1) *
          F y i) ∂longMeasure (P := P) a L.T) ≤ ε) :
    let F := D a (lastLevel hk)
    let W := primeWeight ℝ (CodingPhaseSpec.FamilyAt B a A) hA
    avg (fun p : F => ∫ x, avg (fun i =>
        rowFactor a L p.val i x.1 * W (position (P := P) a i x.1) *
          rowLetterError a L O p.val i x.2) ∂ν)
      ≤ avg (fun p : F => ∫ y, rowWeightedError L (rowScale a) (primeStep p.val)
        O (fun _ => 1) y ∂longMeasure (P := P) a L.T) + ε := by
  classical
  let F := D a (lastLevel hk)
  let W := primeWeight ℝ (CodingPhaseSpec.FamilyAt B a A) hA
  let μ := longMeasure (P := P) a L.T
  let I := Fin (N.val * scale a)
  letI : NeZero (N.val * scale a) := ⟨Nat.mul_ne_zero N.property.ne' (rowScale a).property.ne'⟩
  letI : IsProbabilityMeasure μ := P.probability _
  letI : IsProbabilityMeasure ν := by
    haveI : IsProbabilityMeasure (ν.map Prod.fst) := hfst.map_eq.symm ▸ inferInstanceAs (IsProbabilityMeasure μ)
    exact Measure.isProbabilityMeasure_of_map hfst.measurable.aemeasurable
  have hInt (p : F) : p.val ∈ internalPrimes a :=
    Finset.mem_biUnion.mpr ⟨lastLevel hk, Finset.mem_univ _, Finset.mem_union_right _ p.property⟩
  have he (p : F) (i : I) := integral_conditional_pair hν hfst hsnd
    (rowLetterError a L O p.val i) (letterError_aemeasurable L O p.val (hstep p) i)
    (fun y => (letterError_bounds L O p.val i y).1)
    (fun y => (letterError_bounds L O p.val i y).2) (by norm_num)
  choose H hHm hH₀ hH₂ hH using he
  let G (y : Ω) (i : I) := avg (fun p : F => rowFactor a L p.val i y * H p i y)
  have hGm : ReadableWord O a hk G := by
    intro i
    have hr (p : F) := rowFactor_readable L O hk p.val (hInt p) i
    letI : MeasurableSpace Ω := information O a hk
    exact measurable_avg _ (fun p => (hr p).mul (hHm p i))
  have hFinal : D a (lastLevel hk) = finalFamily a := final_eq hk hk' a
  have hG y i : |G y i| ≤ 2 * blockWeight L (position (P := P) a i y) *
      primeWeight ℝ (finalFamily a) ((final_eq hk hk' a) ▸ hD) (position (P := P) a i y) := by
    rw [← weight_of_nonempty ((final_eq hk hk' a) ▸ hD), ← hFinal,
      weight_of_nonempty hD, weight_eq_avg, ← avg_mul]
    refine (avg_abs _).trans (avg_mono fun p => ?_)
    have hr := (rowFactor_bounds L p.val i y).1
    rw [abs_mul, abs_of_nonneg hr, abs_of_nonneg (hH₀ p i y)]
    calc
      _ ≤ rowFactor a L p.val i y * 2 := mul_le_mul_of_nonneg_left (hH₂ p i y) hr
      _ = _ := by unfold rowFactor; ring
  -- The same factorization applies to the test weight and to the constant weight.
  have hfactor (w : ProfiniteInt → ℝ) (mw : Measurable w) (bw : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |w z| ≤ C) :
      avg (fun p : F => ∫ x, avg (fun i =>
        rowFactor a L p.val i x.1 * w (position (P := P) a i x.1) *
          rowLetterError a L O p.val i x.2) ∂ν) =
        ∫ y, avg (fun i => w (position (P := P) a i y) * G y i) ∂μ := by
    obtain ⟨C, hC, bW⟩ := bw
    let f (p : F) (i : I) (y : Ω) := rowFactor a L p.val i y * w (position (P := P) a i y)
    have mf p i : Measurable (f p i) := (rowFactor_borel L p.val i).mul (mw.comp (position_measurable a i))
    have bf p i y : |f p i y| ≤ (p.val.val * L.M) * C := by
      rw [show f p i y = _ from rfl, abs_mul, abs_of_nonneg (rowFactor_bounds L p.val i y).1]
      exact mul_le_mul (rowFactor_bounds L p.val i y).2 (bW _) (abs_nonneg _) (by positivity [L.M_ge_one])
    have i₁ p i : Integrable (fun x : Ω × Ω => f p i x.1 * rowLetterError a L O p.val i x.2) ν :=
      integral_mul_bounded ((mf p i).comp measurable_fst).aemeasurable
        ((letterError_aemeasurable L O p.val (hstep p) i).comp_quasiMeasurePreserving
          hsnd.quasiMeasurePreserving) (by positivity [L.M_ge_one]) (fun x => bf p i x.1)
        (fun x => by rw [abs_of_nonneg (letterError_bounds L O p.val i x.2).1]
                     exact (letterError_bounds L O p.val i x.2).2)
    have i₂ p i : Integrable (fun y => f p i y * H p i y) μ :=
      integral_mul_bounded (mf p i).aemeasurable
        (aemeasurable_information O a hk _ (hHm p i))
        (by positivity [L.M_ge_one]) (bf p i)
        (fun x => by rw [abs_of_nonneg (hH₀ p i x)]; exact hH₂ p i x)
    calc
      _ = avg (fun p : F => avg (fun i => ∫ x, f p i x.1 * rowLetterError a L O p.val i x.2 ∂ν)) :=
        avg_congr fun p => integral_avg _ (i₁ p)
      _ = avg (fun p : F => avg (fun i => ∫ y, f p i y * H p i y ∂μ)) :=
        avg_congr fun p => avg_congr fun i => hH p i _ (mf p i).aemeasurable ⟨_, bf p i⟩
      _ = ∫ y, avg (fun p : F => avg (fun i => f p i y * H p i y)) ∂μ := by
        rw [integral_avg _ (fun p => integrable_avg _ (i₂ p))]
        exact avg_congr fun p => (integral_avg _ (i₂ p)).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only
        rw [avg_comm]
        apply avg_congr
        intro i
        change _ = w (position (P := P) a i y) * avg (fun p : F => rowFactor a L p.val i y * H p i y)
        rw [← avg_mul]
        exact avg_congr fun p => by unfold f; ring)
  have hWm : Measurable W := measurable_weight _ hA
  let C := ((CodingPhaseSpec.FamilyAt B a A).card : ℝ)⁻¹ *
    ∑ q ∈ CodingPhaseSpec.FamilyAt B a A, ((q : Nat.Primes).val : ℝ)
  have hC := weight_nonneg_bound (CodingPhaseSpec.FamilyAt B a A)
  have bW : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |W z| ≤ C := by
    refine ⟨C, (hC 0).1.trans (hC 0).2, fun z => ?_⟩
    unfold W
    rw [← weight_of_nonempty hA, abs_of_nonneg (hC z).1]
    exact (hC z).2
  have hOne := hfactor (fun _ => 1) measurable_const ⟨1, by norm_num, by simp⟩
  have hunweighted : (∫ y, avg (G y) ∂μ) =
      avg (fun p : F => ∫ y, rowWeightedError L (rowScale a) (primeStep p.val)
        O (fun _ => 1) y ∂μ) := by
    simp only [one_mul] at hOne
    rw [← hOne]
    apply avg_congr
    intro p
    have hr : ∀ᵐ x ∂ν, ∀ i : I, rowFactor a L p.val i x.1 = rowFactor a L p.val i x.2 :=
      ae_all_iff.mpr fun i =>
        shared_real ν (information O a hk) Prod.fst Prod.snd hshare _
          (rowFactor_readable L O hk p.val (hInt p) i)
    let g (y : Ω) := avg (fun i : I => rowFactor a L p.val i y * rowLetterError a L O p.val i y)
    have hg : Integrable g μ := integrable_avg _ (fun i =>
      integral_mul_bounded (C := (p.val.val : ℝ) * L.M) (rowFactor_borel L p.val i).aemeasurable
        (letterError_aemeasurable L O p.val (hstep p) i)
        (by positivity [L.M_ge_one])
        (fun y => by rw [abs_of_nonneg (rowFactor_bounds L p.val i y).1]
                     exact (rowFactor_bounds L p.val i y).2)
        (fun y => by rw [abs_of_nonneg (letterError_bounds L O p.val i y).1]
                     exact (letterError_bounds L O p.val i y).2))
    calc
      _ = ∫ x, g x.2 ∂ν := integral_congr_ae (by
        filter_upwards [hr] with x hx
        exact avg_congr fun i => by rw [mul_one, hx i])
      _ = ∫ y, g y ∂μ := integral_comp_eq hsnd hg
      _ = _ := integral_congr_ae (Eventually.of_forall fun y => by
        unfold rowWeightedError
        rw [row_eq_avg]
        exact avg_congr fun i => by unfold rowFactor rowLetterError position primeStep; simp [rowScale, mul_assoc])
  have hGi (i : I) := aemeasurable_information O a hk (longCutoff a L.T) (hGm i)
  have hGb (i : I) : ∃ R : ℝ, 0 ≤ R ∧ ∀ y, |G y i| ≤ R := by
    let R := ((finalFamily a).card : ℝ)⁻¹ * ∑ q ∈ finalFamily a, ((q : Nat.Primes).val : ℝ)
    have hR : 0 ≤ R := by positivity
    refine ⟨2 * L.M * R, by positivity [L.M_ge_one], fun y => (hG y i).trans ?_⟩
    rw [← weight_of_nonempty ((final_eq hk hk' a) ▸ hD)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (L.weight_le _) (by norm_num))
      (weight_nonneg_bound _ _).2 (weight_nonneg_bound _ _).1 (by positivity [L.M_ge_one])
  have hI : Integrable (fun y => avg (G y)) μ := integrable_avg _ fun i => by
    obtain ⟨R, _, hR⟩ := hGb i
    exact integrable_bounded (hGi i) hR
  have hIW : Integrable (fun y => avg (fun i => W (position (P := P) a i y) * G y i)) μ :=
    integrable_avg _ fun i => by
      obtain ⟨R, _, hR⟩ := hGb i
      exact integral_mul_bounded (hWm.comp (position_measurable a i)).aemeasurable (hGi i)
        ((hC 0).1.trans (hC 0).2)
        (fun y => by unfold W; rw [← weight_of_nonempty hA, abs_of_nonneg (hC _).1]; exact (hC _).2)
        hR
  have hdiff := hphase G hGm hG
  have hid y : avg (fun i => (W (position (P := P) a i y) - 1) * G y i) =
      avg (fun i => W (position (P := P) a i y) * G y i) - avg (G y) := by
    simp only [sub_mul, one_mul, avg_sub]
  change (∫ y, avg (fun i => (W (position (P := P) a i y) - 1) * G y i) ∂μ) ≤ ε at hdiff
  simp_rw [hid] at hdiff
  rw [integral_sub hIW hI, hunweighted] at hdiff
  dsimp only
  rw [hfactor W hWm bW]
  linarith

private theorem decoded_deviation (L : Block P N) (O : Observable P)
    (p : Nat.Primes) (hp : scale a ≤ p.val) (W : ProfiniteInt → ℝ) (x : Ω × Ω) :
    deviation L (rowScale a) (primeStep p) W Prod.fst
        (decodedDifference L O (rowScale a) (primeStep p) Prod.fst Prod.snd) x =
      |avg (fun i => rowFactor a L p i x.1 * (W (position (P := P) a i x.1) - 1) *
        |rowWord L O (rowScale a) (primeStep p) x.1 i -
          rowWord L O (rowScale a) (primeStep p) x.2 i|)| := by
  let s := primeStep p
  let q := rowScale a
  letI : NeZero (N.val * scale a) := ⟨Nat.mul_ne_zero N.property.ne' q.property.ne'⟩
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  unfold deviation
  congr 1
  let g (i : Fin (N.val * scale a)) := blockWeight L (position (P := P) a i x.1) *
    (W (position (P := P) a i x.1) - 1) *
      |rowWord L O q s x.1 i - rowWord L O q s x.2 i|
  have he := CodingSample.sum_offsets P N q s hp x.1 g
  change _ = _
  rw [← show rowAverage ℝ (N.val * scale a) p.val (P.z x.1) g =
      avg (fun i => rowFactor a L p i x.1 * (W (position (P := P) a i x.1) - 1) *
        |rowWord L O q s x.1 i - rowWord L O q s x.2 i|) by
    rw [row_eq_avg]
    exact avg_congr fun i => by unfold rowFactor g position; ring]
  unfold rowAverage
  push_cast
  change ((p.val : ℝ) / ((N.val : ℝ) * scale a)) * _ = _
  congr 1
  change _ = ∑ i ∈ rowIndices (N.val * q.val) s.val (P.z x.1), g i
  rw [← he]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : CodingSampleSpec.offset P (primeStep p) i x.1 < N.val * (rowScale a).val <;>
    simp [CodingSampleSpec.envelope, decodedDifference, hi, g, position, s, q]

private theorem compare_rows (L : Block P N) (O : Observable P)
    {ν : Measure (Ω × Ω)} [IsProbabilityMeasure ν]
    (hfst : MeasurePreserving Prod.fst ν (longMeasure (P := P) a L.T))
    (hsnd : MeasurePreserving Prod.snd ν (longMeasure (P := P) a L.T))
    (p : Nat.Primes) (hp : scale a ≤ p.val) (W : ProfiniteInt → ℝ)
    (mW : Measurable W) (hW : ∀ z, 0 ≤ W z) (bW : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, W z ≤ C)
    (hshare : ∀ᵐ x ∂ν, ∀ i, rowFactor a L p i x.1 = rowFactor a L p i x.2)
    (r : ℝ) (hr : @integral (Ω × Ω) ℝ _ _
      (inferInstanceAs (MeasurableSpace (NullMeasurableSpace (Ω × Ω) ν))) ν.completion
      (deviation L (rowScale a) (primeStep p) W Prod.fst
        (decodedDifference L O (rowScale a) (primeStep p) Prod.fst Prod.snd)) ≤ r) :
    (∫ x, rowGap L O (rowScale a) (primeStep p) W x ∂ν) ≤
      (∫ x, rowGap L O (rowScale a) (primeStep p) (fun _ => 1) x ∂ν) +
      (∫ y, rowWeightedError L (rowScale a) (primeStep p) O W y ∂longMeasure (P := P) a L.T) +
      (∫ x, avg (fun i => rowFactor a L p i x.1 * W (position (P := P) a i x.1) *
        rowLetterError a L O p i x.2) ∂ν) +
      2 * (∫ y, rowWeightedError L (rowScale a) (primeStep p) O (fun _ => 1) y ∂longMeasure (P := P) a L.T) + r := by
  let μ := longMeasure (P := P) a L.T
  let I := Fin (N.val * scale a)
  letI : NeZero (N.val * scale a) := ⟨Nat.mul_ne_zero N.property.ne' (rowScale a).property.ne'⟩
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  letI : IsProbabilityMeasure μ := P.probability _
  let U (i : I) := rowFactor a L p i
  let V (i : I) (x : Ω × Ω) := delta O _ x i
  let D (i : I) (x : Ω × Ω) :=
    |rowWord L O (rowScale a) (primeStep p) x.1 i - rowWord L O (rowScale a) (primeStep p) x.2 i|
  let e (i : I) := rowLetterError a L O p i
  let avgRow (w : ProfiniteInt → ℝ) (g : I → Ω × Ω → ℝ) (x : Ω × Ω) :=
    avg (fun i => U i x.1 * w (position (P := P) a i x.1) * g i x)
  let e₁ (i : I) (x : Ω × Ω) := e i x.1
  let e₂ (i : I) (x : Ω × Ω) := e i x.2
  have hUi i := (rowFactor_borel (a := a) L p i).aemeasurable (μ := μ)
  have hei i := letterError_aemeasurable (a := a) L O p hp i
  have hvi i : AEMeasurable (fun y => word O (N.val * scale a) y i) μ :=
    ((measurable_pi_apply i).comp_aemeasurable (CodingObservable.word_properties O _).1.aemeasurable).mono_ac
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData _)
  have hdi i := rowWord_aemeasurable L O (rowScale a) (primeStep p) hp i
  have hmV i : AEMeasurable (V i) ν :=
    continuous_abs.measurable.comp_aemeasurable
      (((hvi i).comp_quasiMeasurePreserving hfst.quasiMeasurePreserving).sub
        ((hvi i).comp_quasiMeasurePreserving hsnd.quasiMeasurePreserving))
  have hmD i : AEMeasurable (D i) ν :=
    continuous_abs.measurable.comp_aemeasurable
      (((hdi i).comp_quasiMeasurePreserving hfst.quasiMeasurePreserving).sub
        ((hdi i).comp_quasiMeasurePreserving hsnd.quasiMeasurePreserving))
  have m₁ i : AEMeasurable (e₁ i) ν := (hei i).comp_quasiMeasurePreserving hfst.quasiMeasurePreserving
  have m₂ i : AEMeasurable (e₂ i) ν := (hei i).comp_quasiMeasurePreserving hsnd.quasiMeasurePreserving
  have bV (i : I) (x : Ω × Ω) : |V i x| ≤ 2 := by
    rw [show V i x = |word O _ x.1 i - word O _ x.2 i| from rfl, abs_abs]
    exact (abs_sub _ _).trans (by
      have h := (CodingObservable.word_properties O (N.val * scale a)).2.2
      linarith [h x.1 i, h x.2 i])
  have bD (i : I) (x : Ω × Ω) : |D i x| ≤ 2 := by
    unfold D
    rw [abs_abs]
    exact (abs_sub _ _).trans (by
      linarith [rowWord_bound L O (rowScale a) (primeStep p) x.1 i,
        rowWord_bound L O (rowScale a) (primeStep p) x.2 i])
  have be (i : I) y : |e i y| ≤ 2 := by
    rw [abs_of_nonneg (letterError_bounds L O p i y).1]
    exact (letterError_bounds L O p i y).2
  obtain ⟨C, hC, bW⟩ := bW
  have hint (w : ProfiniteInt → ℝ) (mw : Measurable w) {b : ℝ}
      (bw : ∀ z, |w z| ≤ b) (g : I → Ω × Ω → ℝ)
      (mg : ∀ i, AEMeasurable (g i) ν) (bg : ∀ i x, |g i x| ≤ 2) :
      Integrable (avgRow w g) ν := integrable_avg _ fun i => by
    refine integral_mul_bounded
      (((rowFactor_borel L p i).comp measurable_fst).mul
        (mw.comp ((position_measurable a i).comp measurable_fst))).aemeasurable (mg i)
      (C := p.val * L.M * b) (by positivity [L.M_ge_one, (abs_nonneg (w 0)).trans (bw 0)]) ?_ (bg i)
    intro x
    rw [abs_mul, abs_of_nonneg (rowFactor_bounds L p i x.1).1]
    exact mul_le_mul (rowFactor_bounds L p i x.1).2 (bw _) (abs_nonneg _) (by positivity [L.M_ge_one])
  have bW' z : |W z| ≤ C := by rw [abs_of_nonneg (hW z)]; exact bW z
  have hterm (w : ProfiniteInt → ℝ) (mw : Measurable w) {b : ℝ} (bw : ∀ z, |w z| ≤ b) :
      (∫ x, avgRow w e₁ x ∂ν) =
        ∫ y, rowWeightedError L (rowScale a) (primeStep p) O w y ∂μ := by
    have hg : Integrable (fun y => avg (fun i : I => U i y * w (position (P := P) a i y) * e i y)) μ :=
      integrable_avg _ fun i => integral_mul_bounded ((hUi i).mul
        (mw.comp (position_measurable a i)).aemeasurable) (hei i)
        (C := p.val * L.M * b) (by positivity [L.M_ge_one, (abs_nonneg (w 0)).trans (bw 0)])
        (fun y => by
          rw [abs_mul, abs_of_nonneg (rowFactor_bounds L p i y).1]
          exact mul_le_mul (rowFactor_bounds L p i y).2 (bw _) (abs_nonneg _) (by positivity [L.M_ge_one]))
        (be i)
    refine (integral_comp_eq hfst hg).trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
    unfold rowWeightedError
    rw [row_eq_avg]
    exact avg_congr fun i => by
      let u := Ud p.val (position (P := P) a i y)
      let b := blockWeight L (position (P := P) a i y)
      change u * b * w (position (P := P) a i y) * e i y =
        u * (b * w (position (P := P) a i y) * e i y)
      ring
  have hone : ∀ z : ProfiniteInt, |(1 : ℝ)| ≤ 1 := by simp
  have hu₂ : (∫ x, avgRow (fun _ => 1) e₂ x ∂ν) =
      ∫ y, rowWeightedError L (rowScale a) (primeStep p) O (fun _ => 1) y ∂μ := by
    let g (y : Ω) := avg (fun i : I => U i y * e i y)
    have hg : Integrable g μ := integrable_avg _ fun i =>
      integral_mul_bounded (hUi i) (hei i) (C := p.val * L.M) (by positivity [L.M_ge_one])
        (fun y => by rw [abs_of_nonneg (rowFactor_bounds L p i y).1]
                     exact (rowFactor_bounds L p i y).2) (be i)
    calc
      _ = ∫ x, g x.2 ∂ν := integral_congr_ae (by
        filter_upwards [hshare] with x hx
        exact avg_congr fun i => by simp only [mul_one, U]; rw [hx i])
      _ = ∫ y, g y ∂μ := integral_comp_eq hsnd hg
      _ = _ := integral_congr_ae (Eventually.of_forall fun y => by
        unfold rowWeightedError
        rw [row_eq_avg]
        exact avg_congr fun i => by
          let u := Ud p.val (position (P := P) a i y)
          let b := blockWeight L (position (P := P) a i y)
          change u * b * e i y = u * (b * 1 * e i y)
          ring)
  have hgap (w : ProfiniteInt → ℝ) (x : Ω × Ω) :
      rowGap L O (rowScale a) (primeStep p) w x = avgRow w V x := by
    unfold rowGap avgRow
    rw [row_eq_avg]
    exact avg_congr fun i => by
      let u := Ud p.val (position (P := P) a i x.1)
      let b := blockWeight L (position (P := P) a i x.1)
      change u * (b * w (position (P := P) a i x.1) * V i x) =
        u * b * w (position (P := P) a i x.1) * V i x
      ring
  have hde (x : Ω × Ω) :
      deviation L (rowScale a) (primeStep p) W Prod.fst
        (decodedDifference L O (rowScale a) (primeStep p) Prod.fst Prod.snd) x =
        |avgRow W D x - avgRow (fun _ => 1) D x| := by
    rw [decoded_deviation L O p hp W x, ← avg_sub]
    congr 1
    exact avg_congr fun i => by unfold U D; ring
  have triangle (i : I) (x : Ω × Ω) :
      V i x ≤ D i x + e₁ i x + e₂ i x ∧ D i x ≤ V i x + e₁ i x + e₂ i x := by
    let v₁ := word O (N.val * scale a) x.1 i
    let v₂ := word O (N.val * scale a) x.2 i
    let d₁ := rowWord L O (rowScale a) (primeStep p) x.1 i
    let d₂ := rowWord L O (rowScale a) (primeStep p) x.2 i
    change |v₁ - v₂| ≤ |d₁ - d₂| + |v₁ - d₁| + |v₂ - d₂| ∧
      |d₁ - d₂| ≤ |v₁ - v₂| + |v₁ - d₁| + |v₂ - d₂|
    constructor
    · have ht := (abs_add_le (d₁ - d₂ + (v₁ - d₁)) (d₂ - v₂)).trans
        (add_le_add_left (abs_add_le (d₁ - d₂) (v₁ - d₁)) _)
      rwa [show d₁ - d₂ + (v₁ - d₁) + (d₂ - v₂) = v₁ - v₂ by ring, abs_sub_comm d₂ v₂] at ht
    · have ht := (abs_add_le (v₁ - v₂ + (d₁ - v₁)) (v₂ - d₂)).trans
        (add_le_add_left (abs_add_le (v₁ - v₂) (d₁ - v₁)) _)
      rwa [show v₁ - v₂ + (d₁ - v₁) + (v₂ - d₂) = d₁ - d₂ by ring, abs_sub_comm d₁ v₁] at ht
  have hlift (w : ProfiniteInt → ℝ) (hw : ∀ z, 0 ≤ w z)
      (b d : I → Ω × Ω → ℝ) (hb : ∀ i x, b i x ≤ d i x + e₁ i x + e₂ i x) (x : Ω × Ω) :
      avgRow w b x ≤ avgRow w d x + avgRow w e₁ x + avgRow w e₂ x := by
    unfold avgRow
    rw [← avg_add, ← avg_add]
    apply avg_mono
    intro i
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hb i x) (mul_nonneg (rowFactor_bounds L p i x.1).1 (hw _))
  have t₁ := integral_mono (hint W mW bW' V hmV bV)
    (((hint W mW bW' D hmD bD).add (hint W mW bW' e₁ m₁ fun i x => be i x.1)).add
      (hint W mW bW' e₂ m₂ fun i x => be i x.2)) (hlift W hW V D fun i x => (triangle i x).1)
  have t₂ := integral_mono (hint (fun _ => 1) measurable_const hone D hmD bD)
    (((hint (fun _ => 1) measurable_const hone V hmV bV).add
      (hint (fun _ => 1) measurable_const hone e₁ m₁ fun i x => be i x.1)).add
      (hint (fun _ => 1) measurable_const hone e₂ m₂ fun i x => be i x.2))
    (hlift (fun _ => 1) (by simp) D V fun i x => (triangle i x).2)
  have t₃ := integral_mono ((hint W mW bW' D hmD bD).sub (hint (fun _ => 1) measurable_const hone D hmD bD))
    (((hint W mW bW' D hmD bD).sub (hint (fun _ => 1) measurable_const hone D hmD bD)).abs)
    (fun x => le_abs_self _)
  have iD := hint W mW bW' D hmD bD
  have ie₁ := hint W mW bW' e₁ m₁ (fun i x => be i x.1)
  have ie₂ := hint W mW bW' e₂ m₂ (fun i x => be i x.2)
  have iV' := hint (fun _ => 1) measurable_const hone V hmV bV
  have ie₁' := hint (fun _ => 1) measurable_const hone e₁ m₁ (fun i x => be i x.1)
  have ie₂' := hint (fun _ => 1) measurable_const hone e₂ m₂ (fun i x => be i x.2)
  simp only [Pi.add_apply] at t₁ t₂
  have hsum₁ := integral_add (iD.add ie₁) ie₂
  have hsum₂ := integral_add (iV'.add ie₁') ie₂'
  simp only [Pi.add_apply] at hsum₁ hsum₂
  rw [hsum₁, integral_add iD ie₁, hterm W mW bW'] at t₁
  rw [hsum₂, integral_add iV' ie₁',
    hterm (fun _ => 1) measurable_const hone, hu₂] at t₂
  change (∫ x, avgRow W D x - avgRow (fun _ => 1) D x ∂ν) ≤ _ at t₃
  rw [integral_sub (hint W mW bW' D hmD bD) (hint (fun _ => 1) measurable_const hone D hmD bD)] at t₃
  have hiDev : Integrable (deviation L (rowScale a) (primeStep p) W Prod.fst
      (decodedDifference L O (rowScale a) (primeStep p) Prod.fst Prod.snd)) ν := by
    rw [funext hde]
    exact ((hint W mW bW' D hmD bD).sub (hint (fun _ => 1) measurable_const hone D hmD bD)).abs
  have hr' := (integral_comp_eq (measurePreserving_uncomplete ν) hiDev) ▸ hr
  change (∫ x, deviation L (rowScale a) (primeStep p) W Prod.fst
    (decodedDifference L O (rowScale a) (primeStep p) Prod.fst Prod.snd) x ∂ν) ≤ r at hr'
  rw [funext hde] at hr'
  simp_rw [hgap]
  change _ ≤ _ + _ + (∫ x, avgRow W e₂ x ∂ν) + _ + _
  change (∫ x, avgRow W D x ∂ν) - (∫ x, avgRow (fun _ => 1) D x ∂ν) ≤
    (∫ x, |avgRow W D x - avgRow (fun _ => 1) D x| ∂ν) at t₃
  linarith

private theorem subtype_avg {α : Type*} (F : Finset α) (g : F → ℝ) :
    avg g = ∑ x : F, (F.card : ℝ)⁻¹ * g x := by
  simp only [avg, Fintype.card_coe, div_eq_inv_mul]
  rw [Finset.mul_sum]

private theorem table_mono {κ : ℝ} {n : ℕ} {f g : Table κ n → ℝ}
    (h : ∀ a, f a ≤ g a) : tableAverage f ≤ tableAverage g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (CodingTable.tableMassNonnegative κ n a)

private theorem table_add {κ : ℝ} {n : ℕ} (f g : Table κ n → ℝ) :
    tableAverage (fun a => f a + g a) = tableAverage f + tableAverage g := by
  simp [tableAverage, mul_add, Finset.sum_add_distrib]

private theorem table_const {κ : ℝ} {n : ℕ}
    (ht : ∑ a : Table κ n, tableMass a = 1) (c : ℝ) :
    tableAverage (fun _ : Table κ n => c) = c := by
  simp [tableAverage, ← Finset.sum_mul, ht]

private theorem finalStep {κ : ℝ} (hk : 0 < κ) {n : ℕ} (a : Table κ n)
    (p : D a (lastLevel hk)) :
    ∃ x : LevelDraw a (lastLevel hk), levelStep x = p.val.val := by
  let j := lastLevel hk
  haveI : IsEmpty (Later j) := ⟨fun i => by
    have hi : j.val < i.val.val := i.property
    have hj : j.val = height κ - 1 := rfl
    have hb := i.val.isLt
    omega⟩
  exact ⟨⟨p, fun i => isEmptyElim i⟩, by simp [levelStep]⟩

private theorem background_le_info (O : Observable P) (hk : 0 < κ)
    (p : Nat.Primes) (hp : p ∈ internalPrimes a) :
    background P N (primeStep p) ≤ information O a hk := by
  have hi : initialInformation P.toPrefixData a ≤ information O a hk := le_sup_left
  have hl : P.toPrefixData.lowPrimeInformation (N.val : ℝ) ≤ initialInformation P.toPrefixData a :=
    le_sup_left
  let obs (q : ↥(internalPrimes a)) := MeasurableSpace.comap
    (samplePhase P.toPrefixData (primeStep q.val)) inferInstance
  have ho : (⨆ q, obs q) ≤ initialInformation P.toPrefixData a := le_sup_right
  have ht : background P N (primeStep p) =
      P.toPrefixData.lowPrimeInformation (N.val : ℝ) ⊔ obs ⟨p, hp⟩ := rfl
  rw [ht]
  exact sup_le (hl.trans hi) ((le_iSup obs ⟨p, hp⟩).trans (ho.trans hi))

/-- The extra test weight on the first draw preserves the final-row limit. -/
theorem weightedFinal_conditional
    (sharing : sharingStatement.{u}) (final : finalStatement.{u}) :
    weightedFinalStatement.{u} := by
  classical
  intro κ hk hk' B hB E hE Ω mΩ P length O L hcode ν hν A
  let j := lastLevel hk
  let f : CodingFamiliesSpec.Family κ := .inr (.inr A)
  let gap (n : ℕ) (a : Table κ (length n).val) (W : ProfiniteInt → ℝ) :=
    avg (fun p : D a j => ∫ x, rowGap (L n) O (rowScale a) (primeStep p.val) W x ∂ν n a)
  let unweighted n := tableAverage (fun a => gap n a (fun _ => 1))
  let target n := tableAverage (fun a => gap n a
    (CodingAveragedWeightsSpec.weight (testPrimes B (scale a) A)))
  have hroot : Tendsto unweighted atTop (𝓝 0) := by
    simpa only [unweighted, gap, subtype_avg, j, primeStep] using
      final κ hk hk' B hB E hE O L hcode ν hν
  suffices Tendsto target atTop (𝓝 0) by
    simpa only [target, gap, subtype_avg, j, primeStep] using this
  obtain ⟨C₁, hC₁, hband⟩ := CodingFamilies.steps κ hk hk' B hB E hE
  let c : ℝ := C₁
  have hc : 1 ≤ c := Nat.one_le_cast.mpr (by omega)
  obtain ⟨C₂, hC₂, hsame⟩ := CodingSame.sameSample κ hk hk' B hB E hE c hc
  obtain ⟨C₃, hC₃, hsample⟩ :=
    CodingFamilySampling.pairedSampling κ hk hk' B hB E hE
  have hlen := hcode.2.2.1.1
  have heps := hcode.2.2.2.2
  have hrate : Tendsto (fun n : ℕ => CodingFamilySamplingSpec.rate κ (length n).val) atTop (𝓝 0) :=
    (CodingFamilySampling.rateTendsToZero κ hk).comp hlen
  have htotal : Tendsto (fun n => unweighted n + C₂ * Real.sqrt (absoluteError (L n) O) +
      3 * c ^ 2 * absoluteError (L n) O + C₃ * CodingFamilySamplingSpec.rate κ (length n).val)
      atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero, add_zero] using
      (((hroot.add (heps.sqrt.const_mul C₂)).add (heps.const_mul (3 * c ^ 2))).add (hrate.const_mul C₃))
  rw [tendsto_order]
  constructor
  · intro b hb
    apply Eventually.of_forall
    intro n
    refine hb.trans_le ?_
    unfold target tableAverage gap avg
    apply Finset.sum_nonneg
    intro a _
    apply mul_nonneg (CodingTable.tableMassNonnegative κ (length n).val a)
    apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro p _
    apply integral_nonneg
    intro x
    unfold rowGap rowAverage
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
    exact mul_nonneg (mul_nonneg (CodingCode.weight_nonneg _ _)
      (weight_nonneg_bound _ _).1) (abs_nonneg _)
  · intro ε hε
    have hsmall := CodingFamilySampling.coprime κ B hB E hE O L hcode
    have hphase := CodingPhase.weighted (M := P) O κ hk hk' B hB (ε / 2) (by positivity)
    filter_upwards [hlen.eventually hband, hlen.eventually hsame, hsample O L hcode, hsmall,
      hlen.eventually hphase, hlen.eventually (CodingFamilies.nonempty κ hk hk' B hB),
      hlen.eventually (CodingFamilies.separation κ hk hk' B hB),
      hlen.eventually (CodingTable.tableLawEventuallyNormalized κ hk hk'),
      (tendsto_order.mp htotal).2 (ε / 2) (by positivity)] with n hband hsame hsamp hsmall
        hphase hne hsep htab htot
    let N := length n
    let ι (a : Table κ N.val) := ↥(D a j)
    let W (a : Table κ N.val) := CodingAveragedWeightsSpec.weight (testPrimes B (scale a) A)
    have hj : j.val ≠ 0 := lastLevel_ne κ hk hk'
    let d : CodingFamiliesSpec.Family κ := .inr (.inl ⟨j, hj⟩)
    have hD (a : Table κ N.val) : (D a j).Nonempty := hne.2 a d
    have hA (a : Table κ N.val) : (testPrimes B (scale a) A).Nonempty := hne.2 a f
    have hdis (a : Table κ N.val) : Disjoint (testPrimes B (scale a) A) (D a j) :=
      (hsep a).1 f d (by simp [f,d])
    have hstep (a : Table κ N.val) (p : ι a) : RowStep a B E (primeStep p.val) := by
      obtain ⟨x, hx⟩ := finalStep hk a p
      exact Or.inl ⟨j, x, hx.symm⟩
    have hspan (a : Table κ N.val) (p : ι a) : scale a ≤ p.val.val ∧ (p.val.val : ℝ) ≤ c * scale a := by
      obtain ⟨x, hx⟩ := finalStep hk a p
      have hb := (hband a).1 j x
      rw [hx] at hb
      refine ⟨hb.1, ?_⟩
      dsimp [c]
      exact_mod_cast hb.2
    have hcsmall (a : Table κ N.val) (p : ι a) (q : Nat.Primes) (hq : q ∈ (L n).primes) :
        ¬ q.val ∣ p.val.val := by
      exact q.property.coprime_iff_not_dvd.mp (hsmall a (primeStep p.val) (hstep a p) q hq)
    have hcTest (a : Table κ N.val) (p : ι a) (q : Nat.Primes) (hq : q ∈ testPrimes B (scale a) A) :
        q.val.Coprime p.val.val :=
      (Nat.coprime_primes q.property p.val.property).2
        (fun he => Finset.disjoint_left.mp (hdis a) hq ((Subtype.ext he).symm ▸ p.property))
    let err (a : Table κ N.val) (w : ProfiniteInt → ℝ) :=
      avg (fun p : ι a => ∫ y, rowWeightedError (L n) (rowScale a) (primeStep p.val)
        O w y ∂longMeasure (P := P) a (L n).T)
    have hsame' : tableAverage (fun a => err a (W a)) ≤ C₂ * Real.sqrt (absoluteError (L n) O) := by
      have hs := hsame N rfl (L n) O (.single f) ι
          (fun a _ => ((D a j).card : ℝ)⁻¹) (fun _ p => primeStep p.val) rowScale
          (fun _ => rfl) (fun _ _ => by positivity)
          (fun a => by
            letI : Nonempty (ι a) := (hD a).to_subtype
            have ha := subtype_avg (D a j) (fun _ => 1)
            simp only [mul_one] at ha
            rw [← ha]
            exact avg_const (ι := ι a) 1)
          hspan hcsmall (fun a p q hq => q.property.coprime_iff_not_dvd.mp (hcTest a p q hq))
      have heq (a : Table κ N.val) : err a (W a) = ∑ p : ι a, ((D a j).card : ℝ)⁻¹ *
          (∫ y, rowWeightedError (L n) (rowScale a) (primeStep p.val)
            O (W a) y ∂longMeasure (P := P) a (L n).T) :=
        subtype_avg (D a j) _
      simp_rw [heq]
      exact hs
    have hplain (a : Table κ N.val) : err a (fun _ => 1) ≤ c ^ 2 * absoluteError (L n) O :=
      (avg_mono fun p : ι a => CodingRowError.error (L n) (rowScale a) (primeStep p.val)
        O c (hspan a p).1 (hspan a p).2 (hcsmall a p)).trans_eq
        (letI : Nonempty (ι a) := (hD a).to_subtype; avg_const _)
    have hlocal (a : Table κ N.val) :
        gap n a (W a) ≤ gap n a (fun _ => 1) + err a (W a) +
          3 * c ^ 2 * absoluteError (L n) O + C₃ * CodingFamilySamplingSpec.rate κ N.val + ε / 2 := by
      obtain ⟨hfst, hsnd, hshare, _⟩ := sharing (L n) O hk a (ν n a) (hν n a)
      let μ := longMeasure (P := P) a (L n).T
      letI : IsProbabilityMeasure μ := P.probability _
      haveI : IsProbabilityMeasure ((ν n a).map Prod.fst) := hfst.map_eq.symm ▸ inferInstanceAs (IsProbabilityMeasure μ)
      letI : IsProbabilityMeasure (ν n a) := Measure.isProbabilityMeasure_of_map hfst.measurable.aemeasurable
      let r := C₃ * CodingFamilySamplingSpec.rate κ N.val
      have hpair (p : ι a) : @integral (Ω × Ω) ℝ _ _
          (inferInstanceAs (MeasurableSpace (NullMeasurableSpace (Ω × Ω) (ν n a)))) (ν n a).completion
          (deviation (L n) (rowScale a) (primeStep p.val) (W a) Prod.fst
            (decodedDifference (L n) O (rowScale a) (primeStep p.val) Prod.fst Prod.snd)) ≤ r := by
        letI : IsProbabilityMeasure (ν n a).completion :=
          ⟨(Measure.completion_apply (ν n a) Set.univ).trans (measure_univ (μ := ν n a))⟩
        have ht := hsamp a (primeStep p.val) (hstep a p) f none (by simp)
          (fun q hq => hcTest a p q (by simpa [supports, f, CodingFamiliesSpec.primes] using hq))
          (ν n a).completion Prod.fst Prod.snd
          (CodingSample.completion_projection hfst) (CodingSample.completion_projection hsnd)
          (fun S hS => (Measure.ae_completion _).symm ▸
            hshare S (background_le_info O hk p.val
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_right _ p.property⟩) S hS))
        have hW : samplingWeight B a f none = W a := by
          funext z
          simp [samplingWeight, CodingFamilySamplingSpec.familyWeight, CodingFamiliesSpec.primes,
            f, hA a, W, weight_of_nonempty (hA a)]
        rw [hW] at ht
        exact ht
      have hmix := mixed_error hk' (L n) O (hν n a) hfst hsnd hshare B A (hA a) (hD a)
        (fun p => (hspan a p).1) (ε / 2) (fun F hm hb => by
          have ht := hphase N.property a (L n) A (hA a) ((final_eq hk hk' a) ▸ hD a) F hm hb
          simp only [interval_eq_avg] at ht
          exact (le_abs_self _).trans (abs_integral_le_integral_abs.trans ht))
      have hbW z := weight_nonneg_bound (testPrimes B (scale a) A) z
      have hrow (p : ι a) := compare_rows (L n) O hfst hsnd p.val (hspan a p).1 (W a)
        (weight_measurable _) (fun z => (hbW z).1) ⟨_, (hbW 0).1.trans (hbW 0).2, fun z => (hbW z).2⟩
        (ae_all_iff.mpr fun i => shared_real (ν n a) (information O a hk) Prod.fst Prod.snd hshare _
          (rowFactor_readable (L n) O hk p.val
            (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_right _ p.property⟩) i))
        r (hpair p)
      letI : Nonempty (ι a) := (hD a).to_subtype
      have havg := avg_mono hrow
      simp only [avg_add, avg_mul, avg_const] at havg
      change gap n a (W a) ≤ _ at havg
      simp only [← weight_of_nonempty (hA a)] at hmix
      dsimp [gap, err, W, r] at *
      linarith [hplain a]
    have hglob := table_mono hlocal
    simp only [table_add] at hglob
    rw [table_const (κ := κ) (n := N.val) htab, table_const (κ := κ) (n := N.val) htab,
      table_const (κ := κ) (n := N.val) htab] at hglob
    change target n ≤ unweighted n + tableAverage (fun a => err a (W a)) + _ + _ + _ at hglob
    linarith

end

end OrdinaryV89.CodingLastWeight

universe v8_closure_3d79042cf057fd16_u0
theorem _root_.«OrdinaryV89».«CodingLastWeight».«weightedFinal» : _root_.«OrdinaryV89».«CodingLastWeightSpec».«weightedFinalStatement».{v8_closure_3d79042cf057fd16_u0} :=
  @_root_.«OrdinaryV89».«CodingLastWeight».«weightedFinal_conditional».{v8_closure_3d79042cf057fd16_u0} (@_root_.«OrdinaryV89».«CodingPropagation».«sharing».{v8_closure_3d79042cf057fd16_u0}) (@_root_.«OrdinaryV89».«CodingPropagation».«final».{v8_closure_3d79042cf057fd16_u0})
