import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D04_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.Periodize
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.CutoffLift
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.TorusDecay

noncomputable section
open TopologicalSpace ExpandedFA.PartIV.Periodic JointAnalysis.AN07
open JointAnalysis.AN07.CutoffLiftSpec JointAnalysis.AN07.TorusProductSpec MeasureTheory
namespace JointAnalysis.AN11
open LocalSpec
namespace LocalProof
variable {a b d : ℕ} {K H : Compacts (Space d)}

def per (Q : PeriodBox d) (h : (K : Set (Space d)) ⊆ Q.region) :=
  Q.periodize.comp (stageInclusion ℂ h).toLinearMap

def coeff (Q : PeriodBox d) (h : (K : Set (Space d)) ⊆ Q.region) (n : Lattice d) :=
  (testFourierCoeffLM n).comp (per Q h)

def transfer (Q : PeriodBox d) {U : Opens (Space d)} (χ : TestSpace ℂ U) :=
  cutoffLiftCLM ((coordinates d).symm Q.base) ((coordinates d).symm Q.side) χ

lemma growth (A : Smooth ℂ d →L[ℂ] Stage H) (q : Seminorm ℂ (Stage H))
    (hq : Continuous q) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ k, q (A (character k)) ≤ C * (1 + frequencyNorm k)^m := by
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous (smooth_partial_topology ℂ d)
    (q.comp A.toLinearMap) (hq.comp A.continuous)
  let m := s.sup id
  refine ⟨C * (1 + 2 * Real.pi)^m, m, by positivity, fun k => (hC (character k)).trans ?_⟩
  change (C : ℝ) * (s.sup (smoothPartialSeminorm ℂ d)) (character k) ≤ _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
  refine le_trans ?_ (TorusDecay.characterBound d m k)
  apply Seminorm.finset_sup_apply_le (apply_nonneg _ _)
  exact fun i hi => smoothPartialSeminorm_mono (Finset.le_sup (f := id) hi) _

lemma absolute (A : Smooth ℂ d →L[ℂ] Stage H) (F : Smooth ℂ d)
    (q : Seminorm ℂ (Stage H)) (hq : Continuous q) :
    Summable (fun n => q (testFourierCoeff F n • A (character n))) := by
  obtain ⟨C,m,_,hc⟩ := growth A q hq
  obtain ⟨_,_,hw⟩ := weighted_estimate d m
  refine ((hw F).1.mul_left C).of_nonneg_of_le (fun _ => apply_nonneg _ _) fun n => ?_
  rw [map_smul_eq_mul, ← mul_assoc, mul_comm ‖_‖]
  exact mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)

lemma reconstruct (Q : PeriodBox d) (h : (K : Set (Space d)) ⊆ Q.region)
    (A : Smooth ℂ d →L[ℂ] Stage H) (χ : Space d → ℂ)
    (hχ : ∀ x ∈ K, χ x = 1) (hs : ∀ x ∉ Q.region, χ x = 0)
    (ha : ∀ F x, A F x = χ x * lift F (Q.unitCoord x)) (φ : Stage K) :
    Expands φ (fun n => coeff Q h n φ • A (character n)) := by
  refine ⟨A (per Q h φ), fun x => ?_, ?_⟩
  · rw [ha]
    by_cases hx : x ∈ Q.region
    · rw [show lift (per Q h φ) (Q.unitCoord x) = φ x from Q.pullback _ x hx]
      by_cases hk : x ∈ K
      · rw [hχ x hk, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport (fun h' => hk (φ.tsupport_subset h')), mul_zero]
    · rw [hs x hx, zero_mul]
      exact (image_eq_zero_of_notMem_tsupport (fun h' => hx (h (φ.tsupport_subset h')))).symm
  · have hs' := (D04_04.fourierExpansion d (per Q h φ)).2.mapL A
    simp only [map_smul] at hs'
    exact hs'

lemma chooseCut (Q : PeriodBox d) (h : (K : Set (Space d)) ⊆ Q.region) :
    ∃ χ : TestSpace ℂ Q.region, ∀ x ∈ K, χ x = 1 := by
  obtain ⟨χ, _, U, hu, _, he⟩ := P102.U4.cutoff d Q.region K h
  refine ⟨TestFunction.postcompCLM Complex.ofRealCLM χ, fun x hx => ?_⟩
  change (χ x : ℂ) = 1
  rw [he x (hu hx), Complex.ofReal_one]

lemma single (Q : PeriodBox d) (h : (K : Set (Space d)) ⊆ Q.region)
    (χ : TestSpace ℂ Q.region) (hc : ∀ x ∈ K, χ x = 1) :
    K ≤ supportCompact χ ∧ Factor (fun n => transfer Q χ (character n)) (coeff Q h) := by
  refine ⟨fun x hx => subset_tsupport χ (show χ x ≠ 0 by rw [hc x hx]; exact one_ne_zero),
    growth (transfer Q χ), reconstruct Q h _ χ hc ?_ (fun _ _ => rfl)⟩
  exact fun x hx => image_eq_zero_of_notMem_tsupport (fun h' => hx (χ.tsupport_subset h'))

lemma coeffTensor (F : Smooth ℂ a) (G : Smooth ℂ b) (p : Lattice a × Lattice b) :
    testFourierCoeff (tensor F G) ((blocks a b ℤ).symm p) =
      testFourierCoeff F p.1 * testFourierCoeff G p.2 := by
  let e := blocks a b UnitAddCircle
  have hm := TorusProduct.haar a b
  unfold testFourierCoeff
  rw [← integral_prod_mul, ← hm.integral_comp (hm.measurable.measurableEmbedding e.injective)]
  apply integral_congr_ae
  filter_upwards with x
  let n := (blocks a b ℤ).symm p
  have hn : blocks a b ℤ (-n) = (-p.1, -p.2) := by
    change -(blocks a b ℤ n) = -p
    rw [show blocks a b ℤ n = p from Equiv.apply_symm_apply _ _]
  have he := TorusProduct.chars a b (-n)
  rw [hn] at he
  change (character (-n)).val x * (tensor F G).val x = _
  rw [he]
  exact mul_mul_mul_comm _ _ _ _

lemma rapid (Q : PeriodBox (a+b)) {M : Compacts (Space (a+b))}
    (h : (M : Set (Space (a+b))) ⊆ Q.region) (N : ℤ) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ φ (p : Lattice a × Lattice b),
      ‖coeff Q h ((blocks a b ℤ).symm p) φ‖ ≤ C * coordinateSupSeminorm ℂ M m φ /
        (1 + frequencyNorm p.1 + frequencyNorm p.2)^N := by
  obtain ⟨C,m,hC,hc⟩ := TorusDecay.decay a b N.toNat
  refine ⟨C * (1 + ‖Q.side‖)^m,m,by positivity, fun φ p =>
    ((hc (per Q h φ)).2.2 p).trans ?_⟩
  let w := 1 + frequencyNorm p.1 + frequencyNorm p.2
  have hw : 1 ≤ w := le_trans (le_add_of_nonneg_right (frequencyNorm_nonneg p.1))
    (le_add_of_nonneg_right (frequencyNorm_nonneg p.2))
  rw [mul_assoc]
  refine div_le_div₀ (mul_nonneg hC (mul_nonneg (by positivity) (apply_nonneg _ _)))
    (mul_le_mul_of_nonneg_left (Q.bound m M h φ) hC)
    (zpow_pos (zero_lt_one.trans_le hw) _) ?_
  simpa only [zpow_natCast] using zpow_le_zpow_right₀ hw (Int.self_le_toNat N)

variable (Q : PeriodBox a) (R : PeriodBox b)
    (χ : TestSpace ℂ Q.region) (η : TestSpace ℂ R.region)

def pairTransfer : Smooth ℂ (a+b) →L[ℂ]
    Stage (productCompact (supportCompact χ) (supportCompact η)) :=
  (ContDiffMapSupportedIn.monoCLM ℂ).comp (transfer (Q.prod R) (productTest χ η))

lemma pair_apply (F : Smooth ℂ (a+b)) (x : Space (a+b)) :
    pairTransfer Q R χ η F x =
      productTest χ η x * lift F ((Q.prod R).unitCoord x) := by
  have h : supportCompact (productTest χ η) ≤
      productCompact (supportCompact χ) (supportCompact η) := outerFun_support χ η
  unfold pairTransfer
  rw [ContinuousLinearMap.comp_apply, ContDiffMapSupportedIn.monoCLM_apply, ite_eq_left ⟨le_rfl,h⟩]
  rfl

lemma pair_char (p : Lattice a × Lattice b) (x : Space (a+b)) :
    pairTransfer Q R χ η (character ((blocks a b ℤ).symm p)) x =
    transfer Q χ (character p.1) (splitCoords a b x).1 *
    transfer R η (character p.2) (splitCoords a b x).2 := by
  rw [pair_apply, TorusProduct.chars a b, Equiv.apply_symm_apply]
  let z := splitCoords a b x
  let t := (Q.prod R).unitCoord x
  have hl : (blocks a b ℝ t).1 = Q.unitCoord z.1 := by
    funext i
    change (x (i.castAdd b) - (Q.prod R).base (i.castAdd b)) / (Q.prod R).side (i.castAdd b) =
      (x (i.castAdd b) - Q.base i) / Q.side i
    simp [PeriodBox.prod]
  have hr : (blocks a b ℝ t).2 = R.unitCoord z.2 := by
    funext j
    change (x (Fin.natAdd a j) - (Q.prod R).base (Fin.natAdd a j)) /
      (Q.prod R).side (Fin.natAdd a j) = (x (Fin.natAdd a j) - R.base j) / R.side j
    simp [PeriodBox.prod]
  change (χ z.1 * η z.2) * (lift (character p.1) (blocks a b ℝ t).1 *
    lift (character p.2) (blocks a b ℝ t).2) = _
  rw [hl, hr, mul_mul_mul_comm]
  rfl

end LocalProof
open LocalProof

theorem localDecomposition : LocalSpec.statement := by
  intro a b Q R K L hK hL
  obtain ⟨χ,hχ⟩ := chooseCut Q hK
  obtain ⟨η,hη⟩ := chooseCut R hL
  have hM : (productCompact K L : Set (Space (a+b))) ⊆ (Q.prod R).region := by
    rw [Q.region_prod R]
    exact fun _ hz => ⟨hK hz.1,hL hz.2⟩
  let A := pairTransfer Q R χ η
  let e := (blocks a b ℤ).symm
  obtain ⟨hk,hf⟩ := single Q hK χ hχ
  obtain ⟨hl,hg⟩ := single R hL η hη
  refine ⟨supportCompact χ, supportCompact η, _, _, coeff Q hK, coeff R hL,
    fun p => coeff (Q.prod R) hM (e p), fun p => A (character (e p)),
    hk, χ.tsupport_subset, hl, η.tsupport_subset, hf, hg, pair_char Q R χ η,
    ?_, rapid (a := a) (b := b) (Q.prod R) hM, ?_⟩
  · intro x y φ he p
    have hp : per (Q.prod R) hM φ = tensor (per Q hK x) (per R hL y) :=
      Q.product R (stageInclusion ℂ hK x) (stageInclusion ℂ hL y) (stageInclusion ℂ hM φ) he
    change testFourierCoeff (per (Q.prod R) hM φ) (e p) = _
    rw [hp]
    exact coeffTensor _ _ p
  · intro φ
    have hc : ∀ x ∈ productCompact K L, productTest χ η x = 1 := by
      intro x hx
      change χ (splitCoords a b x).1 * η (splitCoords a b x).2 = 1
      rw [hχ _ hx.1,hη _ hx.2,one_mul]
    have hs : ∀ x ∉ (Q.prod R).region, productTest χ η x = 0 := by
      rw [Q.region_prod R]
      exact fun x hx => image_eq_zero_of_notMem_tsupport
        (fun h => hx ((productTest χ η).tsupport_subset h))
    obtain ⟨ψ,hψ,hsum⟩ := reconstruct (Q.prod R) hM A (productTest χ η) hc hs
      (pair_apply Q R χ η) φ
    have hr := (e.hasSum_iff (f := fun n => coeff (Q.prod R) hM n φ • A (character n))).mpr hsum
    refine ⟨⟨ψ,hψ,hr⟩,fun q hq => ?_⟩
    have hab := absolute A (per (Q.prod R) hM φ) q hq
    exact (e.summable_iff (f := fun n => q (testFourierCoeff (per (Q.prod R) hM φ) n • A (character n)))).mpr hab

end JointAnalysis.AN11
