import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.LogDerivativeRadii
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.D03_04

open Set D12Complex
namespace FourVolumeAnalysis.Nevanlinna
namespace Expected

private theorem proxNN (g : Map) (t : ℝ) : 0 ≤ proximity g t :=
  Real.circleAverage_nonneg_of_nonneg fun _ _ => Real.posLog_nonneg

private theorem countNN (g : Map) (a : RiemannSphere) {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ counting g a t := by
  unfold counting
  exact finsum_nonneg fun z => mul_nonneg (Nat.cast_nonneg _) (weight_nonneg t ht z)

private theorem smallCount {g : Map} (hg : NonconstantMap g) (a : RiemannSphere)
    {R s : ℝ} (hR : 1 ≤ R) (hRs : R < s) :
    Real.log (s/R) *
      (∑ᶠ z : ℂ, if ‖z‖ < R then (multiplicity g a z : ℝ) else 0) ≤ counting g a s := by
  have hs := hR.trans hRs.le
  have hRp : 0 < R := by linarith
  have hsp : 0 < s := by linarith
  have fin := finiteMultiplicity g hg.1 a s
  unfold counting
  rw [mul_finsum]
  apply finsum_le_finsum
  · apply fin.subset
    intro z hz
    change _ ≠ (0 : ℝ) at hz
    by_cases h : ‖z‖ < R
    · exact ⟨(h.trans hRs).le, fun he => hz (by simp [he])⟩
    · simp [h] at hz
  · apply fin.subset
    intro z hz
    change _ ≠ (0 : ℝ) at hz
    refine ⟨?_, fun he => hz (by simp [he])⟩
    by_contra hn
    have h : z ≠ 0 := by
      rintro rfl
      simp [hsp.le] at hn
    simp [weight, h, hn] at hz
  · intro z
    dsimp only
    split_ifs with h
    · rw [mul_comm]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      unfold weight
      split_ifs with hz hzs
      · exact Real.log_le_log (by positivity) (div_le_self hsp.le hR)
      · exact Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_left hsp.le (norm_pos_iff.mpr hz) h.le)
      · exact (hzs (h.trans hRs).le).elim
    · rw [mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (weight_nonneg s hs z)

private theorem chooseRadius {g : Map} (hg : NonconstantMap g) {r s : ℝ} (hrs : r < s) :
    ∃ R : ℝ, r + (s-r)/3 < R ∧ R < r + 2*(s-r)/3 ∧
      ∀ z : ℂ, ‖z‖ = R → g z ≠ sphereFinite 0 ∧ g z ≠ sphereInfty := by
  have fin := (((CountingBridge.finiteFiber g (sphereFinite 0) (.inl hg)).2 s).union
    ((CountingBridge.finiteFiber g sphereInfty (.inl hg)).2 s)).image (fun z => ‖z‖)
  have hi := Set.Ioo_infinite (show r + (s-r)/3 < r + 2*(s-r)/3 by linarith)
  obtain ⟨R, ⟨hl, hu⟩, h⟩ := Set.not_subset.mp (fun he => hi (fin.subset he))
  refine ⟨R, hl, hu, fun z hz => ?_⟩
  have hs : ‖z‖ ≤ s := by linarith
  exact ⟨fun e => h ⟨z, Or.inl ⟨hs,e⟩,hz⟩, fun e => h ⟨z, Or.inr ⟨hs,e⟩,hz⟩⟩

private theorem combined (G : {g : Map // NonzeroMap g}) {t : ℝ} (ht : 1 ≤ t) :
    proximity G.val t + proximity (meromorphicInv G.val) t +
      (counting G.val (sphereFinite 0) t + counting G.val sphereInfty t) =
      2 * characteristic G.val t - Real.log ‖leading G‖ := by
  unfold characteristic
  linarith only [FourVolumeAnalysis.Nevanlinna.Reciprocity.proximityDifference G t ht]

private theorem radiusProof : logDerivativeRadii := by
  intro g hg
  have hn : NonzeroMap g := by
    refine ⟨hg.1, ?_⟩
    obtain ⟨z,w,h⟩ := hg.2
    by_contra! e
    exact h ((e z).trans (e w).symm)
  let G : {g : Map // NonzeroMap g} := ⟨g,hn⟩
  let L := Real.log ‖leading G‖
  let K := 2 + |L|
  have hk : 0 < K := by unfold K; positivity
  refine ⟨18*K, by positivity, ?_⟩
  intro r s hr hrs
  obtain ⟨R,hl,hu,havoid⟩ := chooseRadius hg hrs
  refine ⟨R,hl,hu,havoid,?_⟩
  have hR : 1 ≤ R := by linarith
  have hRs : R < s := by linarith
  have hs : 1 ≤ s := by linarith
  have hRp : 0 < R := by linarith
  have hsp : 0 < s := by linarith
  have hd : 0 < s-r := by linarith
  have ht : 0 ≤ characteristic g s :=
    add_nonneg (proxNN g s) (countNN g sphereInfty hs)
  have hb : 2 * characteristic g s - L ≤ K * (1 + characteristic g s) := by
    unfold K
    linarith only [neg_le_abs L, mul_nonneg (abs_nonneg L) ht]
  have hm := (FourVolumeAnalysis.Nevanlinna.firstMainRegularity g hg).2 (mem_Ici.mpr hR) (mem_Ici.mpr hs) hRs.le
  have hp : proximity g R + proximity (meromorphicInv g) R ≤ K * (1 + characteristic g s) := by
    have e := combined G hR
    change proximity g R + proximity (meromorphicInv g) R +
      (counting g (sphereFinite 0) R + counting g sphereInfty R) =
      2 * characteristic g R - L at e
    linarith only [e,hm,hb,countNN g (sphereFinite 0) hR,countNN g sphereInfty hR]
  have hc : counting g (sphereFinite 0) s + counting g sphereInfty s ≤
      K * (1 + characteristic g s) := by
    have e := combined G hs
    change proximity g s + proximity (meromorphicInv g) s +
      (counting g (sphereFinite 0) s + counting g sphereInfty s) =
      2 * characteristic g s - L at e
    linarith only [e,hb,proxNN g s,proxNN (meromorphicInv g) s]
  constructor
  · calc
      _ ≤ 2*s*(K*(1 + characteristic g s))/((s-r)/3)^2 := by
        apply div_le_div₀ (by positivity) _ (by positivity)
        · exact pow_le_pow_left₀ (by positivity) (by linarith) 2
        · exact mul_le_mul (by linarith) hp
            (add_nonneg (proxNN g R) (proxNN _ R)) (by positivity)
      _ = _ := by field_simp; ring
  · have hlog : (s-r)/(3*s) ≤ Real.log (s/R) := by
      apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity : 0 < s/R))
      rw [inv_div]
      field_simp
      linarith
    have he := (add_le_add (smallCount hg (sphereFinite 0) hR hRs)
      (smallCount hg sphereInfty hR hRs)).trans hc
    rw [← mul_add] at he
    have hp' : 0 < Real.log (s/R) := lt_of_lt_of_le (by positivity) hlog
    calc
      _ ≤ K*(1 + characteristic g s)/Real.log (s/R) := (le_div_iff₀' hp').mpr he
      _ ≤ K*(1 + characteristic g s)/((s-r)/(3*s)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hlog
      _ ≤ _ := by
        field_simp
        nlinarith

end Expected

theorem logDerivativeRadii : Expected.logDerivativeRadii := Expected.radiusProof

end FourVolumeAnalysis.Nevanlinna
