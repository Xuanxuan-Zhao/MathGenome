import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CommonSpectrum
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SpectralGraph
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SpectralDescent
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CommonSpectrum
import Batteries.Tactic.OpenPrivate

open Filter Set Asymptotics LocalUniformity
open scoped BigOperators

namespace OrdinaryV89.CommonSpectrum

open LocalUniformity.CommonSpectrumSpec Loc8Spec SpecdefSpec SpDivideSpec
  SpScaleSpec SpRecordsSpec SpReconstructSpec DescentSpec

noncomputable section

-- Reuse the geometric, analytic and finite-list steps of LU §8.
open private GraphData GraphData.mk GraphData.group GraphData.space GraphData.vertices
  GraphData.graph GraphData.height GraphData.densityLower GraphData.controlled GraphData.unobstructed
  unobstructed_mono envelope_mono retainedFlow_mono tendsto_tStar positiveSpectrum
  selectedScale envelope_absorb envelope_le_half_log selectedLengthGraphBounds
  graphVertexBound graphEdgeDensity enlargedList_mono controlledModel_mono spectrum_mono
  terminalWeight_nonnegative envelope_subpower RankedBiasedList commonBiasedSublist_bounded
  pointSpectrum centre_cases obstruction_cases lift_common_choice rankedList_relaxRank
  realizes_mono terminalAtom_dimension terminalBias_mono
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CommonSpectrum

open private class_le_dimension from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpCentral

section
universe u v

open scoped Topology in
/-- The descent hypothesis for varying graph families gives a single
obstruction exponent for all eligible graphs of a fixed shape. -/
private theorem uniformDescent
    (hdescent : SpectralDescentSpec.descentStatement.{0,u,v,0,0})
    {D kMax k d : ℕ}
    (hD : 1 ≤ D) (hMax : 1 ≤ kMax)
    (hk : 0 < k) (hkm : k ≤ kMax) (hd : d ≤ D) :
    ∃ (bg : ℝ) (Ch Cgroup Cgrid Cvector Cleft : ℕ), IsGraphExponent D delta0 bg ∧ 0 < Ch ∧
      ∀ (x : ℕ → ℝ), Tendsto x atTop atTop → ∀ (b B : ℝ),
        bg + 2 ≤ b → b < B →
      ∀ (C : PositionBounds) (adm : ℕ → GraphData.{u,v} C k d → Prop)
        (Q₀ K : ℝ), 0 < Q₀ →
        (∀ (f : ℕ → ℕ) (A : ℕ → GraphData.{u,v} C k d),
          (∀ j, j ≤ f j) → (∀ j, adm (f j) (A j)) →
          IsLogarithmicScale atTop (x ∘ f) (fun j => (GraphData.graph (A j)).Y) ∧
          HasFixedLogPowerSize atTop (x ∘ f) (fun j => (GraphData.graph (A j)).windows.length) ∧
          (∃ cₕ : ℝ, 0 < cₕ ∧ ∀ᶠ j in atTop,
            L (x (f j)) ^ b / 2 ≤ (GraphData.graph (A j)).T ∧ (GraphData.graph (A j)).T ≤ L (x (f j)) ^ B ∧
            cₕ * L (x (f j)) ^ (10 * B + 2) ≤ (GraphData.graph (A j)).windows.length) ∧
          (∀ᶠ j in atTop, GraphData.controlled (A j) (spectralEnvelope Q₀ (x (f j))) K)) →
        ∃ n : ℕ, ∀ᶠ i in atTop, ∀ A, adm i A →
          GraphData.unobstructed A (spectralEnvelope n (x i)) →
          RetainedFlow (GraphData.graph A) Ch Cgroup Cgrid Cvector Cleft (spectralEnvelope n (x i)) := by
  cases k with
  | zero => omega
  | succ k =>
   obtain ⟨bg, Ch, Cgroup, Cgrid, Cvector, Cleft, hbg, hCh, hgo⟩ :=
    hdescent D kMax hD hMax
   refine ⟨bg, Ch, Cgroup, Cgrid, Cvector, Cleft, hbg, hCh, ?_⟩
   intro x hx b B hb hB C adm Q₀ K hQ₀ hadm
   let good i := 1 ≤ tStar (x i)
   have hgood : ∀ᶠ i in atTop, good i :=
     (tendsto_tStar.comp hx).eventually_ge_atTop 1
   let P (i : ℕ) (A : GraphData.{u,v} C (k + 1) d) (n : ℕ) :=
     GraphData.unobstructed A (spectralEnvelope n (x i)) →
     RetainedFlow (GraphData.graph A) Ch Cgroup Cgrid Cvector Cleft (spectralEnvelope n (x i))
   suffices h : ∃ n : ℕ, ∀ᶠ i in atTop, ∀ A, good i ∧ adm i A → P i A n by
     obtain ⟨n, hn⟩ := h
     refine ⟨n, ?_⟩
     filter_upwards [hgood, hn] with i hi hni A ha
     exact hni A ⟨hi, ha⟩
   -- If uniformity fails, choose a counterexample at each growing cutoff.
   by_contra! h
   have hbad (n : ℕ) : ∃ i, n ≤ i ∧ ∃ A, (good i ∧ adm i A) ∧
       GraphData.unobstructed A (spectralEnvelope n (x i)) ∧
       ¬RetainedFlow (GraphData.graph A) Ch Cgroup Cgrid Cvector Cleft (spectralEnvelope n (x i)) := by
     obtain ⟨i, hi, A, ha, hp⟩ := (frequently_atTop.mp (h n)) n
     exact ⟨i, hi, A, ha, not_imp.mp hp⟩
   choose f hf A hA hunob hfail using hbad
   have hf' : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
   obtain ⟨hY, hlen, hT, hctl⟩ := hadm f A hf fun j => (hA j).2
   let shape : ℕ → Fin kMax × Fin (D+1) :=
     fun _ => (⟨k, by omega⟩, ⟨d, by omega⟩)
   have hctl' : ∀ᶠ j in atTop,
       let R := spectralEnvelope Q₀ ((x ∘ f) j)
       GridDSpec.ControlledModel (GraphData.space (A j)) (GraphData.graph (A j)).lattice
         (GraphData.graph (A j)).basis (GraphData.height (A j)) ∧
       (GraphData.height (A j)) ≤ R ∧ (GraphData.graph (A j)).diameter ≤ R ∧ ((GraphData.graph (A j)).J₀ : ℝ) ≤ R ∧
       SpExpandSpec.graphScale (GraphData.graph (A j)) / R ≤ (Fintype.card (Fin (GraphData.vertices (A j))) : ℝ) ∧
       (Fintype.card (Fin (GraphData.vertices (A j))) : ℝ) ≤ K * SpExpandSpec.graphScale (GraphData.graph (A j)) ∧
       R⁻¹ ≤ (GraphData.densityLower (A j)) ∧ (GraphData.densityLower (A j)) ≤ density (GraphData.graph (A j)) Finset.univ := by
     simpa [GraphData.controlled] using hctl
   obtain ⟨Q, Qsize, hQ, hQsize, hrun⟩ :=
     hgo atTop (x ∘ f) b B (hx.comp hf') hb hB shape
       (M := fun j => GraphData.group (A j)) (X := fun j => GraphData.space (A j))
       (fun j => GraphData.graph (A j)) (fun j => GraphData.height (A j))
       hY hlen hT Q₀ K (fun j => GraphData.densityLower (A j)) hQ₀ hctl'
   let n := Nat.ceil (max Q Qsize)
   have hnQ : Q ≤ (n : ℝ) := (le_max_left Q Qsize).trans (Nat.le_ceil _)
   have hnsize : Qsize ≤ (n : ℝ) := (le_max_right Q Qsize).trans (Nat.le_ceil _)
   have hno : ∀ᶠ j in atTop, GraphData.unobstructed (A j) (spectralEnvelope Q (x (f j))) := by
     filter_upwards [eventually_ge_atTop n] with j hj
     have hle := hnQ.trans (Nat.cast_le.mpr hj)
     exact unobstructed_mono _ (envelope_mono (hA j).1 hle) (hunob j)
   have hflow := hrun hno
   obtain ⟨j, hj, hnj⟩ := (hflow.and (eventually_ge_atTop n)).exists
   exact hfail j (retainedFlow_mono _ (Real.exp_pos _)
     (envelope_mono (hA j).1 (hnsize.trans (Nat.cast_le.mpr hnj))) hj)

private theorem positiveDimensionUnobstructed
    (hdescent : SpectralDescentSpec.descentStatement.{0,u,v,0,0})
    {D k kMax d : ℕ}
    (hD : 1 ≤ D) (hMax : 1 ≤ kMax)
    (hk : 0 < k) (hd : 0 < d) (hdD : d ≤ D)
    (hdeg : 0 < d * filtrationStretch D k d) (hkm : d * filtrationStretch D k d ≤ kMax) :
    ∃ (bg : ℝ) (CP CV : ℕ), 2 ≤ bg ∧ 2 ≤ CP ∧ 2 ≤ CV ∧
    ∀ (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ) (ρ α : ℕ → ArithmeticSequence)
      (a b B : ℝ) (s : ℕ) (second : Option (ℝ × ℝ))
      (lo hi loLen hiLen F : ℝ), 0 < lo → lo ≤ hi →
      0 < loLen → loLen ≤ hiLen → 0 < F → bg + 2 ≤ b →
      IsTerminalScale atTop B X Y h →
      IsTerminalWeightData atTop a b B s second X P ν →
      (∀ᶠ i in atTop, OneBounded (ρ i) ∧ PrimeRelation (logPrimeBand (X i) b B) (ρ i) (α i)) →
      ∀ C : ℝ, (CP : ℝ) ≤ C →
      ∃ R E : ℝ, 0 < R ∧ F ≤ R ∧ F ≤ E ∧
      ∀ᶠ i in atTop,
        ∀ (l : ℝ), loLen * h i ≤ l → l ≤ hiLen * h i →
        ∀ {G : NilpotentLieGroup.{u,v}}
          (M : FilteredNilmanifold G (d * filtrationStretch D k d))
          (basis : AdaptedIntegralBasis M d) (m : ℕ) (V : Fin m → SpDivideSpec.WindowTest M)
          (Z : G.Algebra) (frequency : Fin m → ℤ) (period : ℕ),
          let Q := spectralEnvelope F (X i)
          let W := terminalWeight (X i) (P i) (ν i) s b B second
          (∀ j, M.layer j = characteristicLayer G D k d j) →
          SpDivideSpec.IsEnlargedBiasedList basis lo hi (Y i) l Q W (ρ i) V →
          (∀ U : G.Algebra, (∀ W : G.Algebra, ⁅U, W⁆ = 0) → ∃ t : ℝ, U = t • Z) →
          (∀ v, HasCentralFrequency M Z (frequency v) (V v).observable ∧
            frequency v ≠ 0 ∧ |(frequency v : ℝ)| ≤ Q) →
          0 < period → (period : ℝ) ≤ Q →
          (∀ v, Function.Periodic (V v).periodicMask (period : ℤ)) →
          (∀ v, ¬ GridDSpec.UnitGridObstruction M basis.basis (V v).g (V v).window
            (spectralEnvelope R (X i))) →
          HasCommonSpectrumReal (X i) (Y i) (h i) (spectralEnvelope E (X i))
            lo hi loLen hiLen 1 C CV W (ρ i) := by
  obtain ⟨bg, Ch, Cgroup, Cgrid, Cvector, Cleft, hbg, _, hdes⟩ :=
    uniformDescent hdescent hD hMax hdeg hkm hdD
  have hbg' : 2 ≤ bg := (by norm_num : (2 : ℝ) ≤ 1100).trans
    ((le_max_left _ _).trans hbg.le)
  obtain ⟨CP, CV, hCP, hCV, hspec⟩ :=
    positiveSpectrum.{u,v} d (d * filtrationStretch D k d) Ch Cgroup Cgrid Cvector Cleft 1
  refine ⟨bg, CP, CV, hbg', hCP, hCV, ?_⟩
  intro X Y h P ν ρ α a b B s second lo hi loLen hiLen F hlo hhi
    hLo hLoHi hF hb hsc hw hρ C hC
  let c := min loLen hiLen⁻¹
  have hc : 0 < c := lt_min hLo (inv_pos.mpr (hLo.trans_le hLoHi))
  have hb1 : 1 < b := hw.2.2.1
  have hbB : b < B := hw.2.2.2.1
  obtain ⟨Cgraph, Rgraph, hCg, hRg, hgraph⟩ :=
    SpectralGraph.comparisonGraph.{0,u,v} atTop X P Y h ν ρ α a b B s D k d second lo hi c F
      hsc hw hρ hlo hhi hc hF hk hd hdD
  obtain ⟨Cscale, hCscale, hscale⟩ :=
    selectedScale Budget.logarithmicBudget (hb1.trans hbB) hsc hLo hLoHi
  let pos : PositionBounds := ⟨lo, hi, 4, hlo, hhi, by norm_num⟩
  let K := hi + 1
  have hK : 1 ≤ K := by linarith [hlo.trans_le hhi]
  let F₀ := max F (Cgraph + 1)
  have hF₀ : 0 < F₀ := hF.trans_le (le_max_left ..)
  let adm (i : ℕ) (A : GraphData.{u,v} pos (d * filtrationStretch D k d) d) :=
    (GraphData.graph A).Y = Y i ∧
    loLen * h i ≤ (GraphData.graph A).windows.length ∧ (GraphData.graph A).windows.length ≤ hiLen * h i ∧
    L (X i) ^ b / 2 ≤ (GraphData.graph A).T ∧ (GraphData.graph A).T ≤ L (X i) ^ B ∧
    GraphData.controlled A (spectralEnvelope F₀ (X i)) K
  have hadm (f : ℕ → ℕ) (A : ℕ → GraphData.{u,v} pos (d * filtrationStretch D k d) d)
      (hf : ∀ j, j ≤ f j) (hA : ∀ j, adm (f j) (A j)) :
      IsLogarithmicScale atTop (X ∘ f) (fun j => (GraphData.graph (A j)).Y) ∧
      HasFixedLogPowerSize atTop (X ∘ f) (fun j => (GraphData.graph (A j)).windows.length) ∧
      (∃ cₕ : ℝ, 0 < cₕ ∧ ∀ᶠ j in atTop,
        L (X (f j)) ^ b / 2 ≤ (GraphData.graph (A j)).T ∧ (GraphData.graph (A j)).T ≤ L (X (f j)) ^ B ∧
        cₕ * L (X (f j)) ^ (10 * B + 2) ≤ (GraphData.graph (A j)).windows.length) ∧
      (∀ᶠ j in atTop, GraphData.controlled (A j) (spectralEnvelope F₀ ((X ∘ f) j)) K) := by
    have hf' : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
    obtain ⟨C, hC, hY⟩ := hsc.2.1
    refine ⟨⟨C, hC, ?_⟩, ⟨Cscale, hCscale, ?_⟩, ⟨loLen, hLo, ?_⟩,
      Eventually.of_forall fun j => (hA j).2.2.2.2.2⟩
    · filter_upwards [hf'.eventually hY] with j hj
      dsimp only [Function.comp_apply]
      rw [(hA j).1]
      exact hj
    · filter_upwards [hf'.eventually hscale] with j hj
      obtain ⟨_,_,_,_,_,_,hlo,hhi,_⟩ := hj _ (hA j).2.1 (hA j).2.2.1
      exact ⟨hlo,hhi⟩
    · filter_upwards [hf'.eventually hscale] with j hj
      exact ⟨(hA j).2.2.2.1, (hA j).2.2.2.2.1,
        (hj _ (hA j).2.1 (hA j).2.2.1).2.2.2.2.2.2.2.2⟩
  obtain ⟨n, hflow⟩ := hdes X hsc.1 b B hb hbB pos adm F₀ K hF₀ hadm
  let R := max F (max Rgraph (n : ℝ))
  let E₀ := max (max F F₀) (max (n : ℝ) 1)
  have hE₀ : 0 < E₀ := hF.trans_le ((le_max_left ..).trans (le_max_left ..))
  refine ⟨R, E₀ + 1, hF.trans_le (le_max_left ..), le_max_left ..,
    (show F ≤ E₀ by exact (le_max_left ..).trans (le_max_left ..)).trans (by linarith), ?_⟩
  have hmono := (tendsto_tStar.comp hsc.1).eventually_ge_atTop 1
  have hGabs := hsc.1.eventually (envelope_absorb Cgraph K hCg hK SpTests.spectralLoss)
  have hEabs := hsc.1.eventually
    (envelope_absorb E₀ (max 1 hiLen) hE₀ (le_max_left _ _) SpTests.spectralLoss)
  have hEsmall := hsc.1.eventually (envelope_le_half_log E₀)
  have hTlarge : ∀ᶠ i in atTop, (2 : ℝ) ≤ L (X i) ^ b / 2 := by
    have ht := (tendsto_rpow_atTop (show 0 < b by linarith)).comp (Real.tendsto_log_atTop.comp hsc.1)
    filter_upwards [ht.eventually_ge_atTop (4 : ℝ)] with i hi
    change 4 ≤ L (X i) ^ b at hi
    linarith
  filter_upwards [hgraph, hscale, hflow, hmono, hGabs, hEabs, hEsmall, hTlarge] with
    i hg hsi hf ht hGa hEa hEs hTl
  intro l hll hlu G M basis m V Z freq period Q W hfil hlist hcenter hfreq hperiod hpQ hpper hunob
  obtain ⟨hl, hn, hL, hS, hLS, hSL, _, _, _⟩ := hsi l hll hlu
  have hₕ : 0 < h i := by
    by_contra! h
    exact (not_lt_of_ge (hlu.trans (mul_nonpos_of_nonneg_of_nonpos (hLo.trans_le hLoHi).le h)))
      (zero_lt_one.trans_le hl)
  obtain ⟨_, hcl, hcu⟩ := selectedLengthGraphBounds hLo hLoHi hₕ hll hlu
  obtain ⟨r, j, A, H, hAY, hAlen, hAV, hAB, hAT, hTl', hTu, hEdges, hJ, hDiam, hH, hCtl, _⟩ :=
    hg l hcl hcu M basis m V Z freq period (spectralEnvelope R (X i))
      hfil hlist hcenter hfreq hperiod hpQ hpper
      (envelope_mono ht ((le_max_left ..).trans (le_max_right ..))) hunob
  have hScale : SpExpandSpec.graphScale A = N (Y i) l := by
    change N A.Y A.windows.length = _
    rw [hAY, hAlen]
  have hWin (v : Fin m) : (V v).window = SpRelationSpec.window A.windows v ∧
      (V v).g = A.windows.trajectory v := by
    refine ⟨?_, (hAV v).2.symm⟩
    have hv := (hAV v).1
    have hl := (hlist.2.2.2.2.2 v).2.2.1.trans hAlen.symm
    generalize (V v).window = I at hv hl ⊢
    cases I
    simp only [SpRelationSpec.window, ShortInterval.mk.injEq]
    exact ⟨hv.symm, hl⟩
  have hV := graphVertexBound A (hScale.symm ▸ hn)
  have hm : 0 < m := by
    have h : 0 < (m : ℝ) :=
      (div_pos (zero_lt_one.trans_le hn) (Real.exp_pos _)).trans_le hlist.2.2.1
    exact_mod_cast h
  have hPrime : 0 < primeCount A.T := by
    have h₂ : (2 : ℝ) ≤ A.T := hTl.trans hTl'
    rw [hAT] at h₂ ⊢
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ j) (by positivity)
    apply Finset.card_pos.mpr
    have hne : p ≠ 2 * 2 ^ j := by
      intro h
      have hd : 2 ∣ p := h ▸ dvd_mul_right 2 (2 ^ j)
      have he := (Nat.dvd_prime hp).mp hd
      have htwo : 2 ≤ (2 : ℕ) ^ j := by exact_mod_cast h₂
      omega
    have hband : GridDSpec.PrimeInBand ((2 : ℝ) ^ j) p :=
      ⟨hp, by exact_mod_cast hlt.le, by exact_mod_cast lt_of_le_of_ne hle hne⟩
    refine ⟨p, ?_⟩
    simp only [bandPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
    exact ⟨hband.2.2, hband⟩
  let Hgraph := spectralEnvelope Cgraph (X i)
  let datum : GraphData.{u,v} pos (d * filtrationStretch D k d) d :=
    GraphData.mk G M m r A H (Hgraph * K)⁻¹
  have hE₀F : F ≤ E₀ := (le_max_left ..).trans (le_max_left ..)
  have hE₀F₀ : F₀ ≤ E₀ := (le_max_right ..).trans (le_max_left ..)
  have hCF₀ : Cgraph ≤ F₀ := (show Cgraph ≤ Cgraph + 1 by linarith).trans (le_max_right ..)
  have hCtl' : GraphData.controlled datum (spectralEnvelope F₀ (X i)) K := by
    have h₁ := envelope_mono (x := X i) ht hCF₀
    have h₂ : Hgraph * K ≤ spectralEnvelope F₀ (X i) := by
      rw [mul_comm]
      exact hGa.2.trans (envelope_mono ht (le_max_right ..))
    refine ⟨hCtl, hH.trans h₁, hDiam.trans h₁, ?_, ?_, hV, ?_,
      graphEdgeDensity A (H := Hgraph) (K := K) (Real.exp_pos _) (zero_lt_one.trans_le hK) hPrime hm hV ?_⟩
    · exact (show (A.J₀ : ℝ) ≤ 2 by exact_mod_cast hJ).trans (hGa.1.trans h₁)
    · rw [hScale]
      exact (div_le_div_of_nonneg_left (le_trans zero_le_one hn) (Real.exp_pos _)
        (envelope_mono ht (le_max_left ..))).trans hlist.2.2.1
    · exact inv_anti₀ (mul_pos (Real.exp_pos _) (zero_lt_one.trans_le hK)) h₂
    · rw [hScale]
      exact hEdges
  have hAdm : adm i datum := ⟨hAY, hAlen.symm ▸ hll, hAlen.symm ▸ hlu, hTl', hTu, hCtl'⟩
  have hUn : GraphData.unobstructed datum (spectralEnvelope (n : ℝ) (X i)) := by
    apply unobstructed_mono datum (envelope_mono ht ((le_max_right ..).trans (le_max_right ..)))
    intro v
    change ¬ GridDSpec.UnitGridObstruction M A.basis (A.windows.trajectory v)
      (SpRelationSpec.window A.windows v) _
    rw [hAB, ← (hWin v).1, ← (hWin v).2]
    exact hunob v
  have hnE : (n : ℝ) ≤ E₀ := (le_max_left ..).trans (le_max_right ..)
  have hret : RetainedFlow A Ch Cgroup Cgrid Cvector Cleft (spectralEnvelope E₀ (X i)) :=
    retainedFlow_mono A (Real.exp_pos _) (envelope_mono ht hnE) (hf datum hAdm hUn)
  have hQH := envelope_mono (x := X i) ht hE₀F
  have hList' := enlargedList_mono (Real.exp_pos _) hQH hlist
  have hListA : SpDivideSpec.IsEnlargedBiasedList basis pos.lower pos.upper A.Y
      A.windows.length (spectralEnvelope E₀ (X i)) W (ρ i) V := by
    rw [hAY, hAlen]
    exact hList'
  have hSA : S A.Y A.windows.length = S (Y i) l := by rw [hAY, hAlen]
  have hAns := hspec A basis V (X i) (h i) loLen hiLen (spectralEnvelope E₀ (X i)) C
    period W (ρ i) hC hEa.1 (by rw [hSA, pow_one]; linarith) (class_le_dimension basis)
    (hAlen.symm ▸ hl) hL (hSA.symm ▸ hS) (hSA.symm ▸ hLS) (hSA.symm ▸ hSL)
    (controlledModel_mono hCtl (hH.trans (envelope_mono ht (hCF₀.trans hE₀F₀)))) hAB
    ⟨hₕ, hAlen.symm ▸ hll, hAlen.symm ▸ hlu⟩ hWin hListA ⟨hperiod, hpQ.trans hQH, hpper⟩ hret
  rw [hAY] at hAns
  exact spectrum_mono (hl.trans ((one_le_div₀ (zero_lt_one.trans_le hl)).mp hn))
    (mul_pos (zero_lt_one.trans_le (le_max_left ..)) (Real.exp_pos _)) hEa.2 le_rfl hAns hₕ


end

/-- The common spectral family from the ordinary fixed-width descent premise. -/
theorem commonSpectrum_conditional.{u,v}
    (hdescent : SpectralDescentSpec.descentStatement.{0,u,v,0,0}) :
    CommonSpectrumSpec.commonSpectrumStatement.{u,v} := by
  classical
  intro D k hD hk
  let kMax := D * (k * D.factorial)
  have hMax : 1 ≤ kMax :=
    Nat.mul_pos hD (Nat.mul_pos hk (Nat.factorial_pos _))
  have hstep (d : Fin D) :=
    let hd : 0 < d.val + 1 := Nat.succ_pos _
    let hdD : d.val + 1 ≤ D := d.isLt
    let hs := (SpTests.fullLayers D k (d.val + 1) hk hd hdD).1
    positiveDimensionUnobstructed hdescent hD hMax hk hd hdD
      (Nat.mul_pos hd (lt_of_lt_of_le hk hs))
      (Nat.mul_le_mul hdD (Nat.div_le_self _ _))
  choose bg CP CV hbg hCP hCV hrun using hstep
  let bgMax := max 2 (Finset.univ.sup fun d => Nat.ceil (bg d))
  let cp := max 3 (Finset.univ.sup CP)
  let cv := max 2 (Finset.univ.sup CV)
  have hbg' (d : Fin D) : bg d ≤ (bgMax : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((Finset.le_sup (f := fun d => Nat.ceil (bg d)) (Finset.mem_univ d)).trans (le_max_right ..)))
  have hcp (d : Fin D) : CP d ≤ cp := (Finset.le_sup (f := CP) (Finset.mem_univ d)).trans (le_max_right ..)
  have hcv (d : Fin D) : CV d ≤ cv := (Finset.le_sup (f := CV) (Finset.mem_univ d)).trans (le_max_right ..)
  refine ⟨bgMax,cp,cv,by exact_mod_cast le_max_left 2 _,by exact (by decide : 2 ≤ 3).trans (le_max_left ..),
    le_max_left ..,?_⟩
  intro C hC r hr G M basis F hF X Y h P ν a b B s second hgb hw hsc ρ α hρ
    proportional loIn hiIn c hloIn hhiIn hc W hcorr
  obtain ⟨Finitial,hFinit,lo,hi,loLen,hiLen,hSelected⟩ :=
    Loc8.biasedLists.{u,v,0} atTop D k r hD hk hr G M basis F hF
      X Y h P ν a b B s second hw hsc ρ (hρ.mono fun _ hi => hi.1)
      proportional loIn hiIn c hloIn hhiIn hc hcorr
  obtain ⟨i₀,hi₀⟩ := hSelected.exists
  obtain ⟨l₀,m₀,I₀,A₀,hlist₀⟩ := hi₀
  obtain ⟨hh₀,_,_,hlo,hhi,hLo,hll₀,hlu₀,_,_,_⟩ := hlist₀
  have hLoHi : loLen ≤ hiLen :=
    le_of_mul_le_mul_right (hll₀.trans hlu₀) hh₀
  have hL := (Real.tendsto_log_atTop.comp hsc.1).eventually_ge_atTop 2
  have ht := (tendsto_tStar.comp hsc.1).eventually_ge_atTop 1
  have hWT : ∀ᶠ i in atTop, ∀ n, 0 ≤ W i n :=
    hw.2.2.2.2.2.2.1.mono (fun i hi => terminalWeight_nonnegative hi.2.2)
  have hexp (F : ℝ) : ∀ᶠ i in atTop, spectralEnvelope F (X i) ≤ L (X i) :=
    hsc.1.eventually (by
      simpa only [Real.rpow_one] using envelope_subpower F 1 (by norm_num))
  have hSc : ∀ᶠ i in atTop, ∀ l, loLen * h i ≤ l → l ≤ hiLen * h i → 1 ≤ N (Y i) l := by
    have hB : 1 < B := hw.2.2.1.trans hw.2.2.2.1
    obtain ⟨_,_,hscale⟩ := selectedScale Budget.logarithmicBudget hB hsc hLo hLoHi
    exact hscale.mono (fun i hi l h₁ h₂ => (hi l h₁ h₂).2.1)
  have hY₁ (i : ℕ) (hsc : ∀ l, loLen * h i ≤ l → l ≤ hiLen * h i → 1 ≤ N (Y i) l)
      {l : ℝ} {Q : ℝ} {m : ℕ} {I : Fin m → ShortInterval} {A : Fin m → IntegerSequence}
      (hl : IsBiasedList.{u,v} D k (Y i) (h i) Q lo hi loLen hiLen l (W i) (ρ i) I A)
      (h₁ : 1 ≤ l) : 1 ≤ Y i :=
    h₁.trans ((one_le_div₀ (zero_lt_one.trans_le h₁)).mp
      (hsc l hl.2.2.2.2.2.2.1 hl.2.2.2.2.2.2.2.1))
  -- The induction lets the loss exponent grow at each dimension reduction.
  have main : ∀ d ≤ D, ∀ F₀ : ℝ, 0 < F₀ →
      ∃ E : ℝ, F₀ ≤ E ∧
      ∀ᶠ i in atTop, ∀ (Q l : ℝ) (m : ℕ) (I : Fin m → ShortInterval) (A : Fin m → IntegerSequence),
        2 ≤ Q → Q ≤ spectralEnvelope F₀ (X i) →
        RankedBiasedList.{u,v} D k d (Y i) (h i) Q lo hi loLen hiLen l (W i) (ρ i) I A →
        HasCommonSpectrumReal (X i) (Y i) (h i) (spectralEnvelope E (X i)) lo hi loLen hiLen 1
          C cv (W i) (ρ i) := by
    intro d
    induction d with
    | zero =>
      intro hd F₀ hF₀
      obtain ⟨Cc,hcommon⟩ := commonBiasedSublist_bounded SpTests.commonBiasedSublist hd
      have hLoss := hsc.1.eventually (SpTests.spectralLoss Cc F₀ hF₀)
      refine ⟨F₀ + 1,by linarith,?_⟩
      filter_upwards [hL, hLoss, hexp (F₀ + 1)] with i hLi hLoss hsmall
      intro Q l m I A hQ hQE hr
      obtain ⟨J,T,q,hT,hcnt,hq,hqQ,hdata⟩ :=
        hcommon (Y i) (h i) Q lo hi loLen hiLen l (W i) (ρ i) m I A hQ hr.1 hr.2
      have hQp : 0 < Q := by linarith
      have hE : Q * (2 * Q) ^ Cc ≤ spectralEnvelope (F₀ + 1) (X i) :=
        (mul_le_mul hQE (pow_le_pow_left₀ (by positivity) (by gcongr) _) (by positivity)
          (Real.exp_pos _).le).trans hLoss.2
      have hcnt' := (div_le_div_of_nonneg_left (div_nonneg hr.1.2.1.le hr.1.1.le)
        (by positivity : 0 < Q * (2 * Q) ^ Cc) hE).trans hcnt
      cases T with
      | point =>
        exact pointSpectrum D k J I A hr.1 hcnt' hLi
          ((Nat.cast_le.mpr (le_max_left 3 _)).trans hC)
          ((le_mul_of_one_le_right hQp.le (one_le_pow₀ (by linarith))).trans hE)
          hsmall hq hqQ (fun j hj => (hdata j hj).2)
      | positive r A' =>
        have hr₀ : r = 0 := Nat.eq_zero_of_le_zero hT
        have hJpos := (div_pos (div_pos hr.1.2.1 hr.1.1) (by positivity)).trans_le hcnt
        obtain ⟨j,hj⟩ := Finset.card_pos.mp (by exact_mod_cast hJpos)
        obtain ⟨_,_,_,_,_,_,_,hf,_⟩ := hdata j hj
        exact (Nat.ne_of_gt hf.1 hr₀).elim
    | succ d ih =>
      intro hd F₀ hF₀
      have hdpos : 0 < d + 1 := Nat.succ_pos _
      let dj : Fin D := ⟨d,hd⟩
      let F₁ := F₀ + 1
      let F₂ := F₁ + 1
      let F₃ := F₂ + 1
      have hF₁ : 0 < F₁ := by dsimp [F₁]; linarith
      have hF₂ : 0 < F₂ := by dsimp [F₂]; linarith
      have hF₃ : 0 < F₃ := by dsimp [F₃]; linarith
      obtain ⟨Cc,hcommon⟩ := commonBiasedSublist_bounded SpTests.commonBiasedSublist hd
      obtain ⟨Cz,hcentre⟩ := centre_cases SpCentral.centralReduction hk hdpos hd
      obtain ⟨Co,hCo,hobstr⟩ := obstruction_cases Obstr.listReduction hk hdpos hd
      obtain ⟨R,E₁,hR,hRF,hE₁,hpos⟩ :=
        hrun dj X Y h P ν ρ α a b B s second lo hi loLen hiLen F₃ hlo hhi
          hLo hLoHi hF₃ (by linarith [hbg' dj]) hsc hw hρ C ((Nat.cast_le.mpr (hcp dj)).trans hC)
      obtain ⟨E₂,hE₂,hchild⟩ := ih (Nat.le_of_succ_le hd) (R + 1) (by linarith)
      let E := max E₁ E₂
      have hFE : F₀ ≤ E := by
        have := hE₁.trans (le_max_left E₁ E₂)
        dsimp [F₃,F₂,F₁] at this
        linarith
      let K := max 1 (2 / loLen)
      have hK := hsc.1.eventually
        (envelope_absorb F₂ K hF₂ (le_max_left _ _) SpTests.spectralLoss)
      have hRf := hsc.1.eventually (SpTests.spectralLoss Co R hR)
      have hRc := hsc.1.eventually (SpTests.spectralLoss Cc F₀ hF₀)
      have hRz := hsc.1.eventually (SpTests.spectralLoss Cz F₁ hF₁)
      have hlen := hsc.2.2.choose_spec.2
      have hgrid : ∀ᶠ i in atTop, ∀ l, loLen * h i ≤ l →
          GridDSpec.gridConstant ((d+1) * filtrationStretch D k (d+1)) * spectralEnvelope R (X i) ≤ l := by
        let g := GridDSpec.gridConstant ((d+1) * filtrationStretch D k (d+1))
        filter_upwards [hL, hlen, hexp R, (Real.tendsto_log_atTop.comp hsc.1).eventually_ge_atTop (g / loLen)] with
          i hLi hhi hsmall hg l hlow
        change 2 ≤ L (X i) at hLi
        change g / loLen ≤ L (X i) at hg
        have hB : 1 < B := hw.2.2.1.trans hw.2.2.2.1
        have hp : L (X i) ^ (2 : ℕ) ≤ L (X i) ^ (10 * B + 2) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
        have hg₀ : 0 ≤ g := (by norm_num : (0 : ℝ) ≤ 16).trans (le_max_left ..)
        exact (mul_le_mul_of_nonneg_left hsmall hg₀).trans (calc
          g * L (X i) ≤ (loLen * L (X i)) * L (X i) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            rw [mul_comm]
            exact (div_le_iff₀ hLo).mp hg
          _ = loLen * L (X i) ^ (2 : ℕ) := by ring
          _ ≤ loLen * h i := mul_le_mul_of_nonneg_left (hp.trans hhi.1) hLo.le
          _ ≤ l := hlow)
      have hlen1 : ∀ᶠ i in atTop, ∀ l, loLen * h i ≤ l → l ≤ hiLen * h i → 1 ≤ l := by
        obtain ⟨_,_,hs⟩ := selectedScale Budget.logarithmicBudget
          (hw.2.2.1.trans hw.2.2.2.1) hsc hLo hLoHi
        exact hs.mono (fun i hi l h₁ h₂ => (hi l h₁ h₂).1)
      refine ⟨E,hFE,?_⟩
      filter_upwards [hpos,hchild,hL,ht,hWT,hρ,hSc,hlen1,hK,hRf,hRc,hRz,hgrid,hexp E] with
        i hpos hchild hLi hti hWi hρi hSi hlen1 hKi hRfi hRci hRzi hgi hsmall
      intro Q l m I A hQ hQE hr
      have hlist := hr.1
      have hlow := hlist.2.2.2.2.2.2.1
      have hupp := hlist.2.2.2.2.2.2.2.1
      have hY := hY₁ i hSi hlist (hlen1 l hlow hupp)
      have hhh := hlist.1
      have child {Q : ℝ} {m : ℕ} {I : Fin m → ShortInterval} {A : Fin m → IntegerSequence}
          (hQ : 2 ≤ Q) (hQR : Q ≤ spectralEnvelope (R + 1) (X i))
          (hRank : RankedBiasedList.{u,v} D k d (Y i) (h i) Q lo hi loLen hiLen l (W i) (ρ i) I A) :
          HasCommonSpectrumReal (X i) (Y i) (h i) (spectralEnvelope E (X i)) lo hi loLen hiLen 1
            C cv (W i) (ρ i) :=
        spectrum_mono hY (Real.exp_pos _) (envelope_mono hti (le_max_right ..)) le_rfl
          (hchild Q l m I A hQ hQR hRank) hhh
      obtain ⟨J,T,q,hT,hcnt,hq,hqQ,hdata⟩ :=
        hcommon (Y i) (h i) Q lo hi loLen hiLen l (W i) (ρ i) m I A hQ hlist hr.2
      let Q₁ := spectralEnvelope F₁ (X i)
      let Q₂ := spectralEnvelope F₂ (X i)
      let Q₃ := spectralEnvelope F₃ (X i)
      let R₀ := spectralEnvelope R (X i)
      have hQp : 0 < Q := by linarith
      have hFle : F₀ ≤ F₁ := by dsimp [F₁]; linarith
      have hFle' : F₁ ≤ F₂ := by dsimp [F₂]; linarith
      have hFle'' : F₂ ≤ F₃ := by dsimp [F₃]; linarith
      have hQQ₁ : Q ≤ Q₁ := hQE.trans (envelope_mono hti hFle)
      have hQ₁₂ : Q₁ ≤ Q₂ := envelope_mono hti hFle'
      have hQ₂₃ : Q₂ ≤ Q₃ := envelope_mono hti hFle''
      have hQ₂R : Q₂ ≤ R₀ := hQ₂₃.trans (envelope_mono hti hRF)
      have hE_Q : Q ≤ spectralEnvelope E (X i) := hQE.trans (envelope_mono hti hFE)
      have hLoss : Q * (2 * Q) ^ Cc ≤ Q₁ :=
        (mul_le_mul hQE (pow_le_pow_left₀ (by positivity) (by gcongr) _) (by positivity)
          (Real.exp_pos _).le).trans hRci.2
      have hcnt' := (div_le_div_of_nonneg_left (div_nonneg hlist.2.1.le hhh.le)
        (by positivity : 0 < Q * (2 * Q) ^ Cc) hLoss).trans hcnt
      cases T with
      | point =>
        have hJ := (div_le_div_of_nonneg_left (div_nonneg hlist.2.1.le hhh.le)
          (Real.exp_pos _) (envelope_mono hti (hFle'.trans
            (hFle''.trans (hE₁.trans (le_max_left E₁ E₂)))))).trans hcnt'
        exact pointSpectrum D k J I A hlist hJ hLi
          ((Nat.cast_le.mpr (le_max_left 3 _)).trans hC) hE_Q hsmall hq hqQ
          (fun j hj => (hdata j hj).2)
      | positive e A' =>
        obtain ⟨m',I',A'',hr',hdata'⟩ := lift_common_choice hlist J (.positive e A') q
          hQQ₁ hcnt' hq hqQ hdata
        have hQ₁p := hQ.trans hQQ₁
        have hQ₁R := (hQ₁₂.trans hQ₂R).trans (envelope_mono hti (by linarith : R ≤ R+1))
        by_cases he : e ≤ d
        · exact child hQ₁p hQ₁R (rankedList_relaxRank he hr')
        have heq : e = d + 1 := by change e ≤ d + 1 at hT; omega
        subst e
        have hdata'' (i : Fin m') : ∃ b v f, IsSmoothMask Q₁ b ∧ OneBoundedOnIntegers v ∧
            Function.Periodic v (q : ℤ) ∧ SpTestsSpec.Realizes Q₁ (.positive (d+1) A') f ∧
            ∀ n ∈ (I' i).integers, A'' i n = terminalAtomValue (I' i) b v f n := by
          obtain ⟨b,v,f,hb,hv,hp,hf,hA⟩ := hdata' i
          exact ⟨b,v,f,hb,hv,hp,realizes_mono (.positive (d+1) A') hQQ₁ hf,hA⟩
        rcases hcentre A' I' A'' q hr'.1 hWi hρi.1 hQ₁p hq (hqQ.trans hQQ₁)
            hdata'' Q₂ hRzi.2 with ⟨m'',I'',A''',hr''⟩ | hCentre
        · exact child (hQ₁p.trans hQ₁₂)
            (hQ₂R.trans (envelope_mono hti (by linarith : R ≤ R+1))) hr''
        have hprod : 2 * Q₂ ≤ loLen * Q₃ := calc
          _ = loLen * ((2 / loLen) * Q₂) := by field_simp
          _ ≤ loLen * (K * Q₂) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_max_right 1 (2 / loLen)) (Real.exp_pos _).le) hLo.le
          _ ≤ _ := mul_le_mul_of_nonneg_left hKi.2 hLo.le
        rcases hobstr hCentre (hQ₁p.trans hQ₁₂) hQ₂R hQ₂₃ hprod hρi.1 hWi (hgi l hlow) with
          ⟨m'',I'',A''',hr''⟩ | ⟨G,M,basis,m'',V,Z,freq,q',hfil,hlist',hZ,hfreq,hq',hq'Q,hper,hunob⟩
        · have hlow : 2 ≤ (2 * R₀) ^ Co :=
            (by linarith : 2 ≤ 2 * R₀).trans
              (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ 2 * R₀) hCo)
          exact child hlow
            ((le_mul_of_one_le_left (by positivity : 0 ≤ (2 * R₀) ^ Co)
              (by linarith : 1 ≤ R₀)).trans hRfi.2) hr''
        · exact spectrum_mono hY (Real.exp_pos _) (envelope_mono hti (le_max_left ..)) (hcv dj)
            (hpos l hlow hupp M basis m'' V Z freq q' hfil hlist' hZ hfreq hq' hq'Q hper hunob) hhh
  obtain ⟨E,hE,hmain⟩ := main D le_rfl Finitial hFinit
  refine ⟨max c E,lo,hi,loLen,hiLen,1,le_max_left ..,hlo,hhi,hLo,hLoHi,by norm_num,?_⟩
  have hQ₂ := hsc.1.eventually (SpTests.spectralLoss 0 Finitial hFinit)
  apply Eventually.frequently
  filter_upwards [hmain,hSelected,hQ₂,ht] with i hiMain hsel hQ₂ ht
  obtain ⟨l,m,I,A,hlist⟩ := hsel
  have hRank : RankedBiasedList.{u,v} D k D (Y i) (h i) (spectralEnvelope Finitial (X i))
      lo hi loLen hiLen l (W i) (ρ i) I A :=
    ⟨hlist,fun j => let ⟨r,hr⟩ := (hlist.2.2.2.2.2.2.2.2.2.2 j).2.2.2.1
      ⟨r,terminalAtom_dimension hr,hr⟩⟩
  have hAns := hiMain _ l m I A hQ₂.1 le_rfl hRank
  obtain ⟨l',m',I',A',q,Ω,table,hlen,hll,hlu,hcnt,hdisj,hq,hqQ,hΩ,hτ,hA⟩ := hAns
  have hEE := envelope_mono (x := X i) ht (le_max_right c E)
  refine ⟨l',m',I',A',q,Ω,table,hlen,hll,hlu,?_,hdisj,hq,hqQ,hΩ,hτ,?_⟩
  · exact (div_le_div_of_nonneg_left (div_nonneg hlist.2.1.le hlist.1.le)
      (Real.exp_pos _) hEE).trans hcnt
  · intro j
    obtain ⟨ha,hb,hc,hd,he,hf⟩ := hA j
    exact ⟨ha,hb,hc,hd,terminalBias_mono (Real.exp_pos _) hEE he,hf⟩

/-- Proposition 8.1 with the adopted fixed-width comparison and descent. -/
theorem commonSpectrum.{u,v} : CommonSpectrumSpec.commonSpectrumStatement.{u,v} :=
  commonSpectrum_conditional SpectralDescent.descent.{0,u,v,0,0}

end

end OrdinaryV89.CommonSpectrum
