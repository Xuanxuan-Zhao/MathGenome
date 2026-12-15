import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralDescent
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralFlow
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SpectralLift
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SpectralDenominator
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DyadicPrimes
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Descent
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SpectralFlow
open Filter LocalUniformity
open scoped Topology BigOperators Asymptotics

namespace OrdinaryV89.SpectralDescent

open SpRecordsSpec SpScaleSpec SpTorsionSpec SpExpandSpec LiftSpec SpRelationSpec
noncomputable section

open private SplitLift SplitLift.vertices SplitLift.vertices_nonempty SplitLift.records
  SplitLift.symmetric SplitLift.lift SplitLift.split SplitLift.degree restrictGraph
  restrictMixing card_restrict retainedRecords ball_of_component flow_to_retained
  walkLength_exists splitLift_of_composite spectral_subpower model_mono on_good_indices
  modelAtShape graphAtShape graphAtShape_apply retainedFlow_mono
  envelope_walk envelope_le_square
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Descent

set_option maxHeartbeats 1200000 in
private theorem descend_split_family.{i',a',b',c',e'}
    {ι : Type i'} (l : Filter ι) {D k d Ch Cs Cgrid Cgroup Cvector Cleft : ℕ}
    {bg BT K : ℝ} {C : PositionBounds}
    {M : ι → NilpotentLieGroup.{a',b'}} {X : ∀ j, FilteredNilmanifold (M j) k}
    {V : ι → Type c'} {E : ι → Type e'} [∀ j, Fintype (V j)] [∀ j, Fintype (E j)]
    (G : ∀ j, ComparisonGraph (X j) d (V j) (E j) C)
    (δ μ b bsize : ι → ℝ) (J : ∀ j, SplitLift (G j) Ch Cs (δ j))
    (hK : 0 < K)
    (hdenom : ∀ (D : ℕ) (C : PositionBounds) (bg BT : ℝ) (Bsplit : ℕ),
      IsGraphExponent D delta0 bg →
      ∀ (ι : Type i') (l : Filter ι)
        (M : ι → NilpotentLieGroup.{a',b'}) (k' d : ι → ℕ)
        (X : ∀ j, FilteredNilmanifold (M j) (k' j))
        (V : ι → Type c') (E : ι → Type e')
        [∀ j, Fintype (V j)] [∀ j, Fintype (E j)] [∀ j, Nonempty (V j)]
        (G : ∀ j, ComparisonGraph (X j) (d j) (V j) (E j) C)
        (A : ∀ j, Lift (G j)) (ρ : ∀ j, V j → ℝ → (M j).G) (m : ∀ j, V j → ℕ)
        (δ : ι → ℝ),
        let n j := N (G j).Y (G j).windows.length
        let s j := Real.log (n j)
        (∀ j, k' j ≤ k) → Tendsto n l atTop →
        (∀ᶠ j in l, s j ^ bg ≤ (G j).T ∧ (G j).T ≤ s j ^ BT ∧ 0 < δ j ∧
          SplitSamples (G j) (A j) (ρ j) (m j) ∧
          (∀ a, (m j a : ℝ) ≤ n j ^ Bsplit) ∧
          ∀ a, δ j * (primeCount (G j).T : ℝ) ^ 2 ≤
            (edgeCount (G j).incidence {a} Finset.univ : ℝ)) →
        (∀ ε : ℝ, 0 < ε → ∀ᶠ j in l,
          ((G j).J₀ : ℝ) ≤ s j ^ ε ∧ (δ j)⁻¹ ≤ s j ^ ε) →
        Tendsto (fun j => GramSpec.kappa delta0 (n j) (G j).T *
          s j ^ (2 * (A1 D : ℝ))) l (𝓝 0) →
        ∀ᶠ j in l, ∃ root : V j,
          (∀ a, m j a ≤ m j root) ∧ (m j root : ℝ) ≤ s j ^ Cgrid ∧
          (∀ e, Retained (G j).incidence (m j root) e →
            Retained (G j).incidence (m j root) ((G j).incidence.reverse e)) ∧
          ∀ a : Component (G j).incidence (m j root) root,
            m j a.val = m j root ∧
            δ j * (primeCount (G j).T : ℝ) ^ 2 / 2 ≤
              (retainedDegree (G j).incidence (m j root) a.val : ℝ))
    (hbg : IsGraphExponent D delta0 bg)
    (hflow : ∀ (Cball : ℝ) (F : PositionBounds), 0 < Cball →
      ∀ {ι : Type i'} (l : Filter ι) (L : ι → NilpotentLieGroup.{a',b'})
        (X : ∀ j, FilteredNilmanifold (L j) k) (V : ι → Type c') (E : ι → Type e')
        [∀ j, Fintype (V j)] [∀ j, Fintype (E j)]
        (G : ∀ j, ComparisonGraph (X j) d (V j) (E j) F) (J : ∀ j, Lift (G j))
        (retained : ∀ j, Finset (E j)) (root : ∀ j, V j) (r mstar : ι → ℕ)
        (T₁ ρ : ∀ j, V j → ℝ → (L j).G) (edgeConstant : ∀ j, E j → (G j).lattice),
        let n j := TransportSpec.scale (G j)
        let s j := Real.log (n j)
        let B j := SpBallSpec.ball (G j).incidence (retained j) (root j) (r j)
        Tendsto n l atTop → GramRequirement l D delta0 s (fun j => (G j).T) →
        (∀ᶠ j in l,
          1 ≤ r j ∧ (r j : ℝ) ≤ Cball * s j ∧
          (∀ e ∈ retained j, (G j).incidence.reverse e ∈ retained j) ∧
          (s j)⁻¹ * ((B j).card : ℝ) * (primeCount (G j).T : ℝ)^2 ≤
            (SpBallSpec.distinctInternalCount (G j).incidence (retained j) (B j) : ℝ) ∧
          GridDSpec.ControlledModel (X j) (G j).lattice (G j).basis (s j ^ (1 : ℕ)) ∧
          (G j).diameter ≤ s j ^ (1 : ℕ) ∧
          (∀ a, HasRescaledHeightAtMost (X j).toFilteredLieGroup (G j).basis
            (liftLength (J j)) (n j ^ Cs) (T₁ j a)) ∧
          (∀ e t, T₁ j ((G j).incidence.src e) (((G j).incidence.q e : ℕ) * t) =
            liftError (J j) e t * T₁ j ((G j).incidence.dst e) (((G j).incidence.p e : ℕ) * t) *
              (edgeConstant j e : (L j).G)) ∧
          0 < mstar j ∧ (mstar j : ℝ) ≤ s j ^ Cgrid ∧
          (∀ a ∈ B j, (X j).OnGrid (mstar j : ℝ) (G j).lattice (ρ j a) ∧
            ∀ t, (J j).trajectory a t = T₁ j a t * ρ j a t)) →
        ∀ᶠ j in l, FlowSpec.OnTransportedBall (G j) (J j) (B j) (root j) (T₁ j) (ρ j) (mstar j)
          Cgrid Cgroup Cvector Cleft)
    (hn : Tendsto (fun j => graphScale (G j)) l atTop)
    (hGram : GramRequirement l D delta0 (fun j => Real.log (graphScale (G j))) (fun j => (G j).T))
    (hGram' : Tendsto (fun j => GramSpec.kappa delta0 (graphScale (G j)) (G j).T *
      Real.log (graphScale (G j)) ^ (2 * (A1 D : ℝ))) l (𝓝 0))
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l,
      ((G j).J₀ : ℝ) ≤ (Real.log (graphScale (G j))) ^ ε ∧
      (δ j)⁻¹ ≤ (Real.log (graphScale (G j))) ^ ε)
    (hdata : ∀ᶠ j in l,
      let s := Real.log (graphScale (G j))
      s ^ bg ≤ (G j).T ∧ (G j).T ≤ s ^ BT ∧ 2 ≤ (G j).T ∧
      0 < (primeCount (G j).T : ℝ) ∧ 0 < δ j ∧ 0 < μ j ∧ mixingEstimate (G j) (μ j) ∧
      (Fintype.card (V j) : ℝ) ≤ K * graphScale (G j) ∧
      2 ≤ s ∧ 4 * (b j) ^ 2 ≤ s ∧ ((G j).J₀ : ℝ) ≤ b j ∧ (δ j)⁻¹ ≤ b j ∧ μ j ≤ b j ∧
      8 * (b j) ^ 2 ≤ bsize j ∧
      GridDSpec.ControlledModel (X j) (G j).lattice (G j).basis s ∧ (G j).diameter ≤ s) :
    ∀ᶠ j in l, DescentSpec.RetainedFlow (G j) Ch Cgroup Cgrid Cvector Cleft (bsize j) := by
  classical
  let V' (j : ι) := ↥(SplitLift.vertices (J j))
  let E' (j : ι) := ↥(SplitLift.records (J j))
  let (j : ι) : Fintype (V' j) := inferInstanceAs (Fintype ↥(SplitLift.vertices (J j)))
  let (j : ι) : Fintype (E' j) := inferInstanceAs (Fintype ↥(SplitLift.records (J j)))
  let (j : ι) : Nonempty (V' j) := by
    obtain ⟨v, hv⟩ := (SplitLift.vertices_nonempty (J j))
    exact ⟨⟨v, hv⟩⟩
  let G' j := restrictGraph (G j) (SplitLift.vertices (J j)) (SplitLift.records (J j)) (SplitLift.symmetric (J j))
  let A j := (SplitLift.lift (J j))
  have split j := (SplitLift.split (J j))
  choose T₁ ρ m edgeFactor hvertex hedge using split
  -- The denominator theorem sees the split right factors on the full pruned graph.
  have hden := hdenom D C bg BT Cs hbg ι l M (fun _ => k) (fun _ => d)
    X V' E' G' A ρ m δ (fun _ => le_rfl) hn (by
      filter_upwards [hdata] with j h
      exact ⟨h.1, h.2.1, h.2.2.2.2.1,
        ⟨fun a => (hvertex j a).2.1, edgeFactor j, fun e t => (hedge j e t).2⟩,
        fun a => (hvertex j a).2.2.1, (SplitLift.degree (J j))⟩) hsub hGram'
  let Cball : ℝ := 1 + (|Real.log K| + 1) / Real.log 2
  have hCball : 0 < Cball := by dsimp [Cball]; positivity
  let R (j : ι) (root : V' j) : Finset (E' j) := retainedRecords (G' j).incidence (m j root)
  let B (j : ι) (root : V' j) (r : ℕ) := SpBallSpec.ball (G' j).incidence (R j root) root r
  let Ready (j : ι) (root : V' j) (r : ℕ) : Prop :=
    let n := graphScale (G j)
    let s := Real.log n
    1 ≤ r ∧ (r : ℝ) ≤ Cball * s ∧
    (∀ e ∈ R j root, (G' j).incidence.reverse e ∈ R j root) ∧
    s⁻¹ * ((B j root r).card : ℝ) * (primeCount (G j).T : ℝ)^2 ≤
      (SpBallSpec.distinctInternalCount (G' j).incidence (R j root) (B j root r) : ℝ) ∧
    0 < m j root ∧ (m j root : ℝ) ≤ s ^ Cgrid ∧
    (∀ a ∈ B j root r, (X j).OnGrid (m j root : ℝ) (G j).lattice (ρ j a)) ∧
    n / bsize j ≤ ((B j root r).card : ℝ)
  have hready : ∀ᶠ j in l, ∃ p : V' j × ℕ, Ready j p.1 p.2 := by
    filter_upwards [hdata, hden] with j hd hden
    obtain ⟨_, _, _, hP, hδ, hμ, hmix, hcard, hS, hbudget, hJ, hδb, hμb, hsize, _, _⟩ := hd
    obtain ⟨root, _, hmB, hrev, hdeg⟩ := hden
    have hcard' : (Fintype.card (V' j) : ℝ) ≤ K * graphScale (G j) :=
      (Nat.cast_le.mpr (card_restrict (SplitLift.vertices (J j)))).trans hcard
    obtain ⟨r, hr, hrB, hballSize, hdistinct, hballComp⟩ :=
      ball_of_component (G' j) (m j root) root K (μ j) (δ j) (b j)
        hP hS hbudget hK hμ hδ hcard' hJ hδb hμb hrev (fun a => (hdeg a).2)
        (restrictMixing (G j) (SplitLift.vertices (J j)) (SplitLift.records (J j)) (SplitLift.symmetric (J j)) (μ j) hmix)
    refine ⟨(root, r), hr, hrB, ?_, hdistinct, (hvertex j root).2.1.1, hmB, ?_,
      (div_le_div_of_nonneg_left (div_pos (G j).Y_pos (G j).windows.length_pos).le
        (by have := hμ.trans_le hμb; positivity) hsize).trans hballSize⟩
    · intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrev e (Finset.mem_filter.mp he).2⟩
    · intro a ha
      rw [← (hdeg ⟨a, hballComp a ha⟩).1]
      exact (hvertex j a).2.1.2.1
  let p (j : ι) : V' j × ℕ := if h : ∃ p : V' j × ℕ, Ready j p.1 p.2 then h.choose
    else (Classical.choice inferInstance, 0)
  have hp : ∀ᶠ j in l, Ready j (p j).1 (p j).2 :=
    hready.mono fun j h => by simpa only [p, dite_eq_left h] using h.choose_spec
  -- Flow's transport construction uses this ball and the original split identities.
  have hf := hflow Cball C hCball l M X V' E' G' A (fun j => R j (p j).1)
    (fun j => (p j).1) (fun j => (p j).2) (fun j => m j (p j).1) T₁ ρ edgeFactor hn hGram (by
      filter_upwards [hp, hdata] with j hp hd
      obtain ⟨hr, hrS, hsym, hdist, hm, hmB, hsamp, _⟩ := hp
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hmodel, hdiam⟩ := hd
      have hmodel' : GridDSpec.ControlledModel (X j) (G' j).lattice (G' j).basis
          (Real.log (TransportSpec.scale (G' j))) := hmodel
      have hdiam' : (G' j).diameter ≤ Real.log (TransportSpec.scale (G' j)) := hdiam
      exact ⟨hr, hrS, hsym, hdist, by simpa only [pow_one] using hmodel',
        by simpa only [pow_one] using hdiam', fun a => (hvertex j a).1,
        fun e t => (hedge j e t).1, hm, hmB,
        fun a ha => ⟨hsamp a ha, (hvertex j a).2.2.2⟩⟩)
  filter_upwards [hf, hp] with j hflow hp
  exact flow_to_retained (J j) _ _ (T₁ j) (ρ j) _ hp.2.2.2.2.2.2.2 hflow

open private compareScales from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Budget
open private band_eq from MathGenome.Internal.LocalUniformity.LocalUniformity2026.CommonDenominator

set_option maxHeartbeats 1500000 in
private theorem descent_fixed_shape.{i',a',b',c',e'}
    (flow : SpectralFlowSpec.flowStatement.{i',a',b',c',e'})
    (D k d : ℕ) (hD : 1 ≤ D) (hk : 1 ≤ k) (hd : d ≤ D) :
    ∃ (bg : ℝ) (ChMin Cgroup Cgrid Cvector Cleft : ℕ),
    IsGraphExponent D delta0 bg ∧ 0 < ChMin ∧
    ∀ (Ch : ℕ), ChMin ≤ Ch →
    ∀ {ι : Type i'} (l : Filter ι) (x : ι → ℝ) (bStar BT : ℝ),
      Tendsto x l atTop → bg + 2 ≤ bStar → bStar < BT →
    ∀ {M : ι → NilpotentLieGroup.{a',b'}} {X : ∀ j, FilteredNilmanifold (M j) k}
      {V : ι → Type c'} {E : ι → Type e'} [∀ j, Fintype (V j)] [∀ j, Fintype (E j)]
      {C : PositionBounds} (G : ∀ j, ComparisonGraph (X j) d (V j) (E j) C)
      (H : ι → ℝ),
      IsLogarithmicScale l x (fun j => (G j).Y) →
      HasFixedLogPowerSize l x (fun j => (G j).windows.length) →
      (∃ cₕ : ℝ, 0 < cₕ ∧ ∀ᶠ j in l, L (x j) ^ bStar / 2 ≤ (G j).T ∧
        (G j).T ≤ L (x j) ^ BT ∧ cₕ * L (x j) ^ (10 * BT + 2) ≤ (G j).windows.length) →
    ∀ (Q₀ K : ℝ) (d₀ : ι → ℝ), 0 < Q₀ →
      (∀ᶠ j in l,
        let R := spectralEnvelope Q₀ (x j)
        GridDSpec.ControlledModel (X j) (G j).lattice (G j).basis (H j) ∧
        H j ≤ R ∧ (G j).diameter ≤ R ∧ ((G j).J₀ : ℝ) ≤ R ∧
        graphScale (G j) / R ≤ (Fintype.card (V j) : ℝ) ∧
        (Fintype.card (V j) : ℝ) ≤ K * graphScale (G j) ∧
        R⁻¹ ≤ d₀ j ∧ d₀ j ≤ density (G j) Finset.univ) →
    ∀ (μ : ι → ℝ) (Q Qmix : ℝ), 0 < Q →
      (∀ᶠ j in l, |μ j| ≤ spectralEnvelope Qmix (x j)) →
      (∀ᶠ j in l, 0 < μ j ∧ mixingEstimate (G j) (μ j)) →
      GramRequirement l D delta0 (fun j => Real.log (graphScale (G j))) (fun j => (G j).T) →
      (∀ᶠ j in l, ∃ U : Finset (V j),
        (spectralEnvelope Q (x j))⁻¹ ≤ density (G j) U / 8 ∧
        Composite (G j) U (Ch : ℝ) (Real.log (graphScale (G j)))⁻¹) →
      ∀ᶠ j in l, DescentSpec.RetainedFlow (G j) Ch Cgroup Cgrid Cvector Cleft
        (spectralEnvelope (max Q (max Qmix Q₀) + 1 + 2) (x j)) := by
  classical
  have hstructure : StructuralParametersAdmissible D k delta0 :=
    ⟨hD, hk, by norm_num [delta0, OrdinaryV89.rho0]⟩
  have hwidth : delta0 ≤ WidthSpec.delta := by
    norm_num [delta0, OrdinaryV89.rho0, WidthSpec.delta]
  obtain ⟨bg, c, C₀, hbg, _, hc, _, hterminal⟩ :=
    Budget.terminalBudget_conditional.{i'} OrdinaryV89.dyadicPrimes D k delta0 hstructure hwidth
  obtain ⟨Ch₀, Cs, hwalk⟩ := Walk.split.{a',b',c',e'} k d 5 (by norm_num)
  obtain ⟨Cgrid, hdenom⟩ :=
    SpectralDenominator.spectral_denominator.{a',b',c',e',i'} k
  obtain ⟨Cgroup, Cvector, Cleft, hflow⟩ := flow D d k Cs 1 Cgrid hD hd
  refine ⟨bg, max 1 Ch₀, Cgroup, Cgrid, Cvector, Cleft, hbg,
    lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _), ?_⟩
  intro Ch hCh ι l x bStar BT hx hbStar hBT M X V E _ _ C G H hY hh hwindow Q₀ K d₀ hQ₀ hin
    μ Q Qmix hQ hμenv hmix hGram hcomp
  let n j := graphScale (G j)
  let s j := Real.log (n j)
  let T j := (G j).T
  let K' := max 1 K
  have hK' : 0 < K' := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨hn, hseq, hspec, _⟩ := Budget.logarithmicBudget.{i'} l x
    (fun j => (G j).Y) (fun j => (G j).windows.length) hx hY hh
  have hn' : Tendsto n l atTop := hn
  have hs := Real.tendsto_log_atTop.comp hn'
  obtain ⟨cₕ, hcₕ, hwin⟩ := hwindow
  obtain ⟨hterm, _⟩ := hterminal l x (fun j => (G j).Y) (fun j => (G j).windows.length)
    T bStar BT cₕ hx hY hh hbStar hBT hcₕ hwin
  let A := max Q (max Qmix Q₀) + 1
  let b j := spectralEnvelope A (x j)
  let bsize j := spectralEnvelope (A + 2) (x j)
  have hQA : Q ≤ A := by unfold A; linarith [le_max_left Q (max Qmix Q₀)]
  have hQmixA : Qmix ≤ A := by
    unfold A
    linarith [(le_max_left Qmix Q₀).trans (le_max_right Q (max Qmix Q₀))]
  have hQ₀A : Q₀ + 1 ≤ A := by
    unfold A
    linarith [(le_max_right Qmix Q₀).trans (le_max_right Q (max Qmix Q₀))]
  have hA : 0 < A := hQ.trans_le hQA
  have hQ₀le : Q₀ ≤ A := by linarith
  have hspecb : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, |b j| ≤ s j ^ ε :=
    hspec b ⟨A, hA, Eventually.of_forall fun j => abs_of_pos (Real.exp_pos _)|>.le⟩
  have hbball := spectral_subpower hn' hspecb
  have hts : Tendsto (fun j => tStar (x j)) l atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hx))
  let p := (k + 1) * k
  have hlargeTstar := hts.eventually_ge_atTop (max 3 (p : ℝ))
  have hcompare := compareScales hx hseq
  have hbg₀ : (1100 : ℝ) < bg := (le_max_left _ _).trans_lt hbg
  have hBT₀ : 0 < BT := by linarith
  have hupper : ∀ᶠ j in l, T j ≤ s j ^ (BT + 1) := by
    filter_upwards [hcompare, hwin, hs.eventually_ge_atTop ((2 : ℝ) ^ BT)] with j hj hw hp
    have hs₂ : 2 ≤ s j := hj.1
    have hs₀ : 0 < s j := by linarith
    calc
      T j ≤ L (x j) ^ BT := hw.2.1
      _ ≤ (2 * s j) ^ BT := Real.rpow_le_rpow (by linarith [hj.2.1]) hj.2.2.1 hBT₀.le
      _ = (2 : ℝ) ^ BT * s j ^ BT := Real.mul_rpow (by norm_num) hs₀.le
      _ ≤ s j * s j ^ BT := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = s j ^ (BT + 1) := by rw [Real.rpow_add hs₀, Real.rpow_one, mul_comm]
  have hband : ∀ᶠ j in l, s j ^ bg ≤ T j ∧ T j ≤ s j ^ (BT + 1) ∧
      2 ≤ T j ∧ 0 < (primeCount (T j) : ℝ) ∧
      c * (T j / Real.log (T j)) ≤ (primeCount (T j) : ℝ) ∧
      (primeCount (T j) : ℝ) ≤ C₀ * (T j / Real.log (T j)) ∧
      s j ^ (4 : ℕ) ≤ T j := by
    filter_upwards [hterm, hupper, hs.eventually_ge_atTop 2] with j hh hu hs₂
    change 2 ≤ s j at hs₂
    have h₄ : s j ^ (4 : ℕ) ≤ T j := by
      rw [← Real.rpow_natCast]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ s j)
        (by push_cast; linarith : ((4 : ℕ) : ℝ) ≤ bg)).trans hh.1
    obtain ⟨hlo, hhi, hp⟩ := hh.2.2 true false
    change c * (T j / Real.log (T j)) ≤ ((GramSpec.primeBand (T j) true false).card : ℝ) at hlo
    change ((GramSpec.primeBand (T j) true false).card : ℝ) ≤ C₀ * (T j / Real.log (T j)) at hhi
    change s j ^ (1000 : ℝ) ≤ ((GramSpec.primeBand (T j) true false).card : ℝ) at hp
    rw [← band_eq] at hlo hhi hp
    refine ⟨hh.1, hu, ?_, (Real.rpow_pos_of_pos (by linarith) _).trans_le hp, hlo, hhi, h₄⟩
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hs₂ 4
    norm_num at this
    linarith
  -- The walk theorem is over the real scale atTop. Since log x ≤ 2 log n,
  -- this envelope for n majorizes the budget from the original scale x.
  let W n := spectralEnvelope A (n ^ (2 : ℕ))
  have hwalk' := hn'.eventually (hwalk (BT + 1) c C₀ K' C W hc hK' (envelope_walk A))
  have hlocal : ∀ᶠ j in l, ∃ δ : ℝ, 0 < δ ∧ δ⁻¹ ≤ b j ∧ Nonempty (SplitLift (G j) Ch Cs δ) := by
    filter_upwards [hcomp, hin, hband, hwalk', hlargeTstar, hcompare, hx.eventually_gt_atTop 0,
      hn'.eventually_gt_atTop 1] with j hcomp hin hband hw ht hcmp hxj hn₁
    obtain ⟨U, hδlower, hcomposite⟩ := hcomp
    obtain ⟨hmodel, hH, hdiam, hJ, _, hcard, _, _⟩ := hin
    obtain ⟨_, hThi, hT₂, _, hcpr, hCpr, hT₄⟩ := hband
    let δ := density (G j) U / 8
    have hδ : 0 < δ := (inv_pos.mpr (Real.exp_pos _)).trans_le hδlower
    have hT : 1 < T j := by linarith
    have ht₁ : 1 ≤ tStar (x j) := by linarith [le_max_left (3 : ℝ) (p : ℝ)]
    have htP : (p : ℝ) ≤ tStar (x j) := (le_max_right _ _).trans ht
    have hQb : spectralEnvelope Q (x j) ≤ b j :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht₁ hQA)
    have hRb : spectralEnvelope Q₀ (x j) ≤ b j :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht₁ hQ₀le)
    have hδb : δ⁻¹ ≤ b j :=
      (show δ⁻¹ ≤ spectralEnvelope Q (x j) from by
        have h : δ⁻¹ ≤ ((spectralEnvelope Q (x j))⁻¹)⁻¹ :=
          (inv_le_inv₀ hδ (inv_pos.mpr (Real.exp_pos _))).mpr hδlower
        rwa [inv_inv] at h).trans hQb
    have hbW : b j ≤ W (n j) :=
      envelope_le_square hA.le hxj (by linarith) hcmp.2.1 ht₁ hcmp.2.2.1
    have hdiamP : (G j).diameter ^ p ≤ W (n j) := by
      refine le_trans ?_ hbW
      calc
        _ ≤ spectralEnvelope Q₀ (x j) ^ p :=
          pow_le_pow_left₀ (by linarith [(G j).diameter_ge]) hdiam _
        _ = Real.exp ((tStar (x j) ^ Q₀) * p) := by
          rw [spectralEnvelope, ← Real.exp_nat_mul, mul_comm]
        _ ≤ b j := by
          apply Real.exp_le_exp.mpr
          calc
            _ ≤ tStar (x j) ^ Q₀ * tStar (x j) :=
              mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using htP) (by positivity)
            _ = tStar (x j) ^ (Q₀ + 1) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
            _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht₁ hQ₀A
    obtain ⟨jwalk, hjwalk⟩ := walkLength_exists (Real.log_nonneg hn₁.le) hT
    refine ⟨δ, hδ, hδb, splitLift_of_composite hcomposite hdiamP ?_⟩
    intro B Q' hsym J hdegree herr hlength
    have hcard' : (Fintype.card ↥B : ℝ) ≤ K' * n j :=
      (Nat.cast_le.mpr (card_restrict B)).trans
        (hcard.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)))
    have hrange : SpClosedSpec.CountRange (BT + 1) c C₀ W (n j) (T j) δ
        (primeCount (T j) : ℝ) (G j).J₀ jwalk :=
      ⟨hn₁, hT, hT₄, hThi, hδ, hδb.trans hbW, hJ.trans (hRb.trans hbW), hcpr, hCpr⟩
    exact hw (X j) (restrictGraph (G j) B Q' hsym) J δ (H j) jwalk rfl hcard' hrange hjwalk
      hdegree hmodel (hH.trans (hRb.trans hbW)) herr
      ((pow_le_pow_right₀ hn₁.le ((le_max_right 1 Ch₀).trans hCh)).trans hlength)
  have hGram' := (Budget.polynomialHeight l D delta0 0 n T (fun _ => 0) (fun _ => 1)
    hn' (by norm_num) (by
      filter_upwards [hband] with j h
      exact ⟨h.2.2.1, le_rfl, Nat.zero_lt_one, by simp, by simp⟩) hGram).2
  -- Use the lift witnesses on the eventual set where they are defined.
  let Good (j : ι) := ∃ δ : ℝ, 0 < δ ∧ δ⁻¹ ≤ b j ∧ Nonempty (SplitLift (G j) Ch Cs δ)
  let ι' := Subtype Good
  let l' : Filter ι' := l.comap Subtype.val
  have hι' : Tendsto (Subtype.val : ι' → ι) l' l := tendsto_comap
  let δ (j : ι') := j.property.choose
  let J (j : ι') := Classical.choice j.property.choose_spec.2.2
  have hδ (j : ι') : 0 < δ j ∧ (δ j)⁻¹ ≤ b j.val := ⟨j.property.choose_spec.1, j.property.choose_spec.2.1⟩
  have hJbound : ∀ᶠ j in l, ((G j).J₀ : ℝ) ≤ b j := by
    filter_upwards [hin, hlargeTstar] with j hj ht
    exact hj.2.2.2.1.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le
      (by linarith [le_max_left (3 : ℝ) (p : ℝ)]) hQ₀le))
  have hμbound' : ∀ᶠ j in l, μ j ≤ b j := by
    filter_upwards [hμenv, hlargeTstar] with j hj ht
    exact (le_abs_self _).trans (hj.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le
      (by linarith [le_max_left (3 : ℝ) (p : ℝ)]) hQmixA)))
  have hmodel : ∀ᶠ j in l, GridDSpec.ControlledModel (X j) (G j).lattice (G j).basis (s j) ∧
      (G j).diameter ≤ s j := by
    have h := hspec (fun j => spectralEnvelope Q₀ (x j))
      ⟨Q₀, hQ₀, Eventually.of_forall fun _ => (abs_of_pos (Real.exp_pos _)).le⟩ 1 zero_lt_one
    filter_upwards [hin, h] with j hj h
    rw [abs_of_pos (show 0 < spectralEnvelope Q₀ (x j) from Real.exp_pos _), Real.rpow_one] at h
    exact ⟨model_mono hj.1 (hj.2.1.trans h), hj.2.2.1.trans h⟩
  have hsize : ∀ᶠ j in l, 8 * b j ^ 2 ≤ bsize j := by
    filter_upwards [hlargeTstar] with j ht
    exact SpBall.enlarge_ball_envelope ((le_max_left _ _).trans ht) hA.le
      ((abs_of_pos (Real.exp_pos _)).le)
  apply on_good_indices l hlocal
  exact descend_split_family l' (fun j : ι' => G j.val) δ (fun j => μ j.val)
    (fun j => b j.val) (fun j => bsize j.val) J hK' hdenom hbg hflow
    (hn'.comp hι') (hGram.comp_tendsto hι') (hGram'.comp hι') (fun ε hε => by
      filter_upwards [hι'.eventually hJbound, hι'.eventually (hspecb ε hε)] with j hj hb
      change |b j.val| ≤ s j.val ^ ε at hb
      have hb' := (le_abs_self _).trans hb
      exact ⟨hj.trans hb', (hδ j).2.trans hb'⟩) (by
      filter_upwards [hι'.eventually hband, hι'.eventually hmix, hι'.eventually hin,
        hι'.eventually hbball, hι'.eventually hJbound, hι'.eventually hμbound',
        hι'.eventually hsize, hι'.eventually hmodel] with j ht hm hi hb hJ hμ hsize hmod
      exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, (hδ j).1, hm.1, hm.2,
        hi.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_pos (G j.val).Y_pos (G j.val).windows.length_pos).le),
        hb.1, hb.2, hJ, (hδ j).2, hμ, hsize, hmod⟩)

/-- Descent for the scale-dependent original comparison graphs, conditional on
transported flow at the adopted width. -/
theorem descent_conditional.{a,u,v,w,z}
    (flow : SpectralFlowSpec.flowStatement.{a,u,v,w,z}) :
    SpectralDescentSpec.descentStatement.{a,u,v,w,z} := by
  classical
  intro D kMax hD hkMax
  obtain ⟨bgLift, hbgLift, hLift⟩ := SpectralLift.lifting.{a,u,v,w,z} D kMax hD hkMax
  let Shape := Fin kMax × Fin (D + 1)
  let s₀ : Shape := (⟨0, hkMax⟩, ⟨0, Nat.zero_lt_succ D⟩)
  have hfinite : (Finset.univ : Finset Shape).Nonempty := ⟨s₀, Finset.mem_univ _⟩
  have hfixed (s : Shape) :=
    descent_fixed_shape.{a,u,v,w,z} flow D (s.1.val + 1) s.2.val
      hD (Nat.zero_lt_succ _) (Nat.le_of_lt_succ s.2.isLt)
  choose bg ch cg cq cv cl _hbg hch hfixed using hfixed
  let bgAll := (Finset.univ : Finset Shape).sup' hfinite bg
  let Ch := Finset.univ.sup ch
  let Cgroup := Finset.univ.sup cg
  let Cgrid := Finset.univ.sup cq
  let Cvector := Finset.univ.sup cv
  let Cleft := Finset.univ.sup cl
  have hbgAll (s : Shape) : bg s ≤ bgAll :=
    Finset.le_sup' bg (Finset.mem_univ s)
  have hCh (s : Shape) : ch s ≤ Ch := Finset.le_sup (f := ch) (Finset.mem_univ s)
  have hCh₀ : 0 < Ch := (hch s₀).trans_le (hCh s₀)
  refine ⟨max bgLift bgAll, Ch, Cgroup, Cgrid, Cvector, Cleft,
    hbgLift.trans_le (le_max_left _ _), hCh₀, ?_⟩
  intro ι l x bStar BT hx hbStar hBT shape M X V E _ _ C G H hY hh hwindow Q₀ K d₀ hQ₀ hin
  obtain ⟨μ, _, _, hμbound, _, _, hmix, _, Q, _, hQ, hGram, _, hcomp⟩ :=
    hLift l x bStar BT hx (by linarith [le_max_left bgLift bgAll]) hBT shape G H hY hh
      hwindow Q₀ K d₀ hQ₀ hin
  obtain ⟨Qmix, _, hμenv⟩ := hμbound
  let Qsize := max Q (max Qmix Q₀) + 1 + 2
  refine ⟨Q, Qsize, hQ, by dsimp [Qsize]; linarith [le_max_left Q (max Qmix Q₀)], ?_⟩
  intro hno
  have hcomp' : ∀ᶠ j in l, ∃ U : Finset (V j),
      (spectralEnvelope Q (x j))⁻¹ ≤ density (G j) U / 8 ∧
      Composite (G j) U (Ch : ℝ) (Real.log (graphScale (G j)))⁻¹ := by
    filter_upwards [hcomp (Ch : ℝ) (by exact_mod_cast hCh₀), hno] with j hj hn
    obtain ⟨U, _, hd, hc⟩ := hj hn
    exact ⟨U, hd, hc⟩
  obtain ⟨hn, _, _, _⟩ := Budget.logarithmicBudget.{a} l x
    (fun j => (G j).Y) (fun j => (G j).windows.length) hx hY hh
  have hS : Tendsto (fun j => Real.log (graphScale (G j))) l atTop :=
    Real.tendsto_log_atTop.comp hn
  let P j := DescentSpec.RetainedFlow (G j) Ch Cgroup Cgrid Cvector Cleft
    (spectralEnvelope Qsize (x j))
  have hfiber (s : Shape) : ∀ᶠ j in l, shape j = s → P j := by
    let I := {j // shape j = s}
    let l' : Filter I := l.comap Subtype.val
    have hi : Tendsto (Subtype.val : I → ι) l' l := tendsto_comap
    let X' (j : I) : FilteredNilmanifold (M j.val) (s.1.val + 1) := modelAtShape j.property (X j.val)
    let G' (j : I) : ComparisonGraph (X' j) s.2.val (V j.val) (E j.val) C :=
      graphAtShape j.property (G j.val)
    have hY' (j : I) : (G' j).Y = (G j.val).Y :=
      graphAtShape_apply j.property (G j.val) (fun _ _ g => g.Y)
    have hh' (j : I) : (G' j).windows.length = (G j.val).windows.length :=
      graphAtShape_apply j.property (G j.val) (fun _ _ g => g.windows.length)
    have hT' (j : I) : (G' j).T = (G j.val).T :=
      graphAtShape_apply j.property (G j.val) (fun _ _ g => g.T)
    have hf := hfixed s Ch (hCh s) l' (fun j => x j.val) bStar BT (hx.comp hi)
      (by linarith [(hbgAll s).trans (le_max_right bgLift bgAll)]) hBT
      G' (fun j => H j.val)
      (by
        obtain ⟨A, hA, hY⟩ := hY
        exact ⟨A, hA, by simpa only [hY'] using hi.eventually hY⟩)
      (by
        obtain ⟨A, hA, hh⟩ := hh
        exact ⟨A, hA, by simpa only [hh'] using hi.eventually hh⟩)
      (by
        obtain ⟨cₕ, hcₕ, hw⟩ := hwindow
        exact ⟨cₕ, hcₕ, by simpa only [hT', hh'] using hi.eventually hw⟩)
      Q₀ K (fun j => d₀ j.val) hQ₀
      (by
        filter_upwards [hi.eventually hin] with j hj
        let R := spectralEnvelope Q₀ (x j.val)
        have he := graphAtShape_apply j.property (G j.val) (fun _ X g =>
          GridDSpec.ControlledModel X g.lattice g.basis (H j.val) ∧
          H j.val ≤ R ∧ g.diameter ≤ R ∧ (g.J₀ : ℝ) ≤ R ∧
          graphScale g / R ≤ (Fintype.card (V j.val) : ℝ) ∧
          (Fintype.card (V j.val) : ℝ) ≤ K * graphScale g ∧
          R⁻¹ ≤ d₀ j.val ∧ d₀ j.val ≤ density g Finset.univ)
        exact he.mpr hj)
      (fun j => μ j.val) Q Qmix hQ (hi.eventually hμenv)
      (by
        filter_upwards [hi.eventually hmix] with j hj
        have he := graphAtShape_apply j.property (G j.val)
          (fun _ _ g => mixingEstimate g (μ j.val))
        exact ⟨hj.1, he.mpr hj.2⟩)
      (by simpa only [GramRequirement, Function.comp_def, hT', S, graphScale, hY', hh'] using hGram.comp_tendsto hi)
      (by
        filter_upwards [hi.eventually hcomp'] with j hj
        have he := graphAtShape_apply j.property (G j.val) (fun _ _ g =>
          ∃ U : Finset (V j.val),
            (spectralEnvelope Q (x j.val))⁻¹ ≤ density g U / 8 ∧
            Composite g U (Ch : ℝ) (Real.log (graphScale g))⁻¹)
        exact he.mpr hj)
    have hf' : ∀ᶠ j : I in l', P j.val := by
      filter_upwards [hf, hi.eventually (hS.eventually_ge_atTop 1),
        hi.eventually (hn.eventually_ge_atTop 1)] with j hj hs hn
      have ht := graphAtShape_apply j.property (G j.val) (fun _ _ g =>
        DescentSpec.RetainedFlow g Ch (cg s) (cq s) (cv s) (cl s)
          (spectralEnvelope Qsize (x j.val)))
      exact retainedFlow_mono hs hn
        (Finset.le_sup (f := cg) (Finset.mem_univ s))
        (Finset.le_sup (f := cq) (Finset.mem_univ s))
        (Finset.le_sup (f := cv) (Finset.mem_univ s))
        (Finset.le_sup (f := cl) (Finset.mem_univ s)) (ht.mp hj)
    change (∀ᶠ j : I in l.comap Subtype.val, P j.val) at hf'
    rw [eventually_comap] at hf'
    exact hf'.mono fun j hj hshape => hj ⟨j, hshape⟩ rfl
  filter_upwards [Filter.eventually_all.mpr hfiber] with j hj
  exact hj (shape j) rfl

end

end OrdinaryV89.SpectralDescent

universe v8_closure_b74c5081f05bec3a_u0 v8_closure_b74c5081f05bec3a_u1 v8_closure_b74c5081f05bec3a_u2 v8_closure_b74c5081f05bec3a_u3 v8_closure_b74c5081f05bec3a_u4
theorem _root_.«OrdinaryV89».«SpectralDescent».«descent» : _root_.«OrdinaryV89».«SpectralDescentSpec».«descentStatement».{v8_closure_b74c5081f05bec3a_u0, v8_closure_b74c5081f05bec3a_u1, v8_closure_b74c5081f05bec3a_u2, v8_closure_b74c5081f05bec3a_u3, v8_closure_b74c5081f05bec3a_u4} :=
  @_root_.«OrdinaryV89».«SpectralDescent».«descent_conditional».{v8_closure_b74c5081f05bec3a_u0, v8_closure_b74c5081f05bec3a_u1, v8_closure_b74c5081f05bec3a_u2, v8_closure_b74c5081f05bec3a_u3, v8_closure_b74c5081f05bec3a_u4} (@_root_.«OrdinaryV89».«SpectralFlow».«flow».{v8_closure_b74c5081f05bec3a_u0, v8_closure_b74c5081f05bec3a_u1, v8_closure_b74c5081f05bec3a_u2, v8_closure_b74c5081f05bec3a_u3, v8_closure_b74c5081f05bec3a_u4})
