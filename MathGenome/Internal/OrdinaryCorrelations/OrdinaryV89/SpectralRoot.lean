import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralRoot
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralGapScale
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralKernel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Flow
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SpectralGapScale
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SpectralKernel
open Filter
open LocalUniformity FlowSpec SpInvariantSpec SpKernelSpec SpGapsSpec

namespace OrdinaryV89.SpectralRoot

universe a u v

open private remainingMass recordMass remainingMass_threshold remainingMass_scale
  remainingMass_kernel retainedList_mono admissibleScale_mono scaleLoss_le kernelLoss_le
  controlled_factor_product rootFlow_split rootFlow_weaken central_rootFlow zero_rootFlow
  state_filter bounds_filter ambient_laws selected_bounds advance_kernel lieDimension_unique
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Flow
open private ambientSubgroupHeight
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpInvariant

private theorem enlarge_bounds {ι : Type a} {l : Filter ι} {R : RootData.{a,u,v} ι}
    {A : DescentData R} {b c : ℕ → ℕ} {m H : ℕ}
    (hN : Tendsto R.scale l atTop) (hle : ∀ j, b j ≤ c j)
    (h : StateBounds l R A b m H) : StateBounds l R A c m H := by
  have hS := (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1
  have liftControl {J : ι → Type} {f : (i : ι) → J i → ℝ → (R.group i).G}
      (hf : ControlledWith l R b f) : ControlledWith l R c f := by
    intro C hC j
    filter_upwards [hS, hf C hC j] with i hi hj x t ht n
    exact ⟨(hj x t ht n).1, (hj x t ht n).2.trans (pow_le_pow_right₀ hi (hle j))⟩
  refine ⟨h.1, liftControl h.2.1, liftControl h.2.2.1, ?_⟩
  filter_upwards [hS, h.2.2.2] with i hi hb
  have hp := pow_le_pow_right₀ hi (hle 0)
  obtain ⟨hs, ⟨hr, W, e, Y, he, hY⟩, hv⟩ := hb
  have height {x : ℝ} : RationalEntryHeightAtMost x (logScale R i ^ b 0) →
      RationalEntryHeightAtMost x (logScale R i ^ c 0) :=
    fun ⟨q, heq, hq⟩ => ⟨q, heq, hq.trans hp⟩
  exact ⟨fun x y z => height (hs x y z), ⟨hr, W, e, Y, he, fun j n => height (hY j n)⟩,
    hv.trans hp⟩

private theorem terminate_zero (d k f : ℕ) (b : ℕ → ℕ)
    (hb : Monotone b) (hb₀ : 1 ≤ b 0) :
    ∃ L : ℕ → ℕ, ∀ {ι : Type a} {l : Filter ι} {R : RootData.{a,u,v} ι}
      {A : DescentData R} {m H : ℕ},
      R.dimension = d → R.filtrationDegree = k → A.factorCount = f →
      IsDescentState l R A → StateBounds l R A b m H →
      (∀ᶠ i in l, HasLieDimension R i (A.subgroup i) 0) → RootFlow l R 0 0 L := by
  obtain ⟨L, hprod⟩ := controlled_factor_product Chart.multiplication k d f b hb hb₀
  refine ⟨L, ?_⟩
  intro ι l R A m H hd hk hf hA hBounds hDim
  have hGeom i : (R.group i).lowerCentral (k + 1) = ⊥ ∧
      (∀ x, (R.group i).exp ((R.group i).log x) = x) ∧ (R.group i).log 1 = 0 := by
    simpa only [hk] using (ambient_laws R i).2.2
  exact zero_rootFlow hA (fun i => ⟨(ambient_laws R i).1, (ambient_laws R i).2.1⟩) hDim
    (hprod A hd hf hA.1.1 hGeom (hBounds.2.2.2.mono fun _ h => h.1) hBounds.2.1)

/-- The induction runs with separate counters for completed kernel drops and remaining
dimension. The width in every Gram hypothesis is the adopted width. -/
private theorem descend
    (selectScale : SpectralGapScaleSpec.selectScaleStatement.{a})
    (kernel : SpectralKernelSpec.kernelDescentStatement.{a,u,v})
    (D d k : ℕ) (hD : 1 ≤ D) (remaining : ℕ) :
    ∀ (drops f m H : ℕ) (b : ℕ → ℕ), drops + remaining ≤ D → Monotone b → 1 ≤ b 0 →
    ∃ (G V : ℕ) (L : ℕ → ℕ), ∀ Cg : ℝ, 1 ≤ Cg → ∃ B₀ : ℝ, 1 ≤ B₀ ∧
      ∀ (B : ℝ), B₀ ≤ B →
      ∀ {ι : Type a} (l : Filter ι) (R : RootData.{a,u,v} ι) (A : DescentData R),
        R.dimension = d → R.filtrationDegree = k → A.factorCount = f →
        IsDescentState l R A → StateBounds l R A b m H →
        SpScaleSpec.GramRequirement l D delta0 (logScale R) R.primeScale →
        (∀ᶠ i in l, IsRetainedList Cg (R.scale i) (R.primeScale i)
          (R.radius i) (R.positions i) (R.records i)) →
        (∀ᶠ i in l, (∃ e ≤ remaining, HasLieDimension R i (A.subgroup i) e) ∧
          |A.center i| ≤ Cg * R.radius i ∧
          remainingMass B (logScale R i) (recordMass R i) drops drops ≤
            ((A.retained i).card : ℝ)) →
        RootFlow l R G V L := by
  classical
  induction remaining with
  | zero =>
    intro drops f m H b _ hb hb₀
    obtain ⟨L, hzero⟩ := terminate_zero.{a,u,v} d k f b hb hb₀
    refine ⟨0, 0, L, fun _ _ => ⟨1, le_rfl, ?_⟩⟩
    intro B hB ι l R A hd hk hf hA hBounds hGram hList hCurrent
    apply hzero hd hk hf hA hBounds
    filter_upwards [hCurrent] with i hi
    obtain ⟨e, he, hdim⟩ := hi.1
    simpa only [Nat.eq_zero_of_le_zero he] using hdim
  | succ remaining ih =>
    intro drops f m H b hsteps hb hb₀
    obtain ⟨Lzero, hzero⟩ := terminate_zero.{a,u,v} d k f b hb hb₀
    let bs (j : ℕ) := j + b j
    have hbs : Monotone bs := fun x y hxy => Nat.add_le_add hxy (hb hxy)
    have hbs₀ : 1 ≤ bs 0 := by simpa [bs] using hb₀
    obtain ⟨C, hC, hkernel⟩ := kernel d k m f
    let step (j : ℕ) := C j * (1 + bs j + SpScaleSpec.a0 D + SpScaleSpec.A1 D + SpScaleSpec.K0 D)
    let next (j : ℕ) := (Finset.range (j + 1)).sup step
    let m' := C 0 * (m + 1)
    let H' := C 0 * (1 + H)
    have hstep (j : ℕ) : bs j ≤ step j := by
      calc
        bs j ≤ 1 * (1 + bs j + SpScaleSpec.a0 D + SpScaleSpec.A1 D + SpScaleSpec.K0 D) := by omega
        _ ≤ step j := Nat.mul_le_mul_right _ (hC j)
    have hnext (j : ℕ) : step j ≤ next j :=
      Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self j))
    have hmono : Monotone next := fun _ _ h => Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))
    obtain ⟨G₁, V₁, L₁, hContinue⟩ :=
      ih (drops + 1) (f + 1) m' H' next (by omega) hmono ((hbs₀.trans (hstep 0)).trans (hnext 0))
    refine ⟨max (step 0) G₁, max H' V₁, fun j => max (Lzero j) (max (step j) (L₁ j)), ?_⟩
    intro Cg hCg
    obtain ⟨Cscale, loss, _, hloss, hselect⟩ :=
      selectScale D Cg Cg hD hCg (zero_le_one.trans hCg)
    let K := max Cg Cscale
    obtain ⟨ρ, K₁, K₂, hρ, _, _, hkernel⟩ :=
      hkernel D bs H K hD hbs hbs₀ (hCg.trans (le_max_left ..))
    obtain ⟨B₁, hB₁, hContinue⟩ := hContinue Cg hCg
    let B₀ := max B₁ (max loss⁻¹ ρ⁻¹)
    refine ⟨B₀, hB₁.trans (le_max_left ..), ?_⟩
    intro B hB ι l R A hd hk hf hA hBounds hGram hList hCurrent
    have hBB₁ : B₁ ≤ B := (le_max_left ..).trans hB
    have hBpos : 1 ≤ B := hB₁.trans hBB₁
    have hBloss : loss⁻¹ ≤ B := ((le_max_left ..).trans (le_max_right B₁ _)).trans hB
    have hBρ : ρ⁻¹ ≤ B := ((le_max_right ..).trans (le_max_right B₁ _)).trans hB
    let Z : Set ι := {i | HasLieDimension R i (A.subgroup i) 0}
    apply rootFlow_split (I := Z)
    · have hZ : ∀ᶠ i in l ⊓ 𝓟 Z, HasLieDimension R i (A.subgroup i) 0 :=
        eventually_inf_principal.mpr (Eventually.of_forall fun _ hz => hz)
      refine rootFlow_weaken (hA.1.1.mono_left inf_le_left) (Nat.zero_le _) (Nat.zero_le _)
        (fun j => le_max_left _ _) ?_
      exact hzero hd hk hf (state_filter inf_le_left hA) (bounds_filter inf_le_left hBounds) hZ
    let lp := l ⊓ 𝓟 Zᶜ
    have hp : lp ≤ l := inf_le_left
    have hAp := state_filter hp hA
    have hBoundsP := bounds_filter hp hBounds
    have hCurrentP := hCurrent.filter_mono hp
    have hListP := hList.filter_mono hp
    have hGramP := Asymptotics.IsLittleO.mono hGram hp
    have hNotZero : ∀ᶠ i in lp, i ∈ Zᶜ :=
      eventually_inf_principal.mpr (Eventually.of_forall fun _ hi => hi)
    have hThreshold := remainingMass_threshold SpSelect.descentBudget R hAp.1.1 hD hBpos
    have hSelectPoint := hselect lp R.scale R.primeScale R.radius R.vertices R.positions
      R.records hAp.1.1 hGramP hListP
    let Selected (i : ι) (ε U : ℝ) (F : Finset (Record (R.vertices i))) : Prop :=
        IsRetainedList K (R.scale i) (R.primeScale i) (R.radius i) (R.positions i) F ∧
        (IsSelectionScale D K (R.scale i) (R.radius i) (A.center i) ε U ∧
          F ⊆ A.retained i ∧
          ∀ e ∈ F, normalizedGap (R.scale i) (R.positions i) (A.center i) ε U e ∈ Set.Icc (1 : ℝ) 2) ∧
        loss / Real.log (logScale R i) * ((A.retained i).card : ℝ) ≤ (F.card : ℝ)
    have hChoices : ∀ᶠ i in lp, ∃ ε U F, Selected i ε U F := by
      filter_upwards [hSelectPoint, hCurrentP, hAp.2.2.2.2.2.2.2, hThreshold, hListP]
        with i hsel hc ha ht hl
      have hDensity := (ht drops drops (by omega) (by omega)).trans hc.2.2
      obtain ⟨ε, U, F, hscale, hsub, hnorm, hcount⟩ :=
        hsel (A.retained i) ha.2.1 hDensity (A.center i) hc.2.1
      exact ⟨ε, U, F, retainedList_mono hl (le_max_left ..) (hsub.trans ha.2.1),
        ⟨admissibleScale_mono hscale (le_max_right ..) (zero_le_one.trans hl.2.2.2.2.1),
          hsub, fun e he => (hnorm e he).2⟩, hcount⟩
    have chooseSelected (i : ι) :
        ∃ ε U F, (∃ ε₀ U₀ F₀, Selected i ε₀ U₀ F₀) → Selected i ε U F := by
      by_cases h : ∃ ε₀ U₀ F₀, Selected i ε₀ U₀ F₀
      · obtain ⟨ε, U, F, hF⟩ := h
        exact ⟨ε, U, F, fun _ => hF⟩
      · exact ⟨1, 1, ∅, fun hs => (h hs).elim⟩
    choose ε U F hSelected using chooseSelected
    have hPick : ∀ᶠ i in lp, Selected i (ε i) (U i) (F i) := hChoices.mono hSelected
    let A₁ := selectedData A ε F
    have hSel := hPick.mono fun _ h => h.2.1
    have hA₁ : IsDescentState lp R A₁ :=
      (SpInvariant.select lp R A D ε U F hAp ⟨K, hSel⟩).1
    have hBounds₁ : StateBounds lp R A₁ bs m H := selected_bounds hAp.1 hBoundsP hSel
    have hS := (Real.tendsto_log_atTop.comp hAp.1.1).eventually_gt_atTop 1
    have hMass₁ : ∀ᶠ i in lp, remainingMass B (logScale R i) (recordMass R i) (drops + 1) drops
        ≤ ((F i).card : ℝ) := by
      filter_upwards [hCurrentP, hPick, hS] with i hc hF hs
      exact remainingMass_scale hBpos hs hc.2.2
        (scaleLoss_le hloss hBloss hs (by positivity) hF.2.2)
    have hTest : ∀ᶠ i in lp,
        IsCharacterTestList D K (R.scale i) (R.primeScale i) (R.radius i) (R.positions i)
          (A₁.center i) (A₁.sign i) (U i) (A₁.retained i) ∧
        ∃ e, HasLieDimension R i (A₁.subgroup i) (e + 1) := by
      filter_upwards [hPick, hThreshold, hMass₁, hCurrentP, hNotZero] with i hF ht hm hc hz
      refine ⟨⟨hF.1, hF.2.1.1, (ht (drops + 1) drops (by omega) (by omega)).trans hm,
        hF.2.1.2.2⟩, ?_⟩
      obtain ⟨e, _, he⟩ := hc.1
      cases e with
      | zero => exact (hz he).elim
      | succ e => exact ⟨e, he⟩
    obtain ⟨I, hCentral, hKernel⟩ :=
      hkernel lp R A₁ U hd hk hf hA₁ hBounds₁ hGramP hTest
    apply rootFlow_split (I := I)
    · exact rootFlow_weaken (hAp.1.1.mono_left inf_le_left) (le_max_left ..)
        (le_max_left ..) (fun j => (le_max_left ..).trans (le_max_right ..))
        (central_rootFlow hCentral)
    let l₂ := lp ⊓ 𝓟 Iᶜ
    have h₂ : l₂ ≤ lp := inf_le_left
    have hBounds₂ := bounds_filter h₂ hBounds₁
    obtain ⟨A₂, hf₂, hA₂, ha₂, hOut⟩ :=
      advance_kernel (state_filter h₂ hA₁) hBounds₂.2.1 hstep hKernel
    refine rootFlow_weaken hA₂.1.1 (le_max_right ..) (le_max_right ..)
      (fun j => (le_max_right ..).trans (le_max_right ..)) ?_
    refine hContinue B hBB₁ l₂ R A₂ hd hk (hf₂.trans (congrArg (· + 1) hf)) hA₂
      (enlarge_bounds hA₂.1.1 hnext ha₂)
      (Asymptotics.IsLittleO.mono hGramP h₂) (hListP.filter_mono h₂) ?_
    filter_upwards [hOut, hCurrentP.filter_mono h₂, hMass₁.filter_mono h₂, hListP.filter_mono h₂,
      hA₂.2.2.2.2.2.2.2] with i ho hc hm hl ha
    obtain ⟨_, hLoss₂, ⟨e, hOld, hNew⟩, ref, href, hcenter⟩ := ho
    obtain ⟨old, hOldBound, hOldDim⟩ := hc.1
    have hdim := lieDimension_unique hOld hOldDim (ambient_laws R i).2.1
    refine ⟨⟨e, by omega, hNew⟩, ?_, remainingMass_kernel hBpos hm
      (kernelLoss_le hρ hBρ (by positivity) hLoss₂)⟩
    rw [hcenter]
    exact hl.2.2.2.2.2.2.2.2.2.2 ref (ha.2.1 href)

/-- Start the fixed-width descent in the ambient group with the original orientation. -/
theorem root_flow_conditional.{w,u',v'}
    (selectScale : SpectralGapScaleSpec.selectScaleStatement.{w})
    (kernel : SpectralKernelSpec.kernelDescentStatement.{w,u',v'}) :
    SpectralRootSpec.rootFlowStatement.{w,u',v'} := by
  intro D d k m H b hD hdD hb hb₀
  obtain ⟨G, V, L, hrun⟩ := descend selectScale kernel D d k hD d 0 0 m H b
    (by omega) hb hb₀
  refine ⟨G, V, L, ?_⟩
  intro Cg hCg
  obtain ⟨B, _, hrun⟩ := hrun Cg hCg
  intro ι l R E η hd hk hN hGram hRoot hPoly hError hHeight hId
  let A := initialData R E η
  have hScale : IsRootScale l R :=
    ⟨hN, ⟨Cg, hRoot.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩,
      b 0, hHeight.mono fun _ h => h.1⟩
  have hA : IsDescentState l R A :=
    SpInvariant.initialize l R E η hScale ⟨m, H, hPoly⟩ ⟨b 0, hHeight.mono fun _ h => h.2⟩
      (fun C hC j => ⟨b j, hError C hC j⟩) hId
  have hS := (Real.tendsto_log_atTop.comp hN).eventually_ge_atTop 1
  have hBounds : StateBounds l R A b m H := by
    refine ⟨hPoly, fun _ _ _ => Eventually.of_forall fun _ e => Fin.elim0 e, hError, ?_⟩
    filter_upwards [hS, hHeight] with i hi h
    obtain ⟨hr, W, e, Y, he, hY⟩ := ambientSubgroupHeight (R.basis i)
    refine ⟨h.1, ⟨hr, W, e, Y, he, ?_⟩, h.2⟩
    intro j z
    obtain ⟨r, hr, hbnd⟩ := hY j z
    exact ⟨r, hr, hbnd.trans (one_le_pow₀ hi)⟩
  apply hrun B le_rfl l R A hd hk rfl hA hBounds hGram (hRoot.mono fun _ h => h.1)
  filter_upwards [hRoot] with i hi
  have hdim : HasLieDimension R i (A.subgroup i) d := by
    refine ⟨⊤, ?_, ?_⟩
    · ext g
      constructor
      · intro _
        exact ⟨(R.group i).log g, by simp, (Bch.diffeomorphism (R.group i)).2.1 g⟩
      · intro _
        exact Subgroup.mem_top _
    · change Module.finrank ℝ (⊤ : Submodule ℝ (R.group i).Algebra) = d
      rw [finrank_top]
      simpa [hd] using Module.finrank_eq_card_basis (R.basis i).basis
  refine ⟨⟨d, le_rfl, hdim⟩, ?_, ?_⟩
  · simpa [A, initialData] using
      mul_nonneg (zero_le_one.trans hCg) (zero_le_one.trans hi.1.2.2.2.2.1)
  · simpa [A, initialData, remainingMass, recordMass, mul_assoc] using hi.2.2.2

/-- The common root flow obtained with the fixed-width gap and kernel estimates. -/
theorem root_flow : SpectralRootSpec.rootFlowStatement.{a,u,v} :=
  root_flow_conditional SpectralGapScale.select_scale SpectralKernel.kernel_descent

end OrdinaryV89.SpectralRoot
