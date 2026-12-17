import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TowerHaar
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FixedPhase
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WindowIndependence
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WeakCompact
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Atoms
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseUnique
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResetCutoff
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Zoom
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Shift

import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FixedPhase
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TowerFamily
open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.TowerHaar

open ShiftSpec ApproximationSpec DecisionDataSpec NoiseSpec NoiseDataSpec
open PolynomialSpec PhaseModelSpec ReadPhaseSpec PowerCutsSpec ZoomSpec TowerFamilySpec
open TowerHaarSpec

noncomputable section

open private circleAdmissible from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseUnique
open private probabilityMapComp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PoweredWord

private theorem positiveCutoffs {N : ℕ → Positive}
    (h : Tendsto (fun j => (N j : ℕ)) atTop atTop) : Tendsto N atTop atTop :=
  tendsto_atTop.2 fun n => (h.eventually_ge_atTop (n : ℕ)).mono fun _ hj => hj

private theorem cutoffCluster_iff {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    (x : Positive → E) (y : E) : y ∈ cutoffClusterSet x ↔ MapClusterPt y atTop x := by
  constructor
  · rintro ⟨N, hN, h⟩
    exact h.mapClusterPt.of_comp (positiveCutoffs hN)
  · intro h
    have hs : MapClusterPt y atTop (x ∘ OrderIso.pnatIsoNat.symm) := by
      rwa [mapClusterPt_comp, OrderIso.map_atTop]
    obtain ⟨σ, hσ, hlim⟩ := hs.tendsto_subseq
    exact ⟨Nat.succPNat ∘ σ,
      tendsto_atTop_mono (fun j => Nat.le_succ (σ j)) hσ.tendsto_atTop, hlim⟩

private theorem fullOrOtherLimit (g : Phase) :
    IsFullShiftLimit g.circleExtend (PhaseModelSpec.phaseModelLaw .haar) ∨
      ∃ X ∈ shiftLimitSet g.circleExtend, X ≠ PhaseModelSpec.phaseModelLaw .haar := by
  classical
  by_cases hh : IsFullShiftLimit g.circleExtend (PhaseModelSpec.phaseModelLaw .haar)
  · exact Or.inl hh
  · right
    by_contra! hn
    apply hh
    apply tendsto_nhds_of_unique_mapClusterPt
    intro X hx
    exact hn X ((cutoffCluster_iff _ _).2 hx)

private theorem haarMarginal_implies_exactTrivial
    (positive : FixedPhaseSpec.positiveGeneratorStatement) (g : Phase)
    {X : ProcessLaw Circle} (hX : X ∈ shiftLimitSet g.circleExtend)
    (hhaar : X.map (fun x => x (0 : ℤ)) = ShiftLimits.ProcessSpec.circleHaar) :
    ApproximationSpec.exactPowers g = {0} := by
  classical
  by_contra hn
  obtain ⟨G, hG⟩ := ApproximationAlgebra.exactPowersSubgroup g
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top G).mp G.isAddCyclic
  have ha0 : a ≠ 0 := by
    intro hz
    apply hn
    rw [← hG, ← ha, hz]
    simp
  let e : Positive := ⟨a.natAbs, Int.natAbs_pos.mpr ha0⟩
  have he : ApproximationSpec.exactPowers g = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ) := by
    rw [← hG, ← ha]
    exact congrArg (fun S : AddSubgroup ℤ => (S : Set ℤ)) (Int.zmultiples_natAbs a).symm
  have hm : ((e : ℕ) : ℤ) ∈ ApproximationSpec.exactPowers g := by
    rw [he]
    exact AddSubgroup.mem_zmultiples _
  obtain ⟨χ, w, t, hdata⟩ := hm
  have hp : IsExactPretence (g ^ (e : ℕ)) χ w t := by simpa only [zpow_natCast] using hdata
  change X ∈ ShiftSpec.shiftLimitSet g.circleExtend at hX
  rw [(positive.1 g e χ w t he hp).1] at hX
  obtain ⟨η, hη, rfl⟩ := hX
  exact (phaseModelOneSiteHaar (.fixed e χ w t η) ⟨hp.1, hη⟩ 0).mp hhaar

private theorem frequencyDiverges {d : Positive} {β : ℝ} {N : ℕ → Positive}
    {t : ℕ → ℝ} (h : HasPolynomialScale d β N t) :
    Tendsto (fun j => |t j|) atTop atTop := by
  apply tendsto_atTop_mono (f := fun j => |t j| / ((N j : ℕ) : ℝ) ^ ((d : ℕ) - 1)) _ h.1
  intro j
  have hone : (1 : ℝ) ≤ (N j : ℕ) := by exact_mod_cast (N j).property
  exact div_le_self (abs_nonneg _) (one_le_pow₀ hone)

private theorem cutDiverges {N M : ℕ → Positive} {a : PartSize} (h : IsPowerCut N M a) :
    Tendsto (fun j => (M j : ℕ)) atTop atTop := by
  have hR : Tendsto (fun j => Real.log (N j : ℕ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp h.1)
  have hlog := h.2.2.pos_mul_atTop a.property.1 hR
  have hM : Tendsto (fun j => Real.log (M j : ℕ)) atTop atTop := by
    apply hlog.congr'
    filter_upwards [hR.eventually_gt_atTop 0] with j hj
    exact div_mul_cancel₀ _ (ne_of_gt hj)
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine tendsto_atTop_mono (f := fun j => Real.log (M j : ℕ)) ?_ hM
  intro j
  have hp : (0 : ℝ) < (M j : ℕ) := by exact_mod_cast (M j).property
  linarith [Real.log_le_sub_one_of_pos hp]

private theorem nonergodicMoving {b l : Positive} {χ : ResidueSpec.ModelCharacter}
    {w : Phase} {v : ℝ} {ρ : ProbabilityMeasure Circle}
    (ha : IsAdmissiblePhaseModel (.moving b χ w l v ρ)) :
    ¬ Ergodic (shift : Path Circle → Path Circle)
        (PhaseModelSpec.phaseModelLaw (.moving b χ w l v ρ) : Measure (Path Circle)) := by
  intro he
  let a := PhaseModelData.moving b χ w l v ρ
  let c := ComplexModelSpec.ComplexModelData.nonzero ∅ (fun _ => 0) 0 a
  have hc : ComplexModelSpec.IsAdmissibleComplexModel c := circleAdmissible a ha
  have hmap : MeasurePreserving (fun (x : Path Circle) h => (x h : ℂ))
      (PhaseModelSpec.phaseModelLaw a : Measure (Path Circle))
      (ComplexModelSpec.complexModelLaw c : Measure (Path ℂ)) := by
    refine ⟨by fun_prop, ?_⟩
    change _ = (ComplexModelSpec.complexModelLaw (.nonzero ∅ (fun _ => 0) 0 a) : Measure (Path ℂ))
    rw [phaseModelEmptyMask a, ProbabilityMeasure.toMeasure_map]
  exact (Atoms.atoms c hc).2.1.mp
    (hmap.ergodic_of_ergodic_semiconj he (by fun_prop) (fun _ => rfl))

private theorem movingTowerOfOtherLimit (tower : towerFamilyStatement)
    (g : Phase) (hg : ApproximationSpec.exactPowers g = {0})
    {X : ProcessLaw Circle} (hX : X ∈ shiftLimitSet g.circleExtend)
    (hne : X ≠ PhaseModelSpec.phaseModelLaw .haar) : HasMovingTower g := by
  obtain ⟨N, hN, hlim⟩ := hX
  obtain ⟨σ, a, _, _, _, heq, _, hdata⟩ :=
    phaseNecessity g N X ⟨hN, hlim⟩
  cases a with
  | haar => exact (hne heq).elim
  | fixed r χ w t η =>
    have hm : ((r : ℕ) : ℤ) ∈ ApproximationSpec.exactPowers g :=
      ⟨χ, w, t, by simpa only [zpow_natCast] using hdata.1⟩
    rw [hg, Set.mem_singleton_iff] at hm
    exact (r.ne_zero (by exact_mod_cast hm)).elim
  | moving r χ w d β ν =>
    obtain ⟨s, hs, hscale, _, _⟩ := hdata
    obtain ⟨τ, ξ, R, b, ψ, t, u, centre, marks, _, hξ, _, _, _, hd, hgrp, hb, ht, hpow⟩ :=
      resetCutoff g r (N ∘ σ) χ s hg hs (frequencyDiverges hscale)
    obtain ⟨J, ρ, hJ, hρ, hfam, hfourier⟩ := tower g R b r ξ ψ t u centre marks
      hg hξ hd hgrp hb ht hpow
    refine ⟨R, b, ξ, ψ, t, u, centre, marks, J, ρ, hξ, hd, hgrp,
      ⟨r, hb, ht, hpow⟩, hJ, hρ, ?_, hfourier⟩
    obtain ⟨_, _, _, hw, _, _, hmarks⟩ := hpow
    filter_upwards [hfam] with l hl
    intro v hv
    have hnoise : ρ (towerScale l) ∈ circleNoise := by
      obtain ⟨κ, hκ, Q, hdis, hsum, hrep⟩ := hρ (towerScale l)
      apply noiseRepresentationMemCircleNoise _
      exact ⟨zoomIntensity (towerScale l) marks.intensity, marks.jump, 1, κ, hκ, Q, J,
        zoomAdmissible _ _ hmarks.1, hdis, hsum, hJ, hrep⟩
    have hadm : IsAdmissiblePhaseModel (.moving b ψ u l v (ρ (towerScale l))) :=
      ⟨hw, hnoise, hl.1⟩
    obtain ⟨M, hM, hcut, hsc, hconv⟩ := hl.2 v hv
    exact ⟨hadm, nonergodicMoving hadm, WindowIndependence.movingWindow b ψ u l v _,
      M, hM, hcut, hsc, cutDiverges hcut, hconv⟩

private theorem residuePhaseObserved (f : Phase) (N : Positive) :
    (residuePhaseEmpirical f N).map Prod.snd = empiricalLaw f.circleExtend N := by
  unfold residuePhaseEmpirical residuePhaseMarginal
  rw [probabilityMapComp _ (by fun_prop) measurable_snd]
  exact markedMarginal f.circleExtend N

private theorem haarLimitOfTower {g : Phase} (h : HasMovingTower g) :
    PhaseModelSpec.phaseModelLaw .haar ∈ shiftLimitSet g.circleExtend := by
  obtain ⟨R, b, ξ, χ, t, w, centre, m, J, ρ, _, _, _, _, _, _, hfam, _⟩ := h
  obtain ⟨l₀, hl₀⟩ := eventually_atTop.1 hfam
  let d : ℕ → Positive := fun j => l₀ + j.succPNat
  have hd : Tendsto (fun j => (d j : ℕ)) atTop atTop := by
    exact tendsto_atTop_mono (fun j => by simp [d]; omega) tendsto_id
  let a : ℕ → PhaseModelData := fun j => .moving b χ w (d j) 0 (ρ (towerScale (d j)))
  have ha : ∀ j, PhaseModelSpec.phaseModelLaw (a j) ∈ shiftLimitSet g.circleExtend := by
    intro j
    have hle : l₀ ≤ d j := by change (l₀ : ℕ) ≤ (d j : ℕ); simp [d]
    obtain ⟨_, _, _, M, _, _, _, hM, hconv⟩ := hl₀ (d j) hle 0 (Or.inr rfl)
    refine ⟨M, hM, ?_⟩
    have hp : (residuePhaseMarginal (PhaseModelSpec.phaseModelMarkedLaw (a j))).map Prod.snd =
        PhaseModelSpec.phaseModelLaw (a j) := by
      unfold residuePhaseMarginal PhaseModelSpec.phaseModelLaw
      rw [probabilityMapComp _ (by fun_prop) measurable_snd]
      rfl
    have hm := (ProbabilityMeasure.continuous_map continuous_snd).tendsto
      (residuePhaseMarginal (PhaseModelSpec.phaseModelMarkedLaw (a j)))
    simpa only [Function.comp_def, residuePhaseObserved, hp] using hm.comp hconv
  have hclosed : IsClosed (shiftLimitSet g.circleExtend) := by
    convert (isClosed_setOfPred_clusterPt
      (f := Filter.map (empiricalLaw g.circleExtend) atTop)) using 1
    exact Set.ext fun X => cutoffCluster_iff _ _
  exact hclosed.mem_of_tendsto
    (WindowIndependence.movingConvergence (fun _ => b) (fun _ => χ) (fun _ => w) d
      (fun _ => 0) (fun j => ρ (towerScale (d j))) hd)
    (Eventually.of_forall ha)

private theorem markedHaarOfOrdinary {g : Phase}
    (h : PhaseModelSpec.phaseModelLaw .haar ∈ shiftLimitSet g.circleExtend) :
    ∃ N : ℕ → Positive,
      IsMarkedShiftLimitAlong (fun _ => g.circleExtend) N (PhaseModelSpec.phaseModelMarkedLaw .haar) := by
  obtain ⟨N, hN, hconv⟩ := h
  obtain ⟨σ, a, _, horder, hadm, _, hmarked, _⟩ :=
    phaseNecessity g N (PhaseModelSpec.phaseModelLaw .haar) ⟨hN, hconv⟩
  have hzero : PowerIndexSpec.powerIndex (PhaseModelSpec.phaseModelLaw .haar) = 0 :=
    phaseModelPowerIndex .haar trivial
  rw [hzero] at horder
  cases a with
  | haar => exact ⟨N ∘ σ, hmarked⟩
  | fixed r χ w t η => exact (r.ne_zero horder).elim
  | moving r χ w d β ρ => exact (r.ne_zero horder).elim

theorem towerHaar_conditional
    (positive : FixedPhaseSpec.positiveGeneratorStatement)
    (tower : towerFamilyStatement) : towerHaarStatement := by
  intro g
  have hforward (hg : ApproximationSpec.exactPowers g = {0}) :
      PhaseModelSpec.phaseModelLaw .haar ∈ shiftLimitSet g.circleExtend ∧
      (IsFullShiftLimit g.circleExtend (PhaseModelSpec.phaseModelLaw .haar) ∨ HasMovingTower g) := by
    rcases fullOrOtherLimit g with hf | ⟨X, hX, hne⟩
    · refine ⟨⟨Nat.succPNat, tendsto_atTop_mono Nat.le_succ tendsto_id, ?_⟩, Or.inl hf⟩
      exact hf.comp (OrderIso.pnatIsoNat.symm.tendsto_atTop)
    · have hm := movingTowerOfOtherLimit tower g hg hX hne
      exact ⟨haarLimitOfTower hm, Or.inr hm⟩
  have hsite : (PhaseModelSpec.phaseModelLaw .haar).map (fun x => x (0 : ℤ)) =
      ShiftLimits.ProcessSpec.circleHaar := (phaseModelOneSiteHaar .haar trivial 0).mpr trivial
  have hhaarToSite (h : PhaseModelSpec.phaseModelLaw .haar ∈ shiftLimitSet g.circleExtend) :
      ∃ X ∈ shiftLimitSet g.circleExtend, X.map (fun x => x (0 : ℤ)) =
        ShiftLimits.ProcessSpec.circleHaar := ⟨_, h, hsite⟩
  have hsiteToExact (h : ∃ X ∈ shiftLimitSet g.circleExtend,
      X.map (fun x => x (0 : ℤ)) = ShiftLimits.ProcessSpec.circleHaar) :
      ApproximationSpec.exactPowers g = {0} := by
    obtain ⟨X, hX, hm⟩ := h
    exact haarMarginal_implies_exactTrivial positive g hX hm
  exact ⟨⟨fun hg => hhaarToSite (hforward hg).1, hsiteToExact⟩,
    ⟨fun hm => (hforward (hsiteToExact hm)).1, hhaarToSite⟩,
    fun hg => ⟨markedHaarOfOrdinary (hforward hg).1, (hforward hg).2⟩⟩

end
end ComplexShiftLimits.TowerHaar

theorem _root_.«ComplexShiftLimits».«TowerHaar».«towerHaar» : _root_.«ComplexShiftLimits».«TowerHaarSpec».«towerHaarStatement» :=
  @_root_.«ComplexShiftLimits».«TowerHaar».«towerHaar_conditional» (@_root_.«ComplexShiftLimits».«FixedPhase».«positiveGenerator») (@_root_.«ComplexShiftLimits».«TowerFamily».«towerFamily»)
