import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.TowerConsequences
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TowerHaar
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexNecessity
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.TowerConsequences

open ShiftSpec ApproximationSpec ResidueSpec RadialSpec RadialLimitSpec
open PhaseModelSpec ComplexModelSpec ComplexNecessitySpec
open ReadPhaseSpec PowerCutsSpec TowerFamilySpec WindowIndependenceSpec
open TowerHaarSpec TowerConsequencesSpec
open ShiftLimits.ProcessSpec (shiftedRow)

noncomputable section

open private circleAdmissible from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseUnique
open private probabilityMapComp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PoweredWord
open private marked_boundary from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexNecessity
open private tendsto_map_parameter from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Drift
open private observation_measurable from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit
open private extractHaar markedSubsequence mapMarked continuous_mapMarked markedMap
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseNecessity

private theorem ergodicPhaseModel (p : PhaseModelData) (hp : IsAdmissiblePhaseModel p) :
    Ergodic (shift : Path Circle → Path Circle) (phaseModelLaw p : Measure (Path Circle)) ↔
      match p with
      | .haar => True
      | .fixed _ _ _ t _ => t = 0
      | .moving .. => False := by
  let c := ComplexModelData.nonzero ∅ (fun _ => 0) 0 p
  let F : Path Circle → Path ℂ := fun x h => x h
  let G : Path ℂ → Path Circle := fun x h => Circle.exp (Complex.arg (x h))
  have hF : Measurable F := by fun_prop
  have hG : Measurable G := Measurable.of_eval fun h =>
    (Circle.exp.continuous.measurable).comp (Complex.measurable_arg.comp (measurable_pi_apply h))
  have hpres : MeasurePreserving F (phaseModelLaw p : Measure _) (complexModelLaw c : Measure _) := by
    refine ⟨hF, ?_⟩
    rw [show complexModelLaw c = (phaseModelLaw p).map F from phaseModelEmptyMask p,
      ProbabilityMeasure.toMeasure_map]
  have hinv : G ∘ F = id := by
    funext x h
    exact Circle.exp_arg (x h)
  have hback : MeasurePreserving G (complexModelLaw c : Measure _) (phaseModelLaw p : Measure _) :=
    ⟨hG, by rw [← hpres.map_eq, Measure.map_map hG hF, hinv, Measure.map_id]⟩
  have hclass := (Atoms.atoms c (circleAdmissible p hp)).2.1
  have hiff : Ergodic (shift : Path Circle → Path Circle) (phaseModelLaw p : Measure _) ↔
      Ergodic (shift : Path ℂ → Path ℂ) (complexModelLaw c : Measure _) :=
    ⟨fun he => hpres.ergodic_of_ergodic_semiconj he (by fun_prop) (fun _ => rfl),
      fun he => hback.ergodic_of_ergodic_semiconj he (by fun_prop) (fun _ => rfl)⟩
  refine hiff.trans (hclass.trans ?_)
  cases p <;> rfl

private theorem exactGenerator {g : Phase} (hg : ApproximationSpec.exactPowers g ≠ {0}) :
    ∃ (e : Positive) (χ : ModelCharacter) (w : Phase) (t : ℝ),
      ApproximationSpec.exactPowers g = (AddSubgroup.zmultiples ((e : ℕ) : ℤ) : Set ℤ) ∧
      IsExactPretence (g ^ (e : ℕ)) χ w t := by
  obtain ⟨G, hG⟩ := ApproximationAlgebra.exactPowersSubgroup g
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top G).mp G.isAddCyclic
  have ha0 : a ≠ 0 := by
    intro hz
    apply hg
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
  exact ⟨e, χ, w, t, he, by simpa only [zpow_natCast] using hdata⟩

theorem ergodicPhaseSubsequence : ergodicPhaseSubsequenceStatement := by
  intro g
  constructor
  · rintro ⟨X, hX, hXerg⟩
    by_cases hg : ApproximationSpec.exactPowers g = {0}
    · exact Or.inl hg
    obtain ⟨e, χ, w, t, he, hp⟩ := exactGenerator hg
    rw [(FixedPhase.positiveGenerator.1 g e χ w t he hp).1] at hX
    obtain ⟨η, hη, rfl⟩ := hX
    have ht : t = 0 := (ergodicPhaseModel (.fixed e χ w t η) ⟨hp.1, hη⟩).mp hXerg
    exact Or.inr ⟨e, χ, w, he, ht ▸ hp⟩
  · rintro (hg | ⟨e, χ, w, he, hp⟩)
    · have hh := (TowerHaar.towerHaar g).2.1.mp ((TowerHaar.towerHaar g).1.mp hg)
      exact ⟨_, hh, (ergodicPhaseModel .haar trivial).mpr trivial⟩
    · obtain ⟨η, σ, hσ, hη⟩ := CompactSpace.tendsto_subseq
        (fun j => fixedPhaseCentre w 0 (Nat.succPNat j))
      have hcut : η ∈ cutoffClusterSet (fixedPhaseCentre w 0) :=
        ⟨Nat.succPNat ∘ σ,
          tendsto_atTop_mono (fun j => Nat.le_succ (σ j)) hσ.tendsto_atTop, hη⟩
      refine ⟨phaseModelLaw (.fixed e χ w 0 η), ?_,
        (ergodicPhaseModel (.fixed e χ w 0 η) ⟨hp.1, hcut⟩).mpr rfl⟩
      rw [(FixedPhase.positiveGenerator.1 g e χ w 0 he hp).1]
      exact ⟨η, hcut, rfl⟩

private theorem measurablePairedWord (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) :
    Measurable (fun x : MarkedPhaseSample =>
      (x.1, x.2.1, fun h => (x.2.2 h, complexWord B a ℓ x.1 x.2.2 h))) :=
  measurable_fst.prodMk (measurable_snd.fst.prodMk (Measurable.of_eval fun h =>
    ((measurable_pi_apply h).comp measurable_snd.snd).prodMk
      ((measurable_pi_apply h).comp (measurableComplexMarkedWord B a ℓ).snd.snd)))

set_option backward.isDefEq.respectTransparency false in
theorem adjoinPrescribedRadii : adjoinPrescribedRadiiStatement := by
  intro f g B a ℓ N μ hf hdata ha hc hφ
  let A := ℝ × Path Circle
  let : PolishSpace A := inferInstanceAs (PolishSpace (ℝ × Path Circle))
  let R := (A × ProfiniteInt) × Path (ℝ × ℝ)
  let swap : MarkedPhaseSample → A × ProfiniteInt := fun x => (x.2, x.1)
  let x (j n : ℕ) : A := ((n : ℝ) / ((N j : ℕ) : ℝ), shiftedRow g.circleExtend n)
  have hs : Continuous swap := continuous_snd.prodMk continuous_fst
  have hx : Tendsto (fun j => (uniformPrefix (N j)).map (fun n => (x j n, (n : ProfiniteInt))))
      atTop (𝓝 (μ.map swap)) := by
    have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hφ.2 hs
    change Tendsto (fun j => ((uniformPrefix (N j)).map (fun n => ((n : ProfiniteInt), x j n))).map
      swap) atTop _ at ht
    simp_rw [probabilityMapComp _ (measurable_of_countable _) hs.measurable] at ht
    exact ht
  have hj := RadialLimit.adjoinRadial N x (μ.map swap) f B a hf hdata ha hφ.1 hx
  let F : ℝ × R → ProfiniteInt × ℝ × Path (Circle × ℂ) :=
    fun p => (p.2.1.2, p.2.1.1.1, fun h =>
      (p.2.1.1.2 h, ((Real.exp p.1 * (p.2.2 h).2 : ℝ) : ℂ) * (p.2.1.1.2 h : ℂ)))
  have hF : Continuous F := by
    refine continuous_snd.fst.snd.prodMk (continuous_snd.fst.fst.fst.prodMk
      (continuous_pi fun h => ?_))
    have hy : Continuous (fun p : ℝ × R => p.2.1.1.2 h) :=
      (continuous_apply h).comp continuous_snd.fst.fst.snd
    exact hy.prodMk ((Complex.continuous_ofReal.comp ((Real.continuous_exp.comp continuous_fst).mul
      ((continuous_apply h).comp continuous_snd.snd).snd)).mul (continuous_subtype_val.comp hy))
  have hmap := tendsto_map_parameter hj hc hF
  let row (j : ℕ) (i : ℤ) : Circle × ℂ :=
    (g.circleExtend i, ((Real.exp (radialCentre B a (N j)) *
      (normalizedObservation f B a (N j) i).2 : ℝ) : ℂ) * (g.circleExtend i : ℂ))
  have hrow : IsMarkedShiftLimitAlong row N (pairedRadialLaw B a ℓ μ) := by
    refine ⟨hφ.1, ?_⟩
    have hFm (r : ℝ) : Measurable (fun x : R => F (r, x)) :=
      (hF.comp (continuous_const.prodMk continuous_id)).measurable
    have hobs : Measurable (fun y : A × ProfiniteInt => (y, radialObservation B a y.2)) :=
      measurable_id.prodMk ((observation_measurable B a).comp measurable_snd)
    rw [probabilityMapComp _ hobs (hFm ℓ), probabilityMapComp _ hs.measurable ((hFm ℓ).comp hobs)]
      at hmap
    have hstep (j : ℕ) : ((uniformPrefix (N j)).map (fun n : ℕ =>
        ((x j n, (n : ProfiniteInt)), fun h => normalizedObservation f B a (N j) ((n : ℤ) + h)))).map
        (fun p => F (radialCentre B a (N j), p)) = markedEmpiricalLaw (row j) (N j) :=
      probabilityMapComp _ (measurable_of_countable _) (hFm _)
    exact hmap.congr' (.of_forall hstep)
  refine marked_boundary N row _ _ hrow (fun j i hi => ?_)
  have hg : g.circleExtend i = g i.toNat := rfl
  simp only [row, normalizedObservation, ShiftSpec.extend, dite_eq_left hi, withRadius, hg,
    ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rfl

private theorem phaseMarkedSubsequence (g : Phase) (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) :
    ∃ (σ : ℕ → ℕ) (μ : MarkedLaw Circle), StrictMono σ ∧
      IsMarkedShiftLimitAlong (fun _ => g.circleExtend) (N ∘ σ) μ := by
  obtain ⟨σ, μ, hσ, hμ⟩ := markedSubsequence (fun _ i => (g.circleExtend i, ())) N hN
  refine ⟨σ, μ.map (mapMarked Prod.fst), hσ, hμ.1, ?_⟩
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ.2
    (continuous_mapMarked (E := Circle × Unit) continuous_fst)
  simpa only [markedMap _ _ measurable_fst, Function.comp_def] using h

private theorem continuousResidueWord {E : Type*} [TopologicalSpace E] :
    Continuous (residueWord (E := E)) :=
  continuous_fst.prodMk continuous_snd.snd

private def attachComplex (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (x : ProfiniteInt × Path Circle) : ProfiniteInt × Path (Circle × ℂ) :=
  (x.1, fun h => (x.2 h, complexWord B a ℓ x.1 x.2 h))

private theorem measurableAttachComplex (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ) :
    Measurable (attachComplex B a ℓ) := by
  let ins : ProfiniteInt × Path Circle → MarkedPhaseSample := fun x => (x.1, 0, x.2)
  have hi : Measurable ins := by fun_prop
  exact continuousResidueWord.measurable.comp ((measurablePairedWord B a ℓ).comp hi)

private theorem pairedRadialResidue (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (μ : MarkedLaw Circle) :
    (pairedRadialLaw B a ℓ μ).map residueWord =
      (residuePhaseMarginal μ).map (attachComplex B a ℓ) := by
  change (pairedRadialLaw B a ℓ μ).map residueWord = (μ.map residueWord).map _
  unfold pairedRadialLaw
  rw [probabilityMapComp _ (measurablePairedWord B a ℓ) continuousResidueWord.measurable,
    probabilityMapComp _ (continuousResidueWord (E := Circle)).measurable
      (measurableAttachComplex B a ℓ)]
  rfl

/-- Compactness supplies the position on subsubsequences. The image after
forgetting position depends only on the given phase and residue law. -/
private theorem adjoinResidueRadii (f : Positive → ℝ) (g : Phase)
    (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (N : ℕ → Positive) (μ : MarkedLaw Circle)
    (hf : IsCompletelyMultiplicative f) (hdata : HasRadialData f B a)
    (ha : AdmissibleRadial B a) (hc : Tendsto (fun j => radialCentre B a (N j)) atTop (𝓝 ℓ))
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (hφ : Tendsto (fun j => residuePhaseEmpirical g (N j)) atTop (𝓝 (residuePhaseMarginal μ))) :
    Tendsto (fun j => (markedEmpiricalLaw
      (extend (fun n : Positive => (g (n : ℕ), withRadius f g n))) (N j)).map residueWord)
      atTop (𝓝 ((pairedRadialLaw B a ℓ μ).map residueWord)) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨σ, ν, hσ, hν⟩ := phaseMarkedSubsequence g (N ∘ ns) (hN.comp hns)
  have hs := hns.comp hσ.tendsto_atTop
  have he : residuePhaseMarginal ν = residuePhaseMarginal μ :=
    tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν.2 continuousResidueWord)
      (hφ.comp hs)
  have hr := adjoinPrescribedRadii f g B a ℓ (N ∘ ns ∘ σ) ν hf hdata ha (hc.comp hs) hν
  have hlim := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hr.2 continuousResidueWord
  rw [pairedRadialResidue, he, ← pairedRadialResidue] at hlim
  exact ⟨σ, hlim⟩

private theorem pairedToComplex (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (μ : MarkedLaw Circle) :
    (pairedRadialLaw B a ℓ μ).map (mapMarked Prod.snd) = radialPhaseMarkedLaw B a ℓ μ := by
  unfold pairedRadialLaw radialPhaseMarkedLaw
  rw [probabilityMapComp _ (measurablePairedWord B a ℓ)
    (continuous_mapMarked (E := Circle × ℂ) continuous_snd).measurable]
  rfl

private theorem projectComplexLimit (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (f : Positive → ℝ) (g : Phase) (N : ℕ → Positive) (μ : MarkedLaw Circle)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (h : Tendsto (fun j => (markedEmpiricalLaw
      (extend (fun n : Positive => (g (n : ℕ), withRadius f g n))) (N j)).map residueWord)
      atTop (𝓝 ((pairedRadialLaw B a ℓ μ).map residueWord))) :
    IsOrdinaryShiftLimitAlong (withRadius f g) N
      ((radialPhaseMarkedLaw B a ℓ μ).map (fun x => x.2.2)) := by
  let read : ProfiniteInt × Path (Circle × ℂ) → Path ℂ := fun x h => (x.2 h).2
  have hread : Continuous read := continuous_pi fun h =>
    continuous_snd.comp ((continuous_apply h).comp continuous_snd)
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h hread
  have hmap (ν : MarkedLaw (Circle × ℂ)) :
      (ν.map residueWord).map read = (ν.map (mapMarked Prod.snd)).map (fun x => x.2.2) := by
    rw [probabilityMapComp _ continuousResidueWord.measurable hread.measurable,
      probabilityMapComp _ (continuous_mapMarked (E := Circle × ℂ) continuous_snd).measurable
        continuous_snd.snd.measurable]
    rfl
  have hrow : Prod.snd ∘ extend (fun n : Positive => (g (n : ℕ), withRadius f g n)) =
      extend (withRadius f g) := by
    funext i
    by_cases hi : 0 < i <;> simp [ShiftSpec.extend, hi]
  have hproj (j : ℕ) :
      (markedEmpiricalLaw (extend (withRadius f g)) (N j)).map (fun x => x.2.2) =
        empiricalLaw (extend (withRadius f g)) (N j) := markedMarginal _ _
  simp only [hmap, pairedToComplex, markedMap _ _ measurable_snd, hrow, hproj] at ht
  exact ⟨hN, ht⟩

private theorem markedHaarFull (g : Phase)
    (h : IsFullShiftLimit g.circleExtend (phaseModelLaw .haar)) :
    Tendsto (fun N => markedEmpiricalLaw g.circleExtend N) atTop (𝓝 (phaseModelMarkedLaw .haar)) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hnat := tendsto_PNat_val_atTop_atTop.comp hns
  have hlim : IsShiftLimitAlong (fun _ => g.circleExtend) ns (phaseModelLaw .haar) :=
    ⟨hnat, h.comp hns⟩
  obtain ⟨σ, _, hσ⟩ := extractHaar g ns _ hlim (phaseModelPowerIndex .haar trivial)
  exact ⟨σ, hσ.2⟩

theorem radialTower : radialTowerStatement := by
  intro f g B a ℓ hf hdata ha hfull hg
  obtain ⟨⟨N, hN⟩, htower⟩ := (TowerHaar.towerHaar g).2.2 hg
  have hadjoin (M : ℕ → Positive) (ν : MarkedLaw Circle)
      (hM : IsMarkedShiftLimitAlong (fun _ => g.circleExtend) M ν) :=
    adjoinPrescribedRadii f g B a ℓ M ν hf hdata ha (hfull.comp hM.1) hM
  let haar := phaseModelMarkedLaw .haar
  let cH := ComplexModelData.nonzero B a ℓ .haar
  have hpair := hadjoin N haar hN
  have hcomplex := projectComplexLimit B a ℓ f g N haar hpair.1
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hpair.2 continuousResidueWord)
  have hcluster : ℓ ∈ cutoffClusterSet (fun L : Positive => radialCentre B a L) :=
    ⟨N, hN.1, hfull.comp hN.1⟩
  have hcH : IsAdmissibleComplexModel cH := ⟨ha, hcluster⟩
  refine ⟨⟨N, hpair, hcomplex⟩, (Atoms.atoms cH hcH).2.1.mpr trivial, ?_, ?_⟩
  · intro h
    constructor
    · apply tendsto_of_subseq_tendsto
      intro ns hns
      have hnat := tendsto_PNat_val_atTop_atTop.comp hns
      exact ⟨id, (hadjoin ns _ ⟨hnat, (markedHaarFull g h).comp hns⟩).2⟩
    · apply tendsto_of_subseq_tendsto
      intro ns hns
      have hnat := tendsto_PNat_val_atTop_atTop.comp hns
      have hj := hadjoin ns haar ⟨hnat, (markedHaarFull g h).comp hns⟩
      have hp := projectComplexLimit B a ℓ f g ns haar hnat
        (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hj.2 continuousResidueWord)
      exact ⟨id, hp.2⟩
  rcases htower with hh | ⟨R, b, ξ, χ, t, w, centre, m, J, ρ, hξ, hd, hgrp, hdata', hJ, hρ, htower, _⟩
  · exact Or.inl hh
  right
  refine ⟨R, b, ξ, χ, w, t, centre, m, J, ρ, hξ, hd, hgrp, hdata', hJ, hρ, ?_⟩
  filter_upwards [htower] with l hl
  intro v hv
  obtain ⟨hadm, _, hwin, M, hM, hcut, hscale, hdiv, hphase⟩ := hl v hv
  let model := PhaseModelData.moving b χ w l v (ρ (towerScale l))
  let model' := PhaseModelData.moving b χ (eraseBadPhase B w) l v (ρ (towerScale l))
  have hc := hfull.comp hdiv
  obtain ⟨p, hp, heq, hrfl⟩ := normalizeComplexPhase B a ℓ M model ha hadm hdiv hc trivial
  change p = model' at hrfl
  subst p
  let c := ComplexModelData.nonzero B a ℓ model'
  have hAdm : IsAdmissibleComplexModel c := ⟨ha, hp⟩
  have hNonerg : ¬ Ergodic (shift : Path ℂ → Path ℂ) (complexModelLaw c : Measure _) :=
    (Atoms.atoms c hAdm).2.1.mp
  have hpair := adjoinResidueRadii f g B a ℓ M (phaseModelMarkedLaw model)
    hf hdata ha hc hdiv hphase
  have hcomplex := projectComplexLimit B a ℓ f g M (phaseModelMarkedLaw model) hdiv hpair
  change IsOrdinaryShiftLimitAlong (withRadius f g) M
    ((ComplexModelSpec.radialPhaseMarkedLaw B a ℓ (PhaseModelSpec.phaseModelMarkedLaw model)).map
      (fun x => x.2.2)) at hcomplex
  rw [heq] at hcomplex
  exact ⟨hadm, hAdm, hNonerg, hwin, M, hM, hcut, hscale, hdiv, hpair, hcomplex⟩

end
end ComplexShiftLimits.TowerConsequences
