import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Prediction
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Prediction
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LocalAdjust
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs
import Mathlib.Data.Fintype.EquivFin

open OrdinaryV89 Filter
open scoped BigOperators Topology

namespace ShiftLimits.Classical.Prediction

open ShiftLimits.Classical.PredictionSpec

noncomputable section

universe u

variable {k : ℕ}

/-- Regard normalized observations as admissible observations. -/
private def ofExternal (F : ExternalObservations k) : Observations k :=
  ⟨F.forms, F.factors, F.oneBounded, fun j => Or.inl (F.multiplicative j)⟩

private theorem ofExternal_point (F : ExternalObservations k) (n : ℤ) :
    (ofExternal F).point n = F.point n := rfl

private abbrev Retained (F : Observations k) :=
  {j : Fin k // Multiplicative (F.factors j)}

open _root_.Classical in
private noncomputable instance retainedFintype (F : Observations k) : Fintype (Retained F) :=
  Fintype.ofFinite _

private def index (F : Observations k) : Retained F ≃ Fin (Fintype.card (Retained F)) :=
  Fintype.equivFin _

private def normalized (F : Observations k) : ExternalObservations (Fintype.card (Retained F)) :=
  ⟨fun i => F.forms ((index F).symm i).val,
    fun i => F.factors ((index F).symm i).val,
    fun i => F.oneBounded ((index F).symm i).val,
    fun i => ((index F).symm i).property⟩

/-- Restore the original coordinate order and insert zero in each deleted slot. -/
private def insertZeros (F : Observations k) : C((Fin (Fintype.card (Retained F)) → ↥K), (Fin k → ↥K)) := by
  classical
  let z : ↥K := ⟨0, by simp [K]⟩
  let ins (x : Fin (Fintype.card (Retained F)) → ↥K) (j : Fin k) :=
    if h : Multiplicative (F.factors j) then x (index F ⟨j, h⟩) else z
  refine ⟨ins, continuous_pi fun j => ?_⟩
  by_cases h : Multiplicative (F.factors j)
  · simpa [ins, h] using (continuous_apply (index F ⟨j, h⟩))
  · simpa [ins, h] using
      (continuous_const : Continuous (fun _ : Fin (Fintype.card (Retained F)) → ↥K => z))

private def retain (F : Observations k) : C((Fin k → ↥K), (Fin (Fintype.card (Retained F)) → ↥K)) :=
  ⟨fun x i => x ((index F).symm i).val, continuous_pi fun _ => continuous_apply _⟩

private theorem insertZeros_point (F : Observations k) (n : ℤ) :
    insertZeros F ((normalized F).point n) = F.point n := by
  classical
  funext j
  apply Subtype.ext
  unfold insertZeros
  dsimp only [ContinuousMap.coe_mk]
  split_ifs with h
  · simp [ExternalObservations.point, Observations.point, diskValue, normalized]
  · exact (zeroExtend_of_zeroOnPositive _ ((F.admissible j).resolve_left h) _).symm

private theorem retain_point (F : Observations k) (n : ℤ) :
    retain F (F.point n) = (normalized F).point n := rfl

private theorem normalized_cancels_iff (b : ArithmeticSequence) (F : Observations k) :
    (∀ Φ : C(Fin (Fintype.card (Retained F)) → ↥K, ℂ),
      Tendsto (OrdinaryV89.PredictionSpec.correlation b (normalized F) Φ) atTop (𝓝 0)) ↔
    Cancels b F := by
  unfold Cancels
  constructor
  · intro h Φ
    refine (h (Φ.comp (insertZeros F))).congr' (Eventually.of_forall fun N => ?_)
    simp [correlation, OrdinaryV89.PredictionSpec.correlation, insertZeros_point]
  · intro h Φ
    refine (h (Φ.comp (retain F))).congr' (Eventually.of_forall fun N => ?_)
    simp [correlation, OrdinaryV89.PredictionSpec.correlation, retain_point]

private theorem singleTarget_iff (b : ArithmeticSequence) : SingleTarget b ↔ P b := by
  constructor
  · intro h k F hF Φ
    have ht : Tendsto (correlation b (ofExternal F) Φ) atTop (𝓝 0) :=
      h k (ofExternal F) hF Φ
    refine ht.congr' (Eventually.of_forall fun N => ?_)
    simp [correlation, ofExternal_point]
  · intro h k F hF
    exact (normalized_cancels_iff b F).mp
      (h _ (normalized F) (fun i => hF ((index F).symm i).val))

private theorem affineTarget_iff (b : ArithmeticSequence) :
    AffineTarget.{u} b ↔ PiecewisePrediction.{u} b := by
  constructor
  · intro h k F L hL Y _ _ _ T hT hEnt Φ a ha partitions hpart
    simpa [ofExternal_point] using
      h k (ofExternal F) L hL Y T hT hEnt Φ a ha partitions hpart
  · intro h k F L hL Y _ _ _ T hT hEnt Φ a ha partitions hpart
    let ins : C((Fin (Fintype.card (Retained F)) → ↥K) × Y, (Fin k → ↥K) × Y) :=
      ⟨fun p => (insertZeros F p.1, p.2),
        ((insertZeros F).continuous.comp continuous_fst).prodMk continuous_snd⟩
    have hins (n : ℕ) (y : Y) :
        (Φ.comp ins) ((normalized F).point (n : ℤ), y) = Φ (F.point n, y) := by
      change Φ (insertZeros F ((normalized F).point (n : ℤ)), y) = _
      rw [insertZeros_point]
    simpa only [hins] using
      h _ (normalized F) L (fun i => hL ((index F).symm i).val)
        Y T hT hEnt (Φ.comp ins) a ha partitions hpart

theorem continuousPrediction : continuousPredictionStatement.{u} := by
  intro b hb hm
  obtain ⟨hEP, hPA⟩ := OrdinaryV89.continuousPrediction.{u} b hb hm
  exact ⟨hEP.trans (singleTarget_iff b).symm,
    (singleTarget_iff b).trans (hPA.trans (affineTarget_iff b).symm)⟩

theorem zeroPrediction : zeroPredictionStatement.{u} := by
  intro b hb
  obtain ⟨hE, hP, hA⟩ := OrdinaryV89.zeroPrediction.{u} b hb
  exact ⟨hE, (singleTarget_iff b).mpr hP, (affineTarget_iff b).mpr hA⟩

theorem dilation : dilationStatement := LocalAdjust.dilation

theorem supportedDivision : supportedDivisionStatement :=
  LocalAdjust.supportedDivision

private theorem loss_insertZeros (b : ArithmeticSequence) (F : Observations k)
    (G : C(Fin k → ↥K, ℂ)) :
    OrdinaryV89.PredictionSpec.squaredLossDifference b (normalized F) (G.comp (insertZeros F)) =
      squaredLossDifference b F G := by
  funext N
  simp [OrdinaryV89.PredictionSpec.squaredLossDifference, squaredLossDifference, insertZeros_point]

private theorem loss_retain (b : ArithmeticSequence) (F : Observations k)
    (G : C(Fin (Fintype.card (Retained F)) → ↥K, ℂ)) :
    squaredLossDifference b F (G.comp (retain F)) =
      OrdinaryV89.PredictionSpec.squaredLossDifference b (normalized F) G := by
  funext N
  simp [OrdinaryV89.PredictionSpec.squaredLossDifference, squaredLossDifference, retain_point]

theorem squaredLossExpansion : squaredLossExpansionStatement := by
  intro b k F h G
  simpa [loss_insertZeros, predictorEnergy, OrdinaryV89.PredictionSpec.predictorEnergy,
    insertZeros_point] using
      OrdinaryV89.squaredLossExpansion b _ (normalized F)
        ((normalized_cancels_iff b F).mpr h) (G.comp (insertZeros F))

theorem squaredLossCriterion : squaredLossCriterionStatement := by
  intro b hb k F
  have h := OrdinaryV89.squaredLossCriterion b hb _ (normalized F)
  constructor
  · intro hc G
    simpa only [loss_insertZeros] using
      h.mp ((normalized_cancels_iff b F).mpr hc) (G.comp (insertZeros F))
  · intro hl
    apply (normalized_cancels_iff b F).mp (h.mpr ?_)
    intro G
    simpa only [loss_retain] using hl (G.comp (retain F))

theorem twoObservations : twoObservationsStatement := by
  intro b f g hb hm he hf hg hfm hgm Φ
  let F : Observations 2 :=
    ⟨Fin.cases ⟨1, 1, by decide⟩ (fun _ => ⟨2, -1, by decide⟩),
     Fin.cases f (fun _ => g),
     fun j => Fin.cases hf (fun _ => hg) j,
     fun j => Fin.cases hfm (fun _ => hgm) j⟩
  have hn (j : Fin 2) : (F.forms j).c ≠ 0 := by
    fin_cases j
    · change (1 : ℤ) ≠ 0
      decide
    · change (-1 : ℤ) ≠ 0
      decide
  let Ψ : C((Fin 2 → ↥K), ℂ) :=
    Φ.comp ⟨fun x => (x 0, x 1), (continuous_apply 0).prodMk (continuous_apply 1)⟩
  have hvalue (n : ℕ) :
      Ψ (F.point n) = Φ (diskValue f hf ((n : ℤ) + 1), diskValue g hg (2 * (n : ℤ) - 1)) := by
    change Φ (F.point n 0, F.point n 1) = _
    congr 2
    · apply Subtype.ext
      simp [F, Observations.point, diskValue, AffineForm.eval]
  have ht : Tendsto (correlation b F Ψ) atTop (𝓝 0) :=
    (continuousPrediction.{0} b hb hm).1.mp he 2 F hn Ψ
  refine ht.congr' (Eventually.of_forall fun N => ?_)
  simp only [correlation, hvalue]

end

end ShiftLimits.Classical.Prediction
