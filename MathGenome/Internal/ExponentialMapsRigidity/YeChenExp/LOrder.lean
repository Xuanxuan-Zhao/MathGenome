import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LOrder
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LCompetition
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntryBounds
import Mathlib.Topology.Connected.LocallyConnected

open Filter Set
open scoped Function

namespace YeChenExp

open Specs.YeChenExp.LEntries (rescaledFirstEntry entrySupport)

private theorem competitionDisk_isOpen
    {c : ℂ} {U : Specs.YeChenExp.Limits.FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ}
    {E : Set ℂ} {ν : MeasureTheory.ProbabilityMeasure ℂ} {h : ℕ} {Γ : Set ℂ} {m : ℕ}
    (F : CompetitionFamily c U r α E ν h Γ m) (i : Fin F.M) (n : ℕ) (W : Set ℂ)
    (hEmb : Topology.IsEmbedding (competitionCylinder F i n W)) :
    IsOpen (competitionDisk F i n W) := by
  let x : Icc (-3 : ℝ) 3 := ⟨-1, by constructor <;> norm_num⟩
  have hCurve : Continuous (competitionAnnulus F i n W (-1)) :=
    hEmb.continuous.comp (continuous_const.prodMk continuous_id :
      Continuous fun y : AddCircle (competitionHeight F i n) => (x, y))
  let O := (competitionBoundary F i n W)ᶜ
  have hCompact : IsCompact (competitionBoundary F i n W) := by
    by_cases hH : 0 < competitionHeight F i n
    · let : Fact (0 < competitionHeight F i n) := ⟨hH⟩
      exact isCompact_range hCurve
    · have hConst (y : AddCircle (competitionHeight F i n)) :
          competitionAnnulus F i n W (-1) y = 0 := by
        change Specs.YeChenExp.CAnnulusDef.annulusPhi _ _ _ _ _ _ _ _ (-1) y = 0
        unfold Specs.YeChenExp.CAnnulusDef.annulusPhi
        exact dite_eq_right hH
      change IsCompact (range (competitionAnnulus F i n W (-1)))
      rw [funext hConst, range_const]
      exact isCompact_singleton
  have hO : IsOpen O := hCompact.isClosed.isOpen_compl
  rw [isOpen_iff_mem_nhds]
  intro z hz
  change z ∈ O ∧ Bornology.IsBounded (connectedComponentIn O z) at hz
  refine Filter.mem_of_superset
    (hO.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz.1)) ?_
  intro y hy
  change y ∈ O ∧ Bornology.IsBounded (connectedComponentIn O y)
  exact ⟨connectedComponentIn_subset O z hy, (connectedComponentIn_eq hy) ▸ hz.2⟩

private theorem competitionSource_measurable
    {c : ℂ} {U : Specs.YeChenExp.Limits.FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ}
    {E : Set ℂ} {ν : MeasureTheory.ProbabilityMeasure ℂ} {h : ℕ} {Γ : Set ℂ} {m : ℕ}
    (F : CompetitionFamily c U r α E ν h Γ m) (δ : ℝ) (n : ℕ) (hE : MeasurableSet E) :
    MeasurableSet (competitionSource F δ n) := by
  have ha : Measurable (rescaledFirstEntry c r α n) := (measurableFirstEntry c r α n).2
  have hBalls : IsOpen (⋃ i, competitionBall F i) := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hNear : IsOpen {z : ℂ | Metric.infDist z (entrySupport ν) < δ} :=
    isOpen_lt (Metric.continuous_infDist_pt _) continuous_const
  exact (hE.inter (ha hBalls.measurableSet)).inter (ha hNear.measurableSet)

private theorem measurable_competitionLabel_fiber {M : ℕ} {f : ℂ → ℂ}
    {D : Fin M → Set ℂ} {T : Fin M → ℕ} {S : Set ℂ} (hf : Continuous f)
    (hD : ∀ i, MeasurableSet (D i)) (hS : MeasurableSet S) (a : ℕ × Fin M) :
    MeasurableSet {x ∈ S | selectCompetitionEntry f D T x = some a} := by
  let hits (b : ℕ × Fin M) : Set ℂ := (f^[b.1]) ⁻¹' D b.2
  let Earlier := {b : ℕ × Fin M // competitionEntryKey T b < competitionEntryKey T a}
  have hEq : {x ∈ S | selectCompetitionEntry f D T x = some a} =
      S ∩ (hits a \ ⋃ b : Earlier, hits b.1) := by
    ext x
    have hSome : selectCompetitionEntry f D T x = some a ↔ IsCompetitionEntry f D T x a :=
      selectCompetitionEntry_eq_some
    simp only [Set.mem_ofPred_eq, mem_inter_iff, Set.mem_sdiff, mem_iUnion, hSome]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · intro hs
      exact ⟨hs.1, fun ⟨b, hb⟩ => (not_le_of_gt b.2) (hs.2 b.1 hb)⟩
    · rintro ⟨ha, hEarlier⟩
      exact ⟨ha, fun b hb => le_of_not_gt fun hlt => hEarlier ⟨⟨b, hlt⟩, hb⟩⟩
  have hHits (b : ℕ × Fin M) : MeasurableSet (hits b) :=
    (hf.iterate b.1).measurable (hD b.2)
  rw [hEq]
  exact hS.inter ((hHits a).diff (MeasurableSet.iUnion fun b : Earlier => hHits b.1))

theorem competitionOrder_conditional : Specs.YeChenExp.LOrder.competitionOrder_type := by
  intro c U r α E ν Γ m A V F δ W hr hE
  dsimp only
  intro hDisk
  filter_upwards [hDisk] with j hj
  let D := fun i => competitionDisk (F j.1) i j.2 (W j i)
  let T := fun i => (F j.1).T i j.2
  let S := competitionSource (F j.1) (δ j.1) j.2
  let Q := Specs.YeChenExp.LEntries.orbitFirstEntryTime c r α j.2
  let L := competitionLabel (F j.1) j.2 (W j)
  let f := Specs.YeChenExp.Exp.f c
  have hQ (x : ℂ) (hx : x ∈ S) : ∃ i, (f^[Q x]) x ∈ D i := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx.1.2
    refine ⟨i, (hj i).2 ⟨rescaledFirstEntry c r α j.2 x, hi, ?_⟩⟩
    have hne : (r j.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr.1 j.2).ne'
    change (r j.2 : ℂ) * ((f^[Q x]) x / (r j.2 : ℂ)) = (f^[Q x]) x
    rw [mul_div_cancel₀ _ hne]
  have hLabel (x : ℂ) (hx : x ∈ S) : ∃ a, L x = some a := by
    cases he : L x with
    | some a => exact ⟨a, rfl⟩
    | none =>
      obtain ⟨i, hi⟩ := hQ x hx
      have hn : selectCompetitionEntry f D T x = none := he
      have hNone : selectCompetitionEntry f D T x = none ↔
          ¬ ∃ (k : ℕ) (i : Fin (F j.1).M), (f^[k]) x ∈ D i :=
        selectCompetitionEntry_eq_none
      exact (hNone.mp hn ⟨Q x, i, hi⟩).elim
  have hSelected {x : ℂ} {a : ℕ × Fin (F j.1).M} :
      L x = some a ↔ IsCompetitionEntry f D T x a :=
    selectCompetitionEntry_eq_some
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha⟩ := hLabel x hx
    exact ⟨hQ x hx, a, hSelected.mp ha,
      fun b hb => Option.some.inj ((hSelected.mpr hb).symm.trans ha)⟩
  · intro x hx a ha
    have hs := hSelected.mp ha
    obtain ⟨i, hi⟩ := hQ x hx
    have hTime : a.1 + T a.2 ≤ Q x + T i :=
      Prod.Lex.monotone_fst _ _ (hs.2 (Q x, i) hi)
    have hMax : T i ≤ competitionMaxTime (F j.1) j.2 :=
      Finset.le_sup (f := T) (Finset.mem_univ i)
    refine ⟨hs.1, hTime.trans (Nat.add_le_add_left hMax _), ?_, ?_⟩
    · intro k hk hHit
      have hBefore : competitionEntryKey T (k, a.2) < competitionEntryKey T a :=
        Prod.Lex.toLex_lt_toLex.mpr (Or.inl (Nat.add_lt_add_right hk _))
      exact (not_le_of_gt hBefore) (hs.2 (k, a.2) hHit)
    · intro b hb
      have hEnd : b.1 + T b.2 ≤ a.1 + T a.2 := Prod.Lex.monotone_fst _ _ hb.le
      exact ⟨fun hHit => (not_le_of_gt hb) (hs.2 b hHit), hEnd,
        fun t ht => ⟨Nat.zero_le t, ht.2.trans hEnd⟩⟩
  · intro a
    have hf : Continuous f := continuous_const.mul Complex.continuous_exp
    exact measurable_competitionLabel_fiber hf
      (fun i => (competitionDisk_isOpen _ _ _ _ (hj i).1).measurableSet)
      (competitionSource_measurable _ _ _ hE) a
  · ext x
    simp only [mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx =>
      let ⟨a, ha⟩ := hLabel x hx
      ⟨a, hx, ha⟩⟩
  · intro a b hab
    exact Set.disjoint_left.mpr fun x hx hy =>
      hab (Option.some.inj (hx.2.symm.trans hy.2))

end YeChenExp

theorem _root_.«YeChenExp».«competitionOrder» : _root_.«Specs».«YeChenExp».«LOrder».«competitionOrder_type» :=
  @_root_.«YeChenExp».«competitionOrder_conditional»
