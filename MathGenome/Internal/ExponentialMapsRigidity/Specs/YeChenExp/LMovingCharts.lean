import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LCompetition

/-! Moving indices in the finite covers of §25. -/

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.LMovingCharts

open LCompetition

variable {c : ℂ} {U : Limits.FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
  {ν : MeasureTheory.ProbabilityMeasure ℂ} {h : ℕ} {Γ : Set ℂ} {m : ℕ}

/-- The sign taking the original chart to the radial chart. -/
def competitionOrientation (F : CompetitionFamily c U r α E ν h Γ m)
    (i : Fin F.M) : ℂ :=
  if F.ξ i = F.w i / (α : ℂ) then 1 else -1

abbrev competitionOrientation_type :=
  {c : ℂ} → {U : Limits.FreeUltrafilter} → {r : ℕ → ℝ} → {α : ℝ} → {E : Set ℂ} →
  {ν : MeasureTheory.ProbabilityMeasure ℂ} → {h : ℕ} → {Γ : Set ℂ} → {m : ℕ} →
  (F : CompetitionFamily c U r α E ν h Γ m) → Fin F.M → ℂ

/-- On a fixed row the moving index agrees with one index on an inner large set. -/
def competitionIndex_stabilizes_type : Prop :=
  ∀ {c : ℂ} {U : Limits.FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {Γ : Set ℂ} {m : ℕ} {h : ℕ}
    (F : CompetitionFamily c U r α E ν h Γ m) (i : ℕ → Fin F.M),
    0 < competitionMinScale F ∧
    ∃ j : Fin F.M, F.w j ∈ LEntries.entrySupport ν ∧
      (∀ᶠ n in Limits.freeFilter U, i n = j ∧ competitionMinScale F ≤ F.s (i n)) ∧
      (fun n => F.T (i n) n) ∈ Scales.effectiveTimes c U r

/-- Testing all moving indices is equivalent to an eventual estimate uniform in the family. -/
def competition_eventually_forall_type : Prop :=
  ∀ {c : ℂ} {U : Limits.FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {Γ : Set ℂ} {m : ℕ}
    {A : ℕ → ℕ} (V : Limits.FreeUltrafilter)
    (F : ∀ h, CompetitionFamily c U r α E ν (A h) Γ m)
    (P : (k : ℕ × ℕ) → Fin (F k.1).M → Prop),
    let l := Limits.jointFilter (Limits.freeFilter V) (Limits.freeFilter U)
    (∀ᶠ k in l, ∀ i, P k i) ↔
      ∀ i : (k : ℕ × ℕ) → Fin (F k.1).M, ∀ᶠ k in l, P k (i k)

/-- The parameters of a moving chart have product-ultrafilter limits. -/
def competitionChart_limits_type : Prop :=
  ∀ {c : ℂ} {U : Limits.FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {Γ : Set ℂ} {m : ℕ}
    {A : ℕ → ℕ} (V : Limits.FreeUltrafilter)
    (F : ∀ h, CompetitionFamily c U r α E ν (A h) Γ m)
    (i : (k : ℕ × ℕ) → Fin (F k.1).M),
    let l := Limits.jointFilter (Limits.freeFilter V) (Limits.freeFilter U)
    ∃ w : ℂ, ∃ β : ℝ, ∃ e : ℂ,
      w ∈ LEntries.entrySupport ν ∧ ‖w‖ = α ∧ β ∈ Icc (0 : ℝ) 1 ∧
      (e = 1 ∨ e = -1) ∧
      Tendsto (fun k => (F k.1).w (i k)) l (𝓝 w) ∧
      Tendsto (fun k => (F k.1).β (i k)) l (𝓝 β) ∧
      (∀ᶠ k in l, competitionOrientation (F k.1) (i k) = e) ∧
      Tendsto (fun k => (F k.1).ξ (i k)) l (𝓝 (e * (w / (α : ℂ))))

/-- The row errors give the record hypotheses in the product limit, with a
deficit at most ε * s in both orbit bounds for each ε > 0. Accuracy may start
on any cofinal sequence of levels. -/
def competitionRecordChart_type : Prop :=
  ∀ {c : ℂ} {U : Limits.FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {Γ : Set ℂ} {m : ℕ}
    {A : ℕ → ℕ} (V : Limits.FreeUltrafilter)
    (F : ∀ h, CompetitionFamily c U r α E ν (A h) Γ m)
    (i : (k : ℕ × ℕ) → Fin (F k.1).M),
    Tendsto A (Limits.freeFilter V) atTop →
    let l := Limits.jointFilter (Limits.freeFilter V) (Limits.freeFilter U)
    let t := fun k : ℕ × ℕ => (F k.1).T (i k) k.2
    ∀ β : ℝ, Tendsto (fun k => (F k.1).β (i k)) l (𝓝 β) →
      LRecordChart.RecordChartHypotheses l c α β (fun k => r k.2)
        (fun k => (F k.1).s (i k)) (fun k => (F k.1).w (i k))
        (fun k => (F k.1).ξ (i k)) (fun k => (F k.1).β (i k))
        (fun k => (F k.1).p (i k) k.2) t
        (fun k => CPuzzleDef.lagPoint c ((F k.1).x (i k) k.2)
          (LEntries.orbitFirstEntryTime c r α k.2 ((F k.1).x (i k) k.2)) (t k)) ∧
      Tendsto (fun k => Exp.b c (t k) / ENNReal.ofReal (r k.2)) l (𝓝 0)

/-- After the sign exchange the inverse has displacement e * iβ, with the
same branch and the same orbit-following conclusion. -/
def competitionInverse_estimate_type : Prop :=
  ∀ {c : ℂ} {U : Limits.FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {Γ : Set ℂ} {m : ℕ} {h : ℕ}
    (F : CompetitionFamily c U r α E ν h Γ m),
    ∀ᶠ n in Limits.freeFilter U, ∀ i : Fin F.M, ∀ Z : ℂ, ‖Z‖ ≤ (h : ℝ) →
      let a := LEntries.rescaledFirstEntry c r α n (F.x i n)
      let u := competitionChart F i n Z
      let γ := LMarkedBranches.rescaledHistoryBranch (r n) a (F.g i n) (F.T i n)
      u / (r n : ℂ) ∈ Base.disk a (‖a‖ * F.ρ i n (F.T i n)) ∧
      ‖competitionInverse F i n Z -
        (Z + competitionOrientation F i * (Complex.I * (F.β i : ℂ)))‖ ≤ 1 / (h : ℝ) ∧
      ∀ (x' : ℂ) (Q' : ℕ), x' ∈ E →
        (∀ j ≤ Q', α * r n / 2 ≤ ‖CPuzzleDef.lagPoint c x' Q' j‖) →
        CPuzzleDef.lagPoint c x' Q' 0 = u →
        F.T i n ≤ Q' ∧ CPuzzleDef.lagPoint c x' Q' (F.T i n) / (r n : ℂ) =
          γ (u / (r n : ℂ))

/-- In the oriented coordinate the same estimate converges locally uniformly. -/
def competitionInverse_converges_type : Prop :=
  ∀ {c : ℂ} {U : Limits.FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} {E : Set ℂ}
    {ν : MeasureTheory.ProbabilityMeasure ℂ} {Γ : Set ℂ} {m : ℕ}
    {A : ℕ → ℕ} (V : Limits.FreeUltrafilter)
    (F : ∀ h, CompetitionFamily c U r α E ν (A h) Γ m)
    (i : (k : ℕ × ℕ) → Fin (F k.1).M),
    Tendsto A (Limits.freeFilter V) atTop →
    let l := Limits.jointFilter (Limits.freeFilter V) (Limits.freeFilter U)
    ∀ (β : ℝ) (e : ℂ),
      Tendsto (fun k => (F k.1).β (i k)) l (𝓝 β) →
      (∀ᶠ k in l, competitionOrientation (F k.1) (i k) = e) →
      TendstoLocallyUniformly (fun k => competitionInverse (F k.1) (i k) k.2)
        (fun Z => Z + e * (Complex.I * (β : ℂ))) l

end Specs.YeChenExp.LMovingCharts
