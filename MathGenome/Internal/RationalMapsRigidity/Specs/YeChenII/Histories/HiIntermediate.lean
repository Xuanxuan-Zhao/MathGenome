import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiFirstVisit

open Filter
open scoped ENNReal Topology
open D12Complex (SphereCoordinate)

namespace YeChenII.HiIntermediateSpec

open DiskSpec RatdefsSpec DynSpec DegreeDefsSpec CoefficientSpec FieldsSpec
open LimitSpec MarkSpec HiActiveDefsSpec HiTwoDefsSpec HiTestsSpec TrDefWitnessSpec

/-- At an intermediate level only the unit at the selected critical point changes. -/
noncomputable def intermediateUnits {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (n D : ℕ) (lam : ℝ) (t : S → ℝ) (R : ℝ)
    (p : S) (h : ℕ) : S → ℝ := by
  classical
  exact fun c => if c = p then maxLevelRadius f H (b n + h) p
    else firstEntryUnit f xStar H u b n D lam t R c

/-- At the first good entry, every intermediate level has a strong witness
of length equal to its first visiting time, with a common constant. At the
cutoff level the units are the original ones. Every real scale between the
cutoff and ordinary radii has a weak witness with the same uniform bound. -/
def firstEntryIntermediate_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (u : FreeUltrafilter) (b : ℕ → ℕ) (μ : SphereCoefficient Set.univ)
    (k : S → SphereCoordinate) (phase : S → UnitPhase) (σ aStar R : ℝ)
    (kStar : SphereCoordinate) (vStar : ℂ) (a δ lam : ℝ) (t : S → ℝ) (D : ℕ → ℕ),
    IsFirstEntrySetup f xStar H b σ aStar R →
    NormalizedJuliaField hd f μ → xStar ∈ juliaSet f →
    (∀ j, ratIterate f j xStar ∉ criticalSet Set.univ f.val) →
    coefficientLebesgueValue kStar μ xStar vStar → ‖vStar‖ = 1 →
    (firstEntryBad f xStar H u b).Nonempty →
    IsFirstEntryTestSizes f xStar H u b μ k phase aStar t →
    IsRetainedFirstEntryTest f xStar H u b μ k phase aStar t lam →
    IsFirstEntrySlack f xStar aStar a δ t →
    (∀ n, IsFirstEntryDepth f xStar H u b a n (D n)) →
    ∃ (p q : S) (L : ℕ → ℕ) (z : ℕ → ℂ) (ϖ : ℂ) (γ B : ℝ),
      p ∈ firstEntryGood f xStar H u b ∧ q ∈ activeCriticalSet f xStar ∧
      Tendsto z (freeFilter u) (𝓝 ϖ) ∧ ‖ϖ‖ ≤ lam * t q ∧ 0 < γ ∧ 8 ≤ B ∧
      ∀ᶠ n in freeFilter u,
        let M := firstEntryCutoff f xStar H u b n (D n) lam t p
        let s := firstEntryUnit f xStar H u b n (D n) lam t R
        let r := fun h => maxLevelRadius f H (b n + h) p
        1 ≤ L n ∧ (L n : WithTop ℕ) < badFirstVisit f xStar H u b a n ∧
        criticalCoordinateDistance p (ratIterate f (L n) xStar) ≤ ENNReal.ofReal (δ * s p) ∧
        (∀ j < L n, ∀ c ∈ firstEntryGood f xStar H u b,
          ENNReal.ofReal (δ * s c) < criticalCoordinateDistance c (ratIterate f j xStar)) ∧
        1 ≤ M ∧ M < D n ∧ firstEntryHit f xStar H (b n) lam t p = (M : WithTop ℕ) ∧
        A (k q) (phase q) q (maxLevelRadius f H (b n) q) (z n) = ratIterate f M p ∧
        ‖z n‖ ≤ lam * t q ∧
        (∀ j, 1 ≤ j → j < M → ∀ c ∈ activeCriticalSet f xStar,
          γ * maxLevelRadius f H (b n) c ≤ sphericalDist (ratIterate f j p) c) ∧
        (∀ h ≤ M, ∃ (Lh : ℕ) (I : S → S), 1 ≤ Lh ∧ Lh ≤ L n ∧
          firstVisitTime (fun j => criticalCoordinateDistance p (ratIterate f j xStar) ≤
            ENNReal.ofReal (δ * r h)) = (Lh : WithTop ℕ) ∧
          StrongWitness f xStar p (r h)
            (intermediateUnits f xStar H u b n (D n) lam t R p h) B Lh I) ∧
        (∃ I : S → S, StrongWitness f xStar p (s p) s B (L n) I) ∧
        ∀ v : ℝ, s p ≤ v → v ≤ maxLevelRadius f H (b n) p →
          ∃ (J : ℕ) (I : S → S), WeakWitness f xStar p v B J I

end YeChenII.HiIntermediateSpec
