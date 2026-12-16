import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.PowerData
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.SelectPower
import Mathlib.Data.PNat.Find
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Sequences

open Filter
open scoped Topology

namespace ShiftLimits

noncomputable section

private def refineApproximation {f : Phase} {N : ℕ → ℕ+} {r : ℕ+}
    (a : PowerApproximation f N r) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    PowerApproximation f N r where
  subsequence := a.subsequence ∘ σ
  strictMono_subsequence := a.strictMono_subsequence.comp hσ
  character := a.character
  bound := a.bound
  bound_pos := a.bound_pos
  frequency := a.frequency ∘ σ
  bounds j := a.bounds (σ j)

theorem exists_powerData : SelectPowerSpec.selection := by
  classical
  intro f N hN
  by_cases h : ∃ r, AdmissiblePower f N r
  · obtain ⟨a⟩ := PNat.find_spec h
    let u : ℕ → ({p : ℕ // p.Prime} → Circle) := fun j p =>
      ((f ^ (PNat.find h : ℕ)) *
        (Phase.characterStar a.character * Phase.twist (a.frequency j)).conj) p
    -- The countable product of circles is compact and first countable.
    obtain ⟨x, σ, hσ, hx⟩ := SeqCompactSpace.tendsto_subseq u
    let w := Phase.ofPrimeValues (fun p => if hp : p.Prime then x ⟨p, hp⟩ else 1)
    let d : PositivePowerData f N :=
      { power := PNat.find h
        approximation := refineApproximation a σ hσ
        minimal := fun _ hr => PNat.find_min' h hr
        persistent := w
        primeLimit := by
          intro p hp
          change Tendsto (fun j => u (σ j) ⟨p, hp⟩) atTop (𝓝 (w p))
          rw [Phase.ofPrimeValues_apply_prime _ p hp, dite_eq_left hp]
          exact tendsto_pi_nhds.mp hx ⟨p, hp⟩ }
    exact ⟨.positive d, hN.comp d.approximation.strictMono_subsequence.tendsto_atTop⟩
  · exact ⟨.noPower (fun r hr => h ⟨r, hr⟩), hN⟩

theorem existsUnique_powerPersistent : SelectPowerSpec.persistentUniqueness := by
  intro f N d
  refine ⟨d.persistent, d.primeLimit, ?_⟩
  intro w hw
  exact Phase.ext_on_primes (fun p hp => tendsto_nhds_unique (hw p hp) (d.primeLimit p hp))

theorem positivePowerData_refine : SelectPowerSpec.refinement := by
  intro f N d σ hσ
  let e : PositivePowerData f N :=
    { power := d.power
      approximation := refineApproximation d.approximation σ hσ
      minimal := d.minimal
      persistent := d.persistent
      primeLimit := fun p hp => (d.primeLimit p hp).comp hσ.tendsto_atTop }
  exact ⟨e, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Any power admissible after extraction was admissible on the original sequence. -/
theorem admissiblePower_of_subsequence {f : Phase} {N : ℕ → ℕ+} {r : ℕ+}
    {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    AdmissiblePower f (N ∘ σ) r → AdmissiblePower f N r := by
  rintro ⟨a⟩
  exact ⟨{ subsequence := σ ∘ a.subsequence
           strictMono_subsequence := hσ.comp a.strictMono_subsequence
           character := a.character
           bound := a.bound
           bound_pos := a.bound_pos
           frequency := a.frequency
           bounds := a.bounds }⟩

theorem powerData_rebase : SelectPowerSpec.rebasing := by
  intro f N d σ hσ
  cases d with
  | noPower hn =>
    exact ⟨.noPower (fun _ hr => hn _ (admissiblePower_of_subsequence hσ hr)),
      rfl, rfl, rfl⟩
  | positive d =>
    change ∃ e : PowerData f (N ∘ d.approximation.subsequence ∘ σ),
      selectedPower e = (d.power : ℕ) ∧
      selectedCutoffs e = N ∘ d.approximation.subsequence ∘ σ ∧
      powerNoiseLaw e = powerNoiseLaw (PowerDataSpec.PowerData.positive d) ∘ σ
    let e : PositivePowerData f (N ∘ d.approximation.subsequence ∘ σ) :=
      { power := d.power
        approximation :=
          { subsequence := id
            strictMono_subsequence := strictMono_id
            character := d.approximation.character
            bound := d.approximation.bound
            bound_pos := d.approximation.bound_pos
            frequency := d.approximation.frequency ∘ σ
            bounds := fun j => d.approximation.bounds (σ j) }
        minimal := fun r hr =>
          d.minimal r (admissiblePower_of_subsequence
            (d.approximation.strictMono_subsequence.comp hσ) hr)
        persistent := d.persistent
        primeLimit := fun p hp => (d.primeLimit p hp).comp hσ.tendsto_atTop }
    exact ⟨.positive e, rfl, rfl, rfl⟩

private theorem finite_characters_below (K : ℕ) :
    Finite {χ : LocalUniformity.ModelCharacter // (χ.level : ℕ) < K} := by
  let Level := {q : ℕ+ // (q : ℕ) < K}
  have : Finite Level :=
    Finite.of_injective (fun q : Level => (⟨q.val, q.property⟩ : Fin K))
      (fun _ _ h => Subtype.ext (Subtype.ext (congrArg Fin.val h)))
  let level (i : Level) : ℕ := i.val
  have (i : Level) : Finite (DirichletCharacter ℂ (level i)) := by
    let : NeZero (level i) := ⟨i.val.ne_zero⟩
    infer_instance
  let encode (χ : {χ : LocalUniformity.ModelCharacter // (χ.level : ℕ) < K}) :
      Σ i : Level, DirichletCharacter ℂ (level i) :=
    ⟨⟨χ.val.level, χ.property⟩, χ.val.character⟩
  apply Finite.of_injective encode
  rintro ⟨⟨q, χ, hχ⟩, hq⟩ ⟨⟨r, ψ, hψ⟩, hr⟩ h
  have hqr : q = r := congrArg (fun x => x.1.val) h
  subst r
  have hχψ : χ = ψ := by
    have he : (⟨⟨q, hq⟩, χ⟩ : Sigma (fun i : Level => DirichletCharacter ℂ (level i))) =
        ⟨⟨q, hq⟩, ψ⟩ := h
    exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
  subst ψ
  rfl

theorem exists_fixedCharacter_subsequence : SelectPowerSpec.fixedCharacter := by
  intro χ C hC
  obtain ⟨K, hK⟩ := exists_nat_gt C
  have hχ (j : ℕ) : ((χ j).level : ℕ) < K := by
    have hj := hC j
    rw [(χ j).primitive] at hj
    exact_mod_cast hj.trans_lt hK
  let u (j : ℕ) : {ψ : LocalUniformity.ModelCharacter // (ψ.level : ℕ) < K} :=
    ⟨χ j, hχ j⟩
  have := finite_characters_below K
  have hfreq : ∃ᶠ j in atTop, ∃ ψ, u j = ψ := Frequently.of_forall fun j => ⟨u j, rfl⟩
  obtain ⟨ψ, hψ⟩ := frequently_exists.mp hfreq
  obtain ⟨σ, hσ, hEq⟩ := extraction_of_frequently_atTop hψ
  exact ⟨ψ, σ, hσ, fun j => congrArg Subtype.val (hEq j)⟩

end

end ShiftLimits
