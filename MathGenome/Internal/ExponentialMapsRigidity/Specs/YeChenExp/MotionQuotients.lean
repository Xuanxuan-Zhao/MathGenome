import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.PeriodicMotion

noncomputable section

open D12Complex Filter Metric Set

namespace Specs.YeChenExp.MotionQuotients

def periodicLocus (param : ℂ) : Set ℂ := {z | ∃ n, Exp.PeriodicPoint param n z}

/-- The normalization and slice properties of the periodic point motion. -/
def IsPeriodicMotion (U : Set ℂ) (param₀ : ℂ) (h : ℂ → ℂ → ℂ) : Prop :=
  (∀ z ∈ periodicLocus param₀, h param₀ z = z ∧ HolomorphicOn U (fun param => h param z)) ∧
  (∀ param ∈ U, BijOn (h param) (periodicLocus param₀) (periodicLocus param))

/-- Three distinct points of the base periodic locus, with common chord endpoint (b). -/
def DistinctPeriodicTriple (param₀ b c d : ℂ) : Prop :=
  b ∈ periodicLocus param₀ ∧ c ∈ periodicLocus param₀ ∧ d ∈ periodicLocus param₀ ∧
    c ≠ b ∧ d ≠ b ∧ d ≠ c

abbrev motionQuotient_type := (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ → ℂ → ℂ

def motionQuotient : motionQuotient_type :=
  fun h b c d param => (h param d - h param b) / (h param c - h param b)

abbrev motionVelocity_type := (ℂ → ℂ → ℂ) → ℂ → ℂ → ℂ

def motionVelocity : motionVelocity_type :=
  fun h param₀ z => deriv (fun param => h param z) param₀

def motionQuotient_holomorphic_omits_type : Prop :=
  ∀ (U : Set ℂ) (param₀ : ℂ) (h : ℂ → ℂ → ℂ), IsPeriodicMotion U param₀ h →
    ∀ b c d, DistinctPeriodicTriple param₀ b c d →
      HolomorphicOn U (motionQuotient h b c d) ∧
      (∀ param ∈ U, motionQuotient h b c d param ≠ 0 ∧ motionQuotient h b c d param ≠ 1) ∧
      motionQuotient h b c d param₀ = (d - b) / (c - b)

def motionQuotient_bounds_type : Prop :=
  ∀ (a : ℂ) (r : ℝ) (param₀ : ℂ) (h : ℂ → ℂ → ℂ),
    let U := ball a r
    param₀ ∈ U → IsPeriodicMotion U param₀ h →
    ∀ K : Set ℂ, IsCompact K → K ⊆ U →
    ∀ m M : ℝ, 0 < m → m ≤ M →
      ∃ L B : ℝ, 0 < L ∧ ∀ b c d, DistinctPeriodicTriple param₀ b c d →
        ‖(d - b) / (c - b)‖ ∈ Icc m M →
        ∀ param ∈ K, L ≤ ‖motionQuotient h b c d param‖ ∧ ‖motionQuotient h b c d param‖ ≤ B

def motionQuotient_tendsto_zero_type : Prop :=
  ∀ (a : ℂ) (r : ℝ) (param₀ : ℂ) (h : ℂ → ℂ → ℂ),
    let U := ball a r
    param₀ ∈ U → IsPeriodicMotion U param₀ h →
    ∀ b c d : ℕ → ℂ, (∀ n, DistinctPeriodicTriple param₀ (b n) (c n) (d n)) →
      Tendsto (fun n => ‖(d n - b n) / (c n - b n)‖) atTop (nhds 0) →
      TendstoLocallyUniformlyOn (fun n => motionQuotient h (b n) (c n) (d n))
        (fun _ => 0) atTop U

def motionVelocity_chord_bound_type : Prop :=
  ∀ (a : ℂ) (r : ℝ) (param₀ : ℂ) (h : ℂ → ℂ → ℂ),
    let U := ball a r
    param₀ ∈ U → IsPeriodicMotion U param₀ h →
    ∀ m M : ℝ, 0 < m → m ≤ M →
      ∃ C : ℝ, 0 < C ∧ ∀ b c d, DistinctPeriodicTriple param₀ b c d →
        ‖(d - b) / (c - b)‖ ∈ Icc m M →
        ‖(motionVelocity h param₀ d - motionVelocity h param₀ b) / (d - b) -
          (motionVelocity h param₀ c - motionVelocity h param₀ b) / (c - b)‖ ≤ C

end Specs.YeChenExp.MotionQuotients
