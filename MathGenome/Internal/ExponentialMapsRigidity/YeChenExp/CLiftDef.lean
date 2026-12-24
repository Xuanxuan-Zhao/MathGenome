import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLiftDef

noncomputable section

namespace YeChenExp

universe u

/-- A univalent chart lifting the exponential coordinate at a marked point. -/
abbrev CLiftChart (M : ℝ) (U : Set ℂ) (G : ℂ → ℂ) (x : ℂ) :=
  Specs.YeChenExp.CLiftDef.CLiftChart M U G x

/-- The countably labeled lift data of Proposition 5.3. -/
abbrev CLiftData (M : ℝ) (L : Type u) [Countable L] :=
  Specs.YeChenExp.CLiftDef.CLiftData M L

namespace CLiftData

/-- The endpoint of the chosen chart at the stretch parameter (M). -/
def endpoint {M : ℝ} {L : Type u} [Countable L] (d : CLiftData M L) (x : d.A) : ℂ :=
  (d.chart x).J (M : ℂ)

/-- The initial disk coordinate is obtained by evaluating the lift equation at (1). -/
theorem entry_eq {M : ℝ} {L : Type u} [Countable L] (d : CLiftData M L) (x : d.A) :
    d.G (d.label x) x =
      Complex.exp (Complex.I * ((d.chart x).θ : ℂ) - ((d.chart x).δ : ℂ)) := by
  let c := d.chart x
  have h₁ : (1 : ℂ) ∈ c.domain :=
    c.segment_subset ⟨1, ⟨le_rfl, d.one_lt.le⟩, Complex.ofReal_one⟩
  simpa only [c.at_one, mul_one] using c.lift_eq 1 h₁

end CLiftData

end YeChenExp
