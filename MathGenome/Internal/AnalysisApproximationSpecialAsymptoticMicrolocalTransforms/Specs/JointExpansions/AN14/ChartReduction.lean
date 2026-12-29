import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ChartData

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve.ChartRow.Spec

/-- The same field works near the whole vertical fibre. The acceleration
identity uses the partial derivatives of the first chart component. -/
def reduction : Prop :=
  ∀ (r : ChartRow) (p : Parameters) (s a : ℂ), r.admissible p → r.sign p s →
    a ∈ base r.energy.equation → r.reductionAt p s a →
    ∃ G : ℂ → ℂ → ℂ → ℂ, ∀ᶠ w : ℂ × ℂ in 𝓝 (a,0), ∀ v : ℂ,
      let x := w.1
      let u := w.2
      let D := r.velocity p s
      AnalyticAt ℂ (fun z : ℂ × ℂ × ℂ => (D z.1 z.2.1 z.2.2, G z.1 z.2.1 z.2.2)) (x,u,v) ∧
      (u ≠ 0 → r.regular x u ∧
        r.R p x u (D x u v) = deriv (fun t => D t u v) x +
          deriv (fun t => D x t v) u * D x u v + u^r.k * G x u v)

/-- Holomorphic branch and affine inversion of the velocity coordinate. -/
def reversible : Prop :=
  ∀ (r : ChartRow) (p : Parameters) (s x u : ℂ),
    ordinary r.energy.equation x (r.Y x u) → u ≠ 0 → deriv (r.Y x) u ≠ 0 →
    ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g (x,r.Y x u) ∧ g (x,r.Y x u) = u ∧
      (∀ᶠ w : ℂ × ℂ in 𝓝 (x,u), g (w.1,r.Y w.1 w.2) = w.2) ∧
      ∀ᶠ w : ℂ × ℂ in 𝓝 (x,r.Y x u),
        let t := w.1
        let b := g w
        b ≠ 0 ∧ r.Y t b = w.2 ∧ ∀ z : ℂ, ∃! v : ℂ, r.Z t b (r.velocity p s t b v) = z

/-- Chain rule in both directions at a regular point. -/
def equationChange : Prop :=
  ∀ (r : ChartRow) (p : Parameters) (s x : ℂ) (u v : ℂ → ℂ),
    AnalyticAt ℂ u x → AnalyticAt ℂ v x →
    ordinary r.energy.equation x (r.Y x (u x)) → u x ≠ 0 → deriv (r.Y x) (u x) ≠ 0 →
    (∀ᶠ t in 𝓝 x, deriv u t = r.velocity p s t (u t) (v t)) →
    let y := fun t => r.Y t (u t)
    let D := r.velocity p s
    AnalyticAt ℂ y x ∧ deriv y x = r.Z x (u x) (deriv u x) ∧
    (deriv (deriv y) x = rhs r.energy.equation p x (y x) (deriv y x) ↔
      r.R p x (u x) (deriv u x) = deriv (fun t => D t (u x) (v x)) x +
        deriv (fun t => D x t (v x)) (u x) * deriv u x + (u x)^r.k * deriv v x)

def recovery : Prop :=
  ∀ (r : ChartRow) (p : Parameters) (s a : ℂ) (u : ℂ → ℂ) (v : ℂ),
    r.sign p s → a ∈ base r.energy.equation → AnalyticAt ℂ u a →
    deriv u a = r.velocity p s a (u a) v →
    MeromorphicAt (fun t => r.Y t (u t)) a ∧
    (r.value = none → u a = 0 → deriv u a = s ∧ deriv u a ≠ 0)

end JointExpansions.AN14.Painleve.ChartRow.Spec
