import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D01_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.MixedGerm

noncomputable section
namespace FourVolumes.EQ01.D01_04.Spec
open Spatial.Spec Transverse.Spec D01_01.Spec Filter Topology
open scoped ContDiff

/-- The normal derivatives give common representatives of the coefficient germs. -/
def Converges {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Space n) (d : ℕ → Space n → E) (u : Chart n → E) : Prop :=
  AnalyticAt ℝ u (p,0) ∧
  (∀ j, d j =ᶠ[𝓝 p] tr ((D (T n))^[j] u)) ∧
  ∀ᶠ y in 𝓝 (p,(0 : ℝ)), HasSum
    (fun j : ℕ => (y.2 ^ j / (j.factorial : ℝ)) • (D (T n))^[j] u (y.1,0)) (u y)

def resultType : Prop :=
  MixedGerm.Spec.mixedGermType ∧
  MixedGerm.Spec.holomorphicMixedGermType ∧
  (∀ {n N m : ℕ}, 1 ≤ m → ∀ (p : Space n) (s : Expr n N) (d : Data n N),
    Valid ω (p,0) m s → Regular ω p m d → Formal p m s d →
    ∃ u, Converges p d u ∧ (D (T n))^[m] u =ᶠ[𝓝 (p,0)] (fun y => eval u y s)) ∧
  (∀ {n N m : ℕ}, 1 ≤ m → ∀ (p : Space n) (s : CExpr n N) (d : CData n N),
    CValid ω (p,0) m s → CRegular ω p m d → CFormal p m s d →
    ∃ u, Converges p d u ∧ (D (T n))^[m] u =ᶠ[𝓝 (p,0)] (fun y => Ceval u y s))

end FourVolumes.EQ01.D01_04.Spec
