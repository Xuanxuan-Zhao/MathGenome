import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.PeriodicPrimitive
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.NearIdentity

noncomputable section
open Set
namespace JointExpansions.AN15.Averaging.Second
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Regular (P B : ℝ) (q : ℝ → E → E) (d : ℝ → E → E →L[ℝ] E) : Prop :=
  Data P univ q ∧ Joint univ d ∧ Spatial univ q d ∧
  (∀ t x, ‖q t x‖ ≤ B) ∧ (∀ t x, ‖d t x‖ ≤ B)

def Twice (P B : ℝ) (q : ℝ → E → E) (d : ℝ → E → E →L[ℝ] E) : Prop :=
  Regular P B q d ∧ ∃ a : ℝ → E → E →L[ℝ] E →L[ℝ] E,
    Joint univ a ∧ Spatial univ d a ∧ ∀ t x, ‖a t x‖ ≤ B

def drift (P : ℝ) (f g : ℝ → E → E) (df : ℝ → E → E →L[ℝ] E) (t : ℝ) (x : E) :=
  g t x + df t x (centered P f t x)

def Inverts (δ : ℝ) (u : ℝ → E → E) (Y : ℝ × E → E) : Prop :=
  ContDiff ℝ 1 Y ∧ (∀ t y, Y (t,y + δ • u t y) = y) ∧
    ∀ t x, Y (t,x) + δ • u t (Y (t,x)) = x

def Corrector (P : ℝ) (u r : ℝ → E → E) : Prop :=
  Data P univ u ∧ ContDiff ℝ 1 (Function.uncurry u) ∧
  ∀ x, mean P u x = 0 ∧ ∀ t, HasDerivAt (fun s => u s x) (r t x) t

def transformType : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P B : ℝ} {f g : ℝ → E → E} {df dg : ℝ → E → E →L[ℝ] E},
    0 < P → Twice P B f df → Twice P B g dg → (∀ x, mean P f x = 0) →
    let u := centered P f
    let H := drift P f g df
    let v := centered P H
    Corrector P u f ∧ Corrector P v (fun t x => H t x - mean P H x) ∧
    (∃ K d, Regular P K H d) ∧
    ∃ C > (0 : ℝ), ∃ η > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < η →
      ∃ Y Z : ℝ × E → E, Inverts ε u Y ∧ Inverts (ε^2) v Z ∧
      (∀ t x, ‖Z (t,Y (t,x)) - x‖ ≤ C * ε) ∧
      ∀ (x : ℝ → E) (s : Set ℝ) (t : ℝ),
        HasDerivWithinAt x (ε • f t (x t) + ε^2 • g t (x t)) s t →
        let y := fun a => Y (a,x a)
        let z := fun a => Z (a,y a)
        ∃ p q : E, HasDerivWithinAt y p s t ∧ HasDerivWithinAt z q s t ∧
          ‖p - ε^2 • H t (y t)‖ ≤ C * ε^3 ∧
          ‖q - ε^2 • mean P H (z t)‖ ≤ C * ε^3
end JointExpansions.AN15.Averaging.Second
