import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves

open Set
noncomputable section
namespace FourVolumes.EQ02.Clock
universe u v
variable {E : Type u} {P : Type v}

def elapsed (s : ℝ) (I : Set ℝ) := {h | s + h ∈ I}
def absolute (s : ℝ) (J : Set ℝ) := {t | t - s ∈ J}
def augment (s : ℝ) (p : P) (x : ℝ → E) (h : ℝ) := ((s + h, x (s + h)), p)
def recover (s : ℝ) (z : ℝ → (ℝ × E) × P) (t : ℝ) := (z (t - s)).1.2

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

def autonomous (f : ℝ → E → P → E) (_ : ℝ) (z : (ℝ × E) × P) :=
  (((1 : ℝ), f z.1.1 z.1.2 z.2), (0 : P))

def Correspondence : Prop :=
  ∀ {E : Type u} {P : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (U : Set ((ℝ × E) × P)) (f : ℝ → E → P → E) (s : ℝ) (ξ : E) (p : P),
    let old := fun I x => ClassicalIVP (DomainSlice U p) (FieldSlice f p) I x s ξ
    let new := fun J z => ClassicalIVP (univ ×ˢ U) (autonomous f) J z 0 ((s, ξ), p)
    (∀ I x, old I x → new (elapsed s I) (augment s p x) ∧
      SameCurve (absolute s (elapsed s I)) (recover s (augment s p x)) I x) ∧
    (∀ J z, new J z → old (absolute s J) (recover s z) ∧
      SameCurve (elapsed s (absolute s J)) (augment s p (recover s z)) J z) ∧
    (∀ I (x : ℝ → E) K y, ExtendsCurve I x K y ↔
      ExtendsCurve (elapsed s I) (augment s p x) (elapsed s K) (augment s p y)) ∧
    (∀ J z L w, new J z → new L w →
      (ExtendsCurve J z L w ↔
        ExtendsCurve (absolute s J) (recover s z) (absolute s L) (recover s w)))

end FourVolumes.EQ02.Clock
