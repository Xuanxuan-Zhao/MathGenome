import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Frame

namespace JointGeometry.CrossRatioSpec

open ProjectiveSpec

set_option linter.checkUnivs false

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

abbrev lineTripleTarget : Fin 3 → Projectivization F (Fin 2 → F) :=
  ![FrameSpec.linePoint none, FrameSpec.linePoint (some 0), FrameSpec.linePoint (some 1)]

def NormalizesLineTriple (p : Fin 3 → Projectivization F V)
    (f : Projectivization F V → Projectivization F (Fin 2 → F)) : Prop :=
  IsProjectivity f ∧ ∀ i, f (p i) = lineTripleTarget i

/-- Select the normalization of a distinct triple in a two-dimensional space. -/
noncomputable def normalizeLineTriple (p : Fin 3 → Projectivization F V) :
    Projectivization F V → Projectivization F (Fin 2 → F) := by
  classical
  exact if h : ∃ f, NormalizesLineTriple p f then h.choose else fun _ => FrameSpec.linePoint none

/-- The extended coordinate of the fourth point after normalizing the first three.
The fourth point may coincide with any member of the triple. -/
noncomputable def crossRatio (p : Fin 3 → Projectivization F V) (d : Projectivization F V) :
    FrameSpec.LineValue F :=
  @Function.invFun _ _ ⟨none⟩ FrameSpec.linePoint (normalizeLineTriple p d)

/-- The two-column determinant in a basis of the vector two-space. -/
def lineDet (b : Module.Basis (Fin 2) F V) (x y : V) : F :=
  b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0

def lineTripleTargetType := ∀ {F : Type*} [Field F],
  Fin 3 → Projectivization F (Fin 2 → F)

def NormalizesLineTripleType := ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V],
  (Fin 3 → Projectivization F V) →
    (Projectivization F V → Projectivization F (Fin 2 → F)) → Prop

def normalizeLineTripleType := ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V],
  (Fin 3 → Projectivization F V) → Projectivization F V → Projectivization F (Fin 2 → F)

def crossRatioType := ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V],
  (Fin 3 → Projectivization F V) → Projectivization F V → FrameSpec.LineValue F

def lineDetType := ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V],
  Module.Basis (Fin 2) F V → V → V → F

def uniqueLineTripleProjectivity : Prop :=
  ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (_hV : Module.finrank F V = 2) (p : Fin 3 → Projectivization F V),
    Function.Injective p → ∃! f, NormalizesLineTriple p f

def normalizeLineTripleSpec : Prop :=
  ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (_hV : Module.finrank F V = 2) (p : Fin 3 → Projectivization F V),
    Function.Injective p → NormalizesLineTriple p (normalizeLineTriple p)

def crossRatioAtNormalization : Prop :=
  ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (_hV : Module.finrank F V = 2) (p : Fin 3 → Projectivization F V),
    Function.Injective p →
    ∀ (f : Projectivization F V → Projectivization F (Fin 2 → F)),
      NormalizesLineTriple p f → ∀ d, FrameSpec.linePoint (crossRatio p d) = f d

def crossRatioFinite : Prop :=
  ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (_hV : Module.finrank F V = 2) (q : Fin 4 → Projectivization F V),
    Function.Injective q →
    ∃ t : F, t ≠ 0 ∧ t ≠ 1 ∧ crossRatio (q ∘ Fin.castSucc) (q (Fin.last 3)) = some t

def crossRatioDeterminant : Prop :=
  ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (b : Module.Basis (Fin 2) F V) (v : Fin 4 → V) (hv : ∀ i, v i ≠ 0),
    let q := fun i => Projectivization.mk F (v i) (hv i)
    Function.Injective q →
    lineDet b (v 0) (v 3) ≠ 0 ∧ lineDet b (v 1) (v 2) ≠ 0 ∧
      crossRatio (q ∘ Fin.castSucc) (q (Fin.last 3)) =
        some (lineDet b (v 1) (v 3) * lineDet b (v 0) (v 2) /
          (lineDet b (v 0) (v 3) * lineDet b (v 1) (v 2)))

def crossRatioInvariant : Prop :=
  ∀ {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (_hV : Module.finrank F V = 2)
    (_hW : Module.finrank F W = 2) (p : Fin 3 → Projectivization F V),
    Function.Injective p →
    ∀ (e : V ≃ₗ[F] W) (d : Projectivization F V),
      crossRatio (projectivity e ∘ p) (projectivity e d) = crossRatio p d

def quadrupleProjectivityIff : Prop :=
  ∀ {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (_hV : Module.finrank F V = 2)
    (_hW : Module.finrank F W = 2) (p : Fin 4 → Projectivization F V)
    (q : Fin 4 → Projectivization F W),
    Function.Injective p → Function.Injective q →
    ((∃ f : Projectivization F V → Projectivization F W,
        IsProjectivity f ∧ ∀ i, f (p i) = q i) ↔
      crossRatio (p ∘ Fin.castSucc) (p (Fin.last 3)) =
        crossRatio (q ∘ Fin.castSucc) (q (Fin.last 3)))

/-- The invariant of a projective line, represented by its vector subspace, is
computed in any basis of that subspace. -/
def crossRatioOnLine : Prop :=
  ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (U : Submodule F V), IsLine U →
    ∀ (b : Module.Basis (Fin 2) F U) (p : Fin 3 → Projectivization F U),
      Function.Injective p →
      ∀ d : Projectivization F U,
        crossRatio (projectivity b.equivFun ∘ p) (projectivity b.equivFun d) = crossRatio p d

end JointGeometry.CrossRatioSpec
