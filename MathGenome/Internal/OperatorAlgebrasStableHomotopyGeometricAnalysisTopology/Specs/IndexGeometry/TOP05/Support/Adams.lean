import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Theories
import Mathlib.CategoryTheory.Preadditive.Basic

noncomputable section
open CategoryTheory MonoidalCategory JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.AdamsSpec
open TheoriesSpec Sequential
universe u
set_option maxHeartbeats 800000
variable (P : Presentation.{u})

/-- First two arrows of a distinguished triangle, in the sequential model. -/
def Triangle {A B C : Ho.{u}} (f : A ⟶ B) (g : B ⟶ C) : Prop :=
  let L := localizeSpectrum ⋙ P.comparison.functor
  ∃ (D F : SequentialSpectrum.{u}) (h : D ⟶ F)
    (a : A ≅ L.obj D) (b : B ≅ L.obj F) (c : C ≅ L.obj (convenientMappingCofiber h)),
    f ≫ b.hom = a.hom ≫ L.map h ∧
    g ≫ c.hom = b.hom ≫ L.map (convenientCofiberInclusion h)

def smash (A B : Ho.{u}) := letI := P.derived; A ⊗ B
def right {A B : Ho.{u}} (f : A ⟶ B) (Y : Ho.{u}) : smash P A Y ⟶ smash P B Y :=
  letI := P.derived
  f ▷ Y
def sphere := letI := P.derived; 𝟙_ Ho.{u}
def unit {E : Ho.{u}} (R : StableRing P E) : sphere P ⟶ E :=
  letI := P.derived
  letI : MonObj E := R
  MonObj.one
def insert {E : Ho.{u}} (R : StableRing P E) (Y : Ho.{u}) : Y ⟶ smash P E Y :=
  letI := P.derived
  (λ_ Y).inv ≫ right P (unit P R) Y

/-- U may be the sphere or the smashing localization of the sphere.
In the latter case X and E are local and the unit factors through U. -/
structure Fiber {E : Ho.{u}} (R : StableRing P E) where
  U : Ho.{u}
  loc : sphere P ⟶ U
  idempotent : IsIso (right P loc U)
  localE : IsIso (right P loc E)
  η : U ⟶ E
  extendsUnit : loc ≫ η = unit P R
  I : Ho.{u}
  i : I ⟶ U
  fiber : Triangle P i η

variable {P} {E : Ho.{u}} {R : StableRing P E} (F : Fiber P R) (X : Ho.{u})
def stage : ℕ → Ho.{u}
  | 0 => X
  | s+1 => smash P F.I (stage s)
def layer (s : ℕ) := smash P E (stage F X s)
def step (s : ℕ) (e : IsIso (right P F.loc (stage F X s))) :
    stage F X (s+1) ⟶ stage F X s :=
  letI := P.derived
  right P F.i _ ≫ inv (right P F.loc _) ≫ (λ_ _).hom

structure Resolution where
  localStage : ∀ s, IsIso (right P F.loc (stage F X s))
  triangles : ∀ s, Triangle P (step F X s (localStage s)) (insert P R (stage F X s))

variable {F X} (D : Resolution F X)
def toInput : (s : ℕ) → (stage F X s ⟶ X)
  | 0 => 𝟙 X
  | s+1 => step F X s (D.localStage s) ≫ toInput s

structure Quotients where
  obj : ℕ → Ho.{u}
  q : ∀ s, X ⟶ obj s
  cofiber : ∀ s, Triangle P (toInput D s) (q s)
  down : ∀ s, obj (s+1) ⟶ obj s
  comm : ∀ s, q (s+1) ≫ down s = q s
  incl : ∀ s, layer F X s ⟶ obj (s+1)
  factor : ∀ s, insert P R (stage F X s) ≫ incl s = toInput D s ≫ q (s+1)
  successive : ∀ s, Triangle P (incl s) (down s)

variable {D} (T : Quotients D)
/-- A sequential homotopy limit modeled by the fiber of 1 minus shift. -/
structure Completion where
  [add : Preadditive Ho.{u}]
  prod : Ho.{u}
  pr : ∀ s, prod ⟶ T.obj s
  product : ∀ (Y : Ho.{u}) (f : ∀ s, Y ⟶ T.obj s), ∃! g : Y ⟶ prod, ∀ s, g ≫ pr s = f s
  diff : prod ⟶ prod
  formula : ∀ s, diff ≫ pr s = pr s - pr (s+1) ≫ T.down s
  target : Ho.{u}
  into : target ⟶ prod
  limit : Triangle P into diff
  compare : X ⟶ target
  compatible : ∀ s, compare ≫ into ≫ pr s = T.q s

abbrev group (Y : Ho.{u}) (j : ℤ) := (homotopy j).obj Y
def E₁ (F : Fiber P R) (X : Ho.{u}) (s : ℕ) (t : ℤ) := group (layer F X s) (t-s)
def destination (r s : ℕ) (t : ℤ) : ℕ × ℤ := (s+r,t+r-1)
variable {T} (L : Completion T)
def filtration (j : ℤ) (s : ℕ) : AddSubgroup (group L.target j) :=
  ((homotopy j).map (L.into ≫ L.pr s) |>.hom).ker

def imageFormula : Prop :=
  ∀ {P : Presentation.{u}} {E : Ho.{u}} {R : StableRing P E}
    {F : Fiber P R} {X : Ho.{u}} {D : Resolution F X} {T : Quotients D}
    (L : Completion T), IsIso L.compare → ∀ (j : ℤ) (s : ℕ) (x : group L.target j),
      x ∈ filtration L j s ↔
        ∃ y : group (stage F X s) j, (homotopy j).map (toInput D s ≫ L.compare) y = x

variable (T) in
def derivedVanishes : Prop :=
  ∀ (j : ℤ) (a : ∀ s, group (T.obj s) j), ∃ b : ∀ s, group (T.obj s) j,
    ∀ s, b s - (homotopy j).map (T.down s) (b (s+1)) = a s

variable (T) in
def descend (s : ℕ) : (n : ℕ) → (T.obj (s+n) ⟶ T.obj s)
  | 0 => 𝟙 _
  | n+1 => T.down (s+n) ≫ descend s n

variable (T) in
/-- Realize Z∞/B∞ inside π_j P_(s+1). The image of π_j Q_s kills exactly
the incoming boundaries. Outgoing obstructions vanish iff there are lifts
through every finite number of further stages. -/
def permanent (j : ℤ) (s : ℕ) (z : group (T.obj (s+1)) j) : Prop :=
  (∃ y : group (layer F X s) j, (homotopy j).map (T.incl s) y = z) ∧
  ∀ n, ∃ w : group (T.obj (s+1+n)) j, (homotopy j).map (descend T (s+1) n) w = z

/-- The comparison out of F^s is restriction to P_(s+1), with kernel
F^(s+1). Completeness is expressed with compatible coset representatives. -/
def StrongConvergence : Prop :=
  derivedVanishes T ∧ ∀ j : ℤ,
    (∀ x, x ∈ filtration L j 0) ∧
    (∀ s, filtration L j (s+1) ≤ filtration L j s) ∧
    (∀ x, (∀ s, x ∈ filtration L j s) → x = 0) ∧
    (∀ a : ℕ → group L.target j, (∀ s, a (s+1) - a s ∈ filtration L j s) →
      ∃ x, ∀ s, x - a s ∈ filtration L j s) ∧
    ∀ s z, permanent T j s z ↔ ∃ x ∈ filtration L j s,
      (homotopy j).map (L.into ≫ L.pr (s+1)) x = z

abbrev A (E : Ho.{u}) := group E
abbrev Gamma (P : Presentation.{u}) (E : Ho.{u}) := group (smash P E E)
abbrev M (P : Presentation.{u}) (E X : Ho.{u}) := group (smash P E X)

variable (P) (E) (R)
def etaL (j : ℤ) : A E j ⟶ Gamma P E j :=
  letI := P.derived
  (homotopy j).map ((ρ_ E).inv ≫ E ◁ unit P R)
def etaR (j : ℤ) : A E j ⟶ Gamma P E j :=
  (homotopy j).map (insert P R E)
def counit (j : ℤ) : Gamma P E j ⟶ A E j :=
  letI := P.derived
  letI : MonObj E := R
  (homotopy j).map (MonObj.mul (X := E))
/-- Target before applying the inverse Künneth map, with Γ on the left. -/
def coaction (Y : Ho.{u}) (j : ℤ) : M P E Y j ⟶ M P E (smash P E Y) j :=
  letI := P.derived
  (homotopy j).map (E ◁ insert P R Y)
def coproduct := coaction P E R E

/-- Homogeneous generators of the normalized cobar groups before multilinearity
and balancing. The last slot is the left comodule coefficient. -/
structure Word (Y : Ho.{u}) (s : ℕ) where
  degrees : Fin s → ℤ
  letters : ∀ i, ((counit P E R (degrees i)).hom.ker)
  coefficientDegree : ℤ
  coefficient : M P E Y coefficientDegree

def internalDegree {Y : Ho.{u}} {s : ℕ} (w : Word P E R Y s) : ℤ :=
  (∑ i, w.degrees i) + w.coefficientDegree

def cobarObject (Y : Ho.{u}) : ℕ → Ho.{u}
  | 0 => smash P E Y
  | n+1 => smash P E (cobarObject Y n)

/-- Multiply adjacent E factors. -/
def degeneracy (Y : Ho.{u}) : (n : ℕ) → Fin (n+1) →
    (cobarObject P E Y (n+1) ⟶ cobarObject P E Y n)
  | n, ⟨0,_⟩ => by
    letI := P.derived
    letI : MonObj E := R
    let Z := Nat.casesOn (motive := fun _ => Ho.{u}) n Y (fun k => cobarObject P E Y k)
    have h : cobarObject P E Y n = smash P E Z := by cases n <;> rfl
    rw [cobarObject, h]
    exact (α_ E E Z).inv ≫ (MonObj.mul (X := E)) ▷ Z
  | 0, ⟨i+1,h⟩ => by omega
  | n+1, ⟨i+1,h⟩ => by
    letI := P.derived
    exact E ◁ degeneracy Y n ⟨i, Nat.lt_of_succ_lt_succ h⟩

def normalized (Y : Ho.{u}) (s : ℕ) (t : ℤ) :
    AddSubgroup (group (cobarObject P E Y s) t) :=
  match s with
  | 0 => ⊤
  | n+1 => ⨅ i, ((homotopy t).map (degeneracy P E R Y n i)).hom.ker
-- Signatures
abbrev TriangleType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.Triangle.{u})
abbrev smashType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.smash.{u})
abbrev rightType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.right.{u})
abbrev sphereType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.sphere.{u})
abbrev unitType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.unit.{u})
abbrev insertType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.insert.{u})
abbrev FiberType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.Fiber.{u})
abbrev FiberValue := @IndexGeometry.TOP05.AdamsSpec.Fiber.{u}
abbrev stageType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.stage.{u})
abbrev layerType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.layer.{u})
abbrev stepType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.step.{u})
abbrev ResolutionType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.Resolution.{u})
abbrev ResolutionValue := @IndexGeometry.TOP05.AdamsSpec.Resolution.{u}
abbrev toInputType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.toInput.{u})
abbrev QuotientsType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.Quotients.{u})
abbrev QuotientsValue := @IndexGeometry.TOP05.AdamsSpec.Quotients.{u}
abbrev CompletionType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.Completion.{u})
abbrev CompletionValue := @IndexGeometry.TOP05.AdamsSpec.Completion.{u}
abbrev groupType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.group.{u})
abbrev E₁Type := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.E₁.{u})
abbrev destinationType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.destination)
abbrev filtrationType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.filtration.{u})
abbrev derivedVanishesType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.derivedVanishes.{u})
abbrev descendType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.descend.{u})
abbrev permanentType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.permanent.{u})
abbrev StrongConvergenceType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.StrongConvergence.{u})
abbrev AType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.A.{u})
abbrev GammaType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.Gamma.{u})
abbrev MType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.M.{u})
abbrev etaLType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.etaL.{u})
abbrev etaRType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.etaR.{u})
abbrev counitType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.counit.{u})
abbrev coactionType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.coaction.{u})
abbrev coproductType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.coproduct.{u})
abbrev WordType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.Word.{u})
abbrev WordValue := @IndexGeometry.TOP05.AdamsSpec.Word.{u}
abbrev internalDegreeType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.internalDegree.{u})
abbrev cobarObjectType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.cobarObject.{u})
abbrev degeneracyType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.degeneracy.{u})
abbrev normalizedType := BundleSpec.signature (@IndexGeometry.TOP05.AdamsSpec.normalized.{u})
end IndexGeometry.TOP05.AdamsSpec
