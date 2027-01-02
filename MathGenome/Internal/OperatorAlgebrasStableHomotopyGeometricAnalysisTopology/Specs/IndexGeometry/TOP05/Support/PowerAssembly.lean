import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Configuration
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Grassmann
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi

noncomputable section
open JointGeometry.Spectra.Specs JointGeometry.CWReplacement.Specs
open JointTopology.Homotopy P202.Cellular
open scoped ComplexConjugate unitInterval
universe u v
namespace IndexGeometry.TOP05.PowerSpec

/-- Coordinate stages of the countable complex inner product universe.
Only vectors supported below N occur in this stage. -/
abbrev Vec := ℕ → ℂ
structure Frame (k N : ℕ) where
  vec : Fin k → Vec
  bound : ∀ i j, N ≤ j → vec i j = 0
  orth : ∀ i j, ∑ a ∈ Finset.range N, conj (vec i a) * vec j a = if i = j then 1 else 0

instance {k N} : TopologicalSpace (Frame k N) :=
  TopologicalSpace.induced Frame.vec inferInstance

variable (X : BasedSpace.{u})
structure Stage (k N : ℕ) where
  label : Fin k → X
  frame : Frame k N

instance {k N} : TopologicalSpace (Stage X k N) :=
  let t := TopologicalSpace.induced (fun a : Stage X k N => (a.label, a.frame)) inferInstance
  @TopologicalSpace.compactlyGenerated.{u} _ t

abbrev Raw := Σ k N, Stage X k N
variable {X}
def fiber (a : Raw X) (x : X) : Submodule ℂ Vec :=
  Submodule.span ℂ {v | ∃ i, x ≠ X.point ∧ a.2.2.label i = x ∧ a.2.2.frame.vec i = v}

variable (X)
abbrev Config := Quotient (Setoid.ker (@fiber X))
def proj (a : Raw X) : Config X := Quotient.mk _ a
def empty : Config X := proj X ⟨0, 0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
  fun i => Fin.elim0 i⟩
def space := based (Config X) (empty X)
variable {X}
def atLabel (c : Config X) : X → Submodule ℂ Vec :=
  Quotient.lift fiber (fun _ _ h => h) c

def special : Prop :=
  ∀ {J : Type u} [Finite J] (Y : J → BasedSpace.{u}), (∀ j, Nonempty (Spaces.basedCells (Y j))) →
    ∃ f : C(Config (wedgeSpace Y), ∀ j, Config (Y j)),
      (∀ c j (x : Y j), x ≠ (Y j).point →
        atLabel (f c j) x = atLabel c (wedgeInclusion Y j x)) ∧
      HPi.Spec.weakEquivalence f

def relabel {Y : BasedSpace.{u}} (g : X → Y) (a : Raw X) : Raw Y :=
  ⟨a.1, a.2.1, g ∘ a.2.2.label, a.2.2.frame⟩

abbrev Assembly (X : BasedSpace.{u}) := BasedMap (space X) (loops (space (suspension X)))
def IsAssembly (f : Assembly X) : Prop :=
  ∀ (a : Raw X) (t : I), asPath (f (proj X a)) t =
    proj (suspension X) (relabel (Y := suspension X) (suspMk X t) a)

def sphere : ℕ → BasedSpace.{0}
  | 0 => based Bool false
  | n+1 => suspension (sphere n)

def positive : Prop :=
  ∀ n, 0 < n → ∃ f : Assembly (sphere n), IsAssembly f ∧ HPi.Spec.weakEquivalence f.hom

abbrev M := space (sphere 0)
abbrev L := loops (space (sphere 1))
def block (b : ℕ) : Vec →ₗ[ℂ] Vec where
  toFun v i := if i % 2 = b then v (i / 2) else 0
  map_add' := by intros; ext i; simp; split <;> simp
  map_smul' := by intros; ext i; simp

def classes (A : Type v) [TopologicalSpace A] (B : BasedSpace.{0}) : Setoid C(A,B) where
  r := ContinuousMap.Homotopic
  iseqv := ⟨ContinuousMap.Homotopic.refl, fun h => h.symm, fun h k => h.trans k⟩

/-- Completion tested on unbased finite CW complexes. The last two clauses
give generation by differences and the common-stabilizer criterion. -/
def Completes (f : Assembly (sphere 0)) : Prop :=
  ∀ (A : Type v) [TopologicalSpace A] [CWStructure A] [Finite (Σ n, Cell A n)],
    ∃ (_ : AddCommMonoid (Quotient (classes A M))) (_ : AddCommGroup (Quotient (classes A L))),
      (∀ a b : C(A,M), ∃ c : C(A,M),
        (∀ x, atLabel (X := sphere 0) (c x) true =
          (atLabel (X := sphere 0) (a x) true).map (block 0) ⊔
          (atLabel (X := sphere 0) (b x) true).map (block 1)) ∧
        Quotient.mk (classes A M) c = Quotient.mk _ a + Quotient.mk _ b) ∧
      (∀ a b : C(A,L), ∃ c : C(A,L),
        (∀ x, asPath (c x) = (asPath (a x)).trans (asPath (b x))) ∧
        Quotient.mk (classes A L) c = Quotient.mk _ a + Quotient.mk _ b) ∧
      ∃ F : Quotient (classes A M) →+ Quotient (classes A L),
        (∀ a, F (Quotient.mk _ a) = Quotient.mk _ (f.hom.comp a)) ∧
        (∀ y, ∃ a b, y = F a - F b) ∧
        ∀ a b, F a = F b ↔ ∃ c, a + c = b + c

def completion : Prop := ∃ f : Assembly (sphere 0), IsAssembly f ∧ Completes.{v} f

def assembly : Prop := ∀ X : BasedSpace.{u}, ∃ f : Assembly X, IsAssembly f

end IndexGeometry.TOP05.PowerSpec
