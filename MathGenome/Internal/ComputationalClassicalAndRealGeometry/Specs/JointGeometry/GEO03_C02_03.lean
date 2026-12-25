import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C02_03_Dual
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Projective

/-! The lattice and projective incidence statements of GEO03-C02-03. -/

namespace JointGeometry.ProjectiveDualitySpec

open MulOpposite ProjectiveDualSpec ProjectiveSpec

/-- The annihilator of a subspace of the dual, pulled back along evaluation. -/
def preannihilator {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    (S : Submodule D (RightDual D V)) : Submodule Dᵐᵒᵖ V where
  carrier := {x | ∀ f ∈ S, f x = 0}
  zero_mem' := fun f _ => f.map_zero
  add_mem' := by
    intro x y hx hy f hf
    rw [map_add, hx f hf, hy f hf, add_zero]
  smul_mem' := by
    intro a x hx f hf
    rw [map_smul, hx f hf, smul_zero]

set_option linter.checkUnivs false in
def preannihilatorType := ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V],
  Submodule D (RightDual D V) → Submodule Dᵐᵒᵖ V

def preannihilatorAnnihilator : Prop :=
  ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (U : Submodule Dᵐᵒᵖ V),
    preannihilator (annihilator U) = U

def annihilatorPreannihilator : Prop :=
  ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (S : Submodule D (RightDual D V)),
    annihilator (preannihilator S) = S

def annihilatorBijective : Prop :=
  ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V],
    Function.Bijective (annihilator (D := D) (V := V))

def annihilatorLeIff : Prop :=
  ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (U W : Submodule Dᵐᵒᵖ V),
    annihilator U ≤ annihilator W ↔ W ≤ U

def annihilatorSup : Prop :=
  ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (U W : Submodule Dᵐᵒᵖ V),
    annihilator (U ⊔ W) = annihilator U ⊓ annihilator W

def annihilatorInf : Prop :=
  ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (U W : Submodule Dᵐᵒᵖ V),
    annihilator (U ⊓ W) = annihilator U ⊔ annihilator W

def annihilatorFinrank : Prop :=
  ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (U : Submodule Dᵐᵒᵖ V),
    Module.finrank D (annihilator U) = Module.finrank Dᵐᵒᵖ V - Module.finrank Dᵐᵒᵖ U

/-- Every primal line determines a unique dual point, and every dual point arises this way. -/
def planeLinePoint : Prop :=
  ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V], Module.finrank Dᵐᵒᵖ V = 3 →
    (∀ L : Submodule Dᵐᵒᵖ V, IsLine L →
      ∃! q : Projectivization D (RightDual D V), q.submodule = annihilator L) ∧
    (∀ q : Projectivization D (RightDual D V),
      ∃! L : Submodule Dᵐᵒᵖ V, IsLine L ∧ q.submodule = annihilator L)

/-- Every primal point determines a dual line, and the dual lines recover the primal points. -/
def planePointLine : Prop :=
  ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V], Module.finrank Dᵐᵒᵖ V = 3 →
    (∀ p : Projectivization Dᵐᵒᵖ V, IsLine (annihilator p.submodule)) ∧
    (∀ M : Submodule D (RightDual D V), IsLine M →
      ∃! p : Projectivization Dᵐᵒᵖ V, annihilator p.submodule = M)

/-- Incidence with a line is exchanged with incidence of the dual point. -/
def incidenceDual : Prop :=
  ∀ {D V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (p : Projectivization Dᵐᵒᵖ V)
    (q : Projectivization D (RightDual D V)) (L : Submodule Dᵐᵒᵖ V),
    q.submodule = annihilator L →
      (p ∈ pointSet L ↔ q ∈ pointSet (annihilator p.submodule))

/-- A family of points lies on a line exactly when the dual lines share a point. -/
def collinearIffConcurrent : Prop :=
  ∀ {D V ι : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V], Module.finrank Dᵐᵒᵖ V = 3 →
    ∀ p : ι → Projectivization Dᵐᵒᵖ V,
      (∃ L : Submodule Dᵐᵒᵖ V, IsLine L ∧ ∀ i, p i ∈ pointSet L) ↔
      ∃ q : Projectivization D (RightDual D V),
        ∀ i, q ∈ pointSet (annihilator (p i).submodule)

/-- A family of lines shares a point exactly when the dual points lie on a line. -/
def concurrentIffCollinear : Prop :=
  ∀ {D V ι : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V], Module.finrank Dᵐᵒᵖ V = 3 →
    ∀ (L : ι → Submodule Dᵐᵒᵖ V) (q : ι → Projectivization D (RightDual D V)),
      (∀ i, (q i).submodule = annihilator (L i)) →
      ((∃ p : Projectivization Dᵐᵒᵖ V, ∀ i, p ∈ pointSet (L i)) ↔
        ∃ M : Submodule D (RightDual D V), IsLine M ∧ ∀ i, q i ∈ pointSet M)

end JointGeometry.ProjectiveDualitySpec
