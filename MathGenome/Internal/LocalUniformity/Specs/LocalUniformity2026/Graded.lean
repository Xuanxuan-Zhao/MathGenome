import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMultidegreeData
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvGrid
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Bch

import Mathlib.Analysis.Normed.Group.Submodule
open scoped BigOperators

namespace LocalUniformity.GradedSpec

open Classical InvPolySpec InvMultidegreeDataSpec InvSizeSpec

noncomputable section
set_option maxHeartbeats 1600000

universe u v w
variable {N : NilpotentLieGroup.{u,v}} {r : ℕ} {D : DegreeSet r}

scoped instance algebraNorm (N : NilpotentLieGroup.{u,v}) : NormedAddCommGroup N.Algebra :=
  N.modelNorm

scoped instance algebraNormedSpace (N : NilpotentLieGroup.{u,v}) : NormedSpace ℝ N.Algebra :=
  N.modelScalar

/-- Exactly the nonconstant tags present in the degree set. -/
abbrev Tag (D : DegreeSet r) :=
  {a : MultiIndex r D.bound // a.val ∈ D.indices ∧ a.val ≠ 0}

instance (D : DegreeSet r) : Fintype (Tag D) := Fintype.ofFinite _

abbrev index (a : Tag D) : Fin r → ℕ := a.val.val

/-- The finite direct sum of the tagged layers, with its product vector-space structure. -/
abbrev Model (L : Filtration N D) := (a : Tag D) → L.layer (index a)

instance modelNorm (L : Filtration N D) : NormedAddCommGroup (Model L) := by
  letI : NormedAddCommGroup N.Algebra := algebraNorm N
  letI (a : Tag D) : NormedAddCommGroup (L.layer (index a)) :=
    Submodule.normedAddCommGroup _
  change NormedAddCommGroup ((a : Tag D) → L.layer (index a))
  exact Pi.normedAddCommGroup

instance modelNormedSpace (L : Filtration N D) : NormedSpace ℝ (Model L) := by
  letI : NormedAddCommGroup N.Algebra := algebraNorm N
  letI : NormedSpace ℝ N.Algebra := algebraNormedSpace N
  letI (a : Tag D) : NormedAddCommGroup (L.layer (index a)) :=
    Submodule.normedAddCommGroup _
  letI (a : Tag D) : NormedSpace ℝ (L.layer (index a)) :=
    NormedSpace.induced ℝ _ N.Algebra (L.layer (index a)).subtype
  change NormedSpace ℝ ((a : Tag D) → L.layer (index a))
  exact Pi.normedSpace


def bracket (L : Filtration N D) (x y : Model L) : Model L := fun c =>
  ⟨∑ a : Tag D, ∑ b : Tag D,
    if index a + index b = index c then ⁅(x a : N.Algebra), (y b : N.Algebra)⁆ else 0, by
      classical
      refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
      split_ifs with h
      · rw [← h]
        exact L.bracket_mem (x a).property (y b).property
      · exact Submodule.zero_mem _⟩

def evaluate (L : Filtration N D) : Model L →ₗ[ℝ] N.Algebra :=
  ∑ a : Tag D, (L.layer (index a)).subtype.comp (LinearMap.proj a)

/-- Keep the components with tags in a specified set. -/
def project (L : Filtration N D) (S : Set (Fin r → ℕ)) : Model L →ₗ[ℝ] Model L :=
  LinearMap.pi fun a => if index a ∈ S then LinearMap.proj a else 0

/-- The sum of the tagged components indexed by the set. -/
def supported (L : Filtration N D) (S : Set (Fin r → ℕ)) : Submodule ℝ (Model L) :=
  LinearMap.ker (project L Sᶜ)

def tail (L : Filtration N D) (a : Fin r → ℕ) : Submodule ℝ (Model L) :=
  supported L (Set.Ici a)

def ordinaryTail (L : Filtration N D) (i : ℕ) : Submodule ℝ (Model L) :=
  supported L {a | max 1 i ≤ totalDegree a}

/-- Each logarithmic coefficient goes into its own tagged component. -/
def lift {L : Filtration N D} (p : Trajectory L) (x : Fin r → ℝ) : Model L :=
  fun a => monomial (index a) x • ⟨p.coefficient a.val, p.mem_layer a.val⟩

def LowerCentralVanishes {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : InvBCHSpec.RealLieBracket E) (k : ℕ) : Prop :=
  letI := h
  LieModule.lowerCentralSeries ℝ E E k = ⊥

def algebraStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {r : ℕ} {D : DegreeSet r} (L : Filtration N D),
    ∃ h : InvBCHSpec.RealLieBracket (Model L),
      (∀ x y, h.bracket x y = bracket L x y) ∧
      @LowerCentralVanishes (Model L) (modelNorm L) (modelNormedSpace L) h D.bound ∧
      (∀ x y, evaluate L (bracket L x y) = ⁅evaluate L x, evaluate L y⁆) ∧
      (∀ α β x y, x ∈ tail L α → y ∈ tail L β → bracket L x y ∈ tail L (α + β)) ∧
      (∀ i j x y, x ∈ ordinaryTail L i → y ∈ ordinaryTail L j →
        bracket L x y ∈ ordinaryTail L (i + j)) ∧
      ∀ α ∈ D.indices, (∀ β ∈ D.indices, α ≤ β → α = β) →
        ∀ x ∈ tail L α, ∀ y, bracket L x y = 0

def projectionStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {r : ℕ} {D : DegreeSet r} (L : Filtration N D),
    (∀ S : LowerSet (Fin r → ℕ), ∀ x y,
      project L (S : Set _) (bracket L x y) =
        project L (S : Set _)
          (bracket L (project L (S : Set _) x) (project L (S : Set _) y))) ∧
    ∀ (m : ℕ) (S : Fin m → LowerSet (Fin r → ℕ)),
      (∀ α ∈ D.indices, α ≠ 0 → ∃ j, α ∈ S j) →
      Function.Injective (fun x j => project L (S j : Set _) x)

def trajectoryStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {r : ℕ} {D : DegreeSet r}
    (L : Filtration N D) (p : Trajectory L),
    p.logPolynomial 0 = 0 →
    (∀ x, evaluate L (lift p x) = p.logPolynomial x) ∧
    ∀ S : LowerSet (Fin r → ℕ), ∀ x,
      evaluate L (project L (S : Set _) (lift p x)) =
        ∑ a : MultiIndex r D.bound,
          if a.val ∈ (S : Set _) then monomial a.val x • p.coefficient a else 0

/-- The ordinary total-degree set includes the constant multi-index. -/
def totalDegreeSet (r k : ℕ) : DegreeSet r where
  indices := {a | totalDegree a ≤ k}
  downwardClosed := fun _ _ hab hb => (Finset.sum_le_sum fun i _ => hab i).trans hb
  bound := k
  totalDegree_le := fun _ h => h

/-- Ordinary degree data give the multidegree layer at a tag of that total degree. -/
def ordinaryStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k r d : ℕ} (M : FilteredNilmanifold N k)
    (B : AdaptedIntegralBasis M d) (A : ℝ) (C : ℕ),
    B.structureConstantsHeightAtMost (Q A C) → ControlledCount A C d →
    ∃ L : Filtration N (totalDegreeSet r k),
      ControlledFiltration B A C L ∧
      (∀ a, (L.layer a : Set N.Algebra) = M.lieLayer (totalDegree a)) ∧
      ∀ p : AdaptedPolynomial M.toFilteredLieGroup r, ∃ P : Trajectory L,
        (∀ a, P.coefficient a = p.coefficient a) ∧ ∀ x, P.logPolynomial x = p.logPolynomial x

/-- A reference basis is chosen once for each tag and reused under every projection. -/
structure ComponentBases (L : Filtration N D) where
  dim : Tag D → ℕ
  basis : ∀ a, Module.Basis (Fin (dim a)) ℝ (L.layer (index a))

def grid {L : Filtration N D} (b : ComponentBases L) (q : ℕ) : Set (Model L) :=
  {x | ∀ a i, ∃ z : ℤ, (b.basis a).repr (x a) i = (q : ℝ) * (z : ℝ)}

def IsControlledBasis {L : Filtration N D} {k d : ℕ} {M : FilteredNilmanifold N k}
    (b : ComponentBases L) (B : AdaptedIntegralBasis M d) (A : ℝ) (C : ℕ) : Prop :=
  ControlledCount A C (∑ a, b.dim a) ∧
  (∀ a i j, RationalEntryHeightAtMost (B.basis.repr ((b.basis a i : L.layer (index a)) :
    N.Algebra) j) (Q A C)) ∧
  ∀ (a b' c : Tag D) (i : Fin (b.dim a)) (j : Fin (b.dim b')) (l : Fin (b.dim c))
    (h : index a + index b' = index c),
    RationalEntryHeightAtMost
      ((b.basis c).repr
        ⟨⁅(b.basis a i : N.Algebra), (b.basis b' j : N.Algebra)⁆,
          h ▸ L.bracket_mem (b.basis a i).property (b.basis b' j).property⟩ l)
      (Q A C)

def basisStatement : Prop :=
  ∀ r K C : ℕ, ∃ C' : ℕ,
    ∀ {N : NilpotentLieGroup.{u,v}} {D : DegreeSet r} {k d : ℕ}
      {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
      (L : Filtration N D) (A : ℝ),
      2 ≤ A → D.bound ≤ K → ControlledFiltration B A C L →
      ∃ b : ComponentBases L, IsControlledBasis b B A C'

/-- Exponential realization of a restricted set of components, with precisely
the common grid and with induced multi-index and ordinary filtrations. -/
structure GridModel {L : Filtration N D} (b : ComponentBases L) (q : ℕ)
    (S : Set (Fin r → ℕ)) where
  group : NilpotentLieGroup.{0,0}
  space : FilteredNilmanifold group D.bound
  dim : ℕ
  basis : AdaptedIntegralBasis space dim
  filtration : Filtration group D
  coordinates : supported L S ≃ₗ[ℝ] group.Algebra
  bracket_coordinates : ∀ x y : supported L S,
    ((coordinates.symm ⁅coordinates x, coordinates y⁆ : supported L S) : Model L) =
      project L S (bracket L x y)
  lattice_coordinates : ∀ x : supported L S,
    group.exp (coordinates x) ∈ space.lattice ↔ (x : Model L) ∈ grid b q
  ordinary_coordinates : ∀ (i : ℕ) (x : supported L S),
    coordinates x ∈ space.lieLayer i ↔ (x : Model L) ∈ ordinaryTail L i
  layer_coordinates : ∀ a (x : supported L S),
    coordinates x ∈ filtration.layer a ↔ if a ∈ D.indices then (x : Model L) ∈ tail L a else x = 0

def GridModel.expCoordinates {L : Filtration N D} {b : ComponentBases L} {q : ℕ}
    {S : Set (Fin r → ℕ)} (G : GridModel b q S) (x : supported L S) : G.group.G :=
  G.group.exp (G.coordinates x)

def latticeStatement : Prop :=
  ∀ r K s k C m : ℕ, ∃ C' : ℕ,
    ∀ {N : NilpotentLieGroup.{u,v}} {D : DegreeSet r} {d : ℕ}
      {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
      (L : Filtration N D) (S : Fin m → LowerSet (Fin r → ℕ)) (A : ℝ),
      2 ≤ A → D.bound ≤ K → N.lowerCentral (s + 1) = ⊥ →
      ControlledFiltration B A C L →
      (∀ α ∈ D.indices, α ≠ 0 → ∃ j, α ∈ S j) →
      ∃ (b : ComponentBases L) (q : ℕ)
        (G : GridModel b q Set.univ) (P : ∀ j, GridModel b q (S j : Set _))
        (e : G.group.G →* N.G) (f : ∀ j, G.group.G →* (P j).group.G),
        0 < q ∧ (q : ℝ) ≤ Q A C' ∧ IsControlledBasis b B A C' ∧
        ControlledFiltration G.basis A C' G.filtration ∧
        (∀ j, ControlledFiltration (P j).basis A C' (P j).filtration) ∧
        Continuous e ∧ (∀ j, Continuous (f j)) ∧
        (∀ x : supported L Set.univ, e (G.expCoordinates x) = N.exp (evaluate L x)) ∧
        (∀ j (x : supported L Set.univ), ∃ y : supported L (S j : Set _),
          (y : Model L) = project L (S j : Set _) x ∧
          f j (G.expCoordinates x) = GridModel.expCoordinates (P j) y) ∧
        (∀ g : G.group.G, g ∈ G.space.lattice → e g ∈ M.lattice) ∧
        Function.Injective (fun (g : G.group.G) (j : Fin m) => f j g) ∧
        ∀ g : G.group.G, g ∈ G.space.lattice ↔ ∀ j : Fin m, f j g ∈ (P j).space.lattice

/-- Pullback along evaluation preserves the phase on a central subspace
whose image lies in the originally specified frequency space. -/
def frequencyStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k l : ℕ} {M : FilteredNilmanifold N k}
      {G : NilpotentLieGroup.{w,w}} {Y : FilteredNilmanifold G l}
      (e : G.G →* N.G) (a : G.Algebra →ₗ[ℝ] N.Algebra)
      {U : Submodule ℝ G.Algebra} {T : Submodule ℝ N.Algebra}
      (ι : U →ₗ[ℝ] T) (η : T →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ)
      (p : Y.Quotient → M.Quotient),
    (∀ x, e (G.exp x) = N.exp (a x)) →
    (∀ g ∈ Y.lattice, e g ∈ M.lattice) →
    (∀ g : G.G, p (QuotientGroup.mk g) = QuotientGroup.mk (e g)) →
    (∀ z : U, (ι z : N.Algebra) = a z) →
    (∀ (z : U) (x : G.Algebra), ⁅(z : G.Algebra), x⁆ = 0) →
    HasVerticalFrequency M η F →
    HasVerticalFrequency Y (η.comp ι) (F ∘ p)

end

end LocalUniformity.GradedSpec
