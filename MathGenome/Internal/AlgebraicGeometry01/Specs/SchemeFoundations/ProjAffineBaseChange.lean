import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import Mathlib.RingTheory.TensorProduct.Maps

/-! Affine base change for Proj, GEO-01 Proposition 6.4. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization
open scoped TensorProduct

namespace Specs.SchemeFoundations.ProjAffineBaseChange

universe u

variable {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
  [Algebra R S] [Algebra R B] (G : ℕ → Submodule R B) [GradedAlgebra G]

/-- Scalars act in degree zero. The submodule description of the grading specifies the same
data as the additive grading together with a map from the base ring into degree zero. -/
def scalarToZero : R →+* G 0 :=
  (algebraMap R B).codRestrict (SetLike.GradeZero.subring G) fun r => by
    change algebraMap R B r ∈ G 0
    exact SetLike.algebraMap_mem_graded G r

/-- We write the scalar factor first, using the canonical tensor commutation equivalence. -/
abbrev grading (S : Type u) [CommRing S] [Algebra R S] (G : ℕ → Submodule R B) :=
  fun i => (G i).baseChange S

abbrev scalarInclusion : G →+*ᵍ grading S G where
  __ := (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := B)).toRingHom
  map_mem hx := Submodule.tmul_mem_baseChange_of_mem 1 hx

abbrev ChartGenerating : Prop :=
  (HomogeneousIdeal.irrelevant (grading S G)) ≤
    (HomogeneousIdeal.irrelevant G).map (scalarInclusion (S := S) G)

instance chartAlgebra (f : B) : Algebra R (Away G f) :=
  ((fromZeroRingHom G (Submonoid.powers f)).comp (scalarToZero G)).toAlgebra

/-- The map from the base-changed original chart, induced by extension of fractions and by
the scalar inclusion. -/
def chartMap (f : B) :
    S ⊗[R] Away G f →ₐ[S] Away (grading S G) (scalarInclusion (S := S) G f) := by
  let C := Away (grading S G) (scalarInclusion (S := S) G f)
  letI : Algebra S C := chartAlgebra (grading S G) (scalarInclusion (S := S) G f)
  letI : Algebra R C := .compHom C (algebraMap R S)
  haveI : @IsScalarTower R S C _ (Algebra.toSMul (R := S)) (Algebra.toSMul (R := R)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let m : Away G f →ₐ[R] C :=
    { Away.map (scalarInclusion (S := S) G) f with
      commutes' := fun r => by
        apply val_injective
        change (Away.map (scalarInclusion (S := S) G) f
          (mk ⟨0, scalarToZero G r, 1, one_mem _⟩)).val =
          (mk (x := Submonoid.powers (scalarInclusion (S := S) G f))
            ⟨0, scalarToZero (grading S G) (algebraMap R S r), 1, one_mem _⟩).val
        rw [HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk, val_mk, val_mk]
        congr 1
        change (1 : S) ⊗ₜ[R] algebraMap R B r = algebraMap R S r ⊗ₜ[R] (1 : B)
        simpa only [Algebra.smul_def, mul_one] using
          (TensorProduct.smul_tmul r (1 : S) (1 : B)).symm }
  exact AlgHom.liftEquiv R S _ C m

abbrev structureMap : Proj G ⟶ Spec (CommRingCat.of R) :=
  Proj.toSpecZero G ≫ Spec.map (CommRingCat.ofHom (scalarToZero G))

def ringBaseMap : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R S))

/-- Each degree piece is identified by the canonical inclusion on simple tensors. -/
def GradingType : Prop :=
  ∀ i : ℕ, ∃ e : S ⊗[R] G i ≃ₗ[S] grading S G i,
    ∀ (s : S) (b : G i), (e (s ⊗ₜ[R] b) : S ⊗[R] B) = s ⊗ₜ[R] (b : B)

def MultiplicationType : Prop :=
  ∀ (i j : ℕ) (x y : S ⊗[R] B), x ∈ grading S G i → y ∈ grading S G j →
    x * y ∈ grading S G (i + j)

def ChartType : Prop :=
  ∀ (d : ℕ) (f : B), 0 < d → f ∈ G d →
    Function.Bijective (chartMap (S := S) G f)

def CoverType : Prop :=
  (⨆ i : (Proj.affineOpenCover G).I₀,
    Proj.basicOpen (grading S G) (scalarInclusion (S := S) G i.2)) = ⊤

/-- The two canonical projections exhibit the base-changed Proj as the fibre product. -/
def PullbackType : Prop :=
  ∃ h : ChartGenerating (S := S) G,
    IsPullback (Proj.map (scalarInclusion (S := S) G) h)
      (structureMap (grading S G)) (structureMap G) (ringBaseMap (R := R) (S := S))

section Iterated

variable {T : Type u} [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T]

/-- Compatibility with a second scalar extension under the canonical tensor identification.
Both projections of the direct comparison agree with those of the iterated comparison. -/
def IteratedType : Prop :=
  ∃ (hS : ChartGenerating (S := S) G)
    (hT : ChartGenerating (S := T) G)
    (hST : ChartGenerating (S := T) (grading S G))
    (e : grading T G →+*ᵍ grading T (grading S G))
    (he : HomogeneousIdeal.irrelevant (grading T (grading S G)) ≤
      (HomogeneousIdeal.irrelevant (grading T G)).map e),
    (∀ x, e x = (Algebra.TensorProduct.cancelBaseChange R S T T B).symm x) ∧
    Proj.map e he ≫ Proj.map (scalarInclusion (S := T) G) hT =
      Proj.map (scalarInclusion (S := T) (grading S G)) hST ≫
        Proj.map (scalarInclusion (S := S) G) hS ∧
    Proj.map e he ≫ structureMap (grading T G) =
      structureMap (grading T (grading S G))

end Iterated

section OriginalGrading

variable {σ : Type u} [SetLike σ B] [AddSubgroupClass σ B]
  (D : ℕ → σ) [GradedRing D] (a : R →+* D 0)

/-- The scalar action induced by the specified ring map into degree zero. -/
abbrev algebraOfZero : Algebra R B :=
  ((algebraMap (D 0) B).comp a).toAlgebra

/-- Regard each of the original additive pieces as a submodule over the specified base. -/
def inducedGrading :
    letI := algebraOfZero D a
    ℕ → Submodule R B := by
  letI := algebraOfZero D a
  intro i
  exact
    { carrier := {x | x ∈ D i}
      zero_mem' := zero_mem (D i)
      add_mem' := add_mem
      smul_mem' := fun r x hx => zero_add i ▸ SetLike.mul_mem_graded (a r).2 hx }

@[instance_reducible]
def inducedGradedRing :
    letI := algebraOfZero D a
    GradedAlgebra (inducedGrading D a) := by
  letI := algebraOfZero D a
  exact
    { one_mem := SetLike.one_mem_graded D
      mul_mem _ _ _ _ hx hy := SetLike.mul_mem_graded (A := D) hx hy
      decompose' := DirectSum.decompose D
      left_inv := DirectSum.Decomposition.left_inv (ℳ := D)
      right_inv := DirectSum.Decomposition.right_inv (ℳ := D) }

abbrev originalInclusion :
    letI := algebraOfZero D a
    D →+*ᵍ grading S (inducedGrading D a) := by
  letI := algebraOfZero D a
  exact
    { __ := (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := B)).toRingHom
      map_mem := fun hx => Submodule.tmul_mem_baseChange_of_mem 1 hx }

/-- Pullback over the original ring map into degree zero, in the original Proj coordinates. -/
def OriginalPullbackType : Prop :=
  letI := algebraOfZero D a
  letI := inducedGradedRing D a
  ∃ h : HomogeneousIdeal.irrelevant (grading S (inducedGrading D a)) ≤
      (HomogeneousIdeal.irrelevant D).map (originalInclusion (S := S) D a),
    IsPullback (Proj.map (originalInclusion (S := S) D a) h)
      (structureMap (grading S (inducedGrading D a)))
      (Proj.toSpecZero D ≫ Spec.map (CommRingCat.ofHom a))
      (ringBaseMap (R := R) (S := S))

end OriginalGrading

/-! Complete declaration types for the parameterized statements above. -/

def GradingStatement : Prop :=
  ∀ {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B] (G : ℕ → Submodule R B) [GradedAlgebra G],
    GradingType (S := S) G

def MultiplicationStatement : Prop :=
  ∀ {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B] (G : ℕ → Submodule R B) [GradedAlgebra G],
    MultiplicationType (S := S) G

def ChartGeneratingStatement : Prop :=
  ∀ {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B] (G : ℕ → Submodule R B) [GradedAlgebra G],
    ChartGenerating (S := S) G

def CoverStatement : Prop :=
  ∀ {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B] (G : ℕ → Submodule R B) [GradedAlgebra G],
    CoverType (S := S) G

def ChartStatement : Prop :=
  ∀ {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B] (G : ℕ → Submodule R B) [GradedAlgebra G],
    ChartType (S := S) G

def PullbackStatement : Prop :=
  ∀ {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B] (G : ℕ → Submodule R B) [GradedAlgebra G],
    PullbackType (S := S) G

def IteratedStatement : Prop :=
  ∀ {R S B : Type u} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B] (G : ℕ → Submodule R B) [GradedAlgebra G]
    {T : Type u} [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T],
    IteratedType (S := S) (T := T) G

def OriginalPullbackStatement : Prop :=
  ∀ {R S B : Type u} [CommRing R] [CommRing S] [CommRing B] [Algebra R S]
    {σ : Type u} [SetLike σ B] [AddSubgroupClass σ B]
    (D : ℕ → σ) [GradedRing D] (a : R →+* D 0),
    OriginalPullbackType (S := S) D a

end Specs.SchemeFoundations.ProjAffineBaseChange
