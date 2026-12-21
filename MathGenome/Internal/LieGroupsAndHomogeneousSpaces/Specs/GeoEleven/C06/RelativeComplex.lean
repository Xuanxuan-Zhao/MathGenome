import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.DeRhamAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C03.Isotropy
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.TangentLie
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.ExteriorCalculus

open scoped ContDiff Manifold

namespace Specs.GeoEleven.RelativeComplex

open Forms DeRhamAlgebra

/-- Alternating covariant tensors on the tangent quotient, fixed by every
element of the subgroup acting by the quotient adjoint representation. -/
def fixedCochains {E K : Type*} [AddCommGroup E] [Module ℝ E] [Monoid K]
    (A : Submodule ℝ E) (ρ : K →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))) (q : ℕ) :
    Submodule ℝ ((E ⧸ A) [⋀^Fin q]→ₗ[ℝ] ℝ) where
  carrier := {a | ∀ (h : K) (v : Fin q → E ⧸ A), a (fun i => ρ h (v i)) = a v}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb h v => congrArg₂ (· + ·) (ha h v) (hb h v)
  smul_mem' := fun c _ ha h v => congrArg (c • ·) (ha h v)

abbrev Cochains {E K : Type*} [AddCommGroup E] [Module ℝ E] [Monoid K]
    (A : Submodule ℝ E) (ρ : K →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))) (q : ℕ) :=
  ↥(fixedCochains A ρ q)

/-- Exterior product with the signed shuffle normalization used for forms. -/
noncomputable def cochainWedge {V : Type*} [AddCommGroup V] [Module ℝ V] {p q : ℕ}
    (a : V [⋀^Fin p]→ₗ[ℝ] ℝ) (b : V [⋀^Fin q]→ₗ[ℝ] ℝ) :
    V [⋀^Fin (p + q)]→ₗ[ℝ] ℝ :=
  (LinearMap.mul' ℝ ℝ).compAlternatingMap
    ((a.domCoprod b).domDomCongr finSumFinEquiv)

/-- The degree-zero sum is empty. In positive degree an increasing pair has
the form `(i.castSucc, j.succ)` with `i ≤ j`. The minus sign accounts for
the successor in the second index. -/
noncomputable def bracketSum {V : Type*} [Bracket V V] :
    (q : ℕ) → ((Fin q → V) → ℝ) → (Fin (q + 1) → V) → ℝ
  | 0, _, _ => 0
  | q + 1, a, v =>
    -∑ i : Fin (q + 1), ∑ j ∈ Finset.Ici i, (-1 : ℤ) ^ (i.val + j.val) •
      a (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆
        (j.removeNth (i.castSucc.removeNth v)))

section
variable {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Group G]
  [TopologicalSpace G] [ChartedSpace E G] [NormedAddCommGroup F] [NormedSpace ℝ F]
  (H : Subgroup G) [ChartedSpace F (G ⧸ H)]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "Q" => (G ⧸ H)
local notation "π" => (QuotientGroup.mk : G → Q)
local notation "o" => (π 1)

variable [LieGroup 𝓘(ℝ, E) ∞ G]

/-- Degreewise linear equivalences preserving the unit, exterior product and
differential identify the two differential graded algebras. -/
structure Correspondence (A : Submodule ℝ E)
    (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace J o)
    (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))) where
  forms : FormComplex J (actionMaps (M := Q) G)
  eval : ∀ q, forms.forms q ≃ₗ[ℝ] fixedCochains A ρ q
  eval_apply : ∀ q (a : forms.forms q) (v : Fin q → E ⧸ A),
    (eval q a).val v = a.val o (fun i => e (v i))
  eval_pullback : ∀ q (a : forms.forms q) (v : Fin q → E),
    (eval q a).val (fun i => A.mkQ (v i)) = pullbackValue I J π a.val 1 v
  d : ∀ q, fixedCochains A ρ q →ₗ[ℝ] fixedCochains A ρ (q + 1)
  chain : ∀ q (a : forms.forms q), eval (q + 1) (forms.d q a) = d q (eval q a)
  d_sq : ∀ q (a : fixedCochains A ρ q), d (q + 1) (d q a) = 0
  bracket_formula : ∀ q (a : fixedCochains A ρ q) (v : Fin (q + 1) → E),
    (d q a).val (fun i => A.mkQ (v i)) =
      bracketSum (V := GroupLieAlgebra I G) q (fun w => a.val (fun i => A.mkQ (w i))) v
  horizontal : ∀ q (a : fixedCochains A ρ q) (v : Fin (q + 1) → E) (i : Fin (q + 1)),
    v i ∈ A → (d q a).val (fun j => A.mkQ (v j)) = 0
  adjoint_fixed : ∀ q (a : fixedCochains A ρ q) (v : Fin (q + 1) → E) (h : H),
    (d q a).val (fun i => A.mkQ (Adjoint.adjointLinearValue (h : G) (v i))) =
      (d q a).val (fun i => A.mkQ (v i))
  gradedRing : DirectSum.GRing (Cochains A ρ)
  gradedAlgebra : @DirectSum.GAlgebra ℕ ℝ (Cochains A ρ) _ _ _ _ gradedRing.toGSemiring
  unit_apply : ∀ v,
    (@GradedMonoid.GOne.one ℕ (Cochains A ρ) _ gradedRing.toGSemiring.toGMonoid.toGOne).val v = 1
  mul_apply : ∀ {p q} (a : fixedCochains A ρ p) (b : fixedCochains A ρ q),
    (@GradedMonoid.GMul.mul ℕ (Cochains A ρ) _
      gradedRing.toGSemiring.toGNonUnitalNonAssocSemiring.toGMul p q a b).val =
        cochainWedge a.val b.val
  leibniz :
    let mul {p q} := @GradedMonoid.GMul.mul ℕ (Cochains A ρ) _
      gradedRing.toGSemiring.toGNonUnitalNonAssocSemiring.toGMul p q
    ∀ {p q} (a : Cochains A ρ p) (b : Cochains A ρ q),
      d (p + q) (mul a b) =
        ((show (p + 1) + q = (p + q) + 1 by omega) ▸ mul (d p a) b) +
          ((-1 : ℝ) ^ p) • mul a (d q b)
  map_one : letI := forms.gradedRing
    eval 0 (GradedMonoid.GOne.one (A := fun q => forms.forms q)) =
      @GradedMonoid.GOne.one ℕ (Cochains A ρ) _ gradedRing.toGSemiring.toGMonoid.toGOne
  map_mul : letI := forms.gradedRing
    ∀ {p q} (a : forms.forms p) (b : forms.forms q),
      eval (p + q) (GradedMonoid.GMul.mul (A := fun q => forms.forms q) a b) =
        @GradedMonoid.GMul.mul ℕ (Cochains A ρ) _
          gradedRing.toGSemiring.toGNonUnitalNonAssocSemiring.toGMul p q (eval p a) (eval q b)

end

/-- The identification for the smooth left-coset manifold of any closed subgroup. -/
def exists_relativeComplexType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (H : Subgroup G), IsClosed (H : Set G) →
    ∃ (t : T2Space (G ⧸ H)) (s : SecondCountableTopology (G ⧸ H))
      (A B : Submodule ℝ E),
      letI := t
      letI := s
      (A : Set E) = ClosedDirections.directionsValue H ∧ IsCompl A B ∧
      ∃ (c : ChartedSpace B (G ⧸ H)),
        letI := c
        ∃ (m : IsManifold 𝓘(ℝ, B) ∞ (G ⧸ H)),
        letI := m
        GeoEleven.SmoothSubmersion 𝓘(ℝ, E) 𝓘(ℝ, B) (QuotientGroup.mk : G → G ⧸ H) ∧
        ∃ (e : (E ⧸ A) ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, B) (QuotientGroup.mk (1 : G) : G ⧸ H))
          (ρ : H →* ((E ⧸ A) ≃ₗ[ℝ] (E ⧸ A))),
          (∀ v : E, e (A.mkQ v) =
            mfderiv 𝓘(ℝ, E) 𝓘(ℝ, B) (QuotientGroup.mk : G → G ⧸ H) (1 : G) v) ∧
          (∀ (h : H) (v : E),
            ρ h (A.mkQ v) = A.mkQ (Adjoint.adjointLinearValue (h : G) v)) ∧
          Nonempty (Correspondence H A e ρ)

end Specs.GeoEleven.RelativeComplex
