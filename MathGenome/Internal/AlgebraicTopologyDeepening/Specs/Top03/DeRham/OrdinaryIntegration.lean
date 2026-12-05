import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.Forms

/-! Ordinary integration into the full dual of smooth singular chains. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory HomologicalComplex
open SmoothManifolds SmoothManifolds.MayerVietorisData
open P202Specs.DeRhamComparison P202Specs.SmoothSingularComparison

universe u

namespace Specs.Top03.DeRham

open _root_.Top03.DeRham

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- Stokes integration for the chosen intrinsic calculus, supplied by P104. -/
def intrinsicIntegration (S : Manifold n M) :
    IntegrationCochainData.IntegrationMap S (calculus S) :=
  Classical.choice (IntegrationCochain.integration_exists S (cotangent S) (formBundle S)
    (calculus S))

private def integrationComponent (S : Manifold n M) (j : ℤ) :
    (formsValue S).X j ⟶ (smoothCochains S).X j :=
  match j with
  | .ofNat q => (formsDegree S q).hom ≫
      ModuleCat.ofHom (P202.DeRhamComparison.integrationInDegree S (intrinsicIntegration S) q)
  | .negSucc _ => 0

private theorem formsDegree_negative (S : Manifold n M) {j : ℤ} (hj : j < 0) :
    Limits.IsZero ((formsValue S).X j) :=
  (moduleCochain (globalComplex (calculus S))).isZero_extend_X
    ComplexShape.embeddingUpNat j (by intro q; change (q : ℤ) ≠ j; omega)

def OrdinaryIntegrationType :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    formsValue S ⟶ smoothCochains S

/-- Integrate in each nonnegative degree and use the zero morphism in negative degrees. -/
def ordinaryIntegrationValue : OrdinaryIntegrationType.{u} := fun S =>
  { f := integrationComponent S
    comm' := by
      intro i j hij
      change i + 1 = j at hij
      subst j
      cases i with
      | negSucc k =>
        exact (formsDegree_negative S (Int.negSucc_lt_zero k)).eq_of_src _ _
      | ofNat q =>
        change (formsDegree S q).hom ≫
            ModuleCat.ofHom (P202.DeRhamComparison.integrationInDegree S (intrinsicIntegration S) q) ≫
              (smoothCochains S).d (q : ℤ) ((q + 1 : ℕ) : ℤ) =
          (formsValue S).d (q : ℤ) ((q + 1 : ℕ) : ℤ) ≫ (formsDegree S (q + 1)).hom ≫
            ModuleCat.ofHom (P202.DeRhamComparison.integrationInDegree S (intrinsicIntegration S) (q + 1))
        have hd := (moduleCochain (globalComplex (calculus S))).extend_d_eq
          ComplexShape.embeddingUpNat (i := q) (j := q + 1)
          (i' := (q : ℤ)) (j' := ((q + 1 : ℕ) : ℤ)) rfl rfl
        change (formsValue S).d (q : ℤ) ((q + 1 : ℕ) : ℤ) =
          (formsDegree S q).hom ≫ (moduleCochain (globalComplex (calculus S))).d q (q + 1) ≫
            (formsDegree S (q + 1)).inv at hd
        rw [hd]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        congr 1
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro ω
        simpa only [moduleCochain, CochainComplex.of_d, ModuleCat.hom_comp,
          ModuleCat.hom_ofHom, LinearMap.comp_apply, globalComplex] using
          (P202.DeRhamComparison.integrationInDegree_commutes S (intrinsicIntegration S) q ω).symm }

def OrdinaryIntegrationEvaluation : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M)
    (q : ℕ) (ω : (calculus S).forms q) (σ : SmoothSimplex S q),
    evaluateSmoothCochain S
      ((ordinaryIntegrationValue S).f (q : ℤ) ((formsDegree S q).inv ω)) σ =
      IntegrationCochainData.simplexIntegral S (cotangent S) ω.val (p104Simplex S σ)

def OrdinaryIntegrationQuasiIso : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M),
    QuasiIso (ordinaryIntegrationValue S)

def OrdinaryIntegrationNaturality : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold n M) (T : Manifold m N) (f : M → N) (hf : MapData.IsSmoothMap S T f),
    pullbackFormsValue S T f hf ≫ ordinaryIntegrationValue S =
      ordinaryIntegrationValue T ≫ smoothCochainMap S T f hf

def SmoothCochainsNegative : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : Manifold n M) (j : ℤ),
    j < 0 → Limits.IsZero ((smoothCochains S).X j)

def SmoothCochainsEmpty : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [IsEmpty M]
    (S : Manifold n M) (j : ℤ), Limits.IsZero ((smoothCochains S).X j)

end Specs.Top03.DeRham
