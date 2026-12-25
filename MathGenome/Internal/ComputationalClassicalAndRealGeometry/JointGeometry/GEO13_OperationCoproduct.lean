import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OperationCoproduct_OrdinaryAction
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FieldProducts
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Maps

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_OperationCoproduct_CanonicalEvaluation
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_OperationCoproduct_OrdinaryAction
noncomputable section

open scoped DirectSum TensorProduct
open CategoryTheory
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.EM.Specs (Family ShiftedClass spectrum operationAction operationUnit)
open JointGeometry.Homology.Specs (HC cohomologyCross cup)
open JointGeometry.HigherDiagonals.Specs (Operation Coherent IsAlexanderWhitney)
open JointGeometry.Spectra.Specs (BasedCW BasedMap convenientSuspensionSpectrum)
open JointGeometry.Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)
open JointGeometry.StableBasis.Specs (HClass Index evaluate stableMonomial universalStable)
open JointGeometry.Transgression.Specs (ordinaryToReduced)
open JointGeometry.OperationCoproduct.Specs
open JointGeometry.OperationCoproduct.CanonicalEvaluation.Specs (Data homGroup)
open P202Specs.AlexanderWhitney (productSpace firstProjection secondProjection)

namespace JointGeometry.OperationCoproduct

private def crossGrade (X Y : TopCat.{0}) (p q : ℕ) :
    CohGrade X p →ₗ[F₂] CohGrade Y q →ₗ[F₂] Coh (productSpace X Y) :=
  ((cup F₂ (productSpace X Y) p q).compl₁₂
    (P202Specs.CupProduct.hPullback F₂ (firstProjection X Y) p)
    (P202Specs.CupProduct.hPullback F₂ (secondProjection X Y) q)).compr₂
      (cohOf (productSpace X Y) (p + q))

/-- The linear extension of the ordinary exterior product to all degrees. -/
def exteriorProduct (X Y : TopCat.{0}) :
    Coh X ⊗[F₂] Coh Y →ₗ[F₂] Coh (productSpace X Y) :=
  TensorProduct.lift <| DirectSum.toModule F₂ ℕ _ fun p =>
    (DirectSum.toModule F₂ ℕ (CohGrade X p →ₗ[F₂] Coh (productSpace X Y))
      fun q => (crossGrade X Y p q).flip).flip

@[simp] theorem exteriorProduct_tmul (X Y : TopCat.{0}) (p q : ℕ)
    (x : CohGrade X p) (y : CohGrade Y q) :
    exteriorProduct X Y (cohOf X p x ⊗ₜ[F₂] cohOf Y q y) =
      cohOf (productSpace X Y) (p + q) (cohomologyCross F₂ X Y p q x y) := by
  simp only [exteriorProduct, TensorProduct.lift.tmul, cohOf, DirectSum.toModule_lof,
    LinearMap.flip_apply]
  rfl


open JointGeometry.FieldProducts.Specs (FiniteFactor CohomologySum)

set_option maxHeartbeats 500000 in
/-- The direct sum of the degreewise Künneth maps is the total exterior
product. In particular the latter detects every tensor. -/
theorem exteriorProduct_bijective
    (kunneth : JointGeometry.FieldProducts.Specs.productKunneth_type.{0, 0})
    (X Y : TopCat.{0}) (hfinite : FiniteFactor F₂ X Y) :
    Function.Bijective (exteriorProduct X Y) := by
  classical
  choose e he using kunneth F₂ X Y hfinite
  let V := fun i : ℕ × ℕ => CohGrade X i.1 ⊗[F₂] CohGrade Y i.2
  let r : (⨁ i, V i) ≃ₗ[F₂] ⨁ n, CohomologySum F₂ X Y n :=
    { DirectSum.sigmaFiberAddEquiv (fun i : ℕ × ℕ => i.1 + i.2) with
      map_smul' := fun c z => by
        apply DirectSum.ext_component (R := F₂)
        intro n
        apply DirectSum.ext_component (R := F₂)
        intro i
        rfl }
  let E := (TensorProduct.directSum F₂ F₂ (CohGrade X) (CohGrade Y)).trans
    (r.trans (DirectSum.congrLinearEquiv e))
  have hE : exteriorProduct X Y = E.toLinearMap := by
    apply TensorProduct.ext
    apply DirectSum.linearMap_ext
    intro p
    apply LinearMap.ext
    intro x
    apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    intro y
    change exteriorProduct X Y (cohOf X p x ⊗ₜ[F₂] cohOf Y q y) =
      E (cohOf X p x ⊗ₜ[F₂] cohOf Y q y)
    rw [exteriorProduct_tmul]
    simp only [E, LinearEquiv.trans_apply, cohOf, TensorProduct.directSum_lof_tmul_lof]
    change _ = DirectSum.congrLinearEquiv e
      (DirectSum.sigmaFiberAddEquiv (fun i : ℕ × ℕ => i.1 + i.2)
        (DirectSum.of V (p,q) (x ⊗ₜ[F₂] y)))
    rw [DirectSum.sigmaFiberAddEquiv_of]
    rw [← DirectSum.lof_eq_of (R := F₂), DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof]
    congr 1
    exact (he (p+q) ⟨(p,q), rfl⟩ x y).symm
  rw [hE]
  exact E.bijective

set_option linter.style.haveILetI false in
/-- Finite-dimensional mod-two cohomology supplies the homological
finite-factor hypothesis of the field Künneth theorem. -/
theorem finiteFactor_of_finiteCohomology
    (dual : JointGeometry.CohomologyRing.Specs.evaluationDuality_type.{0, 0})
    (X Y : TopCat.{0}) (h : ∀ n, FiniteDimensional F₂ (CohGrade X n)) :
    FiniteFactor F₂ X Y := by
  left
  intro n
  letI := h n
  let e := LinearEquiv.ofBijective (JointGeometry.Homology.Specs.kronecker F₂ X n)
    ((dual F₂).1 X n)
  letI : FiniteDimensional F₂ (Module.Dual F₂ (JointGeometry.Homology.Specs.H F₂ X n)) :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  exact FiniteDimensional.of_injective (Module.Dual.eval F₂ _) (Module.eval_apply_injective F₂)


section StageDetection

variable {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module F₂ (G i)]
variable {X : ℕ → TopCat.{0}}
variable (e : ∀ n i, G i →ₗ[F₂] CohGrade (X n) (n + i))

private def stageEvalTotal (n : ℕ) : (⨁ i, G i) →ₗ[F₂] Coh (X n) :=
  DirectSum.toModule F₂ ℕ _ fun i => (cohOf (X n) (n+i)).comp (e n i)

private theorem stageEvalTotal_component (n i : ℕ) :
    (DirectSum.component F₂ ℕ (CohGrade (X n)) (n+i)).comp (stageEvalTotal e n) =
      (e n i).comp (DirectSum.component F₂ ℕ G i) := by
  classical
  apply DirectSum.linearMap_ext
  intro j
  apply LinearMap.ext
  intro x
  simp only [stageEvalTotal, LinearMap.comp_apply, DirectSum.toModule_lof, cohOf,
    DirectSum.component.of]
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

/-- Eventual injectivity on each homogeneous component gives joint tensor
detection by the total exterior products of the stage spaces. -/
theorem stageExteriorProducts_detect
    (kunneth : JointGeometry.FieldProducts.Specs.productKunneth_type.{0, 0})
    (fin : ∀ n, 0 < n → FiniteFactor F₂ (X n) (X n))
    (inj : ∀ n i, i < n → Function.Injective (e n i))
    (t : (⨁ i, G i) ⊗[F₂] (⨁ i, G i))
    (hzero : ∀ n, exteriorProduct (X n) (X n)
      (TensorProduct.map (stageEvalTotal e n) (stageEvalTotal e n) t) = 0) :
    t = 0 := by
  let d := TensorProduct.directSum F₂ F₂ G G
  apply d.injective
  apply DirectSum.ext_component (R := F₂)
  rintro ⟨i,j⟩
  let n := max i j + 1
  let cp := DirectSum.component F₂ (ℕ × ℕ) (fun ij => G ij.1 ⊗[F₂] G ij.2) (i,j)
  have hp : TensorProduct.map (DirectSum.component F₂ ℕ G i) (DirectSum.component F₂ ℕ G j) =
      cp.comp d.toLinearMap := by
    apply TensorProduct.ext
    apply DirectSum.linearMap_ext
    intro p
    apply LinearMap.ext
    intro a
    apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    intro b
    change TensorProduct.map _ _ (DirectSum.lof F₂ ℕ G p a ⊗ₜ[F₂]
      DirectSum.lof F₂ ℕ G q b) = cp (d (DirectSum.lof F₂ ℕ G p a ⊗ₜ[F₂]
      DirectSum.lof F₂ ℕ G q b))
    simp only [TensorProduct.map_tmul, d, TensorProduct.directSum_lof_tmul_lof,
      cp, DirectSum.component.of]
    by_cases hp : p = i <;> by_cases hq : q = j
    · subst p
      subst q
      simp
    · simp [hq]
    · simp [hp]
    · simp [hp]
  have ht : TensorProduct.map (stageEvalTotal e n) (stageEvalTotal e n) t = 0 :=
    (exteriorProduct_bijective kunneth _ _ (fin n (by dsimp [n]; omega))).injective ((hzero n).trans (map_zero _).symm)
  have hz := congrArg (TensorProduct.map
    (DirectSum.component F₂ ℕ (CohGrade (X n)) (n+i))
    (DirectSum.component F₂ ℕ (CohGrade (X n)) (n+j))) ht
  rw [map_zero, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    stageEvalTotal_component, stageEvalTotal_component, TensorProduct.map_comp,
    LinearMap.comp_apply, hp, LinearMap.comp_apply] at hz
  have hi := inj n i (by dsimp [n]; omega)
  have hj := inj n j (by dsimp [n]; omega)
  have ht' := TensorProduct.map_injective_of_flat_flat (e n i) (e n j) hi hj
  exact ht' (hz.trans (map_zero _).symm)


/-- An action with injective homogeneous evaluations in high stages has the
joint detection property needed for descending the coproduct. -/
theorem tensorAction_detects_of_stage_evaluation
    [DirectSum.GSemiring G] [DirectSum.GAlgebra F₂ G]
    (kunneth : JointGeometry.FieldProducts.Specs.productKunneth_type.{0, 0})
    (fin : ∀ n, 0 < n → FiniteFactor F₂ (X n) (X n))
    (inj : ∀ n i, i < n → Function.Injective (e n i))
    (act : ∀ Y : TopCat.{0}, (⨁ i, G i) →ₐ[F₂] Module.End F₂ (Coh Y))
    (u : ∀ n, Coh (X n))
    (hev : ∀ n i a, act (X n) (DirectSum.of G i a) (u n) = cohOf (X n) (n+i) (e n i a))
    (t : (⨁ i, G i) ⊗[F₂] (⨁ i, G i))
    (h : ∀ Y Z z, exteriorProduct Y Z (tensorAction act Y Z t z) = 0) :
    t = 0 := by
  refine stageExteriorProducts_detect e kunneth fin inj t ?_
  intro n
  have htest (a : ⨁ i, G i) : act (X n) a (u n) = stageEvalTotal e n a := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of i a => simpa only [stageEvalTotal, ← DirectSum.lof_eq_of (R := F₂),
        DirectSum.toModule_lof, LinearMap.comp_apply] using hev n i a
    | add a b ha hb => simp [ha, hb]
  have ht (t' : (⨁ i, G i) ⊗[F₂] (⨁ i, G i)) :
      tensorAction act (X n) (X n) t' (u n ⊗ₜ[F₂] u n) =
        TensorProduct.map (stageEvalTotal e n) (stageEvalTotal e n) t' := by
    induction t' using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [tensorAction, AlgHom.coe_comp, Function.comp_apply,
        Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
        TensorProduct.AlgebraTensorModule.map_tmul, TensorProduct.map_tmul, htest]
    | add t₁ t₂ h₁ h₂ => simp [h₁, h₂]
  rw [← ht]
  exact h (X n) (X n) (u n ⊗ₜ[F₂] u n)

end StageDetection


private theorem cohOf_regrade (X : TopCat.{0}) {p q : ℕ} (h : p = q)
    (x : CohGrade X p) :
    cohOf X q (Cartan.Specs.regrade (fun k => (JointGeometry.Homology.Specs.HC F₂ X k : Type))
      h x) = cohOf X p x := by
  subst q
  rfl

set_option maxHeartbeats 500000 in
/-- Cartan for a single square, expressed through the algebra action on the
tensor product of the two ordinary cohomology groups. -/
theorem square_intertwines_exteriorProduct
    {B : Type*} [Semiring B] [Algebra F₂ B]
    (sq : ℕ → B) (A : JointGeometry.Squares.Specs.AbsoluteFamily.{0})
    (act : ∀ X : TopCat.{0}, B →ₐ[F₂] Module.End F₂ (Coh X))
    (hsq : ∀ X p s (x : CohGrade X p),
      act X (sq s) (cohOf X p x) = cohOf X (p + s) (A X p s x))
    (hCartan : Cartan.Specs.External A) (X Y : TopCat.{0}) (s : ℕ)
    (z : Coh X ⊗[F₂] Coh Y) :
    act (productSpace X Y) (sq s) (exteriorProduct X Y z) =
      exteriorProduct X Y
        (tensorAction act X Y (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s, sq ij.1 ⊗ₜ[F₂] sq ij.2) z) := by
  let L := (act (productSpace X Y) (sq s)).comp (exteriorProduct X Y)
  let R := (exteriorProduct X Y).comp
    (tensorAction act X Y (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s, sq ij.1 ⊗ₜ[F₂] sq ij.2))
  change L z = R z
  have h : L = R := by
    apply TensorProduct.ext
    apply DirectSum.linearMap_ext
    intro p
    apply LinearMap.ext
    intro x
    apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    intro y
    change act (productSpace X Y) (sq s)
        (exteriorProduct X Y (cohOf X p x ⊗ₜ[F₂] cohOf Y q y)) =
      exteriorProduct X Y
        (tensorAction act X Y (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s, sq ij.1 ⊗ₜ[F₂] sq ij.2)
          (cohOf X p x ⊗ₜ[F₂] cohOf Y q y))
    simp only [exteriorProduct_tmul, hsq, map_sum, LinearMap.sum_apply,
      tensorAction, AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.map_tmul,
      Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul]
    rw [hCartan X Y p q s x y, map_sum]
    rw [← Finset.sum_attach (s := Finset.HasAntidiagonal.antidiagonal s)]
    apply Finset.sum_congr rfl
    intro i _
    exact cohOf_regrade _ (Cartan.Specs.cartanDegree p q s i) _
  exact DFunLike.congr_fun h z

/-- Both iterated degree splittings sum once over all ordered triples of
nonnegative degrees with total degree `n`. -/
theorem sum_antidiagonal_assoc {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : ℕ → ℕ → ℕ → M) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      ∑ hk ∈ Finset.HasAntidiagonal.antidiagonal ij.1, f hk.1 hk.2 ij.2) =
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      ∑ hk ∈ Finset.HasAntidiagonal.antidiagonal ij.2, f ij.1 hk.1 hk.2 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    conv_lhs =>
      congr
      · skip
      · simp only [Finset.Nat.sum_antidiagonal_succ, Finset.sum_add_distrib]
    rw [Finset.Nat.sum_antidiagonal_succ (f := fun hk => f 0 hk.1 hk.2)]
    rw [← add_assoc, ih (fun i j k => f (i + 1) j k)]

section Relations

variable {K : Type*} [CommRing K]
variable {B C : Type*} [Ring B] [Ring C] [Algebra K B] [Algebra K C]
variable {ι τ : Type*}
variable {M N : τ → Type*} [∀ t, AddCommGroup (M t)] [∀ t, AddCommGroup (N t)]
variable [∀ t, Module K (M t)] [∀ t, Module K (N t)]

/-- Intertwining on generators extends to every word and every linear
combination in the free algebra. -/
theorem intertwines_freeAlgebra
    (f : FreeAlgebra K ι →ₐ[K] B) (g : FreeAlgebra K ι →ₐ[K] C)
    (t : τ) (l : M t →ₗ[K] N t)
    (ρ : B →ₐ[K] Module.End K (N t)) (σ : C →ₐ[K] Module.End K (M t))
    (h : ∀ i z, ρ (f (FreeAlgebra.ι K i)) (l z) = l (σ (g (FreeAlgebra.ι K i)) z))
    (w : FreeAlgebra K ι) (z : M t) :
    ρ (f w) (l z) = l (σ (g w) z) := by
  induction w using FreeAlgebra.induction generalizing z with
  | grade0 r =>
    simp only [AlgHom.commutes, Module.algebraMap_end_eq_smul_id, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul]
  | grade1 i => exact h i z
  | mul w v hw hv =>
    simp only [map_mul, Module.End.mul_apply]
    rw [hv, hw]
  | add w v hw hv =>
    simp only [map_add, LinearMap.add_apply, hw, hv]

set_option maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A family of tests which detects the zero element suffices to descend the
free-algebra formula across relations and carry the intertwining identities
to the quotient. Each test may be calibrated in a different range of degrees. -/
theorem descend_through_relations
    (f : FreeAlgebra K ι →ₐ[K] B) (hf : Function.Surjective f)
    (g : FreeAlgebra K ι →ₐ[K] C)
    (l : ∀ t, M t →ₗ[K] N t)
    (ρ : ∀ t, B →ₐ[K] Module.End K (N t))
    (σ : ∀ t, C →ₐ[K] Module.End K (M t))
    (h : ∀ t i z, ρ t (f (FreeAlgebra.ι K i)) (l t z) =
        l t (σ t (g (FreeAlgebra.ι K i)) z))
    (detect : ∀ c : C, (∀ t z, l t (σ t c z) = 0) → c = 0) :
    ∃ δ : B →ₐ[K] C, δ.comp f = g ∧
      ∀ t b z, ρ t b (l t z) = l t (σ t (δ b) z) := by
  have eqn (t : τ) (w : FreeAlgebra K ι) (z : M t) :
      ρ t (f w) (l t z) = l t (σ t (g w) z) :=
    intertwines_freeAlgebra (M := M) (N := N) f g t (l t) (ρ t) (σ t) (h t) w z
  have hk : RingHom.ker f.toRingHom ≤ RingHom.ker g.toRingHom := by
    intro w hw
    have hz : f w = 0 := RingHom.mem_ker.mp hw
    apply RingHom.mem_ker.mpr
    apply detect
    intro t z
    refine (eqn t w z).symm.trans ?_
    simp only [hz, map_zero, LinearMap.zero_apply]
  let δ₀ : B →+* C := f.toRingHom.liftOfSurjective hf ⟨g.toRingHom, hk⟩
  have hδ₀ (w : FreeAlgebra K ι) : δ₀ (f w) = g w :=
    f.toRingHom.liftOfSurjective_comp_apply hf ⟨g.toRingHom, hk⟩ w
  let δ : B →ₐ[K] C :=
    { δ₀ with
      commutes' := fun r => calc
        δ₀ (algebraMap K B r) = δ₀ (f (algebraMap K (FreeAlgebra K ι) r)) :=
          congrArg δ₀ (f.commutes r).symm
        _ = g (algebraMap K (FreeAlgebra K ι) r) := hδ₀ _
        _ = algebraMap K C r := g.commutes r }
  refine ⟨δ, AlgHom.ext hδ₀, ?_⟩
  intro t b z
  obtain ⟨w, rfl⟩ := hf b
  change ρ t (f w) (l t z) = l t (σ t (δ₀ (f w)) z)
  rw [hδ₀]
  exact eqn t w z

/-- A coproduct with the square formula is coassociative as soon as the
squares generate the algebra. -/
theorem coassociative_of_squares
    (sq : ℕ → B)
    (generate : Function.Surjective (FreeAlgebra.lift K sq))
    (δ : B →ₐ[K] B ⊗[K] B)
    (hδ : ∀ n, δ (sq n) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, sq ij.1 ⊗ₜ[K] sq ij.2) :
    (Algebra.TensorProduct.assoc K K K B B B).toAlgHom.comp
        ((Algebra.TensorProduct.map δ (AlgHom.id K B)).comp δ) =
      (Algebra.TensorProduct.map (AlgHom.id K B) δ).comp δ := by
  let f := FreeAlgebra.lift K sq
  let L := (Algebra.TensorProduct.assoc K K K B B B).toAlgHom.comp
    ((Algebra.TensorProduct.map δ (AlgHom.id K B)).comp δ)
  let R := (Algebra.TensorProduct.map (AlgHom.id K B) δ).comp δ
  change L = R
  have h : L.comp f = R.comp f := by
    apply FreeAlgebra.hom_ext
    funext n
    simp only [L, R, f, Function.comp_apply, AlgHom.coe_comp, FreeAlgebra.lift_ι_apply,
      hδ, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      TensorProduct.tmul_sum, TensorProduct.sum_tmul,
      AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul]
    exact sum_antidiagonal_assoc n (fun i j k => sq i ⊗ₜ[K] (sq j ⊗ₜ[K] sq k))
  apply AlgHom.ext
  intro b
  obtain ⟨w, rfl⟩ := generate b
  exact DFunLike.congr_fun h w

private theorem algHom_ext_of_squares {D : Type*} [Semiring D] [Algebra K D]
    (sq : ℕ → B) (generate : Function.Surjective (FreeAlgebra.lift K sq))
    (g h : B →ₐ[K] D) (hgen : ∀ n, g (sq n) = h (sq n)) : g = h := by
  let f := FreeAlgebra.lift K sq
  have eqn : g.comp f = h.comp f := by
    apply FreeAlgebra.hom_ext
    funext n
    simpa only [f, Function.comp_apply, AlgHom.coe_comp, FreeAlgebra.lift_ι_apply] using hgen n
  apply AlgHom.ext
  intro b
  obtain ⟨w, rfl⟩ := generate b
  exact DFunLike.congr_fun eqn w

/-- The degree-zero augmentation is a counit when it and the coproduct are
algebra maps and the algebra is generated by the squares. -/
theorem counital_of_squares
    (sq : ℕ → B) (generate : Function.Surjective (FreeAlgebra.lift K sq))
    (δ : B →ₐ[K] B ⊗[K] B) (ε : B →ₐ[K] K)
    (hδ : ∀ n, δ (sq n) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, sq ij.1 ⊗ₜ[K] sq ij.2)
    (hε : ∀ n, ε (sq n) = if n = 0 then 1 else 0) :
    ((Algebra.TensorProduct.map ε (AlgHom.id K B)).comp δ =
      Algebra.TensorProduct.includeRight) ∧
    ((Algebra.TensorProduct.map (AlgHom.id K B) ε).comp δ =
      Algebra.TensorProduct.includeLeft) := by
  constructor
  · apply algHom_ext_of_squares sq generate
    intro n
    simp only [AlgHom.coe_comp, Function.comp_apply, hδ, map_sum,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hε,
      Algebra.TensorProduct.includeRight_apply]
    rw [Finset.sum_eq_single (0, n)]
    · simp
    · intro ij hi hne
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
      have hz : ij.1 ≠ 0 := by
        intro e
        apply hne
        exact Prod.ext e (by omega)
      simp [hz]
    · simp
  · apply algHom_ext_of_squares sq generate
    intro n
    simp only [AlgHom.coe_comp, Function.comp_apply, hδ, map_sum,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hε,
      Algebra.TensorProduct.includeLeft_apply]
    rw [Finset.sum_eq_single (n, 0)]
    · simp
    · intro ij hi hne
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
      have hz : ij.2 ≠ 0 := by
        intro e
        apply hne
        exact Prod.ext (by omega) e
      simp [hz]
    · simp

/-- Bundle the coproduct and augmentation after their values on algebra
generators have been established. -/
@[instance_reducible]
def bialgebraOfSquares
    (sq : ℕ → B) (generate : Function.Surjective (FreeAlgebra.lift K sq))
    (δ : B →ₐ[K] B ⊗[K] B) (ε : B →ₐ[K] K)
    (hδ : ∀ n, δ (sq n) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, sq ij.1 ⊗ₜ[K] sq ij.2)
    (hε : ∀ n, ε (sq n) = if n = 0 then 1 else 0) : Bialgebra K B := by
  let C : Coalgebra K B :=
    { comul := δ.toLinearMap
      counit := ε.toLinearMap
      coassoc := LinearMap.ext fun b =>
        DFunLike.congr_fun (coassociative_of_squares sq generate δ hδ) b
      rTensor_counit_comp_comul := LinearMap.ext fun b =>
        DFunLike.congr_fun (counital_of_squares sq generate δ ε hδ hε).1 b
      lTensor_counit_comp_comul := LinearMap.ext fun b =>
        DFunLike.congr_fun (counital_of_squares sq generate δ ε hδ hε).2 b }
  letI := C
  exact Bialgebra.mk' K B (map_one ε) (map_mul ε _ _) (map_one δ) (map_mul δ _ _)


end Relations

set_option maxHeartbeats 500000 in
/-- Convert joint detection by ordinary exterior products into the coproduct
formula and the Cartan identity for all elements of the generated algebra. -/
theorem coproduct_of_exterior_detection
    {B : Type*} [Ring B] [Algebra F₂ B]
    (sq : ℕ → B) (generate : Function.Surjective (FreeAlgebra.lift F₂ sq))
    (A : JointGeometry.Squares.Specs.AbsoluteFamily.{0})
    (act : ∀ X : TopCat.{0}, B →ₐ[F₂] Module.End F₂ (Coh X))
    (hsq : ∀ X p s (x : CohGrade X p),
      act X (sq s) (cohOf X p x) = cohOf X (p + s) (A X p s x))
    (hCartan : Cartan.Specs.External A)
    (detect : ∀ c : B ⊗[F₂] B,
      (∀ X Y z, exteriorProduct X Y (tensorAction act X Y c z) = 0) → c = 0) :
    ∃ δ : B →ₐ[F₂] B ⊗[F₂] B,
      (∀ s, δ (sq s) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s, sq ij.1 ⊗ₜ[F₂] sq ij.2) ∧
      ∀ X Y a z, act (productSpace X Y) a (exteriorProduct X Y z) =
        exteriorProduct X Y (tensorAction act X Y (δ a) z) := by
  let g := FreeAlgebra.lift F₂ fun s =>
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s, sq ij.1 ⊗ₜ[F₂] sq ij.2
  obtain ⟨δ, eqn, act_eq⟩ := descend_through_relations
    (M := fun t : TopCat.{0} × TopCat.{0} => Coh t.1 ⊗[F₂] Coh t.2)
    (N := fun t : TopCat.{0} × TopCat.{0} => Coh (productSpace t.1 t.2))
    (FreeAlgebra.lift F₂ sq) generate g
    (fun t => exteriorProduct t.1 t.2) (fun t => act (productSpace t.1 t.2))
    (fun t => tensorAction act t.1 t.2)
    (fun t i z => by
      simpa only [g, FreeAlgebra.lift_ι_apply] using
        square_intertwines_exteriorProduct sq A act hsq hCartan t.1 t.2 i z)
    (fun c hc => detect c (fun X Y z => hc (X, Y) z))
  refine ⟨δ, ?_, fun X Y a z => act_eq (X, Y) a z⟩
  intro s
  simpa only [g, AlgHom.coe_comp, Function.comp_apply, FreeAlgebra.lift_ι_apply] using
    DFunLike.congr_fun eqn (FreeAlgebra.ι F₂ s)

section GradedCoproduct

variable {G : ℕ → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module F₂ (G i)]
variable [DirectSum.GSemiring G] [DirectSum.GAlgebra F₂ G]

local notation "B" => (⨁ i, G i)
local notation "ιG" => DirectSum.lof F₂ ℕ G

/-- The part of the ordinary tensor product in which the two degrees add to
the prescribed value. -/
def tensorDegree (n : ℕ) : Submodule F₂ (B ⊗[F₂] B) :=
  Submodule.span F₂ {z | ∃ (p q : ℕ) (a : G p) (b : G q),
    p + q = n ∧ z = ιG p a ⊗ₜ[F₂] ιG q b}

omit [DirectSum.GSemiring G] [DirectSum.GAlgebra F₂ G] in
private theorem tmul_mem_tensorDegree (p q : ℕ) (a : G p) (b : G q) :
    ιG p a ⊗ₜ[F₂] ιG q b ∈ tensorDegree (p + q) :=
  Submodule.subset_span ⟨p, q, a, b, rfl, rfl⟩

omit [DirectSum.GAlgebra F₂ G] in
private theorem one_mem_tensorDegree : (1 : B ⊗[F₂] B) ∈ tensorDegree (G := G) 0 := by
  rw [Algebra.TensorProduct.one_def, DirectSum.one_def, ← DirectSum.lof_eq_of (R := F₂)]
  exact tmul_mem_tensorDegree 0 0 _ _

private theorem tensorDegree_mul {p q : ℕ} {x y : B ⊗[F₂] B}
    (hx : x ∈ tensorDegree (G := G) p) (hy : y ∈ tensorDegree (G := G) q) :
    x * y ∈ tensorDegree (G := G) (p+q) := by
  unfold tensorDegree at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, j, a, b, rfl, rfl⟩ := hx
      obtain ⟨k, l, c, d, rfl, rfl⟩ := hy
      rw [Algebra.TensorProduct.tmul_mul_tmul, DirectSum.lof_eq_of, DirectSum.lof_eq_of,
        DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_mul_of, DirectSum.of_mul_of]
      simpa only [DirectSum.lof_eq_of, add_add_add_comm i k j l] using
        (tmul_mem_tensorDegree (i+k) (j+l) (GradedMonoid.GMul.mul a c) (GradedMonoid.GMul.mul b d))
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      fin_cases r
      · change x * ((0 : F₂) • y) ∈ _
        rw [zero_smul, mul_zero]
        exact Submodule.zero_mem _
      · change x * ((1 : F₂) • y) ∈ _
        rw [one_smul]
        exact hy
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx =>
    fin_cases r
    · change ((0 : F₂) • x) * y ∈ _
      rw [zero_smul, zero_mul]
      exact Submodule.zero_mem _
    · change ((1 : F₂) • x) * y ∈ _
      rw [one_smul]
      exact hx

omit [DirectSum.GSemiring G] [DirectSum.GAlgebra F₂ G] in
private theorem tensorDegree_exists_sum {n : ℕ} {x : B ⊗[F₂] B}
    (hx : x ∈ tensorDegree (G := G) n) :
    ∃ t : ∀ i : Cartan.Specs.CartanIndex n, G i.val.1 ⊗[F₂] G i.val.2,
      x = ∑ i : Cartan.Specs.CartanIndex n, TensorProduct.map (ιG i.val.1) (ιG i.val.2) (t i) := by
  classical
  let σ := fun i : Cartan.Specs.CartanIndex n => G i.val.1 ⊗[F₂] G i.val.2
  let f : (⨁ i, σ i) →ₗ[F₂] B ⊗[F₂] B :=
    DirectSum.toModule F₂ _ _ fun i => TensorProduct.map (ιG i.val.1) (ιG i.val.2)
  have hle : tensorDegree (G := G) n ≤ LinearMap.range f := by
    unfold tensorDegree
    apply Submodule.span_le.mpr
    rintro z ⟨p, q, a, b, hpq, rfl⟩
    let i : Cartan.Specs.CartanIndex n := ⟨(p,q), Finset.HasAntidiagonal.mem_antidiagonal.mpr hpq⟩
    refine ⟨DirectSum.lof F₂ _ σ i (a ⊗ₜ[F₂] b), ?_⟩
    have h := DirectSum.toModule_lof F₂ i (a ⊗ₜ[F₂] b)
      (φ := fun i : Cartan.Specs.CartanIndex n => TensorProduct.map (ιG i.val.1) (ιG i.val.2))
    exact h.trans (TensorProduct.map_tmul _ _ _ _)
  obtain ⟨z, rfl⟩ := hle hx
  refine ⟨z, ?_⟩
  conv_lhs => rw [← DirectSum.sum_univ_of z, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact DirectSum.toModule_lof F₂ i (z i)

/-- A multiplicative coproduct with the square formula preserves total degree
on each homogeneous component spanned by words of the prescribed degree. -/
theorem coproduct_degree_of_word_basis
    (sq : ∀ n, G n) (δ : B →ₐ[F₂] B ⊗[F₂] B)
    (hδ : ∀ n, δ (ιG n (sq n)) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ιG ij.1 (sq ij.1) ⊗ₜ[F₂] ιG ij.2 (sq ij.2))
    {I : ℕ → Type*}
    (b : ∀ n, Module.Basis (I n) F₂ (G n))
    (w : ∀ n, I n → List ℕ)
    (hw : ∀ n i, (w n i).sum = n)
    (hb : ∀ n i, ιG n (b n i) = ((w n i).map (fun j => ιG j (sq j))).prod)
    (n : ℕ) (a : G n) :
    ∃ t : ∀ i : Cartan.Specs.CartanIndex n, G i.val.1 ⊗[F₂] G i.val.2,
      δ (ιG n a) = ∑ i : Cartan.Specs.CartanIndex n,
        TensorProduct.map (ιG i.val.1) (ιG i.val.2) (t i) := by
  classical
  have hs (j : ℕ) : δ (ιG j (sq j)) ∈ tensorDegree (G := G) j := by
    rw [hδ]
    apply Submodule.sum_mem
    intro ij hij
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hij]
    exact tmul_mem_tensorDegree _ _ _ _
  have hp (I : List ℕ) :
      δ ((I.map fun j => ιG j (sq j)).prod) ∈ tensorDegree (G := G) I.sum := by
    induction I with
    | nil => simpa only [List.map_nil, List.prod_nil, List.sum_nil, map_one] using
        (one_mem_tensorDegree (G := G))
    | cons j I hi =>
      simpa only [List.map_cons, List.prod_cons, List.sum_cons, map_mul] using
        tensorDegree_mul (hs j) hi
  let f := δ.toLinearMap.comp (ιG n)
  have hle : Submodule.span F₂ (Set.range (b n)) ≤ (tensorDegree (G := G) n).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change δ (ιG n (b n i)) ∈ tensorDegree (G := G) n
    rw [hb]
    simpa only [hw] using hp (w n i)
  apply tensorDegree_exists_sum
  apply hle
  rw [Module.Basis.span_eq]
  exact Submodule.mem_top

end GradedCoproduct

private theorem stableMonomial_product {S : EM.Specs.ShiftModel.{0}} {D : Family.{0}}
    [∀ n, AddCommGroup (Grade S D n)] [DirectSum.GSemiring (Grade S D)]
    (hunit : DirectSum.of (Grade S D) 0 (operationUnit S D) = 1)
    (hmul : ∀ p q (a : Grade S D p) (b : Grade S D q),
      DirectSum.of (Grade S D) (p+q) (cast
        (congrArg (HClass S D) (Nat.cast_add p q).symm) (operationAction S D a b)) =
        DirectSum.of (Grade S D) p a * DirectSum.of (Grade S D) q b)
    (sq : ∀ j, Grade S D j) (I : List ℕ) :
    DirectSum.of (Grade S D) I.sum (stableMonomial sq I) =
      (I.map fun j => DirectSum.of (Grade S D) j (sq j)).prod := by
  induction I with
  | nil => exact hunit
  | cons j I ih =>
    rw [List.map_cons, List.prod_cons, ← ih, ← hmul]
    apply DirectSum.of_eq_of_gradedMonoid_eq
    refine Sigma.ext List.sum_cons ?_
    change HEq (stableMonomial sq (j :: I)) (cast
      (congrArg (HClass S D) (Nat.cast_add j I.sum).symm)
      (operationAction S D (sq j) (stableMonomial sq I)))
    rw [stableMonomial]
    let z := operationAction S D (sq j) (stableMonomial sq I)
    exact (cast_heq _ z).trans (cast_heq _ z).symm

private theorem ordinaryToReduced_regrade (X : TopCat.{0}) {p q : ℤ} (h : p = q)
    (a : HC F₂ X p) :
    ordinaryToReduced X q (cast (congrArg (fun k => (HC F₂ X k : Type)) h) a) =
      cast (congrArg (fun k => (Homology.Specs.reducedHC F₂ X k : Type)) h)
        (ordinaryToReduced X p a) := by
  subst q
  rfl

private theorem comparison_regrade {S : EM.Specs.ShiftModel.{0}} {D : Family.{0}}
    (c : StableBasis.Specs.ShiftedComparison S D) (X : BasedCW.{0}) {p q : ℤ} (h : p = q)
    (x : ShiftedClass S D (convenientSuspensionSpectrum X) p) :
    cast (congrArg (fun k => (Homology.Specs.reducedHC F₂ X.space k : Type)) h) (c X p x) =
      c X q (cast (congrArg (ShiftedClass S D (convenientSuspensionSpectrum X)) h) x) := by
  subst q
  rfl

/-- On the ordinary fundamental class, compatibility with stable composition
identifies the homogeneous output with the linear stable-range evaluation. -/
private theorem ordinary_evaluation_eq {D : Family.{0}} {U : ReducedFamily.{0}}
    (d : Data D U) (n i : ℕ) (h : i < n) (a : Grade d.S D i)
    (y : CohGrade (D.K n).space (n+i))
    (hy : ordinaryToReduced (D.K n).space (n+i : ℕ) y =
      d.c (D.K n) (n+i : ℕ)
        (cast (congrArg (ShiftedClass d.S D (convenientSuspensionSpectrum (D.K n)))
          (by simp [Nat.cast_add, add_comm]))
          (operationAction d.S D a
            ((d.c (D.K n) n).symm
              (ordinaryToReduced (D.K n).space n (d.fundamental n (by omega))))))) :
    y = cast (congrArg (fun k => (HC F₂ (D.K n).space k : Type)) (Nat.cast_add n i).symm)
      (d.ordinaryEvaluation n i h a) := by
  have hnormalized : d.c (D.K n) n (universalStable d.S D n) = D.universal n := by
    rw [universalStable, d.normalized]
    have hid : TopCat.ofHom (BasedMap.id (D.K n).toBasedSpace).hom = 𝟙 (D.K n).space := rfl
    unfold JointGeometry.SpaceCofibers.Specs.pullback
    rw [hid]
    change ((Homology.Specs.reducedCohomologyFunctor F₂ (n : ℤ)).map
        (𝟙 (Opposite.op (D.K n).space))) (D.universal n) = D.universal n
    rw [CategoryTheory.Functor.map_id]
    rfl
  have hfund :
      (d.c (D.K n) n).symm (ordinaryToReduced (D.K n).space n (d.fundamental n (by omega))) =
        universalStable d.S D n :=
    (d.c (D.K n) n).symm_apply_eq.mpr ((d.fundamental_reduce n (by omega)).trans hnormalized.symm)
  apply (P202.AlexanderDuality.positiveReducedCohomologyIso F₂ (D.K n).space (n+i)
    (by omega)).toLinearEquiv.injective
  change ordinaryToReduced (D.K n).space (n+i : ℕ) y = ordinaryToReduced (D.K n).space (n+i : ℕ) _
  let hdeg : (n : ℤ) + i = ((n+i : ℕ) : ℤ) := (Nat.cast_add n i).symm
  have hreduction := (ordinaryToReduced_regrade (D.K n).space hdeg (d.ordinaryEvaluation n i h a)).trans
    (congrArg (cast (congrArg (fun k => (Homology.Specs.reducedHC F₂ (D.K n).space k : Type)) hdeg))
      ((d.ordinaryEvaluation_reduce n i h a).trans (d.reducedEvaluation_apply n i h a)))
  refine hy.trans (Eq.trans ?_ hreduction.symm)
  rw [hfund]
  symm
  refine (comparison_regrade d.c (D.K n) hdeg
    (cast (congrArg (ShiftedClass d.S D (convenientSuspensionSpectrum (D.K n))) (add_comm (i : ℤ) n))
      (operationAction d.S D a (universalStable d.S D n)))).trans ?_
  rw [cast_cast]

set_option maxHeartbeats 900000 in
set_option linter.style.haveILetI false in
/-- The ordinary action and canonical evaluation determine a coproduct on
the actual stable composition algebra. -/
theorem _root_.JointGeometry.GEO13.operationCoproduct_conditional
    (hEval : JointGeometry.OperationCoproduct.CanonicalEvaluation.Specs.Expected.canonicalEvaluation)
    (hAction : JointGeometry.OperationCoproduct.OrdinaryAction.Specs.Expected.ordinaryAction) :
    JointGeometry.OperationCoproduct.Specs.Expected.operationCoproduct := by
  intro D T A R U ht haw hl
  obtain ⟨d⟩ := hEval D T A R U ht haw hl
  letI : ∀ q, AddCommGroup (Grade d.S D q) :=
    fun q => homGroup d.preadditive d.S D (spectrum D) q
  letI : ∀ q, Module F₂ (Grade d.S D q) := fun q => d.V (spectrum D) q
  obtain ⟨g, h⟩ := hAction D T A R U hl d
  letI := g
  obtain ⟨alg, h⟩ := h
  letI := alg
  obtain ⟨ε, act, _, hunit, hmul, hsmul, hsq_zero, hεpos, hgen, hsq, _, hcompat⟩ := h
  let sq : ℕ → Total d.S D := fun j => DirectSum.of (Grade d.S D) j (d.sq j)
  let u (n : ℕ) : Coh (D.K n).space :=
    if hn : 0 < n then cohOf (D.K n).space n (d.fundamental n hn) else 0
  let e (n i : ℕ) : Grade d.S D i →ₗ[F₂] CohGrade (D.K n).space (n+i) :=
    (DirectSum.component F₂ ℕ (CohGrade (D.K n).space) (n+i)).comp
      ((LinearMap.applyₗ (R := F₂) (u n)).comp
        ((act (D.K n).space).toLinearMap.comp (DirectSum.lof F₂ ℕ (Grade d.S D) i)))
  have hproject (n i : ℕ) (a : Grade d.S D i) (y : CohGrade (D.K n).space (n+i))
      (hy : act (D.K n).space (DirectSum.of (Grade d.S D) i a) (u n) =
        cohOf (D.K n).space (n+i) y) : e n i a = y := by
    change DirectSum.component F₂ ℕ (CohGrade (D.K n).space) (n+i)
      (act (D.K n).space (DirectSum.of (Grade d.S D) i a) (u n)) = y
    rw [hy]
    exact DirectSum.component.lof_self _ _ _
  have hev (n i : ℕ) (a : Grade d.S D i) :
      act (D.K n).space (DirectSum.of (Grade d.S D) i a) (u n) =
        cohOf (D.K n).space (n+i) (e n i a) := by
    by_cases hn : 0 < n
    · obtain ⟨y, hy, _⟩ := hcompat (D.K n) n i a (d.fundamental n hn)
      have hy' : act (D.K n).space (DirectSum.of (Grade d.S D) i a) (u n) =
          cohOf (D.K n).space (n+i) y := by
        simpa only [u, dite_eq_left hn] using hy
      rwa [hproject n i a y hy']
    · simp [u, e, hn]
  have hcompare (n i : ℕ) (h : i < n) (a : Grade d.S D i) :
      e n i a = cast (congrArg (fun k => (HC F₂ (D.K n).space k : Type)) (Nat.cast_add n i).symm)
        (d.ordinaryEvaluation n i h a) := by
    have hn : 0 < n := by omega
    obtain ⟨y, hy, hr⟩ := hcompat (D.K n) n i a (d.fundamental n hn)
    rw [hproject n i a y (by simpa only [u, dite_eq_left hn] using hy)]
    exact ordinary_evaluation_eq d n i h a y hr
  have hinj (n i : ℕ) (h : i < n) : Function.Injective (e n i) := by
    intro a b hab
    apply (d.ordinaryEvaluation n i h).injective
    apply (Equiv.cast
      (congrArg (fun k => (HC F₂ (D.K n).space k : Type)) (Nat.cast_add n i).symm)).injective
    exact (hcompare n i h a).symm.trans (hab.trans (hcompare n i h b))
  have hfinite (n : ℕ) (hn : 0 < n) : FiniteFactor F₂ (D.K n).space (D.K n).space :=
    finiteFactor_of_finiteCohomology JointGeometry.CohomologyRing.evaluationDuality
      _ _ (d.finiteCohomology n hn)
  obtain ⟨δ, hδ, hintertwine⟩ := coproduct_of_exterior_detection sq hgen A act hsq
    (JointGeometry.Cartan.externalCartan T A R U ht haw hl)
    (tensorAction_detects_of_stage_evaluation e JointGeometry.FieldProducts.productKunneth
      hfinite hinj act u hev)
  have hε (j : ℕ) : ε (sq j) = if j = 0 then 1 else 0 := by
    cases j with
    | zero => simp [sq, hsq_zero]
    | succ j =>
      rw [ite_eq_right (Nat.succ_ne_zero j)]
      exact hεpos j (d.sq (j+1))
  have hword (q : ℕ) (I : Index q) :
      DirectSum.lof F₂ ℕ (Grade d.S D) q (d.basis q I) = (I.val.val.map sq).prod := by
    rw [DirectSum.lof_eq_of, d.basis_apply, ← stableMonomial_product hunit hmul d.sq]
    apply DirectSum.of_eq_of_gradedMonoid_eq
    exact Sigma.ext I.property.symm (cast_heq _ _)
  refine ⟨d.S, d.c, (fun E q => homGroup d.preadditive d.S D E q), d.V, d.sq,
    g.toGSemiring, bialgebraOfSquares sq hgen δ ε hδ hε, act, exteriorProduct, d.normalized,
    hunit, hmul, hsmul, hsq_zero, hδ, hεpos, ?_, hsq, hcompat, exteriorProduct_tmul,
    hintertwine⟩
  intro n a
  obtain ⟨t, ht⟩ := coproduct_degree_of_word_basis d.sq δ hδ d.basis
    (fun _ I => I.val.val) (fun _ I => I.property) hword n a
  exact ⟨DirectSum.lof F₂ ℕ (Grade d.S D), t, fun _ _ => rfl, ht⟩

end JointGeometry.OperationCoproduct

theorem _root_.«JointGeometry».«GEO13».«operationCoproduct» : _root_.«JointGeometry».«OperationCoproduct».«Specs».«Expected».«operationCoproduct» :=
  @_root_.«JointGeometry».«GEO13».«operationCoproduct_conditional» (@_root_.«JointGeometry».«OperationCoproduct».«CanonicalEvaluation».«canonicalEvaluation») (@_root_.«JointGeometry».«OperationCoproduct».«OrdinaryAction».«ordinaryAction»)
