import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OperationCoproduct_OrdinaryAction
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_Cellular
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.RingTheory.Ideal.Maps

noncomputable section

open scoped DirectSum
open CategoryTheory
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs (reducedHC)
open JointGeometry.EM.Specs (Family spectrum ShiftModel ShiftedClass operationAction operationUnit)
open JointGeometry.StableBasis.Specs (HClass stableMonomial Index iterate ShiftedComparison)
open JointGeometry.Spectra.Specs (BasedCW ConvenientSpectrum convenientSuspensionSpectrum)
open JointGeometry.Squares.Specs (AbsoluteFamily ReducedFamily RelativeFamily Laws)
open JointGeometry.HigherDiagonals.Specs (Operation)
open JointGeometry.Transgression.Specs (ordinaryToReduced)
open JointGeometry.OperationCoproduct.Specs

namespace JointGeometry.OperationCoproduct.OrdinaryAction

open JointGeometry.OperationCoproduct.OrdinaryAction.Specs (ReducedGrade ReducedTotal reducedOf)
open JointGeometry.OperationCoproduct.CanonicalEvaluation.Specs (Data homGroup)

section StableAlgebra

variable {S : ShiftModel.{0}} {D : Family.{0}}

private def natMul {p q : ℕ} (a : Grade S D p) (b : Grade S D q) :
    Grade S D (p + q) :=
  cast (congrArg (HClass S D) (Nat.cast_add p q).symm) (operationAction S D a b)

private theorem heq_natMul {p q : ℕ} (a : Grade S D p) (b : Grade S D q) :
    HEq (natMul a b) (operationAction S D a b) :=
  cast_heq _ _

variable [∀ n, AddCommGroup (Grade S D n)] [∀ n, Module F₂ (Grade S D n)]

/-- The ordinary nonnegative grading of the operation ring, built from stable
composition and the actual stable identity. -/
@[instance_reducible]
def stableGradedRing
    (m : ∀ p q, Grade S D p →ₗ[F₂] Grade S D q →ₗ[F₂] Grade S D (p + q))
    (hm : ∀ p q a b, m p q a b = natMul a b)
    (ha : ∀ p q r (a : Grade S D p) (b : Grade S D q) (x : Grade S D r),
      HEq (natMul (natMul a b) x) (natMul a (natMul b x)))
    (hu : ∀ p (a : Grade S D p),
      HEq (natMul (operationUnit S D) a) a ∧ HEq (natMul a (operationUnit S D)) a) :
    DirectSum.GRing (Grade S D) := by
  letI : GradedMonoid.GMul (Grade S D) := ⟨natMul⟩
  letI : GradedMonoid.GOne (Grade S D) := ⟨operationUnit S D⟩
  exact {
    mul := natMul
    one := operationUnit S D
    mul_zero := fun {p q} a => by rw [← hm]; exact map_zero _
    zero_mul := fun {p q} b => by rw [← hm, map_zero]; rfl
    mul_add := fun {p q} a b c => by simp only [← hm, map_add]
    add_mul := fun {p q} a b c => by simp only [← hm, map_add, LinearMap.add_apply]
    one_mul := fun ⟨p, a⟩ => Sigma.ext (Nat.zero_add p) (hu p a).1
    mul_one := fun ⟨p, a⟩ => Sigma.ext (Nat.add_zero p) (hu p a).2
    mul_assoc := fun ⟨p, a⟩ ⟨q, b⟩ ⟨r, x⟩ =>
      Sigma.ext (Nat.add_assoc p q r) (ha p q r a b x)
    gnpow := GradedMonoid.GMonoid.gnpowRec
    gnpow_zero' := GradedMonoid.GMonoid.gnpowRec_zero
    gnpow_succ' := GradedMonoid.GMonoid.gnpowRec_succ
    natCast := fun n => n • operationUnit S D
    natCast_zero := zero_nsmul _
    natCast_succ := fun n => succ_nsmul _ _
    intCast := fun n => n • operationUnit S D
    intCast_ofNat := fun n => by simp
    intCast_negSucc_ofNat := fun n => negSucc_zsmul _ _ }

/-- Reindex a degree-dependent family of coefficient modules along equality. -/
private def degreeTransport {K : Type*} [Semiring K] {F : ℤ → Type*}
    (G : ∀ q, AddCommGroup (F q))
    (V : ∀ q, letI := G q; Module K (F q)) {p q : ℤ} (h : p = q) :
    letI := G p; letI := G q; letI := V p; letI := V q
    F p →ₗ[K] F q := by
  subst q
  exact LinearMap.id

private theorem degreeTransport_apply {K : Type*} [Semiring K] {F : ℤ → Type*}
    (G : ∀ q, AddCommGroup (F q))
    (V : ∀ q, letI := G q; Module K (F q)) {p q : ℤ} (h : p = q) (x : F p) :
    degreeTransport G V h x = cast (congrArg F h) x := by
  subst q
  rfl

end StableAlgebra

section GradedAlgebra

variable {K : Type*} [CommSemiring K] {G : ℕ → Type*}
variable [∀ n, AddCommGroup (G n)] [∀ n, Module K (G n)] [DirectSum.GSemiring G]

private theorem graded_smul_mul
    (m : ∀ p q, G p →ₗ[K] G q →ₗ[K] G (p + q))
    (hm : ∀ p q a b, m p q a b = GradedMonoid.GMul.mul a b)
    (r : K) (a b : GradedMonoid G) :
    (r • a) * b = r • (a * b) := by
  rcases a with ⟨p, a⟩
  rcases b with ⟨q, b⟩
  change GradedMonoid.mk (p + q) (GradedMonoid.GMul.mul (r • a) b) =
    GradedMonoid.mk (p + q) (r • GradedMonoid.GMul.mul a b)
  simp only [← hm, map_smul, LinearMap.smul_apply]

private theorem graded_mul_smul
    (m : ∀ p q, G p →ₗ[K] G q →ₗ[K] G (p + q))
    (hm : ∀ p q a b, m p q a b = GradedMonoid.GMul.mul a b)
    (r : K) (a b : GradedMonoid G) :
    a * (r • b) = r • (a * b) := by
  rcases a with ⟨p, a⟩
  rcases b with ⟨q, b⟩
  change GradedMonoid.mk (p + q) (GradedMonoid.GMul.mul a (r • b)) =
    GradedMonoid.mk (p + q) (r • GradedMonoid.GMul.mul a b)
  simp only [← hm, map_smul]

/-- Bilinear homogeneous multiplication gives the usual scalar embedding in
degree zero of the direct-sum algebra. -/
@[instance_reducible]
def gradedAlgebraOfBilinear
    (m : ∀ p q, G p →ₗ[K] G q →ₗ[K] G (p + q))
    (hm : ∀ p q a b, m p q a b = GradedMonoid.GMul.mul a b) :
    DirectSum.GAlgebra K G where
  toFun := ((LinearMap.id : K →ₗ[K] K).smulRight GradedMonoid.GOne.one).toAddMonoidHom
  map_one := one_smul K _
  map_mul := fun r s => by
    change (r * s) • (1 : GradedMonoid G) = (r • (1 : GradedMonoid G)) * (s • (1 : GradedMonoid G))
    rw [graded_smul_mul m hm, one_mul, mul_smul]
  commutes := fun r x => by
    change (r • (1 : GradedMonoid G)) * x = x * (r • (1 : GradedMonoid G))
    rw [graded_smul_mul m hm, graded_mul_smul m hm, one_mul, mul_one]
  smul_def := fun r x => by
    change r • x = (r • (1 : GradedMonoid G)) * x
    rw [graded_smul_mul m hm, one_mul]

variable [DirectSum.GAlgebra K G]

private def augmentationFamily (e : G 0 ≃ₗ[K] K) : ∀ n, G n →ₗ[K] K
  | 0 => e
  | _ + 1 => 0

omit [DirectSum.GAlgebra K G] in
private theorem augmentationFamily_mul
    (m : ∀ p q, G p →ₗ[K] G q →ₗ[K] G (p+q))
    (hm : ∀ p q a b, m p q a b = GradedMonoid.GMul.mul a b)
    (e : G 0 ≃ₗ[K] K) (he : e GradedMonoid.GOne.one = 1)
    {p q : ℕ} (a : G p) (b : G q) :
    augmentationFamily e (p+q) (GradedMonoid.GMul.mul a b) =
      augmentationFamily e p a * augmentationFamily e q b := by
  cases q with
  | succ q =>
    change (0 : K) = augmentationFamily e p a * 0
    rw [mul_zero]
  | zero =>
    cases p with
    | succ p => simp [augmentationFamily]
    | zero =>
      have ha : a = e a • GradedMonoid.GOne.one := by
        apply e.injective
        simp [he]
      have hb : b = e b • GradedMonoid.GOne.one := by
        apply e.injective
        simp [he]
      have hoo : m 0 0 GradedMonoid.GOne.one GradedMonoid.GOne.one =
          GradedMonoid.GOne.one (A := G) := by
        rw [hm]
        exact Sigma.mk.inj_iff.mp (one_mul (1 : GradedMonoid G)) |>.2 |> eq_of_heq
      change e (GradedMonoid.GMul.mul a b) = e a * e b
      rw [← hm]
      conv_lhs => rw [ha, hb]
      simp only [map_smul, LinearMap.smul_apply, hoo, he, smul_eq_mul, one_mul, mul_comm]

/-- The augmentation projects onto degree zero and identifies the unit there
with the scalar unit. -/
def degreeZeroAugmentation
    (m : ∀ p q, G p →ₗ[K] G q →ₗ[K] G (p+q))
    (hm : ∀ p q a b, m p q a b = GradedMonoid.GMul.mul a b)
    (e : G 0 ≃ₗ[K] K)
    (he : e GradedMonoid.GOne.one = 1)
    (halg : ∀ r : K, DirectSum.GAlgebra.toFun (R := K) (A := G) r =
      r • GradedMonoid.GOne.one) :
    (⨁ n, G n) →ₐ[K] K :=
  { DirectSum.toSemiring (fun n => (augmentationFamily e n).toAddMonoidHom)
      (by exact he) (augmentationFamily_mul m hm e he) with
    commutes' := fun r => by
      rw [DirectSum.algebraMap_apply]
      refine (DirectSum.toSemiring_of _ (by exact he) (augmentationFamily_mul m hm e he) 0 _).trans ?_
      change e (DirectSum.GAlgebra.toFun (R := K) (A := G) r) = r
      rw [halg, map_smul, he, smul_eq_mul, mul_one] }

@[simp] theorem degreeZeroAugmentation_of_pos
    (m : ∀ p q, G p →ₗ[K] G q →ₗ[K] G (p+q))
    (hm : ∀ p q a b, m p q a b = GradedMonoid.GMul.mul a b)
    (e : G 0 ≃ₗ[K] K) (he : e GradedMonoid.GOne.one = 1)
    (halg : ∀ r : K, DirectSum.GAlgebra.toFun (R := K) (A := G) r =
      r • GradedMonoid.GOne.one) (n : ℕ) (x : G (n + 1)) :
    degreeZeroAugmentation m hm e he halg (DirectSum.of G (n+1) x) = 0 :=
  DirectSum.toSemiring_of _ (by exact he) (augmentationFamily_mul m hm e he) _ _

end GradedAlgebra

theorem lift_surjective_of_homogeneous_basis
    {K : Type*} [CommRing K] {G : ℕ → Type*}
    [∀ n, AddCommGroup (G n)] [∀ n, Module K (G n)]
    [DirectSum.GSemiring G] [DirectSum.GAlgebra K G]
    {I : ℕ → Type*}
    (b : ∀ n, Module.Basis (I n) K (G n))
    (sq : ℕ → ⨁ n, G n) (word : ∀ n, I n → List ℕ)
    (hb : ∀ n i, DirectSum.of G n (b n i) = ((word n i).map sq).prod) :
    Function.Surjective (FreeAlgebra.lift K sq) := by
  classical
  let f := FreeAlgebra.lift K sq
  have hword (w : List ℕ) :
      f ((w.map (FreeAlgebra.ι K)).prod) = (w.map sq).prod := by
    induction w with
    | nil => exact map_one f
    | cons i w ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, ih, f, FreeAlgebra.lift_ι_apply]
  intro x
  apply (f.mem_range).mp
  induction x using DirectSum.induction_on with
  | zero => exact f.range.zero_mem
  | of n x =>
    have hspan : ⊤ ≤ f.range.toSubmodule.comap (DirectSum.lof K ℕ G n) := by
      rw [← (b n).span_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change DirectSum.of G n (b n i) ∈ f.range
      rw [hb, ← hword]
      exact f.mem_range_self _
    exact hspan Submodule.mem_top
  | add x y hx hy => exact f.range.add_mem hx hy

section StableGeneration

variable {S : ShiftModel.{0}} {D : Family.{0}}
variable [∀ n, AddCommGroup (Grade S D n)] [∀ n, Module F₂ (Grade S D n)]
variable [DirectSum.GSemiring (Grade S D)] [DirectSum.GAlgebra F₂ (Grade S D)]

omit [∀ n, Module F₂ (Grade S D n)] [DirectSum.GAlgebra F₂ (Grade S D)] in
private theorem stableMonomial_product
    (hm : ∀ p q (a : Grade S D p) (b : Grade S D q),
      GradedMonoid.GMul.mul a b = natMul a b)
    (hu : GradedMonoid.GOne.one (A := Grade S D) = operationUnit S D)
    (sq : ∀ j, Grade S D j) (I : List ℕ) :
    DirectSum.of (Grade S D) I.sum (stableMonomial sq I) =
      (I.map fun j => DirectSum.of (Grade S D) j (sq j)).prod := by
  induction I with
  | nil =>
    change DirectSum.of (Grade S D) 0 (operationUnit S D) = 1
    rw [← hu, DirectSum.one_def]
  | cons j I ih =>
    rw [List.map_cons, List.prod_cons, ← ih, DirectSum.of_mul_of, hm]
    apply DirectSum.of_eq_of_gradedMonoid_eq
    refine Sigma.ext List.sum_cons ?_
    change HEq (stableMonomial sq (j :: I)) (natMul (sq j) (stableMonomial sq I))
    rw [stableMonomial]
    exact (cast_heq _ _).trans (heq_natMul _ _).symm

/-- The stable algebra is generated by the actual squares as soon as the
admissible words are a homogeneous basis. -/
theorem stable_squares_generate
    (hm : ∀ p q (a : Grade S D p) (b : Grade S D q),
      GradedMonoid.GMul.mul a b = natMul a b)
    (hu : GradedMonoid.GOne.one (A := Grade S D) = operationUnit S D)
    (sq : ∀ j, Grade S D j) (b : ∀ n, Module.Basis (Index n) F₂ (Grade S D n))
    (hb : ∀ n (I : Index n),
      b n I = cast (congrArg (HClass S D) (congrArg Nat.cast I.property))
        (stableMonomial sq I.val.val)) :
    Function.Surjective (FreeAlgebra.lift F₂ fun j => DirectSum.of (Grade S D) j (sq j)) := by
  apply lift_surjective_of_homogeneous_basis b _ (fun _ I => I.val.val)
  intro n I
  rw [hb, ← stableMonomial_product hm hu]
  apply DirectSum.of_eq_of_gradedMonoid_eq
  exact Sigma.ext I.property.symm (cast_heq _ _)

end StableGeneration

open JointGeometry.EMSpaces.Specs (discreteCoefficients)
open JointGeometry.Spectra.Specs (BasedSpace BasedMap)

set_option linter.style.haveILetI false in
private theorem representingStageZero_nontrivial (D : Family.{0}) :
    Nontrivial (reducedHC F₂ (D.K 0).space 0) := by
  obtain ⟨e, he⟩ := (D.homotopyGroups 0).2.2.2 rfl
  obtain ⟨b, _⟩ := D.represents 0 (D.K 0)
  let Y := (D.K 0).toBasedSpace
  let x : Y := e.symm (ULift.up (1 : F₂))
  have hx : x ≠ Y.point := by
    intro h
    have heq := congrArg e h
    rw [he, show e x = ULift.up (1 : F₂) from e.apply_symm_apply _] at heq
    exact one_ne_zero (congrArg ULift.down heq)
  have hn : (Quotient.mk _ (BasedMap.id Y) : JointGeometry.Spectra.Specs.basedHomotopyClasses Y Y)
      ≠ Quotient.mk _ (BasedMap.const Y Y) := by
    intro h
    obtain ⟨H⟩ := Quotient.exact h
    letI : DiscreteTopology discreteCoefficients.{0} := ⟨rfl⟩
    have hh : Continuous (fun t : unitInterval => e (H (t, x))) :=
      e.continuous.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
    have hends := TotallyDisconnectedSpace.eq_of_continuous _ hh
      (0 : unitInterval) (1 : unitInterval)
    apply hx
    apply e.injective
    rw [H.apply_zero, H.apply_one] at hends
    exact hends
  exact ⟨⟨_, _, fun h => hn (b.injective h)⟩⟩

set_option linter.style.haveILetI false in
/-- The stable degree-zero square is the unit. Its action at the zeroth
representing space distinguishes it from zero. -/
theorem squareZero_eq_operationUnit
    {S : ShiftModel.{0}} {D : Family.{0}} {c : ShiftedComparison S D}
    (sq : ∀ j, Grade S D j) (U : ReducedFamily.{0})
    (hzero : U (D.K 0).space 0 0 = LinearMap.id)
    (hmon : ∀ (I : List ℕ) (x : ShiftedClass S D (convenientSuspensionSpectrum (D.K 0)) 0),
      c (D.K 0) ((0 + I.sum : ℕ) : ℤ)
        (cast (congrArg (ShiftedClass S D (convenientSuspensionSpectrum (D.K 0)))
          (by simp [add_comm]))
            (operationAction S D (stableMonomial sq I) x)) =
        iterate U (D.K 0).space 0 (c (D.K 0) 0 x) I)
    [AddCommGroup (Grade S D 0)] [Module F₂ (Grade S D 0)]
    [AddCommGroup (ShiftedClass S D (convenientSuspensionSpectrum (D.K 0)) 0)]
    [Module F₂ (ShiftedClass S D (convenientSuspensionSpectrum (D.K 0)) 0)]
    (m : Grade S D 0 →ₗ[F₂]
      ShiftedClass S D (convenientSuspensionSpectrum (D.K 0)) 0 →ₗ[F₂]
      ShiftedClass S D (convenientSuspensionSpectrum (D.K 0)) 0)
    (hm : ∀ a x, m a x = operationAction S D a x)
    (e : Grade S D 0 ≃ₗ[F₂] F₂) (he : e (operationUnit S D) = 1) :
    sq 0 = operationUnit S D := by
  have hs : ∀ x, c (D.K 0) 0 (m (sq 0) x) = c (D.K 0) 0 x := by
    intro x
    have h := hmon [0] x
    have hu : operationAction S D (sq 0) (operationUnit S D) = sq 0 := by
      letI := S.shift
      exact ShiftedHom.mk₀_id_comp 0 rfl (sq 0)
    change c (D.K 0) 0 (operationAction S D
      (operationAction S D (sq 0) (operationUnit S D)) x) =
        U (D.K 0).space 0 0 (c (D.K 0) 0 x) at h
    rw [hu, hzero, LinearMap.id_apply] at h
    rw [hm]
    exact h
  apply e.injective
  rw [he]
  have hv : e (sq 0) ≠ 0 := by
    intro hv
    have hsq := e.injective (hv.trans (map_zero e).symm)
    letI := representingStageZero_nontrivial D
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (reducedHC F₂ (D.K 0).space 0)
    have hx := hs ((c (D.K 0) 0).symm x)
    have hy := hs ((c (D.K 0) 0).symm y)
    simp only [hsq, map_zero, LinearMap.zero_apply, Equiv.apply_symm_apply] at hx hy
    exact hxy (hx.symm.trans hy)
  have h01 : ∀ b : F₂, b ≠ 0 → b = 1 := by decide
  exact h01 _ hv

open JointGeometry.EMRing.Specs (iteratedSquare)
open JointGeometry.Transgression.Specs (ordinaryToReduced)
open JointGeometry.HigherDiagonals.Specs (Operation)
open JointGeometry.Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)
open JointGeometry.StableBasis.Specs (iterate)
open private absComparison_square from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan

private theorem ordinaryToReduced_cast (X : TopCat.{0}) {p q : ℕ} (h : p = q)
    (a : CohGrade X p) :
    ordinaryToReduced X q (cast (congrArg (CohGrade X) h) a) =
      cast (congrArg (fun i : ℕ => (reducedHC F₂ X i : Type)) h)
        (ordinaryToReduced X p a) := by
  subst q
  rfl

/-- The cochain comparison from ordinary to reduced cohomology preserves
every iterated square. -/
theorem ordinaryToReduced_iterate {T : ∀ i, Operation.{0} i}
    {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}} {U : ReducedFamily.{0}}
    (h : Laws T A R U) (X : TopCat.{0}) (n : ℕ) (a : CohGrade X n) (I : List ℕ) :
    ordinaryToReduced X (n + I.sum : ℕ) (iteratedSquare A X n a I) =
      iterate U X n (ordinaryToReduced X n a) I := by
  induction I with
  | nil => rfl
  | cons j I ih =>
    let hdeg : n + I.sum + j = n + (j :: I).sum := by simp [Nat.add_left_comm, Nat.add_comm]
    change ordinaryToReduced X (n + (j :: I).sum : ℕ)
        (cast (congrArg (CohGrade X) hdeg) (A X (n + I.sum) j (iteratedSquare A X n a I))) =
      cast (congrArg (fun i : ℕ => (reducedHC F₂ X i : Type)) hdeg)
        (U X (n + I.sum) j (iterate U X n (ordinaryToReduced X n a) I))
    rw [ordinaryToReduced_cast]
    congr 1
    · rw [← ih]
      exact (absComparison_square h X (n+I.sum) j (iteratedSquare A X n a I)).symm
    · exact hdeg

open scoped Simplicial
open JointGeometry.Spectra.Specs (BasedCW BasedMap)
open JointGeometry.Homology.Specs (cohomologyFunctor reducedCohomologyFunctor cochains reducedCochains)
open JointGeometry.Transgression.Specs (ordinaryToReduced)
open private simplicialCohomologyFunctor unitSimplicialCohomologyIso singularCohomologyComparison
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability
open private realizedBasedCW from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CWReplacement_Cellular

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
private theorem simplicialCohomology_counit_iso (X : TopCat.{0}) (n : ℕ) :
    IsIso ((simplicialCohomologyFunctor.{0} n).map
      (TopCat.toSSet.map (sSetTopAdj.counit.app X)).op) := by
  let F := simplicialCohomologyFunctor.{0} n
  let η := sSetTopAdj.unit.app (TopCat.toSSet.obj X)
  let f := TopCat.toSSet.map (sSetTopAdj.counit.app X)
  haveI : IsIso (F.map η.op) := unitSimplicialCohomologyIso _ n
  have h : F.map f.op ≫ F.map η.op = 𝟙 _ := by
    rw [← F.map_comp, ← CategoryTheory.op_comp, sSetTopAdj.right_triangle_components]
    exact F.map_id _
  have hf : F.map f.op = inv (F.map η.op) := by
    apply (cancel_mono (F.map η.op)).mp
    rw [h, IsIso.inv_hom_id]
  rw [hf]
  infer_instance

private theorem reducedCohomology_counit_iso (X : TopCat.{0}) (n : ℕ) :
    IsIso ((reducedCohomologyFunctor F₂ (n+1 : ℕ)).map (sSetTopAdj.counit.app X).op) := by
  let c := singularCohomologyComparison.{0} n
  let f := (sSetTopAdj.counit.app X).op
  have h : IsIso ((TopCat.toSSet.op ⋙ simplicialCohomologyFunctor.{0} (n+1)).map f) :=
    simplicialCohomology_counit_iso _ _
  exact (NatIso.isIso_map_iff c f).mp h

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryToReduced_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℤ) :
    (cohomologyFunctor F₂ n).map f.op ≫ ordinaryToReduced X n =
      ordinaryToReduced Y n ≫ (reducedCohomologyFunctor F₂ n).map f.op := by
  let D := P202Specs.CohomologyPairs.dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)
  let uX := P202.AlexanderDuality.forgetAugmentation F₂ X
  let uY := P202.AlexanderDuality.forgetAugmentation F₂ Y
  have hs :
      (cochains F₂).map f.op ≫ D.map uX.op =
        D.map uY.op ≫ (reducedCochains F₂).map f.op := by
    change D.map ((JointGeometry.Homology.Specs.chains F₂).map f).op ≫ D.map uX.op =
      D.map uY.op ≫ D.map ((JointGeometry.Homology.Specs.reducedChains F₂).map f).op
    erw [← D.map_comp, ← D.map_comp, ← CategoryTheory.op_comp, ← CategoryTheory.op_comp]
    let C := JointGeometry.Homology.Specs.chains F₂
    let R := JointGeometry.Homology.Specs.reducedChains F₂
    have h : R.map f ≫ uY = uX ≫ C.map f :=
      P202.AlexanderDuality.forgetAugmentation_naturality F₂ f
    exact congrArg (fun (g : R.obj X ⟶ C.obj Y) => D.map g.op) h.symm
  let H := HomologicalComplex.homologyFunctor (ModuleCat F₂) (ComplexShape.up ℤ) n
  change H.map ((cochains F₂).map f.op) ≫ H.map (D.map uX.op) =
    H.map (D.map uY.op) ≫ H.map ((reducedCochains F₂).map f.op)
  erw [← H.map_comp, ← H.map_comp, hs]

set_option linter.style.haveILetI false in
/-- Singular realization supplies a based CW source inducing an isomorphism on
ordinary positive-degree cohomology of any nonempty topological space. -/
theorem exists_basedCW_cohomology_source (X : TopCat.{0}) (x : X) :
    ∃ (Y : BasedCW.{0}) (f : Y.space ⟶ X),
      ∀ n : ℕ, 0 < n → IsIso ((cohomologyFunctor F₂ (n : ℤ)).map f.op) := by
  let v := TopCat.toSSetObj₀Equiv.symm x
  let Y := realizedBasedCW v
  let f : Y.space ⟶ X := sSetTopAdj.counit.app X
  refine ⟨Y, f, ?_⟩
  intro n hn
  have hr : IsIso ((reducedCohomologyFunctor F₂ (n : ℤ)).map f.op) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact reducedCohomology_counit_iso X k
  have hX : IsIso (ordinaryToReduced X (n : ℤ)) :=
    (P202.AlexanderDuality.positiveReducedCohomologyIso F₂ X n hn).isIso_hom
  have hY : IsIso (ordinaryToReduced Y.space (n : ℤ)) :=
    (P202.AlexanderDuality.positiveReducedCohomologyIso F₂ Y.space n hn).isIso_hom
  have hcomp : IsIso ((cohomologyFunctor F₂ (n : ℤ)).map f.op ≫ ordinaryToReduced Y.space n) :=
    (ordinaryToReduced_natural f n).symm ▸ IsIso.comp_isIso' hX hr
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hY hcomp

open JointGeometry.Squares.Specs (AbsoluteFamily ReducedFamily RelativeFamily Laws)
open JointGeometry.HigherDiagonals.Specs (Operation)
open JointGeometry.Homology.Specs (cohomologyFunctor)
open JointGeometry.EMRing.Specs (iteratedSquare)

/-- The endomorphism of total ordinary cohomology given by a fixed square. -/
def ordinarySquare (A : AbsoluteFamily.{0}) (X : TopCat.{0}) (j : ℕ) :
    Module.End F₂ (Coh X) :=
  DirectSum.toModule F₂ ℕ _ fun n => (cohOf X (n+j)).comp (A X n j)

@[simp] theorem ordinarySquare_apply (A : AbsoluteFamily.{0}) (X : TopCat.{0}) (j n : ℕ)
    (x : CohGrade X n) :
    ordinarySquare A X j (cohOf X n x) = cohOf X (n+j) (A X n j x) :=
  DirectSum.toModule_lof F₂ n x

/-- Before imposing any relations, the squares act by their given
ordinary-cohomology endomorphisms. -/
def freeOrdinaryAction (A : AbsoluteFamily.{0}) (X : TopCat.{0}) :
    FreeAlgebra F₂ ℕ →ₐ[F₂] Module.End F₂ (Coh X) :=
  FreeAlgebra.lift F₂ (ordinarySquare A X)

def totalPullback {X Y : TopCat.{0}} (f : X ⟶ Y) : Coh Y →ₗ[F₂] Coh X :=
  DirectSum.lmap (fun n => ((cohomologyFunctor F₂ n).map f.op).hom)

@[simp] theorem totalPullback_cohOf {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) (a : CohGrade Y n) :
    totalPullback f (cohOf Y n a) = cohOf X n (((cohomologyFunctor F₂ n).map f.op) a) :=
  DirectSum.lmap_lof _ _ _

/-- Each free algebra expression in the squares commutes with pullback. -/
theorem freeOrdinaryAction_natural {T : ∀ j, Operation.{0} j}
    {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}} {U : ReducedFamily.{0}}
    (h : Laws T A R U)
    {X Y : TopCat.{0}} (f : X ⟶ Y) (w : FreeAlgebra F₂ ℕ) (z : Coh Y) :
    freeOrdinaryAction A X w (totalPullback f z) =
      totalPullback f (freeOrdinaryAction A Y w z) := by
  have hgen (j : ℕ) :
      (ordinarySquare A X j).comp (totalPullback f) =
        (totalPullback f).comp (ordinarySquare A Y j) := by
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro x
    change ordinarySquare A X j (totalPullback f (cohOf Y n x)) =
      totalPullback f (ordinarySquare A Y j (cohOf Y n x))
    simp only [totalPullback_cohOf, ordinarySquare_apply, h.absolute_natural]
  induction w using FreeAlgebra.induction generalizing z with
  | grade0 r =>
    simp only [AlgHom.commutes, Module.algebraMap_end_eq_smul_id, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul]
  | grade1 j =>
    simp only [freeOrdinaryAction, FreeAlgebra.lift_ι_apply]
    exact DFunLike.congr_fun (hgen j) z
  | mul w v hw hv =>
    simp only [map_mul, Module.End.mul_apply]
    rw [hv, hw]
  | add w v hw hv =>
    simp only [map_add, LinearMap.add_apply, hw, hv]

private theorem cohOf_cast (X : TopCat.{0}) {p q : ℕ} (h : p = q) (a : CohGrade X p) :
    cohOf X q (cast (congrArg (CohGrade X) h) a) = cohOf X p a := by
  subst q
  rfl

/-- The word endomorphism in the free algebra is the iterated ordinary
Steenrod operation in the correct homogeneous degree. -/
theorem freeOrdinaryAction_word (A : AbsoluteFamily.{0}) (X : TopCat.{0})
    (I : List ℕ) (n : ℕ) (x : CohGrade X n) :
    freeOrdinaryAction A X (I.map (FreeAlgebra.ι F₂)).prod (cohOf X n x) =
      cohOf X (n+I.sum) (iteratedSquare A X n x I) := by
  induction I with
  | nil =>
    simp [iteratedSquare, Module.End.one_eq_id]
    rfl
  | cons j I ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih]
    rw [freeOrdinaryAction, FreeAlgebra.lift_ι_apply, ordinarySquare_apply]
    rw [iteratedSquare, cohOf_cast]
    simp [Nat.add_left_comm, Nat.add_comm]

section HomogeneousAction

variable {G C : ℕ → Type*}
variable [∀ n, AddCommGroup (G n)] [∀ n, Module F₂ (G n)]
variable [∀ n, AddCommGroup (C n)] [∀ n, Module F₂ (C n)]
variable [DirectSum.GSemiring G] [DirectSum.GAlgebra F₂ G]

private def homogeneousActionAt
    (m : ∀ p q, G p →ₗ[F₂] C q →ₗ[F₂] C (p+q)) (p : ℕ) :
    G p →ₗ[F₂] Module.End F₂ (⨁ q, C q) :=
  LinearMap.flip (DirectSum.toModule F₂ ℕ _ fun q =>
    ((m p q).compr₂ (DirectSum.lof F₂ ℕ C (p+q))).flip)

omit [DirectSum.GSemiring G] [DirectSum.GAlgebra F₂ G] in
@[simp] private theorem homogeneousActionAt_lof
    (m : ∀ p q, G p →ₗ[F₂] C q →ₗ[F₂] C (p+q)) (p q : ℕ) (a : G p) (x : C q) :
    homogeneousActionAt m p a (DirectSum.lof F₂ ℕ C q x) =
      DirectSum.lof F₂ ℕ C (p+q) (m p q a x) := by
  simp only [homogeneousActionAt, LinearMap.flip_apply, DirectSum.toModule_lof, LinearMap.compr₂_apply]

/-- The homogeneous shifted action extends to total cohomology by the
universal property of the direct-sum algebra. -/
def totalActionOfHomogeneous
    (m : ∀ p q, G p →ₗ[F₂] C q →ₗ[F₂] C (p+q))
    (hunit : ∀ q (x : C q), HEq (m 0 q (GradedMonoid.GOne.one (A := G)) x) x)
    (hmul : ∀ p q r (a : G p) (b : G q) (x : C r),
      HEq (m (p+q) r (GradedMonoid.GMul.mul a b) x) (m p (q+r) a (m q r b x))) :
    (⨁ p, G p) →ₐ[F₂] Module.End F₂ (⨁ q, C q) := by
  apply DirectSum.toAlgebra F₂ G (homogeneousActionAt m)
  · apply DirectSum.linearMap_ext
    intro q
    apply LinearMap.ext
    intro x
    change homogeneousActionAt m 0 GradedMonoid.GOne.one (DirectSum.lof F₂ ℕ C q x) =
      DirectSum.lof F₂ ℕ C q x
    rw [homogeneousActionAt_lof]
    exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (Nat.zero_add q) (hunit q x))
  · intro p q a b
    apply DirectSum.linearMap_ext
    intro r
    apply LinearMap.ext
    intro x
    change homogeneousActionAt m (p+q) (GradedMonoid.GMul.mul a b)
        (DirectSum.lof F₂ ℕ C r x) =
      homogeneousActionAt m p a (homogeneousActionAt m q b (DirectSum.lof F₂ ℕ C r x))
    simp only [homogeneousActionAt_lof]
    exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext (Nat.add_assoc p q r) (hmul p q r a b x))

end HomogeneousAction

open JointGeometry.Squares.Specs (AbsoluteFamily ReducedFamily RelativeFamily Laws)
open JointGeometry.HigherDiagonals.Specs (Operation)
open JointGeometry.Homology.Specs (cohomologyFunctor)
open JointGeometry.Spectra.Specs (BasedCW)

private abbrev cohComponent (X : TopCat.{0}) (p : ℕ) : Coh X →ₗ[F₂] CohGrade X p :=
  DirectSum.component F₂ ℕ (CohGrade X) p

private theorem ordinarySquare_positive {T : ∀ j, Operation.{0} j}
    {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}} {U : ReducedFamily.{0}}
    (h : Laws T A R U) (X : TopCat.{0}) (j : ℕ) :
    (cohComponent X 0).comp (ordinarySquare A X j) =
      if j = 0 then cohComponent X 0 else 0 := by
  apply DirectSum.linearMap_ext
  intro p
  apply LinearMap.ext
  intro x
  change cohComponent X 0 (ordinarySquare A X j (cohOf X p x)) =
    (if j = 0 then cohComponent X 0 else 0) (cohOf X p x)
  by_cases hj : j = 0
  · subst j
    rw [ordinarySquare_apply, ite_eq_left rfl, h.absolute_zero]
    rfl
  · have hpj : p+j ≠ 0 := by omega
    rw [ordinarySquare_apply, ite_eq_right hj]
    simp [cohOf, DirectSum.component.of, hj]

private theorem freeOrdinaryAction_positive {T : ∀ j, Operation.{0} j}
    {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}} {U : ReducedFamily.{0}}
    (h : Laws T A R U) (X : TopCat.{0}) (w : FreeAlgebra F₂ ℕ) (z : Coh X)
    (hz : cohComponent X 0 z = 0) :
    cohComponent X 0 (freeOrdinaryAction A X w z) = 0 := by
  induction w using FreeAlgebra.induction generalizing z with
  | grade0 r => simp [Module.algebraMap_end_eq_smul_id, hz]
  | grade1 j =>
    simp only [freeOrdinaryAction, FreeAlgebra.lift_ι_apply]
    rw [← LinearMap.comp_apply, ordinarySquare_positive h X j]
    split_ifs with hj <;> simp [hz]
  | mul a b ha hb =>
    simp only [map_mul, Module.End.mul_apply]
    exact ha _ (hb _ hz)
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha _ hz, hb _ hz, add_zero]

set_option linter.style.haveILetI false in
private theorem totalPullback_positive_injective {X Y : TopCat.{0}} (f : Y ⟶ X)
    (hf : ∀ n : ℕ, 0 < n → IsIso ((cohomologyFunctor F₂ (n : ℤ)).map f.op))
    {z : Coh X} (hz : cohComponent X 0 z = 0) (hz' : totalPullback f z = 0) : z = 0 := by
  apply DirectSum.ext_component (R := F₂)
  intro p
  cases p with
  | zero => simpa only [map_zero] using hz
  | succ p =>
    letI := hf (p+1) (Nat.succ_pos p)
    apply (ModuleCat.mono_iff_injective ((cohomologyFunctor F₂ ((p+1 : ℕ) : ℤ)).map f.op)).mp
      inferInstance
    have hcomp : ((cohomologyFunctor F₂ ((p+1 : ℕ) : ℤ)).map f.op).hom.comp
        (cohComponent X (p+1)) = (cohComponent Y (p+1)).comp (totalPullback f) := by
      apply DirectSum.linearMap_ext
      intro q
      apply LinearMap.ext
      intro a
      change ((cohomologyFunctor F₂ ((p+1 : ℕ) : ℤ)).map f.op)
        (cohComponent X (p+1) (cohOf X q a)) =
          cohComponent Y (p+1) (totalPullback f (cohOf X q a))
      rw [totalPullback_cohOf]
      by_cases hq : q = p+1
      · subst q
        simp [cohOf]
      · simp [cohOf, DirectSum.component.of, hq]
    have hh := DFunLike.congr_fun hcomp z
    simpa only [LinearMap.comp_apply, hz', map_zero, ModuleCat.hom_zero] using hh

/-- Vanishing of a free word combination on positive classes of based CW
spaces implies the same vanishing on all positive classes of nonempty spaces. -/
theorem freeOrdinaryAction_vanishes_of_basedCW
    {T : ∀ j, Operation.{0} j} {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}}
    {U : ReducedFamily.{0}} (h : Laws T A R U)
    (w : FreeAlgebra F₂ ℕ)
    (hw : ∀ (Y : BasedCW.{0}) (n : ℕ), 0 < n → ∀ y : CohGrade Y.space n,
      freeOrdinaryAction A Y.space w (cohOf Y.space n y) = 0)
    (X : TopCat.{0}) (x : X) (n : ℕ) (hn : 0 < n) (z : CohGrade X n) :
    freeOrdinaryAction A X w (cohOf X n z) = 0 := by
  obtain ⟨Y, f, hf⟩ := exists_basedCW_cohomology_source X x
  apply totalPullback_positive_injective f hf
  · apply freeOrdinaryAction_positive h
    simp [cohOf, DirectSum.component.of, Nat.ne_of_gt hn]
  · rw [← freeOrdinaryAction_natural h, totalPullback_cohOf]
    exact hw Y n hn _

open JointGeometry.Squares.Specs (AbsoluteFamily ReducedFamily RelativeFamily Laws)
open JointGeometry.HigherDiagonals.Specs (Operation)
open JointGeometry.Homology.Specs (cochains)
open JointGeometry.Spectra.Specs (BasedCW)
open CategoryTheory.Limits

set_option linter.style.haveILetI false in
private theorem emptyCohGrade (X : TopCat.{0}) [IsEmpty X] (n : ℕ) :
    Subsingleton (CohGrade X n) := by
  letI : IsEmpty (P202Specs.SingularChains.Simplex X n) :=
    ⟨fun σ => isEmptyElim (P202Specs.SingularChains.simplexEquiv X n σ
      (Convexity.StdSimplex.single (0 : Fin (n+1))))⟩
  have hs : IsZero (ModuleCat.of F₂ (P202Specs.SingularChains.Chains F₂ X n)) :=
    ModuleCat.isZero_of_subsingleton _
  have hc : IsZero ((P202Specs.SingularChains.ordinaryComplex F₂ F₂ X).X (n : ℤ)) :=
    hs.of_iso (P202Specs.SingularChains.ordinaryNonnegativeIso F₂ F₂ X n)
  have hz : IsZero (((cochains F₂).obj (Opposite.op X)).X (n : ℤ)) :=
    P202.CohomologyPairs.dual_isZero F₂ F₂ _ hc
  exact ModuleCat.subsingleton_of_isZero
    ((((cochains F₂).obj (Opposite.op X)).sc (n : ℤ)).isZero_homology_of_isZero_X₂ hz)

private def freeAugmentation : FreeAlgebra F₂ ℕ →ₐ[F₂] F₂ :=
  FreeAlgebra.lift F₂ fun j : ℕ => if j = 0 then 1 else 0

private theorem freeOrdinaryAction_degreeZero {T : ∀ j, Operation.{0} j}
    {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}} {U : ReducedFamily.{0}}
    (h : Laws T A R U) (X : TopCat.{0}) (w : FreeAlgebra F₂ ℕ) (z : CohGrade X 0) :
    freeOrdinaryAction A X w (cohOf X 0 z) = cohOf X 0 (freeAugmentation w • z) := by
  induction w using FreeAlgebra.induction generalizing z with
  | grade0 r =>
    simp only [AlgHom.commutes, Module.algebraMap_end_eq_smul_id, LinearMap.smul_apply,
      LinearMap.id_apply, Algebra.algebraMap_self, RingHom.id_apply, map_smul]
  | grade1 j =>
    simp only [freeOrdinaryAction, freeAugmentation, FreeAlgebra.lift_ι_apply,
      ordinarySquare_apply]
    by_cases hj : j = 0
    · subst j
      rw [h.absolute_zero, ite_eq_left rfl, one_smul]
      rfl
    · rw [h.absolute_unstable X 0 j (Nat.pos_of_ne_zero hj), ite_eq_right hj]
      simp
  | mul w v hw hv =>
    simp only [map_mul, Module.End.mul_apply]
    rw [hv, hw, mul_smul]
  | add w v hw hv =>
    simp only [map_add, LinearMap.add_apply, hw, hv, add_smul]

set_option linter.style.haveILetI false in
/-- Relations detected on based CW spaces in positive degrees descend to an
ordinary-cohomology action on every space. Degree zero is controlled by the
augmentation. -/
theorem ordinaryAction_of_basedCW_relations
    {B : Type*} [Ring B] [Algebra F₂ B]
    (sq : ℕ → B) (gen : Function.Surjective (FreeAlgebra.lift F₂ sq))
    (ε : B →ₐ[F₂] F₂) (hε : ∀ j, ε (sq j) = if j = 0 then 1 else 0)
    {T : ∀ j, Operation.{0} j} {A : AbsoluteFamily.{0}} {R : RelativeFamily.{0}}
    {U : ReducedFamily.{0}} (h : Laws T A R U)
    (hrel : ∀ w : FreeAlgebra F₂ ℕ, FreeAlgebra.lift F₂ sq w = 0 →
      ∀ (Y : BasedCW.{0}) (n : ℕ), 0 < n → ∀ y : CohGrade Y.space n,
        freeOrdinaryAction A Y.space w (cohOf Y.space n y) = 0) :
    ∃ act : ∀ X : TopCat.{0}, B →ₐ[F₂] Module.End F₂ (Coh X),
      ∀ X, (act X).comp (FreeAlgebra.lift F₂ sq) = freeOrdinaryAction A X := by
  let f := FreeAlgebra.lift F₂ sq
  have haug : ε.comp f = freeAugmentation := by
    apply FreeAlgebra.hom_ext
    funext j
    simpa [freeAugmentation, f] using hε j
  have hh (X : TopCat.{0}) : RingHom.ker f.toRingHom ≤
      RingHom.ker (freeOrdinaryAction A X).toRingHom := by
    intro w hw
    have hz : f w = 0 := RingHom.mem_ker.mp hw
    apply RingHom.mem_ker.mpr
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro z
    change freeOrdinaryAction A X w (cohOf X n z) = 0
    by_cases hn : n = 0
    · subst n
      have ha : freeAugmentation w = 0 := by
        rw [← DFunLike.congr_fun haug w]
        exact (congrArg ε hz).trans (map_zero ε)
      rw [freeOrdinaryAction_degreeZero h, ha, zero_smul, map_zero]
    · cases isEmpty_or_nonempty X with
      | inl e =>
        letI := e
        haveI := emptyCohGrade X n
        rw [Subsingleton.elim z 0, map_zero, map_zero]
      | inr e =>
        exact freeOrdinaryAction_vanishes_of_basedCW h w (hrel w hz) X e.some n
          (Nat.pos_of_ne_zero hn) z
  let act₀ (X : TopCat.{0}) : B →+* Module.End F₂ (Coh X) :=
    f.toRingHom.liftOfSurjective gen ⟨(freeOrdinaryAction A X).toRingHom, hh X⟩
  have hact (X : TopCat.{0}) (w : FreeAlgebra F₂ ℕ) :
      act₀ X (f w) = freeOrdinaryAction A X w :=
    f.toRingHom.liftOfSurjective_comp_apply gen ⟨(freeOrdinaryAction A X).toRingHom, hh X⟩ w
  let act (X : TopCat.{0}) : B →ₐ[F₂] Module.End F₂ (Coh X) :=
    { act₀ X with
      commutes' := fun r => calc
        act₀ X (algebraMap F₂ B r) =
            act₀ X (f (algebraMap F₂ (FreeAlgebra F₂ ℕ) r)) := congrArg (act₀ X) (f.commutes r).symm
        _ = _ := (hact X _).trans ((freeOrdinaryAction A X).commutes r) }
  exact ⟨act, fun X => AlgHom.ext (hact X)⟩

section ShiftedAction

set_option linter.style.haveILetI false

variable {S : ShiftModel.{0}} {D : Family.{0}} {E : ConvenientSpectrum.{0}}

private def natAction {p q : ℕ} (a : Grade S D p) (x : ShiftedClass S D E q) :
    ShiftedClass S D E (p + q : ℕ) :=
  cast (congrArg (ShiftedClass S D E) (Nat.cast_add p q).symm)
    (operationAction S D a x)

private theorem actionReindex {p p' q q' : ℤ} (hp : p = p') (hq : q = q')
    {a : HClass S D p} {a' : HClass S D p'}
    {x : ShiftedClass S D E q} {x' : ShiftedClass S D E q'}
    (ha : HEq a a') (hx : HEq x x') :
    HEq (operationAction S D a x) (operationAction S D a' x') := by
  subst p'
  subst q'
  cases ha
  cases hx
  rfl

private theorem shiftedCompReindex {p q r : ℤ} (h : p + q = r)
    (a : HClass S D p) (x : ShiftedClass S D E q) :
    letI := S.shift
    HEq (operationAction S D a x) (ShiftedHom.comp x a h) := by
  subst r
  rfl

private theorem action_assoc {p q r : ℤ} (a : HClass S D p) (b : HClass S D q)
    (x : ShiftedClass S D E r) :
    HEq (operationAction S D (operationAction S D a b) x)
      (operationAction S D a (operationAction S D b x)) := by
  letI := S.shift
  exact (shiftedCompReindex rfl _ _).trans
    ((heq_of_eq (ShiftedHom.comp_assoc x b a rfl rfl rfl).symm).trans
      (shiftedCompReindex (add_assoc p q r).symm a (operationAction S D b x)).symm)

private theorem action_one {q : ℤ} (x : ShiftedClass S D E q) :
    HEq (operationAction S D (operationUnit S D) x) x := by
  letI := S.shift
  exact (shiftedCompReindex (zero_add q) (operationUnit S D) x).trans
    (heq_of_eq (ShiftedHom.comp_mk₀_id x 0 rfl))

private theorem action_unit_right {q : ℤ} (a : HClass S D q) :
    HEq (operationAction S D a (operationUnit S D)) a := by
  letI := S.shift
  exact (shiftedCompReindex (add_zero q) a (operationUnit S D)).trans
    (heq_of_eq (ShiftedHom.mk₀_id_comp 0 rfl a))

private theorem natAction_assoc {p q r : ℕ} (a : Grade S D p) (b : Grade S D q)
    (x : ShiftedClass S D E r) :
    HEq (natAction (natMul a b) x) (natAction a (natAction b x)) := by
  refine (cast_heq _ _).trans ((actionReindex (Nat.cast_add p q) rfl
    (heq_natMul a b) (HEq.rfl : HEq x x)).trans ?_)
  refine (action_assoc a b x).trans ?_
  exact ((actionReindex rfl (Nat.cast_add q r) (HEq.rfl : HEq a a)
    (cast_heq _ (operationAction S D b x))).symm).trans (cast_heq _ _).symm

private theorem natAction_one {q : ℕ} (x : ShiftedClass S D E q) :
    HEq (natAction (operationUnit S D) x) x :=
  (cast_heq _ _).trans (action_one x)

private theorem natAction_unit_right {q : ℕ} (a : Grade S D q) :
    HEq (natMul a (operationUnit S D)) a :=
  (heq_natMul _ _).trans (action_unit_right a)

end ShiftedAction

section CanonicalAction

set_option backward.isDefEq.respectTransparency false

variable {D : Family.{0}} {U : ReducedFamily.{0}} (d : Data D U)

local instance stableGroup (E : ConvenientSpectrum.{0}) (q : ℤ) :
    AddCommGroup (ShiftedClass d.S D E q) := homGroup d.preadditive d.S D E q

local instance stableModule (E : ConvenientSpectrum.{0}) (q : ℤ) :
    Module F₂ (ShiftedClass d.S D E q) := d.V E q

private noncomputable def stableBilinear (E : ConvenientSpectrum.{0}) (p q : ℕ) :
    Grade d.S D p →ₗ[F₂] ShiftedClass d.S D E q →ₗ[F₂] ShiftedClass d.S D E (p+q : ℕ) :=
  ((d.bilinear E p q).choose).compr₂
    (degreeTransport (stableGroup d E) (stableModule d E) (Nat.cast_add p q).symm)

private theorem stableBilinear_apply (E : ConvenientSpectrum.{0}) (p q : ℕ)
    (a : Grade d.S D p) (x : ShiftedClass d.S D E q) :
    stableBilinear d E p q a x = natAction a x := by
  simp only [stableBilinear, LinearMap.compr₂_apply, degreeTransport_apply,
    (d.bilinear E p q).choose_spec]
  rfl

private def reducedBilinear (X : BasedCW.{0}) (p q : ℕ) :
    Grade d.S D p →ₗ[F₂] ReducedGrade X q →ₗ[F₂] ReducedGrade X (p+q) :=
  let b := (stableBilinear d (convenientSuspensionSpectrum X) p q).compr₂
    (d.comparison X (p+q)).toLinearMap
  (b.flip.compl₁₂ (d.comparison X q).symm.toLinearMap LinearMap.id).flip

private theorem reducedBilinear_apply (X : BasedCW.{0}) (p q : ℕ)
    (a : Grade d.S D p) (x : ReducedGrade X q) :
    reducedBilinear d X p q a x =
      d.comparison X (p+q) (natAction a ((d.comparison X q).symm x)) := by
  change d.comparison X (p+q) (stableBilinear d _ p q a ((d.comparison X q).symm x)) = _
  rw [stableBilinear_apply]

private theorem comparison_heq (X : BasedCW.{0}) {p q : ℕ} (h : p = q)
    {x : ShiftedClass d.S D (convenientSuspensionSpectrum X) p}
    {y : ShiftedClass d.S D (convenientSuspensionSpectrum X) q} (hxy : HEq x y) :
    HEq (d.comparison X p x) (d.comparison X q y) := by
  subst q
  cases hxy
  rfl

@[instance_reducible] private def canonicalGradedRing : DirectSum.GRing (Grade d.S D) :=
  stableGradedRing (stableBilinear d (spectrum D)) (stableBilinear_apply d (spectrum D))
    (fun _ _ _ a b x => natAction_assoc a b x)
    (fun _ a => ⟨natAction_one a, natAction_unit_right a⟩)

@[instance_reducible] private def canonicalGradedAlgebra :
    letI := canonicalGradedRing d
    DirectSum.GAlgebra F₂ (Grade d.S D) :=
  letI := canonicalGradedRing d
  gradedAlgebraOfBilinear (stableBilinear d (spectrum D)) (stableBilinear_apply d (spectrum D))

local instance operationGradedRing : DirectSum.GRing (Grade d.S D) := canonicalGradedRing d
local instance operationGradedAlgebra : DirectSum.GAlgebra F₂ (Grade d.S D) :=
  canonicalGradedAlgebra d

private theorem reducedBilinear_one (X : BasedCW.{0}) (q : ℕ) (x : ReducedGrade X q) :
    HEq (reducedBilinear d X 0 q (operationUnit d.S D) x) x := by
  rw [reducedBilinear_apply]
  exact (comparison_heq d X (Nat.zero_add q) (natAction_one _)).trans
    (heq_of_eq ((d.comparison X q).apply_symm_apply x))

private theorem reducedBilinear_assoc (X : BasedCW.{0}) (p q r : ℕ)
    (a : Grade d.S D p) (b : Grade d.S D q) (x : ReducedGrade X r) :
    HEq (reducedBilinear d X (p+q) r (natMul a b) x)
      (reducedBilinear d X p (q+r) a (reducedBilinear d X q r b x)) := by
  simp only [reducedBilinear_apply, LinearEquiv.symm_apply_apply]
  exact comparison_heq d X (Nat.add_assoc p q r) (natAction_assoc a b _)

private def reducedAction (X : BasedCW.{0}) :
    Total d.S D →ₐ[F₂] Module.End F₂ (ReducedTotal X) :=
  totalActionOfHomogeneous (reducedBilinear d X) (reducedBilinear_one d X)
    (reducedBilinear_assoc d X)

private theorem reducedAction_of (X : BasedCW.{0}) (p q : ℕ)
    (a : Grade d.S D p) (x : ReducedGrade X q) :
    reducedAction d X (DirectSum.of (Grade d.S D) p a) (reducedOf X q x) =
      reducedOf X (p+q) (reducedBilinear d X p q a x) := by
  unfold reducedAction totalActionOfHomogeneous
  rw [DirectSum.toAlgebra_apply]
  erw [DirectSum.toSemiring_of]
  exact homogeneousActionAt_lof (reducedBilinear d X) p q a x

end CanonicalAction

section OrdinaryReduction

set_option backward.isDefEq.respectTransparency false

private def totalReduction (X : BasedCW.{0}) : Coh X.space →ₗ[F₂] ReducedTotal X :=
  DirectSum.lmap fun n => (ordinaryToReduced X.space n).hom

private theorem totalReduction_cohOf (X : BasedCW.{0}) (n : ℕ) (x : CohGrade X.space n) :
    totalReduction X (cohOf X.space n x) =
      reducedOf X n (ordinaryToReduced X.space n x) :=
  DirectSum.lmap_lof _ _ _

private theorem totalReduction_injective_positive (X : BasedCW.{0}) {z : Coh X.space}
    (hz : cohComponent X.space 0 z = 0) (hr : totalReduction X z = 0) : z = 0 := by
  apply DirectSum.ext_component (R := F₂)
  intro n
  cases n with
  | zero => simpa only [map_zero] using hz
  | succ n =>
    let e := P202.AlexanderDuality.positiveReducedCohomologyIso F₂ X.space (n+1) (by omega)
    apply (ModuleCat.mono_iff_injective e.hom).mp inferInstance
    let component := DirectSum.component F₂ ℕ (ReducedGrade X) (n+1)
    have hcomp : e.hom.hom.comp (cohComponent X.space (n+1)) =
        component.comp (totalReduction X) := by
      apply DirectSum.linearMap_ext
      intro j
      apply LinearMap.ext
      intro x
      change ordinaryToReduced X.space (n+1 : ℕ) (cohComponent X.space (n+1) (cohOf X.space j x)) =
        component (totalReduction X (cohOf X.space j x))
      rw [totalReduction_cohOf]
      by_cases hj : j = n+1
      · subst j
        rw [show cohComponent X.space (n+1) (cohOf X.space (n+1) x) = x from
          DirectSum.component.lof_self F₂ (n+1) x]
        exact (DirectSum.component.lof_self F₂ (M := ReducedGrade X) (n+1) _).symm
      · rw [show cohComponent X.space (n+1) (cohOf X.space j x) = 0 from
          by simp [cohOf, DirectSum.component.of, hj]]
        have he := DirectSum.component.of F₂ (M := ReducedGrade X) (n+1) j
          (ordinaryToReduced X.space j x)
        simp [hj] at he
        exact ((ordinaryToReduced X.space (n+1 : ℕ)).hom.map_zero).trans he.symm
    have hh := DFunLike.congr_fun hcomp z
    change e.hom (cohComponent X.space (n+1) z) = component (totalReduction X z) at hh
    rw [hr, map_zero] at hh
    exact hh.trans e.hom.hom.map_zero.symm

end OrdinaryReduction

private theorem emptyIndex_eq (i : Index 0) : i.val.val = [] := by
  have hw : i.val.val.sum = 0 := i.property
  cases hi : i.val.val with
  | nil => rfl
  | cons j js =>
    have hp := i.val.property.1 j (by simp [hi])
    rw [hi, List.sum_cons] at hw
    omega

private def emptyIndex : Index 0 :=
  ⟨⟨[], by simp [_root_.Specs.JointGeometry.GEO13.isAdmissible, _root_.Specs.JointGeometry.GEO13.paddedEntry]⟩, rfl⟩

private instance : Subsingleton (Index 0) := ⟨fun i j =>
  Subtype.ext (Subtype.ext ((emptyIndex_eq i).trans (emptyIndex_eq j).symm))⟩

section CanonicalDescent

set_option backward.isDefEq.respectTransparency false

variable {D : Family.{0}} {U : ReducedFamily.{0}} (d : Data D U)

local instance (E : ConvenientSpectrum.{0}) (q : ℤ) :
    AddCommGroup (ShiftedClass d.S D E q) := stableGroup d E q

local instance (E : ConvenientSpectrum.{0}) (q : ℤ) :
    Module F₂ (ShiftedClass d.S D E q) := stableModule d E q

local instance : DirectSum.GRing (Grade d.S D) := canonicalGradedRing d
local instance : DirectSum.GAlgebra F₂ (Grade d.S D) := canonicalGradedAlgebra d

private abbrev includeSquare (j : ℕ) : Total d.S D :=
  DirectSum.of (Grade d.S D) j (d.sq j)

private abbrev squarePresentation : FreeAlgebra F₂ ℕ →ₐ[F₂] Total d.S D :=
  FreeAlgebra.lift F₂ (includeSquare d)

private theorem squarePresentation_surjective : Function.Surjective (squarePresentation d) := by
  exact stable_squares_generate (fun _ _ _ _ => rfl) rfl d.sq d.basis d.basis_apply

private def zeroEquiv : Grade d.S D 0 ≃ₗ[F₂] F₂ :=
  (d.basis 0).repr.trans (Finsupp.uniqueLinearEquiv F₂ F₂ emptyIndex)

private theorem zeroEquiv_unit : zeroEquiv d (operationUnit d.S D) = 1 := by
  have hb : d.basis 0 emptyIndex = operationUnit d.S D := d.basis_apply 0 emptyIndex
  rw [← hb]
  change (d.basis 0).repr (d.basis 0 emptyIndex) emptyIndex = 1
  classical
  exact (congrArg (fun c : Index 0 →₀ F₂ => c emptyIndex)
    ((d.basis 0).repr_self emptyIndex)).trans Finsupp.single_eq_same

private theorem squareZero {T : ∀ j, Operation.{0} j} {A : AbsoluteFamily.{0}}
    {R : RelativeFamily.{0}} (hl : Laws T A R U) :
    d.sq 0 = operationUnit d.S D := by
  obtain ⟨m, hm⟩ := d.bilinear (convenientSuspensionSpectrum (D.K 0)) 0 0
  exact squareZero_eq_operationUnit d.sq U (hl.reduced_zero _ _) (d.word (D.K 0) 0)
    m hm (zeroEquiv d) (zeroEquiv_unit d)

private def augmentation : Total d.S D →ₐ[F₂] F₂ :=
  degreeZeroAugmentation (stableBilinear d (spectrum D)) (stableBilinear_apply d (spectrum D))
    (zeroEquiv d) (zeroEquiv_unit d) (fun _ => rfl)

private theorem augmentation_positive (q : ℕ) (a : Grade d.S D (q+1)) :
    augmentation d (DirectSum.of (Grade d.S D) (q+1) a) = 0 :=
  degreeZeroAugmentation_of_pos _ _ _ _ _ q a

private theorem comparison_symm (X : BasedCW.{0}) (n : ℕ) (x : ReducedGrade X n) :
    (d.comparison X n).symm x = (d.c X n).symm x := by
  apply (d.c X n).injective
  rw [← d.comparison_apply, LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem reducedAction_formula (X : BasedCW.{0}) (n j : ℕ) (a : Grade d.S D j)
    (x : ReducedGrade X n) :
    reducedAction d X (DirectSum.of (Grade d.S D) j a) (reducedOf X n x) =
      reducedOf X (n+j) (d.c X (n+j : ℕ)
        (cast (congrArg (ShiftedClass d.S D (convenientSuspensionSpectrum X))
          (by simp [Nat.cast_add, add_comm]))
          (operationAction d.S D a ((d.c X n).symm x)))) := by
  rw [reducedAction_of, reducedBilinear_apply, comparison_symm]
  rw [← d.comparison_apply]
  apply DirectSum.of_eq_of_gradedMonoid_eq
  apply Sigma.ext (Nat.add_comm j n)
  apply comparison_heq d X (Nat.add_comm j n)
  exact (cast_heq _ _).trans (cast_heq _ _).symm

private theorem stableMonomial_single (j : ℕ) : stableMonomial d.sq [j] = d.sq j := by
  apply eq_of_heq
  rw [stableMonomial]
  exact (cast_heq _ _).trans (action_unit_right (d.sq j))

private theorem reducedAction_square (X : BasedCW.{0}) (n j : ℕ) (x : ReducedGrade X n) :
    reducedAction d X (includeSquare d j) (reducedOf X n x) =
      reducedOf X (n+j) (U X.space n j x) := by
  rw [reducedAction_formula]
  have hw := d.word X n [j] ((d.c X n).symm x)
  rw [stableMonomial_single d, Equiv.apply_symm_apply] at hw
  change _ = U X.space n j x at hw
  exact congrArg (reducedOf X (n+j)) hw

private theorem freeAction_reduction {T : ∀ j, Operation.{0} j} {A : AbsoluteFamily.{0}}
    {R : RelativeFamily.{0}} (hl : Laws T A R U)
    (X : BasedCW.{0}) (w : FreeAlgebra F₂ ℕ) (z : Coh X.space) :
    totalReduction X (freeOrdinaryAction A X.space w z) =
      reducedAction d X (squarePresentation d w) (totalReduction X z) := by
  have hgen (j : ℕ) :
      (totalReduction X).comp (ordinarySquare A X.space j) =
        (reducedAction d X (includeSquare d j)).comp (totalReduction X) := by
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro x
    change totalReduction X (ordinarySquare A X.space j (cohOf X.space n x)) =
      reducedAction d X (includeSquare d j) (totalReduction X (cohOf X.space n x))
    rw [ordinarySquare_apply, totalReduction_cohOf, totalReduction_cohOf]
    exact (congrArg (reducedOf X (n+j)) (absComparison_square hl X.space n j x).symm).trans
      (reducedAction_square d X n j (ordinaryToReduced X.space n x)).symm
  induction w using FreeAlgebra.induction generalizing z with
  | grade0 r =>
    simp only [AlgHom.commutes, Module.algebraMap_end_eq_smul_id, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul]
  | grade1 j =>
    simpa only [freeOrdinaryAction, squarePresentation, FreeAlgebra.lift_ι_apply,
      LinearMap.comp_apply] using
      DFunLike.congr_fun (hgen j) z
  | mul w v hw hv =>
    simp only [map_mul, Module.End.mul_apply]
    rw [hw, hv]
  | add w v hw hv =>
    simp only [map_add, LinearMap.add_apply, hw, hv]

private theorem ordinaryAction_descends {T : ∀ j, Operation.{0} j} {A : AbsoluteFamily.{0}}
    {R : RelativeFamily.{0}} (hl : Laws T A R U) :
    ∃ act : ∀ X : TopCat.{0}, Total d.S D →ₐ[F₂] Module.End F₂ (Coh X),
      ∀ X, (act X).comp (squarePresentation d) = freeOrdinaryAction A X := by
  apply ordinaryAction_of_basedCW_relations (includeSquare d) (squarePresentation_surjective d)
    (augmentation d) ?augmentation hl ?relations
  case augmentation =>
    intro j
    cases j with
    | zero =>
      change augmentation d (DirectSum.of (Grade d.S D) 0 (d.sq 0)) = _
      rw [squareZero d hl, show DirectSum.of (Grade d.S D) 0 (operationUnit d.S D) = 1 from
        (DirectSum.one_def (Grade d.S D)).symm, map_one]
      rfl
    | succ j => simpa only [Nat.succ_ne_zero, ite_false] using augmentation_positive d j _
  case relations =>
    intro w hw X n hn x
    apply totalReduction_injective_positive X
    · apply freeOrdinaryAction_positive hl
      simp [cohOf, DirectSum.component.of, Nat.ne_of_gt hn]
    · rw [freeAction_reduction d hl, show squarePresentation d w = 0 from hw,
        map_zero, LinearMap.zero_apply]

private theorem ordinaryAction_homogeneous {A : AbsoluteFamily.{0}}
    (act : ∀ X : TopCat.{0}, Total d.S D →ₐ[F₂] Module.End F₂ (Coh X))
    (ha : ∀ X, (act X).comp (squarePresentation d) = freeOrdinaryAction A X)
    (X : TopCat.{0}) (n j : ℕ) (a : Grade d.S D j) (x : CohGrade X n) :
    ∃ y : CohGrade X (n+j), act X (DirectSum.of (Grade d.S D) j a) (cohOf X n x) =
      cohOf X (n+j) y := by
  let f : Grade d.S D j →ₗ[F₂] Coh X :=
    ((LinearMap.flip (LinearMap.id : Module.End F₂ (Coh X) →ₗ[F₂] Module.End F₂ (Coh X)))
      (cohOf X n x)).comp ((act X).toLinearMap.comp (DirectSum.lof F₂ ℕ (Grade d.S D) j))
  have hb : ∀ i : Index j, ∃ y, f (d.basis j i) = cohOf X (n+j) y := by
    intro i
    let h : i.val.val.sum = j := i.property
    refine ⟨cast (congrArg (CohGrade X) (congrArg (fun k : ℕ => n + k) h))
      (iteratedSquare A X n x i.val.val), ?_⟩
    rw [cohOf_cast X (congrArg (fun k : ℕ => n + k) h)]
    let w := (i.val.val.map (FreeAlgebra.ι F₂)).prod
    have hw : squarePresentation d w = DirectSum.of (Grade d.S D) j (d.basis j i) := by
      change squarePresentation d ((i.val.val.map (FreeAlgebra.ι F₂)).prod) = _
      simp only [map_list_prod, List.map_map, squarePresentation, FreeAlgebra.lift_ι_apply,
        Function.comp_def]
      rw [d.basis_apply, ← stableMonomial_product (fun _ _ _ _ => rfl) rfl]
      exact DirectSum.of_eq_of_gradedMonoid_eq
        (Sigma.ext h (cast_heq _ _).symm)
    change act X (DirectSum.of (Grade d.S D) j (d.basis j i)) (cohOf X n x) = _
    rw [← hw]
    exact (congrArg (fun g : Module.End F₂ (Coh X) => g (cohOf X n x))
      (DFunLike.congr_fun (ha X) w)).trans (freeOrdinaryAction_word A X i.val.val n x)
  let proj := cohComponent X (n+j)
  have hf : f = (cohOf X (n+j)).comp (proj.comp f) := by
    apply (d.basis j).ext
    intro i
    obtain ⟨y, hy⟩ := hb i
    simp only [LinearMap.comp_apply, hy]
    rw [show proj (cohOf X (n+j) y) = y from DirectSum.component.lof_self F₂ (n+j) y]
  exact ⟨proj (f a), DFunLike.congr_fun hf a⟩

end CanonicalDescent

set_option linter.style.haveILetI false in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem ordinaryAction_conditional : Specs.Expected.ordinaryAction := by
  intro D T A R U hl d
  letI : ∀ q, AddCommGroup (Grade d.S D q) := fun q => stableGroup d (spectrum D) q
  letI : ∀ q, Module F₂ (Grade d.S D q) := fun q => stableModule d (spectrum D) q
  letI := canonicalGradedRing d
  letI := canonicalGradedAlgebra d
  obtain ⟨act, ha⟩ := ordinaryAction_descends d hl
  refine ⟨canonicalGradedRing d, canonicalGradedAlgebra d, augmentation d, act,
    reducedAction d, (DirectSum.one_def (Grade d.S D)).symm, ?_, ?_, ?_, augmentation_positive d,
    squarePresentation_surjective d, ?_, reducedAction_formula d, ?_⟩
  · intro p q a b
    exact (DirectSum.of_mul_of a b).symm
  · intro q t a
    exact DirectSum.of_smul F₂ (M := Grade d.S D) q t a
  · rw [squareZero d hl]
    exact (DirectSum.one_def (Grade d.S D)).symm
  · intro X n j x
    have h := DFunLike.congr_fun (ha X) (FreeAlgebra.ι F₂ j)
    rw [AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, freeOrdinaryAction,
      FreeAlgebra.lift_ι_apply] at h
    exact (DFunLike.congr_fun h (cohOf X n x)).trans
      (ordinarySquare_apply A X j n x)
  · intro X n j a x
    obtain ⟨y, hy⟩ := ordinaryAction_homogeneous d act ha X.space n j a x
    refine ⟨y, hy, ?_⟩
    obtain ⟨w, hw⟩ := squarePresentation_surjective d (DirectSum.of (Grade d.S D) j a)
    have h := freeAction_reduction d hl X w (cohOf X.space n x)
    have haw := DFunLike.congr_fun (ha X.space) w
    change act X.space (squarePresentation d w) = freeOrdinaryAction A X.space w at haw
    rw [← haw, hw, hy, totalReduction_cohOf, totalReduction_cohOf, reducedAction_formula] at h
    have hh := congrArg (DirectSum.component F₂ ℕ (ReducedGrade X) (n+j)) h
    simpa only [reducedOf, DirectSum.component.lof_self] using hh

end JointGeometry.OperationCoproduct.OrdinaryAction

theorem _root_.«JointGeometry».«OperationCoproduct».«OrdinaryAction».«ordinaryAction» : _root_.«JointGeometry».«OperationCoproduct».«OrdinaryAction».«Specs».«Expected».«ordinaryAction» :=
  @_root_.«JointGeometry».«OperationCoproduct».«OrdinaryAction».«ordinaryAction_conditional»
