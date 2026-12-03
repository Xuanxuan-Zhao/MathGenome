import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveBaseChange
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveFiniteProducts
import Mathlib.Algebra.BigOperators.Module

/-! Finite products of projective module categories and their Grothendieck groups. -/

noncomputable section

universe i u v

namespace KTheoryFoundations.FiniteProducts

open CategoryTheory MulOpposite
open Specs.FiniteProducts
open scoped BigOperators DirectSum

variable {J : Type i} (R : J → Type u) [∀ j, Ring (R j)]

@[simp]
private theorem assemble_smul (P : ∀ j, RightModuleCat.{u,v} (R j))
    (r : (∀ j, R j)ᵐᵒᵖ) (x : assemble R P) (j : J) :
    (r • x) j = (projection R j).op r • x j := rfl

private def project (P : RightModuleCat.{max i u,v} (∀ j, R j)) (j : J) :
    P →ₛₗ[(projection R j).op] coordinate R P j where
  toFun x := ⟨idempotent R j • x, by
    change idempotent R j • (idempotent R j • x) = idempotent R j • x
    rw [← mul_smul, idempotent_mul_self]⟩
  map_add' x y := Subtype.ext (smul_add _ x y)
  map_smul' r x := by
    apply Subtype.ext
    change idempotent R j • (r • x) =
      supportedScalar R j ((projection R j).op r) • (idempotent R j • x)
    rw [← mul_smul, supportedScalar_mul, one_mul, ← mul_smul, supportedScalar_mul,
      projection_supportedScalar, mul_one]

private def coordinateToTensor (P : RightModuleCat.{max i u,v} (∀ j, R j)) (j : J) :
    coordinate R P j →ₗ[(R j)ᵐᵒᵖ] BaseChange.obj (projection R j) P where
  toFun x := BaseChange.unit (projection R j) P x.val
  map_add' x y := (BaseChange.unit (projection R j) P).map_add x.val y.val
  map_smul' a x := by
    change BaseChange.unit (projection R j) P (supportedScalar R j a • x.val) =
      a • BaseChange.unit (projection R j) P x.val
    rw [map_smulₛₗ, projection_supportedScalar]

/-- Extension along a coordinate projection is multiplication by that coordinate idempotent. -/
def tensorCoordinateEquiv (P : RightModuleCat.{max i u,v} (∀ j, R j)) (j : J) :
    BaseChange.obj (projection R j) P ≃ₗ[(R j)ᵐᵒᵖ] coordinate R P j := by
  let f := projection R j
  let F := BaseChange.desc f (project R P j)
  let G := coordinateToTensor R P j
  refine LinearEquiv.ofLinearMap (f := F) (g := G) ?_ ?_
  · apply LinearMap.ext
    intro x
    change F (BaseChange.unit f P x.val) = x
    rw [BaseChange.desc_unit]
    exact Subtype.ext (coordinate_fixed R x)
  · apply BaseChange.linear_ext f
    intro x
    change G (F (BaseChange.unit f P x)) = BaseChange.unit f P x
    rw [BaseChange.desc_unit]
    change BaseChange.unit f P (idempotent R j • x) = BaseChange.unit f P x
    rw [map_smulₛₗ, projection_supportedScalar, one_smul]

theorem tensor_coordinate : Specs.FiniteProducts.TensorCoordinate.{i,u,v} := by
  intro J R _ P j
  refine ⟨tensorCoordinateEquiv R P j, ?_⟩
  intro x a
  change (BaseChange.desc (projection R j) (project R P j)
    (BaseChange.tmul (projection R j) x a)).val = _
  rw [BaseChange.desc_tmul]
  change supportedScalar R j (op a) • (idempotent R j • x) = _
  rw [← mul_smul, supportedScalar_mul, projection_supportedScalar, mul_one]

variable [Fintype J]

private theorem idempotent_sum : ∑ j, idempotent R j = 1 := by
  classical
  apply unop_injective
  calc
    _ = ∑ j, unop (idempotent R j) := map_sum opAddEquiv.symm _ _
    _ = _ := Finset.univ_sum_single 1

omit [Fintype J] in
private theorem idempotent_mul_other {j k : J} (h : j ≠ k) :
    idempotent R j * idempotent R k = 0 := by
  classical
  rw [supportedScalar_mul]
  change op (Pi.single j (unop (1 * op (Pi.single k (1 : R k) j)))) = 0
  simp [Pi.single_eq_of_ne h]

/-- The module is the sum of its coordinate summands, with inverse given by summation. -/
def decomposition (P : RightModuleCat.{max i u,v} (∀ j, R j)) :
    P ≃ₗ[(∀ j, R j)ᵐᵒᵖ] assemble R (coordinate R P) where
  toFun x j := project R P j x
  invFun x := ∑ j, (x j).val
  left_inv x := by
    change (∑ j, idempotent R j • x) = x
    rw [← Finset.sum_smul, idempotent_sum, one_smul]
  right_inv x := by
    funext j
    apply Subtype.ext
    change idempotent R j • (∑ k, (x k).val) = (x j).val
    rw [Finset.smul_sum, Finset.sum_eq_single j]
    · exact coordinate_fixed R (x j)
    · intro k _ hk
      rw [← coordinate_fixed R (x k), ← mul_smul, idempotent_mul_other R (Ne.symm hk), zero_smul]
    · simp
  map_add' x y := funext fun j => (project R P j).map_add x y
  map_smul' r x := funext fun j => (project R P j).map_smulₛₗ r x

/-- The internal direct-sum decomposition, written with finitely supported tuples. -/
theorem coordinate_decomposition : Specs.FiniteProducts.CoordinateDecomposition.{i,u,v} := by
  intro J R _ _ P
  let d := decomposition R P
  let D : P ≃ₗ[(∀ j, R j)ᵐᵒᵖ] (∀ j, coordinateSubmodule R P j) :=
    { d.toEquiv with
      map_add' := d.map_add
      map_smul' := fun r x => funext fun j =>
        ((project R P j).map_smulₛₗ r x).trans (coordinate_restrict_smul R r _) }
  let F := DirectSum.linearEquivFunOnFintype (∀ j, R j)ᵐᵒᵖ J (fun j => ↥(coordinateSubmodule R P j))
  refine ⟨D.trans F.symm, ?_, ?_⟩
  · intro x j
    rfl
  · intro x
    rfl

/-- The coordinate of an assembled module is its corresponding original factor. -/
def assembledCoordinateEquiv (P : ∀ j, RightModuleCat.{u,v} (R j)) (j : J) :
    coordinate R (assemble R P) j ≃ₗ[(R j)ᵐᵒᵖ] P j := by
  classical
  let includeFactor (x : P j) : coordinate R (assemble R P) j :=
    let y : assemble R P := Pi.single (M := fun k => P k) j x
    ⟨y, by
      change idempotent R j • y = y
      funext k
      rw [assemble_smul]
      by_cases h : k = j
      · subst k
        rw [projection_supportedScalar, one_smul]
      · dsimp only [y]
        rw [Pi.single_eq_of_ne h, smul_zero]⟩
  exact
    { toFun := fun x => x.val j
      invFun := includeFactor
      left_inv := fun x => by
        apply Subtype.ext
        funext k
        change Pi.single (M := fun k => P k) j (x.val j) k = x.val k
        by_cases h : k = j
        · subst k
          exact Pi.single_eq_same (M := fun k => P k) j _
        · rw [Pi.single_eq_of_ne h]
          have he := congrFun (coordinate_fixed R x) k
          rw [assemble_smul] at he
          change op (Pi.single j (1 : R j) k) • x.val k = x.val k at he
          rw [Pi.single_eq_of_ne h, op_zero, zero_smul] at he
          exact he
      right_inv := fun x => Pi.single_eq_same (M := fun k => P k) j x
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        change (supportedScalar R j a • (x.val : assemble R P)) j = a • x.val j
        rw [assemble_smul, projection_supportedScalar] }



private theorem exists_common_split (P : ∀ j, FiniteProjective.{u,v} (R j)) :
    ∃ N : ℕ, ∀ j,
      ∃ (s : (P j).obj →ₗ[(R j)ᵐᵒᵖ] (Fin N → (R j)ᵐᵒᵖ))
        (q : (Fin N → (R j)ᵐᵒᵖ) →ₗ[(R j)ᵐᵒᵖ] (P j).obj),
        q.comp s = LinearMap.id := by
  classical
  have h (j : J) :
      ∃ (n : ℕ) (s : (P j).obj →ₗ[(R j)ᵐᵒᵖ] (Fin n → (R j)ᵐᵒᵖ))
        (q : (Fin n → (R j)ᵐᵒᵖ) →ₗ[(R j)ᵐᵒᵖ] (P j).obj),
        q.comp s = LinearMap.id := by
    let := (P j).property.1
    let := (P j).property.2
    obtain ⟨n, q, s, _, _, eq⟩ :=
      Module.Finite.exists_comp_eq_id_of_projective (R j)ᵐᵒᵖ (P j).obj
    exact ⟨n, s, q, eq⟩
  choose n s q hsplit using h
  let N := Finset.univ.sup n
  refine ⟨N, fun j => ?_⟩
  let b : Fin (n j) → Fin N := Fin.castLE (Finset.le_sup (Finset.mem_univ j))
  let pad := Function.ExtendByZero.linearMap (R j)ᵐᵒᵖ (R j)ᵐᵒᵖ b
  let trunc := LinearMap.funLeft (R j)ᵐᵒᵖ (R j)ᵐᵒᵖ b
  refine ⟨pad.comp (s j), (q j).comp trunc, LinearMap.ext fun x => ?_⟩
  have hpad : trunc (pad (s j x)) = s j x := by
    funext k
    change Function.extend b (s j x) 0 (b k) = s j x k
    exact (Fin.castLE_injective _).extend_apply _ _ _
  change q j (trunc (pad (s j x))) = x
  rw [hpad]
  exact DFunLike.congr_fun (hsplit j) x

/-- Assembling finitely many finite projectives gives a finite projective module. -/
theorem finite_projective_assembly : Specs.FiniteProducts.FiniteProjectiveAssembly.{i,u,v} := by
  intro J R _ _ P
  classical
  obtain ⟨N, hsplit⟩ := exists_common_split R P
  choose s q h using hsplit
  let M := assemble R (fun j => (P j).obj)
  let incl : M →ₗ[(∀ j, R j)ᵐᵒᵖ] (Fin N → (∀ j, R j)ᵐᵒᵖ) :=
    { toFun := fun x k => op (fun j => unop (s j (x j) k))
      map_add' := fun x y => funext fun k => unop_injective (funext fun j => by
        change unop (s j (x j + y j) k) =
          unop (s j (x j) k) + unop (s j (y j) k)
        rw [map_add]
        rfl)
      map_smul' := fun r x => funext fun k => unop_injective (funext fun j => by
        change unop (s j ((projection R j).op r • x j) k) =
          unop (s j (x j) k) * unop r j
        rw [map_smul]
        rfl) }
  let retr : (Fin N → (∀ j, R j)ᵐᵒᵖ) →ₗ[(∀ j, R j)ᵐᵒᵖ] M :=
    { toFun := fun y j => q j (fun k => (projection R j).op (y k))
      map_add' := fun x y => funext fun j => by
        change q j (fun k => (projection R j).op (x k + y k)) =
          q j (fun k => (projection R j).op (x k)) + q j (fun k => (projection R j).op (y k))
        rw [← map_add]
        exact congrArg (q j) (funext fun k => map_add (projection R j).op (x k) (y k))
      map_smul' := fun r x => funext fun j => by
        change q j (fun k => (projection R j).op (r * x k)) =
          (projection R j).op r • q j (fun k => (projection R j).op (x k))
        rw [← map_smul]
        exact congrArg (q j) (funext fun k => map_mul (projection R j).op r (x k)) }
  have hs : Function.LeftInverse retr incl :=
    fun x => funext fun j => DFunLike.congr_fun (h j) (x j)
  exact ⟨Module.Finite.of_surjective retr hs.surjective,
    Module.Projective.of_split incl retr (LinearMap.ext hs)⟩


omit [Fintype J] in
theorem coordinate_finite_projective (P : FiniteProjective.{max i u,v} (∀ j, R j)) (j : J) :
    IsFiniteProjective (R j) (coordinate R P.obj j) := by
  obtain ⟨hfin, hproj⟩ := BaseChange.preservesFiniteProjective (projection R j) P
  let := hfin
  let := hproj
  let E := tensorCoordinateEquiv R P.obj j
  exact ⟨Module.Finite.equiv E, Module.Projective.of_equiv' E⟩

omit [Fintype J] in
private def projectiveCoordinates :
    FiniteProjective.{max i u,max i v} (∀ j, R j) ⥤ (∀ j, FiniteProjective.{u,max i v} (R j)) :=
  Functor.pi' (fun j =>
    (IsFiniteProjective (R j)).lift
      (FiniteProjective.inclusion _ ⋙ coordinateFunctor R j)
      (fun P => coordinate_finite_projective R P j))

private def assembleProjectives :
    (∀ j, FiniteProjective.{u,v} (R j)) ⥤ FiniteProjective.{max i u,max i v} (∀ j, R j) :=
  (IsFiniteProjective (∀ j, R j)).lift
    (Functor.pi (fun j => FiniteProjective.inclusion (R j)) ⋙ assembleFunctor R)
    (finite_projective_assembly R)

private def decompositionIso :
    𝟭 (FiniteProjective.{max i u,max i v} (∀ j, R j)) ≅
      projectiveCoordinates.{i,u,v} R ⋙ assembleProjectives R :=
  NatIso.ofComponents
    (fun P => ObjectProperty.isoMk _ (decomposition R P.obj).toModuleIso)
    (fun {P Q} f => by
      apply (FiniteProjective.inclusion _).map_injective
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      funext j
      apply Subtype.ext
      change idempotent R j • f.hom x = f.hom (idempotent R j • x)
      exact (f.hom.hom.map_smul _ _).symm)

private def assembledCoordinateIso :
    assembleProjectives.{i,u,max i v} R ⋙ projectiveCoordinates.{i,u,v} R ≅
      𝟭 (∀ j, FiniteProjective.{u,max i v} (R j)) :=
  NatIso.ofComponents
    (fun P => Pi.isoMk (fun j => ObjectProperty.isoMk _
      (assembledCoordinateEquiv R (fun k => (P k).obj) j).toModuleIso))
    (fun _ => rfl)

/-- The equivalence of finite projectives over a finite product and families of finite projectives. -/
def projectiveEquivalence :
    FiniteProjective.{max i u,max i v} (∀ j, R j) ≌ (∀ j, FiniteProjective.{u,max i v} (R j)) :=
  CategoryTheory.Equivalence.mk (projectiveCoordinates R) (assembleProjectives R)
    (decompositionIso R) (assembledCoordinateIso R)

theorem projective_equivalence : Specs.FiniteProducts.ProjectiveEquivalence.{i,u,v} := by
  intro J R _ _
  exact ⟨projectiveEquivalence R, fun _ => rfl, rfl⟩


private def coordinateProjective (P : FiniteProjective.{max i u,v} (∀ j, R j)) (j : J) :
    FiniteProjective.{u,v} (R j) :=
  ⟨coordinate R P.obj j, coordinate_finite_projective R P j⟩

omit [Fintype J] in
private theorem class_coordinate (P : FiniteProjective.{max i u,v} (∀ j, R j)) (j : J) :
    ProjectiveClass.map (projection R j) (ProjectiveClass.of P) =
      ProjectiveClass.of (coordinateProjective R P j) := by
  rw [ProjectiveClass.map_of]
  exact (ProjectiveClass.of_eq_iff _ _).2 ⟨tensorCoordinateEquiv R P.obj j⟩

private def assembledEquiv {P Q : ∀ j, RightModuleCat.{u,v} (R j)}
    (e : ∀ j, P j ≃ₗ[(R j)ᵐᵒᵖ] Q j) : assemble R P ≃ₗ[(∀ j, R j)ᵐᵒᵖ] assemble R Q where
  toFun x j := e j (x j)
  invFun x j := (e j).symm (x j)
  left_inv x := funext fun j => (e j).symm_apply_apply (x j)
  right_inv x := funext fun j => (e j).apply_symm_apply (x j)
  map_add' x y := funext fun j => (e j).map_add (x j) (y j)
  map_smul' r x := funext fun j => (e j).map_smul ((projection R j).op r) (x j)

private def classProjection : ProjectiveClass (∀ j, R j) →+ (∀ j, ProjectiveClass (R j)) :=
  AddMonoidHom.pi fun j => ProjectiveClass.map (projection R j)

private theorem classProjection_bijective : Function.Bijective (classProjection R) := by
  classical
  constructor
  · intro a b h
    obtain ⟨P, rfl⟩ := ProjectiveClass.of_surjective a
    obtain ⟨Q, rfl⟩ := ProjectiveClass.of_surjective b
    have he (j : J) : Nonempty (coordinate R P.obj j ≃ₗ[(R j)ᵐᵒᵖ] coordinate R Q.obj j) := by
      have hj := congrFun h j
      change ProjectiveClass.map (projection R j) (ProjectiveClass.of P) =
        ProjectiveClass.map (projection R j) (ProjectiveClass.of Q) at hj
      rw [class_coordinate, class_coordinate] at hj
      exact (ProjectiveClass.of_eq_iff _ _).1 hj
    exact (ProjectiveClass.of_eq_iff _ _).2
      ⟨(decomposition R P.obj).trans
        ((assembledEquiv R (fun j => (he j).some)).trans (decomposition R Q.obj).symm)⟩
  · intro c
    choose P hP using fun j => ProjectiveClass.of_surjective (c j)
    let M : FiniteProjective (∀ j, R j) :=
      ⟨assemble R (fun j => (P j).obj), finite_projective_assembly R P⟩
    refine ⟨ProjectiveClass.of M, funext fun j => ?_⟩
    change ProjectiveClass.map (projection R j) (ProjectiveClass.of M) = c j
    rw [class_coordinate, ← hP j]
    exact (ProjectiveClass.of_eq_iff _ _).2 ⟨assembledCoordinateEquiv R (fun k => (P k).obj) j⟩

private def kzeroProjection : KZero (∀ j, R j) →+ (∀ j, KZero (R j)) :=
  AddMonoidHom.pi fun j => KZero.map (projection R j)

omit [Fintype J] in
private theorem kzeroProjection_mk (a b : ProjectiveClass (∀ j, R j)) (j : J) :
    kzeroProjection R (MonoidCompletion.mk a b) j =
      MonoidCompletion.mk (classProjection R a j) (classProjection R b j) := by
  change MonoidCompletion.lift (KZero.ofClass.comp (ProjectiveClass.map (projection R j)))
      (MonoidCompletion.mk a b) = _
  rw [MonoidCompletion.lift_mk, MonoidCompletion.mk_eq_sub]
  rfl

private theorem kzeroProjection_bijective : Function.Bijective (kzeroProjection R) := by
  classical
  obtain ⟨hi, hs⟩ := classProjection_bijective R
  constructor
  · intro x y h
    obtain ⟨a, b, rfl⟩ := MonoidCompletion.exists_mk x
    obtain ⟨c, d, rfl⟩ := MonoidCompletion.exists_mk y
    have hj (j : J) : ∃ t,
        classProjection R a j + classProjection R d j + t =
          classProjection R b j + classProjection R c j + t := by
      have h' := congrFun h j
      rw [kzeroProjection_mk, kzeroProjection_mk] at h'
      exact MonoidCompletion.mk_eq_mk_iff.mp h'
    choose t ht using hj
    obtain ⟨T, hT⟩ := hs t
    refine MonoidCompletion.mk_eq_mk_iff.mpr ⟨T, hi ?_⟩
    simp only [map_add, hT]
    exact funext ht
  · intro x
    choose a b hab using fun j => MonoidCompletion.exists_mk (x j)
    obtain ⟨A, hA⟩ := hs a
    obtain ⟨B, hB⟩ := hs b
    refine ⟨MonoidCompletion.mk A B, funext fun j => ?_⟩
    rw [kzeroProjection_mk, hA, hB, ← hab]

/-- The direct-sum isomorphism whose components are extension along the ring projections. -/
def kzeroDirectSum : KZero (∀ j, R j) ≃+ (⨁ j, KZero (R j)) :=
  (AddEquiv.ofBijective (kzeroProjection R) (kzeroProjection_bijective R)).trans
    (DirectSum.addEquivProd (fun j => KZero (R j))).symm

@[simp]
theorem kzeroDirectSum_apply (x : KZero (∀ j, R j)) (j : J) :
    kzeroDirectSum R x j = KZero.map (projection R j) x := rfl

theorem kzero_direct_sum : Specs.FiniteProducts.KZeroDirectSum.{i,u} := by
  intro J R _ _
  refine ⟨kzeroDirectSum R, fun j => ?_⟩
  exact KZero.extension_formula (projection R j)

end KTheoryFoundations.FiniteProducts
