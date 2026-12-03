import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveKZero
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.SteinitzDecomposition
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.DedekindKZero
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open MulOpposite CommRing
open scoped TensorProduct nonZeroDivisors
open _root_.Specs.KTheoryFoundations.SteinitzDecomposition

namespace KTheoryFoundations.DedekindKZero

open KTheoryFoundations.Specs.DedekindKZero (leftModule asRight)

universe u v w
variable {R : Type u} [CommRing R] [IsDedekindDomain R]

local notation "F" => FractionRing R
local notation "rk" => genericRank R F
local notation "det" => determinant R F

open private exteriorEquiv exterior_ideal genericRank_eq_finrank
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.SteinitzDecomposition

private theorem rank_congr {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : rk M = rk N :=
  (LinearEquiv.baseChange R F _ _ e).finrank_eq

private theorem rank_prod (M : Type v) (N : Type w)
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] :
    rk (M × N) = rk M + rk N := by
  change Module.finrank F (F ⊗[R] (M × N)) = _
  rw [(TensorProduct.prodRight R F F M N).finrank_eq, Module.finrank_prod]
  rfl

private theorem rank_free (n : ℕ) : rk (Fin n → R) = n := by
  rw [genericRank_eq_finrank, Module.finrank_pi, Fintype.card_fin]

private theorem rank_invertible (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Invertible R M] : rk M = 1 :=
  Module.Invertible.finrank_eq_one F (F ⊗[R] M)

/-- A rank-one projective is realized as a fractional ideal by choosing a basis on its generic fiber. -/
private theorem exists_fractionalIdeal (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (h : rk M = 1) :
    ∃ I : FractionalIdeal R⁰ F, I ≠ 0 ∧ Nonempty (M ≃ₗ[R] (I : Submodule R F)) := by
  obtain ⟨e⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one (R := F) h
  let S := Module.Flat.submoduleAlgebra e.symm
  let eS : S ≃ₗ[R] M := Module.Flat.submoduleAlgebraEquiv e.symm
  haveI : Module.Finite R S := Module.Finite.equiv eS.symm
  let I : FractionalIdeal R⁰ F := ⟨S,
    FractionalIdeal.isFractional_of_fg (Module.Finite.iff_fg.mp inferInstance)⟩
  refine ⟨I, ?_, ⟨eS.symm⟩⟩
  intro hI
  letI : Subsingleton S :=
    Submodule.subsingleton_iff_eq_bot.mpr (FractionalIdeal.coeToSubmodule_eq_bot.mpr hI)
  letI : Subsingleton M := eS.symm.injective.subsingleton
  rw [genericRank_eq_finrank, Module.finrank_zero_of_subsingleton] at h
  exact Nat.zero_ne_one h

private def fractionalUnit (I : FractionalIdeal R⁰ F) (hI : I ≠ 0) :
    (FractionalIdeal R⁰ F)ˣ :=
  ⟨I, I⁻¹, DedekindFractionalIdeals.mul_inv_cancel I hI,
    (mul_comm _ _).trans (DedekindFractionalIdeals.mul_inv_cancel I hI)⟩

private theorem fractionalModule_invertible (I : (FractionalIdeal R⁰ F)ˣ) :
    Module.Invertible R (↑(I : FractionalIdeal R⁰ F) : Submodule R F) := by
  let J := Units.map (FractionalIdeal.coeSubmoduleHom R⁰ F).toMonoidHom I
  exact (inferInstance : Module.Invertible R J)

private theorem invertible_of_rank_one (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    (h : rk M = 1) : Module.Invertible R M := by
  obtain ⟨I, hI, ⟨e⟩⟩ := exists_fractionalIdeal (R := R) M h
  have : Module.Invertible R (I : Submodule R F) :=
    fractionalModule_invertible (fractionalUnit I hI)
  exact Module.Invertible.congr e.symm

private def determinantCongr {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : det M ≃ₗ[R] det N := by
  change (⋀[R]^(rk M) M) ≃ₗ[R] (⋀[R]^(rk N) N)
  rw [rank_congr (R := R) e]
  exact exteriorEquiv (rk N) e

/-- The top exterior power of a finite projective over a Dedekind domain is invertible. -/
theorem determinant_invertible (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    Module.Invertible R (det M) := by
  by_cases h : rk M = 0
  · obtain ⟨_, ⟨e⟩⟩ := SteinitzDecomposition.rank_zero R F M h
    exact Module.Invertible.congr e.symm
  · obtain ⟨e⟩ := SteinitzDecomposition.decomposition R F M (Nat.pos_of_ne_zero h)
    haveI : Module.Projective R (det M) :=
      Module.Projective.of_split
        (e.symm.toLinearMap.comp (LinearMap.inr R _ _))
        ((LinearMap.snd R _ _).comp e.toLinearMap)
        (by ext x; simp)
    have hr := rank_congr (R := R) e
    rw [rank_prod (R := R), rank_free (R := R)] at hr
    exact invertible_of_rank_one (R := R) (det M) (by omega)

private def determinantLine (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Invertible R M] : det M ≃ₗ[R] M := by
  change (⋀[R]^(rk M) M) ≃ₗ[R] M
  rw [rank_invertible (R := R) M]
  exact exteriorPower.oneEquiv _ _

/-- The rank-two Steinitz identity for two invertible modules. -/
private theorem line_prod (L : Type v) (T : Type w)
    [AddCommGroup L] [Module R L] [Module.Invertible R L]
    [AddCommGroup T] [Module R T] [Module.Invertible R T] :
    Nonempty ((L × T) ≃ₗ[R] (R × (L ⊗[R] T))) := by
  obtain ⟨I, hI, ⟨eI⟩⟩ := exists_fractionalIdeal (R := R) L (rank_invertible (R := R) L)
  obtain ⟨J, hJ, ⟨eJ⟩⟩ := exists_fractionalIdeal (R := R) T (rank_invertible (R := R) T)
  obtain ⟨e⟩ := SteinitzDecomposition.fractionalIdeal_prod I J hI hJ
  obtain ⟨t, _⟩ := DedekindFractionalIdeals.tensor_mul I J hI hJ
  exact ⟨eI.prodCongr eJ ≪≫ₗ e ≪≫ₗ
    (LinearEquiv.refl R R).prodCongr (t.symm ≪≫ₗ TensorProduct.congr eI.symm eJ.symm)⟩

private theorem determinant_free_line (n : ℕ) (L : Type v)
    [AddCommGroup L] [Module R L] [Module.Invertible R L] :
    Nonempty (det ((Fin n → R) × L) ≃ₗ[R] L) := by
  obtain ⟨A, ⟨e⟩⟩ := Module.Invertible.exists_linearEquiv_ideal R L
  haveI : Module.Projective R A := Module.Projective.of_equiv e
  have hr := rank_congr (R := R) e
  rw [rank_invertible (R := R)] at hr
  have hA : A ≠ ⊥ := by
    intro ha
    letI : Subsingleton A := Submodule.subsingleton_iff_eq_bot.mpr ha
    rw [genericRank_eq_finrank, Module.finrank_zero_of_subsingleton] at hr
    exact Nat.one_ne_zero hr
  obtain ⟨d⟩ := exterior_ideal n A hA
  have h := rank_prod (R := R) (Fin n → R) L
  rw [rank_free (R := R) n, rank_invertible (R := R) L] at h
  change Nonempty ((⋀[R]^(rk ((Fin n → R) × L)) ((Fin n → R) × L)) ≃ₗ[R] L)
  rw [h]
  exact ⟨exteriorEquiv (n + 1) ((LinearEquiv.prodComm R _ _).trans
    (e.prodCongr (LinearEquiv.refl R _))) ≪≫ₗ d ≪≫ₗ e.symm⟩

private def free_prod (n m : ℕ) :
    ((Fin n → R) × (Fin m → R)) ≃ₗ[R] (Fin (n + m) → R) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin m) R R).symm ≪≫ₗ
    LinearEquiv.piCongrLeft R (fun _ => R) finSumFinEquiv

/-- The determinant of a direct sum is isomorphic to the tensor product of determinants. -/
theorem determinant_prod (M : Type v) (N : Type w)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N] :
    Nonempty (det (M × N) ≃ₗ[R] (det M ⊗[R] det N)) := by
  haveI := determinant_invertible (R := R) M
  haveI := determinant_invertible (R := R) N
  by_cases hm : rk M = 0
  · obtain ⟨h, ⟨e⟩⟩ := SteinitzDecomposition.rank_zero R F M hm
    letI := h
    letI : Unique M := uniqueOfSubsingleton 0
    exact ⟨determinantCongr (R := R) LinearEquiv.uniqueProd ≪≫ₗ
      (TensorProduct.lid R _).symm ≪≫ₗ TensorProduct.congr e.symm (LinearEquiv.refl R _)⟩
  by_cases hn : rk N = 0
  · obtain ⟨h, ⟨e⟩⟩ := SteinitzDecomposition.rank_zero R F N hn
    letI := h
    letI : Unique N := uniqueOfSubsingleton 0
    exact ⟨determinantCongr (R := R) LinearEquiv.prodUnique ≪≫ₗ
      (TensorProduct.rid R _).symm ≪≫ₗ TensorProduct.congr (LinearEquiv.refl R _) e.symm⟩
  obtain ⟨eM⟩ := SteinitzDecomposition.decomposition R F M (Nat.pos_of_ne_zero hm)
  obtain ⟨eN⟩ := SteinitzDecomposition.decomposition R F N (Nat.pos_of_ne_zero hn)
  obtain ⟨e⟩ := line_prod (R := R) (det M) (det N)
  let n := (rk M - 1) + (rk N - 1)
  let groupSummands := (eM.prodCongr eN).trans (LinearEquiv.prodProdProdComm R _ _ _ _)
  let combineLines := groupSummands.trans ((free_prod (R := R) _ _).prodCongr e)
  let appendFreeSummand := ((LinearEquiv.refl R _).prodCongr
    (LinearEquiv.funUnique (Fin 1) R R).symm).trans (free_prod (R := R) n 1)
  let normalForm := combineLines ≪≫ₗ (LinearEquiv.prodAssoc R _ _ _).symm ≪≫ₗ
    appendFreeSummand.prodCongr (LinearEquiv.refl R _)
  obtain ⟨d⟩ := determinant_free_line (R := R) (n + 1) (det M ⊗[R] det N)
  exact ⟨determinantCongr (R := R) normalForm ≪≫ₗ d⟩

private theorem of_congr (M : Type v) (N : Type w)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (e : M ≃ₗ[R] N) : KZero.of (asRight (R := R) M) = KZero.of (asRight (R := R) N) := by
  apply congrArg KZero.ofClass
  exact (ProjectiveClass.of_eq_iff _ _).2
    ⟨{ e.toAddEquiv with map_smul' := fun r x => e.map_smul (unop r) x }⟩

private theorem of_prod (M : Type v) (N : Type w)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N] :
    KZero.of (asRight (R := R) (M × N)) =
      KZero.of (asRight (R := R) M) + KZero.of (asRight (R := R) N) := by
  obtain ⟨P, hP⟩ := ProjectiveClass.of_surjective (ProjectiveClass.of (asRight (R := R) M))
  obtain ⟨Q, hQ⟩ := ProjectiveClass.of_surjective (ProjectiveClass.of (asRight (R := R) N))
  obtain ⟨eP⟩ := (ProjectiveClass.of_eq_iff _ _).mp hP
  obtain ⟨eQ⟩ := (ProjectiveClass.of_eq_iff _ _).mp hQ
  have h : ProjectiveClass.of (asRight (R := R) (M × N)) =
      ProjectiveClass.of (FiniteProjective.directSum P Q) :=
    (ProjectiveClass.of_eq_iff _ _).2 ⟨eP.symm.prodCongr eQ.symm⟩
  simpa only [KZero.of, ProjectiveClass.of_directSum, hP, hQ, map_add] using
    congrArg KZero.ofClass h

private theorem of_subsingleton (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] [Subsingleton M] :
    KZero.of (asRight (R := R) M) = 0 := by
  rw [← KZero.of_zero.{u,v} R]
  let : Subsingleton (asRight (R := R) M).obj := ‹Subsingleton M›
  exact congrArg KZero.ofClass ((ProjectiveClass.of_eq_iff _ _).2
    ⟨LinearEquiv.ofSubsingleton _ _⟩)

private theorem of_self : KZero.of (asRight (R := R) R) = KZero.freeClass R := by
  rw [KZero.freeClass_eq_regular]
  apply congrArg KZero.ofClass
  exact (ProjectiveClass.of_eq_iff _ _).2
    ⟨{ AddEquiv.refl R with map_smul' := fun r x => mul_comm (unop r) x }⟩

private theorem of_free (n : ℕ) : KZero.of (asRight (R := R) (Fin n → R)) = n • KZero.freeClass R := by
  induction n with
  | zero =>
    rw [of_subsingleton (R := R), zero_nsmul]
  | succ n ih =>
    let e : (Fin (n + 1) → R) ≃ₗ[R] ((Fin n → R) × R) :=
      (free_prod (R := R) n 1).symm ≪≫ₗ
        (LinearEquiv.refl R _).prodCongr (LinearEquiv.funUnique (Fin 1) R R)
    rw [of_congr (R := R) _ _ e, of_prod (R := R), ih, of_self, succ_nsmul]

private theorem left_finite_projective (P : FiniteProjective.{u,v} R) :
    letI := leftModule P
    Module.Finite R P.obj ∧ Module.Projective R P.obj := by
  letI := leftModule P
  let := P.property.1
  let := P.property.2
  haveI := RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite R)
  haveI := RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite R)
  let e : LinearEquiv ((RingEquiv.toOpposite R).symm : Rᵐᵒᵖ →+* R)
      (σ' := (RingEquiv.toOpposite R : R →+* Rᵐᵒᵖ)) P.obj P.obj :=
    { AddEquiv.refl _ with map_smul' := fun _ _ => rfl }
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,
    Module.Projective.of_equiv (σ' := (RingEquiv.toOpposite R : R →+* Rᵐᵒᵖ)) e⟩

private theorem left_finite (P : FiniteProjective.{u,v} R) :
    letI := leftModule P
    Module.Finite R P.obj :=
  (left_finite_projective P).1

private theorem left_projective (P : FiniteProjective.{u,v} R) :
    letI := leftModule P
    Module.Projective R P.obj :=
  (left_finite_projective P).2

private theorem right_left (P : FiniteProjective.{u,v} R) :
    letI := leftModule P
    letI := left_finite P
    letI := left_projective P
    KZero.of (asRight (R := R) P.obj) = KZero.of P := by
  exact congrArg KZero.ofClass ((ProjectiveClass.of_eq_iff _ _).2
    ⟨{ AddEquiv.refl P.obj with map_smul' := fun _ _ => rfl }⟩)

private def rankDetPair (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    ℤ × Additive (Pic R) :=
  letI := determinant_invertible (R := R) M
  (↑(rk M), Additive.ofMul (Pic.mk R (det M)))

private theorem rankDetPair_congr (M : Type v) (N : Type w)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N]
    (e : M ≃ₗ[R] N) : rankDetPair (R := R) M = rankDetPair (R := R) N := by
  letI := determinant_invertible (R := R) M
  letI := determinant_invertible (R := R) N
  exact Prod.ext (congrArg Nat.cast (rank_congr (R := R) e))
    (congrArg Additive.ofMul (Pic.mk_eq_mk_iff.mpr ⟨determinantCongr (R := R) e⟩))

private theorem rankDetPair_prod (M : Type v) (N : Type w)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Projective R N] :
    rankDetPair (R := R) (M × N) = rankDetPair (R := R) M + rankDetPair (R := R) N := by
  letI := determinant_invertible (R := R) M
  letI := determinant_invertible (R := R) N
  letI := determinant_invertible (R := R) (M × N)
  apply Prod.ext
  · change (↑(rk (M × N)) : ℤ) = ↑(rk M) + ↑(rk N)
    rw [rank_prod (R := R), Nat.cast_add]
  · change Additive.ofMul (Pic.mk R (det (M × N))) =
      Additive.ofMul (Pic.mk R (det M) * Pic.mk R (det N))
    rw [← Pic.mk_tensor]
    exact congrArg Additive.ofMul (Pic.mk_eq_mk_iff.mpr (determinant_prod (R := R) M N))

private theorem rankDetPair_subsingleton (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] [Subsingleton M] :
    rankDetPair (R := R) M = 0 := by
  have h : rk M = 0 := by rw [genericRank_eq_finrank, Module.finrank_zero_of_subsingleton]
  letI := determinant_invertible (R := R) M
  exact Prod.ext (by change (↑(rk M) : ℤ) = 0; simp [h])
    (congrArg Additive.ofMul (Pic.mk_eq_one_iff.mpr (SteinitzDecomposition.rank_zero R F M h).2))

private theorem rankDetPair_line (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Invertible R M] :
    rankDetPair (R := R) M = (1, Additive.ofMul (Pic.mk R M)) := by
  letI := determinant_invertible (R := R) M
  exact Prod.ext (by change (↑(rk M) : ℤ) = 1; simp [rank_invertible (R := R) M])
    (congrArg Additive.ofMul (Pic.mk_eq_mk_iff.mpr ⟨determinantLine (R := R) M⟩))

private def projectivePair (P : FiniteProjective.{u,v} R) : ℤ × Additive (Pic R) :=
  letI := leftModule P
  letI := left_finite P
  letI := left_projective P
  rankDetPair (R := R) P.obj

private theorem projectivePair_congr (P : FiniteProjective.{u,v} R)
    (Q : FiniteProjective.{u,w} R) (h : ProjectiveClass.of P = ProjectiveClass.of Q) :
    projectivePair P = projectivePair Q := by
  obtain ⟨e⟩ := (ProjectiveClass.of_eq_iff _ _).mp h
  letI := leftModule P
  letI := leftModule Q
  letI := left_finite P
  letI := left_finite Q
  letI := left_projective P
  letI := left_projective Q
  exact rankDetPair_congr (R := R) P.obj Q.obj
    { e.toAddEquiv with map_smul' := fun r x => e.map_smul (op r) x }

private theorem projectivePair_prod (P Q : FiniteProjective.{u,v} R) :
    projectivePair (FiniteProjective.directSum P Q) = projectivePair P + projectivePair Q := by
  letI := leftModule P
  letI := leftModule Q
  letI := left_finite P
  letI := left_finite Q
  letI := left_projective P
  letI := left_projective Q
  exact rankDetPair_prod (R := R) P.obj Q.obj

private theorem projectivePair_right (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    projectivePair (asRight (R := R) M) = rankDetPair (R := R) M := by
  let P := asRight (R := R) M
  letI := leftModule P
  let := left_finite P
  let := left_projective P
  exact rankDetPair_congr (R := R) P.obj M
    { AddEquiv.refl M with map_smul' := fun _ _ => rfl }

private def pairOfClass (x : ProjectiveClass R) : ℤ × Additive (Pic R) :=
  projectivePair (ProjectiveClass.of_surjective x).choose

private theorem pairOfClass_of (P : FiniteProjective.{u,v} R) :
    pairOfClass (ProjectiveClass.of P) = projectivePair P :=
  projectivePair_congr _ _ (ProjectiveClass.of_surjective (ProjectiveClass.of P)).choose_spec

private def pairHom : ProjectiveClass R →+ ℤ × Additive (Pic R) where
  toFun := pairOfClass
  map_zero' := by
    rw [← ProjectiveClass.of_zero.{u,u} R, pairOfClass_of]
    exact rankDetPair_subsingleton (R := R) _
  map_add' x y := by
    obtain ⟨P, rfl⟩ := ProjectiveClass.of_surjective x
    obtain ⟨Q, rfl⟩ := ProjectiveClass.of_surjective y
    rw [← ProjectiveClass.of_directSum, pairOfClass_of, pairOfClass_of, pairOfClass_of,
      projectivePair_prod]

/-- Rank and determinant on the group completion of the projective classes. -/
private def rankDetHom : KZero R →+ ℤ × Additive (Pic R) :=
  MonoidCompletion.lift pairHom

private theorem rankDetHom_of (P : FiniteProjective.{u,v} R) :
    rankDetHom (R := R) (KZero.of P) = projectivePair P := by
  exact (DFunLike.congr_fun (MonoidCompletion.lift_comp_of (pairHom (R := R)))
    (ProjectiveClass.of P)).trans (pairOfClass_of P)

private theorem rankDetHom_right (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    rankDetHom (R := R) (KZero.of (asRight (R := R) M)) = rankDetPair (R := R) M :=
  (rankDetHom_of _).trans (projectivePair_right (R := R) M)

private def inverseFun (x : ℤ × Additive (Pic R)) : KZero R :=
  x.1 • KZero.freeClass R + KZero.of (asRight (R := R) (Pic.AsModule x.2.toMul)) - KZero.freeClass R

private theorem of_pic_mul (L T : Pic R) :
    KZero.of (asRight (R := R) L) + KZero.of (asRight (R := R) T) =
      KZero.freeClass R + KZero.of (asRight (R := R) (L * T : Pic R)) := by
  obtain ⟨e⟩ := line_prod (R := R) L T
  have f : (L * T : Pic R) ≃ₗ[R] L ⊗[R] T :=
    (Pic.mk_eq_iff.mp (Pic.mul_eq_tensor L T).symm).some.symm
  rw [← of_prod (R := R), of_congr (R := R) _ _ e, of_prod (R := R), of_self,
    of_congr (R := R) _ _ f.symm]

private def inverseHom : ℤ × Additive (Pic R) →+ KZero R where
  toFun := inverseFun
  map_zero' := by
    let e : (1 : Pic R) ≃ₗ[R] R := (Module.Invertible.free_iff_linearEquiv.mp inferInstance).some
    change (0 : ℤ) • KZero.freeClass R + KZero.of (asRight (R := R) (1 : Pic R)) -
      KZero.freeClass R = 0
    rw [of_congr (R := R) _ _ e, of_self, zero_zsmul, zero_add, sub_self]
  map_add' := by
    rintro ⟨a, L⟩ ⟨b, T⟩
    let l : Pic R := L.toMul
    let t : Pic R := T.toMul
    change (a + b) • KZero.freeClass R + KZero.of (asRight (R := R) (l * t : Pic R)) -
       KZero.freeClass R =
      (a • KZero.freeClass R + KZero.of (asRight (R := R) l) - KZero.freeClass R) +
      (b • KZero.freeClass R + KZero.of (asRight (R := R) t) - KZero.freeClass R)
    rw [add_zsmul]
    have h := of_pic_mul l t
    rw [show KZero.of (asRight (R := R) (l * t : Pic R)) =
      KZero.of (asRight (R := R) l) + KZero.of (asRight (R := R) t) - KZero.freeClass R by rw [h]; abel]
    abel

private theorem inverse_rankDetPair (M : Type v)
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M] :
    inverseHom (rankDetPair (R := R) M) = KZero.of (asRight (R := R) M) := by
  by_cases h : rk M = 0
  · letI := (SteinitzDecomposition.rank_zero R F M h).1
    rw [rankDetPair_subsingleton (R := R), map_zero, of_subsingleton (R := R)]
  letI := determinant_invertible (R := R) M
  obtain ⟨e⟩ := SteinitzDecomposition.decomposition R F M (Nat.pos_of_ne_zero h)
  change (↑(rk M) : ℤ) • KZero.freeClass R +
    KZero.of (asRight (R := R) (Pic.mk R (det M))) - KZero.freeClass R =
    KZero.of (asRight (R := R) M)
  rw [of_congr (R := R) _ _ (Pic.mk.linearEquiv R (det M)),
    of_congr (R := R) _ _ e, of_prod (R := R), of_free (R := R)]
  have hr : rk M = (rk M - 1) + 1 := by omega
  have hz : (↑(rk M) : ℤ) • KZero.freeClass R =
      (rk M - 1) • KZero.freeClass R + KZero.freeClass R := by
    simpa only [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul, natCast_zsmul] using
      congrArg (fun n : ℕ => (n : ℤ) • KZero.freeClass R) hr
  rw [hz]
  abel

private theorem inverse_rankDetHom_of (P : FiniteProjective.{u,v} R) :
    inverseHom (rankDetHom (R := R) (KZero.of P)) = KZero.of P := by
  letI := leftModule P
  letI := left_finite P
  letI := left_projective P
  rw [rankDetHom_of]
  exact (inverse_rankDetPair (R := R) P.obj).trans (right_left P)

private theorem inverse_rankDetHom : Function.LeftInverse (inverseHom (R := R)) rankDetHom := by
  intro x
  obtain ⟨a, b, rfl⟩ := MonoidCompletion.exists_mk x
  obtain ⟨P, rfl⟩ := ProjectiveClass.of_surjective a
  obtain ⟨Q, rfl⟩ := ProjectiveClass.of_surjective b
  rw [MonoidCompletion.mk_eq_sub]
  change inverseHom (rankDetHom (R := R) (KZero.of P - KZero.of Q)) = _
  rw [map_sub, map_sub, inverse_rankDetHom_of, inverse_rankDetHom_of]
  rfl

private theorem rankDetHom_inverse : Function.RightInverse (inverseHom (R := R)) rankDetHom := by
  rintro ⟨a, L⟩
  change rankDetHom (R := R) (a • KZero.freeClass R +
    KZero.of (asRight (R := R) L.toMul) - KZero.freeClass R) = (a, L)
  have hfree : rankDetHom (R := R) (KZero.freeClass R) = (1, 0) := by
    rw [← of_self, rankDetHom_right (R := R), rankDetPair_line (R := R), Pic.mk_self]
    rfl
  rw [map_sub, map_add, map_zsmul, hfree, rankDetHom_right (R := R),
    rankDetPair_line (R := R), Pic.mk_eq_self]
  exact Prod.ext (by simp) (by simp)

/-- The additive rank and determinant isomorphism for a Dedekind domain. -/
def rankDetEquiv : KZero R ≃+ ℤ × Additive (Pic R) :=
  { rankDetHom (R := R) with
    invFun := inverseHom
    left_inv := inverse_rankDetHom
    right_inv := rankDetHom_inverse }

/-- Rank and top exterior power give the coordinates, with the inverse given by the free and line classes. -/
theorem rank_determinant : KTheoryFoundations.Specs.DedekindKZero.RankDeterminant.{u,v} := by
  intro A _ _
  refine ⟨rankDetEquiv, ?_, fun _ _ => rfl⟩
  intro P
  letI := leftModule P
  letI := left_finite P
  letI := left_projective P
  exact ⟨determinant_invertible (R := A) P.obj, rankDetHom_of P⟩

/-- Fractional ideals modulo nonzero principal fractional ideals give the Picard group. -/
theorem ideal_class_comparison :
    KTheoryFoundations.Specs.DedekindKZero.IdealClassComparison.{u} := by
  intro A _ _
  refine ⟨ClassGroup.equivPic A, fun I => ⟨fractionalModule_invertible I, ?_⟩⟩
  change Submodule.unitsToPic A (FractionRing A)
    (FractionalIdeal.unitsMulEquivSubmodule I) = _
  rfl

end KTheoryFoundations.DedekindKZero
