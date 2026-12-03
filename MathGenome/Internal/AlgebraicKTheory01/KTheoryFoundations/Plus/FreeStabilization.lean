import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.FreeStabilization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.SmallModuleModels
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizationCategory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveSummands
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveBaseChange
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.MonoidCompletion
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.StableGeneralLinear
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuillenA
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizationHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.FilteredRealizationHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.GradedLocalization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.PointedRealizationComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.ScalarColumnComparison
import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.Topology.Homotopy.TopCat.ToSSet
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Subfunctor.Image
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.OrdinaryHomologyAxioms

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Convexity
open scoped Matrix ZeroObject Simplicial Topology

universe u

namespace KTheoryFoundations.FreeStabilization

open FreeStabilizationSpec StabilizationHomologySpec
open Specs.C02SmallModels

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable (R : Type u) [Ring R] [HasFiniteBiproducts (Projectives R)]

private def underlyingBiprod (P Q : Projectives R) :
    (underlying R).obj (P ⊞ Q) ≅
      ModuleCat.of Rᵐᵒᵖ ((underlying R).obj P × (underlying R).obj Q) := by
  let F := underlying R
  let : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBiproducts F
  exact F.mapBiprod P Q ≪≫ ModuleCat.biprodIsoProd _ _

private theorem underlyingBiprod_apply (P Q : Projectives R)
    (x : (underlying R).obj (P ⊞ Q)) :
    (underlyingBiprod R P Q).hom x =
      ((underlying R).map biprod.fst x, (underlying R).map biprod.snd x) := by
  have fst_eq : (underlyingBiprod R P Q).hom ≫
      ModuleCat.ofHom (LinearMap.fst Rᵐᵒᵖ _ _) = (underlying R).map biprod.fst := by
    rw [← ModuleCat.biprodIsoProd_inv_comp_fst]
    simp only [underlyingBiprod, Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc,
      Functor.mapBiprod_hom, biprod.lift_fst]
  have snd_eq : (underlyingBiprod R P Q).hom ≫
      ModuleCat.ofHom (LinearMap.snd Rᵐᵒᵖ _ _) = (underlying R).map biprod.snd := by
    rw [← ModuleCat.biprodIsoProd_inv_comp_snd]
    simp only [underlyingBiprod, Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc,
      Functor.mapBiprod_hom, biprod.lift_snd]
  exact Prod.ext (congrArg (fun f => f x) fst_eq) (congrArg (fun f => f x) snd_eq)

omit [HasFiniteBiproducts (Projectives R)] in
theorem freeObject_zero_isZero : IsZero (freeObject R 0) := by
  apply IsZero.of_full_of_faithful_of_isZero (underlying R)
  let : Subsingleton ((underlying R).obj (freeObject R 0)) :=
    (coordinates R 0).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

private def blockIndex {n m : ℕ} (h : n ≤ m) : Fin n ⊕ Fin (m - n) ≃ Fin m :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))

private def mergeColumns {n m : ℕ} (h : n ≤ m) :
    ((Fin (m - n) → R) × (Fin n → R)) ≃ₗ[Rᵐᵒᵖ] (Fin m → R) :=
  { toFun := fun x i => Sum.elim x.2 x.1 ((blockIndex h).symm i)
    invFun := fun y => (fun i => y (blockIndex h (.inr i)), fun i => y (blockIndex h (.inl i)))
    left_inv := by intro x; simp
    right_inv := by
      intro y
      funext i
      obtain ⟨j, rfl⟩ := (blockIndex h).surjective i
      simp only [Equiv.symm_apply_apply]
      cases j <;> rfl
    map_add' := by
      intro x y
      funext i
      simp only [Pi.add_apply]
      cases (blockIndex h).symm i <;> rfl
    map_smul' := by
      intro c x
      funext i
      simp only [RingHom.id_apply, Pi.smul_apply]
      cases (blockIndex h).symm i <;> rfl }

omit [HasFiniteBiproducts (Projectives R)] in
private theorem mergeColumns_at_index {n m : ℕ} (h : n ≤ m)
    (x : (Fin (m - n) → R) × (Fin n → R)) (i : Fin n ⊕ Fin (m - n)) :
    mergeColumns R h x (blockIndex h i) = Sum.elim x.2 x.1 i := by
  change Sum.elim x.2 x.1 ((blockIndex h).symm (blockIndex h i)) = _
  simp

omit [HasFiniteBiproducts (Projectives R)] in
private theorem mergeColumns_apply {n m : ℕ} (h : n ≤ m)
    (x : (Fin (m - n) → R) × (Fin n → R)) (i : Fin m) :
    mergeColumns R h x i =
      if hi : i.val < n then x.2 ⟨i.val, hi⟩ else x.1 ⟨i.val - n, by omega⟩ := by
  obtain ⟨i, rfl⟩ := (blockIndex h).surjective i
  rw [mergeColumns_at_index]
  rcases i with i | i
  · change x.2 i = if hi : i.val < n then x.2 ⟨i.val, hi⟩ else x.1 _
    simp [i.isLt]
  · change x.1 i = if hi : n + i.val < n then x.2 ⟨n + i.val, hi⟩ else x.1 _
    rw [dite_eq_right (by omega)]
    apply congrArg x.1
    apply Fin.ext
    change i.val = n + i.val - n
    omega

/-- The comparison between biproducts and concatenation of finite free columns. -/
def freeBlockSum {n m : ℕ} (h : n ≤ m) :
    freeObject R (m - n) ⊞ freeObject R n ≅ freeObject R m :=
  (underlying R).preimageIso (underlyingBiprod R _ _ ≪≫
    (((coordinates R (m - n)).prodCongr (coordinates R n)).trans
      ((mergeColumns R h).trans (coordinates R m).symm)).toModuleIso)

theorem freeBlockSum_spec {n m : ℕ} (h : n ≤ m) :
    IsBlockSum R h (freeBlockSum R h) := by
  intro x i
  simp only [freeBlockSum, Functor.preimageIso, Functor.map_preimage, Iso.trans_hom,
    ModuleCat.comp_apply, LinearEquiv.toModuleIso_hom]
  change coordinates R m ((coordinates R m).symm
    (mergeColumns R h (((coordinates R (m - n)).prodCongr (coordinates R n))
      ((underlyingBiprod R _ _).hom x)))) i = _
  rw [LinearEquiv.apply_symm_apply, underlyingBiprod_apply]
  exact mergeColumns_apply R h _ i

omit [HasFiniteBiproducts (Projectives R)] in
theorem freeAutomorphism_coordinates {n : ℕ} (g : FiniteGL R n)
    (x : (underlying R).obj (freeObject R n)) :
    coordinates R n ((underlying R).map (freeAutomorphism R g).hom x) =
      g.val *ᵥ coordinates R n x := by
  simp only [freeAutomorphism, Functor.preimageIso, Functor.map_preimage,
    LinearEquiv.toModuleIso_hom]
  change coordinates R n ((coordinates R n).symm
    (FiniteGL.columnEquiv R n g (coordinates R n x))) = _
  rw [LinearEquiv.apply_symm_apply, FiniteGL.columnEquiv_apply]

omit [HasFiniteBiproducts (Projectives R)] in
private theorem block_mulVec_merge {n m : ℕ} (h : n ≤ m) (g : FiniteGL R n)
    (x : (Fin (m - n) → R) × (Fin n → R)) :
    (blockGL h g).val *ᵥ mergeColumns R h x =
      mergeColumns R h (x.1, g.val *ᵥ x.2) := by
  change ((Matrix.fromBlocks g.val 0 0 (1 : Matrix (Fin (m - n)) (Fin (m - n)) R)).submatrix
    (blockIndex h).symm (blockIndex h).symm) *ᵥ mergeColumns R h x = _
  rw [Matrix.submatrix_mulVec_equiv]
  have hx : mergeColumns R h x ∘ blockIndex h = Sum.elim x.2 x.1 :=
    funext (mergeColumns_at_index R h x)
  rw [Equiv.symm_symm, hx, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec,
    add_zero, zero_add, Matrix.one_mulVec]
  rfl

theorem freeBlockSum_equivariant {n m : ℕ} (h : n ≤ m) (g : FiniteGL R n) :
    biprod.map (𝟙 (freeObject R (m - n))) (freeAutomorphism R g).hom ≫
      (freeBlockSum R h).hom =
    (freeBlockSum R h).hom ≫ (freeAutomorphism R (blockGL h g)).hom := by
  apply (underlying R).map_injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (coordinates R m).injective
  change coordinates R m ((underlying R).map (_ ≫ _) x) = coordinates R m ((underlying R).map (_ ≫ _) x)
  rw [(underlying R).map_comp, (underlying R).map_comp]
  simp only [ModuleCat.comp_apply]
  have hfst :
      (underlying R).map biprod.fst ((underlying R).map (biprod.map (𝟙 (freeObject R (m - n)))
        (freeAutomorphism R g).hom) x) = (underlying R).map biprod.fst x := by
    rw [← ModuleCat.comp_apply, ← (underlying R).map_comp, biprod.map_fst, Category.comp_id]
  have hsnd :
      (underlying R).map biprod.snd ((underlying R).map (biprod.map (𝟙 (freeObject R (m - n)))
        (freeAutomorphism R g).hom) x) =
        (underlying R).map (freeAutomorphism R g).hom ((underlying R).map biprod.snd x) := by
    rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← (underlying R).map_comp, ← (underlying R).map_comp,
      biprod.map_snd]
  have form (z : (underlying R).obj (freeObject R (m - n) ⊞ freeObject R n)) :
      coordinates R m ((underlying R).map (freeBlockSum R h).hom z) =
        mergeColumns R h (coordinates R (m - n) ((underlying R).map biprod.fst z),
          coordinates R n ((underlying R).map biprod.snd z)) :=
    funext fun i => (freeBlockSum_spec R h z i).trans
      (mergeColumns_apply R h
        (coordinates R (m - n) ((underlying R).map biprod.fst z),
          coordinates R n ((underlying R).map biprod.snd z)) i).symm
  rw [freeAutomorphism_coordinates, form, hfst, hsnd, freeAutomorphism_coordinates, form,
    block_mulVec_merge]

omit [HasFiniteBiproducts (Projectives R)] in
private theorem coordinates_eqToHom {n m : ℕ} (h : n = m)
    (x : (underlying R).obj (freeObject R n)) (i : Fin m) :
    coordinates R m ((underlying R).map (eqToHom (congrArg (freeObject R) h)) x) i =
      coordinates R n x (Fin.cast h.symm i) := by
  subst m
  simp

private def freeComplementSum {n m p : ℕ} (h : n ≤ m) (k : m ≤ p) :
    freeObject R (p - m) ⊞ freeObject R (m - n) ≅ freeObject R (p - n) :=
  let e : p - m = p - n - (m - n) := by omega
  biprod.mapIso (eqToIso (congrArg (freeObject R) e)) (Iso.refl _) ≪≫
    freeBlockSum R (show m - n ≤ p - n by omega)

private theorem underlying_map_fst {A B C D : Projectives R} (f : A ⟶ C) (g : B ⟶ D)
    (x : (underlying R).obj (A ⊞ B)) :
    (underlying R).map biprod.fst ((underlying R).map (biprod.map f g) x) =
      (underlying R).map f ((underlying R).map biprod.fst x) := by
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    biprod.map_fst]

private theorem underlying_map_snd {A B C D : Projectives R} (f : A ⟶ C) (g : B ⟶ D)
    (x : (underlying R).obj (A ⊞ B)) :
    (underlying R).map biprod.snd ((underlying R).map (biprod.map f g) x) =
      (underlying R).map g ((underlying R).map biprod.snd x) := by
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    biprod.map_snd]

set_option backward.isDefEq.respectTransparency false in
private theorem freeComplementSum_apply {n m p : ℕ} (h : n ≤ m) (k : m ≤ p)
    (x : (underlying R).obj (freeObject R (p - m) ⊞ freeObject R (m - n)))
    (i : Fin (p - n)) :
    coordinates R (p - n) ((underlying R).map (freeComplementSum R h k).hom x) i =
      if hi : i.val < m - n then
        coordinates R (m - n) ((underlying R).map biprod.snd x) ⟨i.val, hi⟩
      else
        coordinates R (p - m) ((underlying R).map biprod.fst x) ⟨i.val - (m - n), by omega⟩ := by
  let e : p - m = p - n - (m - n) := by omega
  change coordinates R (p - n) ((underlying R).map
    (biprod.map (eqToHom (congrArg (freeObject R) e)) (𝟙 _) ≫
    (freeBlockSum R (show m - n ≤ p - n by omega)).hom) x) i = _
  rw [(underlying R).map_comp, ModuleCat.comp_apply, freeBlockSum_spec]
  split
  · rw [underlying_map_snd, (underlying R).map_id]
    rfl
  · rw [underlying_map_fst, coordinates_eqToHom R e]
    rfl

set_option backward.isDefEq.respectTransparency false in
private theorem freeBlockSum_assoc {n m p : ℕ} (h : n ≤ m) (k : m ≤ p) :
    (biprod.associator (freeObject R (p - m)) (freeObject R (m - n)) (freeObject R n)).hom ≫
        biprod.map (𝟙 _) (freeBlockSum R h).hom ≫ (freeBlockSum R k).hom =
      biprod.map (freeComplementSum R h k).hom (𝟙 _) ≫ (freeBlockSum R (h.trans k)).hom := by
  apply (underlying R).map_injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (coordinates R p).injective
  apply funext
  intro i
  change coordinates R p ((underlying R).map (_ ≫ _ ≫ _) x) i =
    coordinates R p ((underlying R).map (_ ≫ _) x) i
  simp only [Functor.map_comp, ModuleCat.comp_apply]
  rw [freeBlockSum_spec R k, freeBlockSum_spec R (h.trans k)]
  have hn (hi : i.val < n) : i.val < m := hi.trans_le h
  by_cases hi : i.val < n
  · rw [dite_eq_left hi, dite_eq_left (hn hi), underlying_map_snd, underlying_map_snd]
    rw [freeBlockSum_spec R h, dite_eq_left hi, (underlying R).map_id]
    simp only [← ModuleCat.comp_apply, ← Functor.map_comp]
    simp [biprod.associator_hom]
  · rw [dite_eq_right hi, underlying_map_fst R (freeComplementSum R h k).hom (𝟙 _) x,
      freeComplementSum_apply]
    by_cases hj : i.val < m
    · have hij : i.val - n < m - n := by omega
      rw [dite_eq_left hj, dite_eq_left hij, underlying_map_snd,
        freeBlockSum_spec R h, dite_eq_right hi]
      simp only [← ModuleCat.comp_apply, ← Functor.map_comp]
      simp [biprod.associator_hom]
    · have hij : ¬i.val - n < m - n := by omega
      rw [dite_eq_right hj, dite_eq_right hij, underlying_map_fst, (underlying R).map_id]
      change coordinates R (p - m) ((underlying R).map biprod.fst
        ((underlying R).map (biprod.associator _ _ _).hom x)) _ =
          coordinates R (p - m) ((underlying R).map biprod.fst
            ((underlying R).map biprod.fst x)) _
      have he : (biprod.associator (freeObject R (p - m)) (freeObject R (m - n))
          (freeObject R n)).hom ≫ biprod.fst = biprod.fst ≫ biprod.fst := by
        simp [biprod.associator_hom]
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp, he]
      apply congrArg (coordinates R (p - m) _)
      apply Fin.ext
      change i.val - m = i.val - n - (m - n)
      omega

theorem exists_free_complement (P : Projectives R) :
    ∃ (Q : Projectives R) (n : ℕ), Nonempty (P ⊞ Q ≅ freeObject R n) := by
  let M := (underlying R).obj P
  let : Module.Finite Rᵐᵒᵖ M := quotientModule_finite R P.obj
  have hp : Module.Projective Rᵐᵒᵖ M := P.property
  obtain ⟨n, N, ⟨e⟩⟩ := (projective_iff_exists_finiteProjective_summand R M).mp hp
  let F := projectiveComparison.{u, 0} R
  let Q := F.objPreimage N
  let i : (underlying R).obj Q ≃ₗ[Rᵐᵒᵖ] N.obj :=
    ULift.moduleEquiv.symm.trans
      (((Specs.inclusion R).mapIso (F.objObjPreimageIso N)).toLinearEquiv)
  refine ⟨Q, n, ⟨(underlying R).preimageIso (underlyingBiprod R P Q ≪≫ ?_)⟩⟩
  exact (((LinearEquiv.refl _ M).prodCongr i).trans
    (e.trans (coordinates R n).symm)).toModuleIso

/-- A completion equality with a free class admits a finite free stabilizing witness. -/
theorem freeStability : FreeStabilizationSpec.freeStability.{u} := by
  intro R _ _
  refine ⟨exists_free_complement R, fun P n => ?_⟩
  rw [MonoidCompletion.of_eq_of_iff]
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨T, rfl⟩ : ∃ T : Projectives R, isoClass T = t := Quotient.exists_rep t
    obtain ⟨Q, k, ⟨e⟩⟩ := exists_free_complement R T
    refine ⟨k, isoClass_eq.mp ?_⟩
    have he := isoClass_eq.mpr ⟨e⟩
    simp only [isoClass_add] at he ⊢
    rw [← he, ← add_assoc, ← add_assoc, ht]
  · rintro ⟨k, ⟨e⟩⟩
    exact ⟨isoClass (freeObject R k), isoClass_eq.mpr ⟨e⟩⟩

/-- A finite family of projectives of the same completed free class can be moved
to one free stage by adding the same finite free module to every member. -/
theorem exists_common_free_stage {I : Type*} [Finite I]
    (h : FreeStabilizationSpec.freeStability.{u}) (P : I → Projectives R) (n : ℕ)
    (hp : ∀ i, MonoidCompletion.of (isoClass (P i)) =
      MonoidCompletion.of (isoClass (freeObject R n))) :
    ∃ k : ℕ, ∀ i, Nonempty (freeObject R k ⊞ P i ≅ freeObject R (n + k)) := by
  classical
  let := Fintype.ofFinite I
  have hs (i : I) := ((h R).2 (P i) n).mp (hp i)
  let a (i : I) := (hs i).choose
  let k := Finset.univ.sup a
  refine ⟨k, fun i => ?_⟩
  have ha : a i ≤ k := Finset.le_sup (Finset.mem_univ i)
  obtain ⟨e⟩ := (hs i).choose_spec
  let c := freeObject R (k - a i)
  let d := freeObject R (a i)
  let F := freeObject R n
  let G := freeObject R k
  let j : d ⊞ P i ≅ d ⊞ F :=
    biprod.braiding d _ ≪≫ e ≪≫ biprod.braiding F d
  let t : G ⊞ P i ≅ G ⊞ F :=
    biprod.mapIso (freeBlockSum R ha).symm (Iso.refl _) ≪≫
      biprod.associator c d (P i) ≪≫ biprod.mapIso (Iso.refl c) j ≪≫
      (biprod.associator c d F).symm ≪≫ biprod.mapIso (freeBlockSum R ha) (Iso.refl _)
  let hn : n ≤ n + k := Nat.le_add_right n k
  let hk : k = (n + k) - n := Nat.add_sub_cancel_left n k |>.symm
  exact ⟨t ≪≫ biprod.mapIso (eqToIso (congrArg (freeObject R) hk)) (Iso.refl F) ≪≫
    freeBlockSum R hn⟩

open Specs.C07

theorem isoClass_free_rank (n : ℕ) :
    isoClass (freeObject R n) = n • isoClass (freeObject R 1) := by
  induction n with
  | zero =>
    rw [zero_nsmul, ← isoClass_zero]
    exact isoClass_eq.mpr ⟨(freeObject_zero_isZero R).iso (isZero_zero _)⟩
  | succ n ih =>
    let e : 1 = (n + 1) - n := (Nat.add_sub_cancel_left n 1).symm
    let b : freeObject R 1 ⊞ freeObject R n ≅ freeObject R (n + 1) :=
      biprod.mapIso (eqToIso (congrArg (freeObject R) e)) (Iso.refl _) ≪≫
        freeBlockSum R (Nat.le_succ n)
    rw [← isoClass_eq.mpr ⟨b⟩, isoClass_add, ih, succ_nsmul, add_comm]

section ProjectiveClasses

private abbrev projectiveClassRepresentative (P : Projectives R) : Specs.ProjectiveClass R :=
  Specs.ProjectiveClass.of ((projectiveComparison.{u,0} R).obj P)

omit [HasFiniteBiproducts (Projectives R)] in
private theorem projectiveClassRepresentative_iso {P Q : Projectives R} (e : P ≅ Q) :
    projectiveClassRepresentative R P = projectiveClassRepresentative R Q :=
  (Specs.ProjectiveClass.of_eq_iff _ _).mpr
    ⟨((Specs.inclusion R).mapIso ((projectiveComparison.{u,0} R).mapIso e)).toLinearEquiv⟩

private def projectiveClassesEquiv : IsoClasses (Projectives R) ≃+ Specs.ProjectiveClass R := by
  let F := projectiveComparison.{u,0} R
  let unlift (P : Projectives R) : (F.obj P).obj ≃ₗ[Rᵐᵒᵖ] (underlying R).obj P :=
    ULift.moduleEquiv
  let p : IsoClasses (Projectives R) →+ Specs.ProjectiveClass R :=
    { toFun := Quotient.lift (projectiveClassRepresentative R)
        (fun _ _ ⟨e⟩ => projectiveClassRepresentative_iso R e)
      map_zero' := by
        change projectiveClassRepresentative R (0 : Projectives R) = 0
        rw [← Specs.ProjectiveClass.of_zero.{u,u} R]
        let : Subsingleton ((underlying R).obj (0 : Projectives R)) :=
          ModuleCat.subsingleton_of_isZero ((underlying R).map_isZero (isZero_zero _))
        let : Subsingleton (F.obj (0 : Projectives R)).obj :=
          (unlift 0).injective.subsingleton
        exact (Specs.ProjectiveClass.of_eq_iff _ _).mpr ⟨LinearEquiv.ofSubsingleton _ _⟩
      map_add' := fun p q => Quotient.inductionOn₂ p q (fun P Q => by
        change Specs.ProjectiveClass.of (F.obj (P ⊞ Q)) =
          Specs.ProjectiveClass.of (F.obj P) + Specs.ProjectiveClass.of (F.obj Q)
        rw [← Specs.ProjectiveClass.of_directSum]
        exact (Specs.ProjectiveClass.of_eq_iff _ _).mpr
          ⟨(unlift (P ⊞ Q)).trans ((underlyingBiprod R P Q).toLinearEquiv.trans
            ((unlift P).symm.prodCongr (unlift Q).symm))⟩) }
  refine AddEquiv.ofBijective p ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b (fun P Q h => ?_)
    obtain ⟨e⟩ := (Specs.ProjectiveClass.of_eq_iff (F.obj P) (F.obj Q)).mp h
    exact isoClass_eq.mpr ⟨F.preimageIso (ObjectProperty.isoMk (Specs.IsFiniteProjective R)
      e.toModuleIso)⟩
  · intro a
    obtain ⟨P, rfl⟩ := Specs.ProjectiveClass.of_surjective a
    let Q := F.objPreimage P
    exact ⟨isoClass Q, (Specs.ProjectiveClass.of_eq_iff _ _).mpr
      ⟨((Specs.inclusion R).mapIso (F.objObjPreimageIso P)).toLinearEquiv⟩⟩

/-- The group completion of the small projective classes is the given
Grothendieck group of finite projective right modules. -/
def completionKZeroEquiv : Completion (Projectives R) ≃+ Specs.KZero R := by
  let e := projectiveClassesEquiv R
  let f := MonoidCompletion.lift (MonoidCompletion.of.comp e.toAddMonoidHom)
  let g := MonoidCompletion.lift (MonoidCompletion.of.comp e.symm.toAddMonoidHom)
  have hf (a : IsoClasses (Projectives R)) :
      f (MonoidCompletion.of a) = MonoidCompletion.of (e a) :=
    DFunLike.congr_fun (MonoidCompletion.lift_comp_of _) a
  have hg (a : Specs.ProjectiveClass R) :
      g (MonoidCompletion.of a) = MonoidCompletion.of (e.symm a) :=
    DFunLike.congr_fun (MonoidCompletion.lift_comp_of _) a
  refine { toFun := f, invFun := g, map_add' := f.map_add, left_inv := ?_, right_inv := ?_ }
  · intro x
    obtain ⟨a, b, rfl⟩ := MonoidCompletion.exists_mk x
    change g (f (MonoidCompletion.mk a b)) = _
    rw [MonoidCompletion.mk_eq_sub]
    simp only [map_sub, hf, hg, e.symm_apply_apply]
  · intro x
    obtain ⟨a, b, rfl⟩ := MonoidCompletion.exists_mk x
    change f (g (MonoidCompletion.mk a b)) = _
    rw [MonoidCompletion.mk_eq_sub]
    simp only [map_sub, hg, hf, e.apply_symm_apply]

theorem completionKZeroEquiv_projective (P : Projectives R) :
    completionKZeroEquiv R (MonoidCompletion.of (isoClass P)) =
      Specs.KZero.of ((projectiveComparison.{u,0} R).obj P) :=
  DFunLike.congr_fun (MonoidCompletion.lift_comp_of _) (isoClass P)

theorem completionKZeroEquiv_free (n : ℕ) :
    completionKZeroEquiv R (MonoidCompletion.of (isoClass (freeObject R n))) =
      n • Specs.KZero.freeClass R := by
  have h : completionKZeroEquiv R (MonoidCompletion.of (isoClass (freeObject R 1))) =
      Specs.KZero.freeClass R := by
    rw [completionKZeroEquiv_projective]
    exact congrArg Specs.KZero.ofClass
      ((Specs.ProjectiveClass.of_eq_iff _ _).mpr
        ⟨ULift.moduleEquiv.trans (coordinates R 1)⟩)
  rw [isoClass_free_rank R n, map_nsmul, map_nsmul, h]

end ProjectiveClasses

private abbrev classElement (P : Projectives R) : ClassRing (Projectives R) :=
  MonoidAlgebra.of ℤ (ClassMonoid (Projectives R)) (Multiplicative.ofAdd (isoClass P))

private theorem classElement_covers (r : classDenominators (Projectives R)) :
    ∃ (s : ClassRing (Projectives R)) (n : ℕ), s * r.val = classElement R (freeObject R n) := by
  rcases r with ⟨r, a, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Projectives R, isoClass P = Multiplicative.toAdd a :=
    Quotient.exists_rep (Multiplicative.toAdd a)
  obtain ⟨Q, n, ⟨e⟩⟩ := exists_free_complement R P
  refine ⟨classElement R Q, n, ?_⟩
  change classElement R Q * MonoidAlgebra.of ℤ _ a = _
  rw [← show Multiplicative.ofAdd (isoClass P) = a from congrArg Multiplicative.ofAdd hP]
  unfold classElement
  rw [← map_mul]
  apply congrArg (MonoidAlgebra.of ℤ _)
  apply congrArg (Multiplicative.ofAdd)
  exact (add_comm _ _).trans (isoClass_eq.mpr ⟨e⟩)

private theorem classElement_smul (H : ModuleCat.{u} ℤ)
    (ρ : ClassMonoid (Projectives R) →* Module.End ℤ H) (P : Projectives R) (x : H) :
    letI := representationModule H ρ
    classElement R P • x = ρ (Multiplicative.ofAdd (isoClass P)) x := by
  change (MonoidAlgebra.lift ℤ (Module.End ℤ H) (ClassMonoid (Projectives R)) ρ)
    (classElement R P) x = _
  rw [MonoidAlgebra.lift_of]

/-- One can always clear a denominator using a finite free class. Equalities
in the image of the core are likewise detected by finite free translations. -/
theorem localization_at_free_classes (h : homologyLocalization.{u})
    (A : ModuleCat.{u} ℤ) (q : ℕ) :
    let H := classifyingHomology A q
    (∀ y : FractionHomology (E := Projectives R) A q,
      ∃ (n : ℕ) (x : CoreHomology (E := Projectives R) A q),
        H.map (secondTranslation (freeObject R n)).toCatHom y =
          H.map (inclusion (E := Projectives R)).toCatHom x) ∧
    ∀ x y : CoreHomology (E := Projectives R) A q,
      H.map (inclusion (E := Projectives R)).toCatHom x =
          H.map (inclusion (E := Projectives R)).toCatHom y ↔
        ∃ n : ℕ, H.map (addCore (freeObject R n)).toCatHom x =
          H.map (addCore (freeObject R n)).toCatHom y := by
  let H := classifyingHomology A q
  obtain ⟨ρ, σ, hρ, hσ, F, hF, hloc⟩ := h (E := Projectives R) A q
  let := representationModule _ ρ
  let := representationModule _ σ
  let := hloc
  have core_action (P : Projectives R) (x : CoreHomology (E := Projectives R) A q) :
      classElement R P • x = H.map (addCore P).toCatHom x := by
    rw [classElement_smul, hρ]
  have fraction_action (P : Projectives R) (x : FractionHomology (E := Projectives R) A q) :
      classElement R P • x = H.map (secondTranslation P).toCatHom x := by
    rw [classElement_smul, hσ]
  constructor
  · intro y
    obtain ⟨⟨x, r⟩, hr⟩ := IsLocalizedModule.surj (classDenominators (Projectives R)) F y
    obtain ⟨s, n, hs⟩ := classElement_covers R r
    refine ⟨n, s • x, ?_⟩
    rw [← fraction_action, ← hs, mul_smul, ← hF, map_smul]
    exact congrArg (s • ·) hr
  · intro x y
    rw [← hF, ← hF, IsLocalizedModule.eq_iff_exists (classDenominators (Projectives R)) F]
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨s, n, hs⟩ := classElement_covers R r
      refine ⟨n, ?_⟩
      rw [← core_action, ← core_action, ← hs, mul_smul, mul_smul]
      exact congrArg (s • ·) hr
    · rintro ⟨n, hn⟩
      refine ⟨⟨classElement R (freeObject R n), ⟨_, rfl⟩⟩, ?_⟩
      change classElement R (freeObject R n) • x = classElement R (freeObject R n) • y
      simpa only [core_action] using hn

section FreeStages

open GroupClassifyingSpec

omit [HasFiniteBiproducts (Projectives R)] in
private theorem freeAutomorphism_one (n : ℕ) :
    freeAutomorphism R (1 : FiniteGL R n) = Iso.refl _ := by
  apply Iso.ext
  apply (underlying R).map_injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (coordinates R n).injective
  change coordinates R n ((underlying R).map (freeAutomorphism R _).hom x) =
    coordinates R n ((underlying R).map (𝟙 _) x)
  rw [freeAutomorphism_coordinates, (underlying R).map_id, Units.val_one, Matrix.one_mulVec]
  rfl

omit [HasFiniteBiproducts (Projectives R)] in
private theorem freeAutomorphism_mul {n : ℕ} (g h : FiniteGL R n) :
    freeAutomorphism R (h * g) = freeAutomorphism R g ≪≫ freeAutomorphism R h := by
  apply Iso.ext
  apply (underlying R).map_injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (coordinates R n).injective
  change coordinates R n ((underlying R).map (freeAutomorphism R (h * g)).hom x) =
    coordinates R n ((underlying R).map (_ ≫ _) x)
  rw [(underlying R).map_comp, ModuleCat.comp_apply, freeAutomorphism_coordinates,
    freeAutomorphism_coordinates, freeAutomorphism_coordinates, Units.val_mul, Matrix.mulVec_mulVec]

private abbrev freePair (n : ℕ) : ProjectiveFractions R :=
  Specs.C07.pair (freeObject R n) (freeObject R n)

private def pairAutomorphism {n : ℕ} (g : FiniteGL R n)
    (b : Bool) : (freePair R n).obj b ≅ (freePair R n).obj b :=
  match b with
  | false => Iso.refl _
  | true => freeAutomorphism R g

/-- The finite-rank functor on the classifying category sends a matrix (g)
to the pair of automorphisms ((1,g)). -/
def freeStage (n : ℕ) : GroupCategory (FiniteGL R n) ⥤ ProjectiveFractions R where
  obj _ := freePair R n
  map g := Slots.isoArrow (pairAutomorphism R g)
  map_id _ := by
    change Slots.isoArrow (pairAutomorphism R (1 : FiniteGL R n)) = 𝟙 _
    rw [show pairAutomorphism R (1 : FiniteGL R n) = fun i => Iso.refl ((freePair R n).obj i) by
      funext i; cases i; rfl; exact freeAutomorphism_one R n]
    exact Slots.isoArrow_id
  map_comp f g := by
    let a : FiniteGL R n := f
    let b : FiniteGL R n := g
    change Slots.isoArrow (pairAutomorphism R (b * a)) =
      Slots.isoArrow (pairAutomorphism R a) ≫ Slots.isoArrow (pairAutomorphism R b)
    rw [Slots.isoArrow_comp]
    congr 1
    funext i
    cases i
    · exact (Iso.refl_trans _).symm
    · exact freeAutomorphism_mul R a b

private abbrev stageAdditionRep {n m : ℕ} (h : n ≤ m) :
    Slots.Rep (freePair R n) (freePair R m) :=
  ⟨freeObject R (m - n), fun b =>
    match b with
    | false => freeBlockSum R h
    | true => freeBlockSum R h⟩

/-- Common addition of the complementary free block implements the
compatibility of the finite-stage functors. -/
def freeStageTransition {n m : ℕ} (h : n ≤ m) :
    freeStage R n ⟶ groupFunctor (blockGL h) ⋙ freeStage R m where
  app _ := Slots.arrow (stageAdditionRep R h)
  naturality _ _ f := by
    let g : FiniteGL R n := f
    change Slots.isoArrow (pairAutomorphism R g) ≫ Slots.arrow (stageAdditionRep R h) =
      Slots.arrow (stageAdditionRep R h) ≫ Slots.isoArrow (pairAutomorphism R (blockGL h g))
    rw [Slots.pre_iso, Slots.post_iso]
    congr 1
    apply Slots.rep_mk_eq
    intro b
    apply Iso.ext
    cases b
    · change biprod.map (𝟙 (freeObject R (m - n))) (𝟙 (freeObject R n)) ≫
          (freeBlockSum R h).hom = (freeBlockSum R h).hom ≫ 𝟙 _
      rw [Slots.map_id_id, Category.id_comp, Category.comp_id]
    · exact freeBlockSum_equivariant R h g

private theorem freeBlockSum_self (n : ℕ) :
    (freeBlockSum R (le_refl n)).hom = biprod.snd := by
  apply (underlying R).map_injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (coordinates R n).injective
  funext i
  change coordinates R n ((underlying R).map (freeBlockSum R (le_refl n)).hom x) i =
    coordinates R n ((underlying R).map biprod.snd x) i
  rw [freeBlockSum_spec, dite_eq_left i.isLt]

private theorem stageAddition_id (n : ℕ) :
    Slots.arrow (stageAdditionRep R (le_refl n)) = 𝟙 (freePair R n) := by
  change Slots.arrow (stageAdditionRep R (le_refl n)) =
    Slots.isoArrow (fun i => Iso.refl ((freePair R n).obj i))
  apply Slots.arrow_eq_iff.mpr
  let e := (freeObject_zero_isZero R).iso (isZero_zero (Projectives R))
  refine ⟨(eqToIso (congrArg (freeObject R) (Nat.sub_self n))) ≪≫ e, ?_⟩
  intro i
  cases i <;>
    change biprod.map _ (𝟙 (freeObject R n)) ≫ ((leftUnit _).hom ≫ 𝟙 _) =
      (freeBlockSum R (le_refl n)).hom
  all_goals rw [leftUnit_hom, Category.comp_id, biprod.map_snd, Category.comp_id, freeBlockSum_self]

private theorem stageAddition_comp {n m p : ℕ} (h : n ≤ m) (k : m ≤ p) :
    Slots.arrow (stageAdditionRep R h) ≫ Slots.arrow (stageAdditionRep R k) =
      Slots.arrow (stageAdditionRep R (h.trans k)) := by
  rw [Slots.arrow_comp]
  apply Slots.arrow_eq_iff.mpr
  refine ⟨freeComplementSum R h k, ?_⟩
  intro i
  cases i <;> exact (freeBlockSum_assoc R h k).symm

private abbrev stageAddition {n m : ℕ} (h : n ≤ m) : freePair R n ⟶ freePair R m :=
  Slots.arrow (stageAdditionRep R h)

private abbrev stageAction {n : ℕ} (g : FiniteGL R n) : freePair R n ⟶ freePair R n :=
  Slots.isoArrow (pairAutomorphism R g)

private theorem stageAction_addition {n m : ℕ} (h : n ≤ m) (g : FiniteGL R n) :
    stageAction R g ≫ stageAddition R h =
      stageAddition R h ≫ stageAction R (blockGL h g) :=
  (freeStageTransition R h).naturality
    (X := groupObject (FiniteGL R n)) (Y := groupObject (FiniteGL R n)) g

private theorem stageAction_comp {n : ℕ} (f g : FiniteGL R n) :
    stageAction R f ≫ stageAction R g = stageAction R (g * f) :=
  ((freeStage R n).map_comp
    (X := groupObject (FiniteGL R n)) (Y := groupObject (FiniteGL R n))
    (Z := groupObject (FiniteGL R n)) f g).symm

set_option backward.isDefEq.respectTransparency false in
/-- The free-stage functors assemble to a functor on the categorical telescope. -/
def freeStages : FreeStageFunctor R where
  functor :=
    { obj := fun n => freePair R n.rank
      map := fun f => stageAddition R f.rankLE ≫ stageAction R f.matrix
      map_id n := by
        change stageAddition R (le_refl n.rank) ≫ stageAction R (1 : FiniteGL R n.rank) = 𝟙 _
        rw [show stageAddition R (le_refl n.rank) = 𝟙 _ from stageAddition_id R n.rank,
          Category.id_comp]
        exact (freeStage R n.rank).map_id (groupObject (FiniteGL R n.rank))
      map_comp f g := by
        change stageAddition R _ ≫ stageAction R (g.matrix * blockGL g.rankLE f.matrix) =
          (stageAddition R f.rankLE ≫ stageAction R f.matrix) ≫
            (stageAddition R g.rankLE ≫ stageAction R g.matrix)
        simp only [Category.assoc]
        rw [← Category.assoc (stageAction R f.matrix), stageAction_addition,
          Category.assoc, ← Category.assoc (stageAddition R f.rankLE), stageAddition_comp,
          stageAction_comp] }
  onObjects _ := rfl
  blockSum := freeBlockSum R
  blockSum_spec := freeBlockSum_spec R
  onArrows h g := by
    change stageAddition R h ≫ stageAction R g = 𝟙 _ ≫ _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, Slots.post_iso]
    congr 1
    apply Slots.rep_mk_eq
    intro i
    cases i
    · exact Iso.trans_refl _
    · rfl

end FreeStages

section StableModel

omit [HasFiniteBiproducts (Projectives R)]
attribute [local instance] Classical.propDecidable

open TopologyModelSpec GroupClassifyingSpec

private abbrev StableComma (z : GroupCategory (StableGL R)) :=
  CostructuredArrow (toStable R) z

private theorem comma_rank_exists {z : GroupCategory (StableGL R)} (X : StableComma R z) :
    ∃ k, X.left.rank ≤ k ∧ ∃ g : FiniteGL R k, StableGL.ofFinite k g = X.hom := by
  obtain ⟨n, g, hg⟩ := StableGL.exists_ofFinite (X.hom : StableGL R)
  let k := max X.left.rank n
  let hn : n ≤ k := le_max_right _ _
  exact ⟨k, le_max_left _ _, blockGL hn g, (StableGL.ofFinite_blockGL hn g).trans hg.symm⟩

private abbrev commaRank {z : GroupCategory (StableGL R)} (X : StableComma R z) : ℕ :=
  Nat.find (comma_rank_exists R X)

private def commaUnit {z : GroupCategory (StableGL R)} (k : ℕ) : StableComma R z :=
  CostructuredArrow.mk (Y := stageObject R k) (1 : StableGL R)

private theorem comma_rank_mono {z : GroupCategory (StableGL R)}
    {X Y : StableComma R z} (f : X ⟶ Y) : commaRank R X ≤ commaRank R Y := by
  obtain ⟨hk, g, hg⟩ := Nat.find_spec (comma_rank_exists R Y)
  let h := f.left.rankLE.trans hk
  apply Nat.find_min' (comma_rank_exists R X)
  refine ⟨h, g * blockGL hk f.left.matrix, ?_⟩
  rw [map_mul, StableGL.ofFinite_blockGL, hg]
  exact CostructuredArrow.w f

private instance {z : GroupCategory (StableGL R)} (X Y : StableComma R z) :
    Subsingleton (X ⟶ Y) where
  allEq f g := by
    apply CostructuredArrow.hom_ext
    apply StageHom.ext R
    apply StableGL.ofFinite_injective
    let y : StableGL R := Y.hom
    let x : StableGL R := X.hom
    have hf : y * StableGL.ofFinite _ f.left.matrix = x := CostructuredArrow.w f
    have hg : y * StableGL.ofFinite _ g.left.matrix = x := CostructuredArrow.w g
    exact mul_left_cancel (hf.trans hg.symm)

private def commaUnitArrow {z : GroupCategory (StableGL R)} {j k : ℕ}
    (h : j ≤ k) : commaUnit R (z := z) j ⟶ commaUnit R k :=
  CostructuredArrow.homMk (stageArrow R h 1) (by
    change 1 * StableGL.ofFinite k 1 = 1
    simp)

private def commaReduction {z : GroupCategory (StableGL R)} :
    StableComma R z ⥤ StableComma R z where
  obj X := commaUnit R (commaRank R X)
  map f := commaUnitArrow R (comma_rank_mono R f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def commaToReduction {z : GroupCategory (StableGL R)} (X : StableComma R z) :
    X ⟶ (commaReduction R).obj X := by
  let h := Nat.find_spec (comma_rank_exists R X)
  let g := h.2.choose
  refine CostructuredArrow.homMk ⟨h.1, g⟩ ?_
  change 1 * StableGL.ofFinite (commaRank R X) g = X.hom
  rw [one_mul]
  exact h.2.choose_spec

open private classifyingMap classifyingMap_id classifyingMap_const
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem comma_contractible (z : GroupCategory (StableGL R)) :
    ContractibleSpace (classifyingSpace.obj (Cat.of (StableComma R z))) := by
  let D := StableComma R z
  let H : D ⥤ D := commaReduction R
  let Z : D := commaUnit R 0
  let a : 𝟭 D ⟶ H :=
    { app := commaToReduction R
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  let b : (Functor.const D).obj Z ⟶ H :=
    { app := fun _ => commaUnitArrow R (Nat.zero_le _)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨classifyingVertex Z, ?_⟩
  have h : (classifyingMap (𝟭 D)).Homotopic (classifyingMap ((Functor.const D).obj Z)) :=
    (Topology.classifyingNatTrans a).trans (Topology.classifyingNatTrans b).symm
  rw [classifyingMap_id, classifyingMap_const] at h
  exact h

/-- The canonical collapse of the categorical telescope to the classifying space
of the directed union is a weak equivalence. -/
theorem telescope_toStable_weak :
    IsWeakEquivalence (classifyingSpace.map (toStable R).toCatHom).hom :=
  QuillenA.costructuredArrowCriterion (toStable R) (comma_contractible R)

open private realizationChart realizationChart_zero realizationChart_map
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

theorem joined_telescopePoint (x : TelescopeSpace R) : Joined (telescopePoint R) x := by
  let X := nerve (Telescope R)
  obtain ⟨n, a, ⟨t⟩, rfl⟩ := Topology.exists_simplexMap_eq X x
  let α : ⦋0⦌ ⟶ n := SimplexCategory.const _ _ 0
  let b := X.map α.op a
  let d := nerveEquiv b
  have hv : realizationChart a ((StdSimplex.single (0 : Fin 1)).map α) =
      classifyingVertex d := by
    rw [← realizationChart_map, realizationChart_zero]
    exact congrArg (fun a : X _⦋0⦌ => vertex a) (nerveEquiv.symm_apply_apply b).symm
  let f : stageObject R 0 ⟶ d := ⟨Nat.zero_le _, 1⟩
  refine (show Joined (telescopePoint R) (classifyingVertex d) from
    ⟨Topology.classifyingEdge f⟩).trans ?_
  rw [← hv]
  exact (PathConnectedSpace.joined _ t).map (realizationChart a).continuous

end StableModel

open TopologyModelSpec GroupClassifyingSpec

private theorem freeStages_mem_zero (x : TelescopeSpace R) :
    (classifyingSpace.map (freeStages R).functor.toCatHom).hom x ∈
      pathComponent (classifyingVertex (zeroPair R)) := by
  let F := (classifyingSpace.map (freeStages R).functor.toCatHom).hom
  have h₀ : F (telescopePoint R) = classifyingVertex (zeroPair R) :=
    (Topology.basedClassifyingMap (freeStages R).functor (stageObject R 0)).point
  change Joined (classifyingVertex (zeroPair R)) (F x)
  rw [← h₀]
  exact (joined_telescopePoint R x).map F.continuous

/-- The realized free-stage comparison factors through the zero component. -/
def intoZeroComponent : BasedMap (telescopePoint R) (zeroPoint R) where
  map :=
    { toFun := fun x => ⟨_, freeStages_mem_zero R x⟩
      continuous_toFun :=
        (classifyingSpace.map (freeStages R).functor.toCatHom).hom.continuous.subtype_mk _ }
  point := by
    apply Subtype.ext
    exact (Topology.basedClassifyingMap (freeStages R).functor (stageObject R 0)).point

theorem intoZeroComponent_factor :
    TopCat.ofHom (intoZeroComponent R).map ≫ componentInclusion R =
      classifyingSpace.map (freeStages R).functor.toCatHom :=
  rfl

private theorem homology_homotopic {A : ModuleCat.{u} ℤ} {q : ℕ}
    {X Y : TopCat.{u}} {f g : X ⟶ Y} (H : TopCat.Homotopy f g) :
    ((SimplicialHomologySpec.singularHomology ℤ q).obj A).map f =
      ((SimplicialHomologySpec.singularHomology ℤ q).obj A).map g :=
  StabilizationHomology.singularHomology_map_eq_of_homotopy H A q

omit [HasFiniteBiproducts (Projectives R)] in
/-- Changing a free basis by conjugation has no effect on integral homology. -/
theorem inner_conjugation_homology {G : Type u} [Group G] (g : G) (q : ℕ) :
    (integralH q).map (classifyingSpace.map (groupFunctor (MulAut.conj g).toMonoidHom).toCatHom)
      = 𝟙 _ := by
  let α : 𝟭 (GroupCategory G) ⟶ groupFunctor (MulAut.conj g).toMonoidHom :=
    { app := fun _ => g
      naturality := by
        intro X Y f
        let a : G := f
        change g * a = (g * a * g⁻¹) * g
        simp [mul_assoc] }
  obtain ⟨H⟩ := Topology.classifyingNatTrans α
  have h := (homology_homotopic (A := integralCoefficients) (q := q) H).symm
  change (integralH q).map _ =
    (integralH q).map (classifyingSpace.map (𝟙 (Cat.of (GroupCategory G)))) at h
  rw [classifyingSpace.map_id, (integralH q).map_id] at h
  exact h


section FreeStageHomology

private abbrev freeCoreObject (n : ℕ) : Core (Projectives R) := ⟨freeObject R n⟩

/-- The action on a free projective is the column action of its matrix. -/
def freeCoreStage (n : ℕ) : GroupCategory (FiniteGL R n) ⥤ Core (Projectives R) where
  obj _ := freeCoreObject R n
  map g := ⟨freeAutomorphism R g⟩
  map_id _ := by
    apply Core.hom_ext
    exact congrArg Iso.hom (freeAutomorphism_one R n)
  map_comp f g := by
    apply Core.hom_ext
    exact congrArg Iso.hom (freeAutomorphism_mul R f g)

/-- Adding a free complement to a free module acts on its automorphisms by the
canonical block embedding. -/
def freeCoreStage_block {n m : ℕ} (h : n ≤ m) :
    freeCoreStage R n ⋙ addCore (freeObject R (m - n)) ≅
      groupFunctor (blockGL h) ⋙ freeCoreStage R m :=
  NatIso.ofComponents (fun _ => Core.isoMk (freeBlockSum R h)) (fun g => by
    apply Core.hom_ext
    exact freeBlockSum_equivariant R h g)

set_option backward.isDefEq.respectTransparency false in
private def freeStageFirstIso (n : ℕ) :
    freeStage R n ≅ (freeCoreStage R n ⋙ inclusion) ⋙ firstTranslation (freeObject R n) :=
  NatIso.ofComponents (fun _ => Slots.slotIso (fun b =>
    match b with
    | false => (rightUnit (freeObject R n)).symm
    | true => Iso.refl _)) (fun g => by
    change Slots.isoArrow (pairAutomorphism R g) ≫ Slots.isoArrow _ =
      Slots.isoArrow _ ≫ Slots.arrow (translateRep _ Bool.not (Slots.isoRep _))
    rw [Slots.isoArrow_comp, Slots.pre_iso]
    apply congrArg Slots.arrow
    apply Slots.rep_mk_eq
    intro i
    cases i
    · change leftUnit _ ≪≫ Iso.refl _ ≪≫ (rightUnit (freeObject R n)).symm =
        biprod.mapIso (Iso.refl _) (rightUnit (freeObject R n)).symm ≪≫
          shiftLeg (freeObject R n) (leftUnit (0 : Projectives R) ≪≫ Iso.refl _) true
      rw [Iso.refl_trans, Iso.trans_refl, shift_id]
      apply Iso.ext
      simpa only [Iso.trans_hom, leftUnit_hom, biprod.mapIso_hom, Iso.refl_hom] using!
        (biprod.map_snd (𝟙 (0 : Projectives R)) (rightUnit (freeObject R n)).symm.hom).symm
    · change leftUnit _ ≪≫ freeAutomorphism R g ≪≫ Iso.refl _ =
        biprod.mapIso (Iso.refl _) (Iso.refl _) ≪≫ (leftUnit _ ≪≫ freeAutomorphism R g)
      apply Iso.ext
      simp [biprod.mapIso_hom])

private def stageClearDenominator (n : ℕ) :
    freeCoreStage R n ⋙ inclusion ⟶ freeStage R n ⋙ secondTranslation (freeObject R n) :=
  let P := freeObject R n
  Functor.whiskerLeft (freeCoreStage R n ⋙ inclusion)
      (Stabilization.commonFirstSecond P) ≫
    Functor.whiskerRight (freeStageFirstIso R n).inv (secondTranslation P)

/-- Multiplication by the free rank n class clears the denominator of the
rank n stabilization map, giving the core inclusion on homology. -/
theorem stageHomology_clear_denominator (A : ModuleCat.{u} ℤ) (q n : ℕ) :
    let H := classifyingHomology A q
    H.map (freeStage R n).toCatHom ≫ H.map (secondTranslation (freeObject R n)).toCatHom =
      H.map (freeCoreStage R n).toCatHom ≫ H.map (inclusion (E := Projectives R)).toCatHom := by
  intro H
  obtain ⟨h⟩ := Topology.classifyingNatTrans (stageClearDenominator R n)
  have e := (homology_homotopic (A := A) (q := q) h).symm
  rw [← H.map_comp, ← H.map_comp]
  exact e

/-- On homology the finite free-stage comparison commutes with stabilization. -/
theorem stageHomology_stabilization (A : ModuleCat.{u} ℤ) (q : ℕ) {n m : ℕ} (h : n ≤ m) :
    let H := classifyingHomology A q
    H.map (freeStage R n).toCatHom =
      H.map (groupFunctor (blockGL (R := R) h)).toCatHom ≫ H.map (freeStage R m).toCatHom := by
  intro H
  obtain ⟨K⟩ := Topology.classifyingNatTrans (freeStageTransition R h)
  have e := homology_homotopic (A := A) (q := q) K
  rw [← H.map_comp]
  exact e

end FreeStageHomology

section Grading

open private realizationChart realizationChart_isClosed_iff
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem isClopen_realization_component {X : SSet.{u}} (x : realization.obj X) :
    IsClopen (pathComponent x) := by
  have h (n : SimplexCategory) (a : X.obj (op n)) :
      realizationChart a ⁻¹' pathComponent x = Set.univ ∨
        realizationChart a ⁻¹' pathComponent x = ∅ := by
    let t₀ : StdSimplex ℝ (Fin (n.len + 1)) := StdSimplex.single 0
    let f := realizationChart a
    have ht (t : StdSimplex ℝ (Fin (n.len + 1))) : Joined (f t₀) (f t) :=
      (PathConnectedSpace.joined t₀ t).map f.continuous
    by_cases h₀ : Joined x (f t₀)
    · exact Or.inl (Set.eq_univ_of_forall fun t => h₀.trans (ht t))
    · right
      refine Set.eq_empty_iff_forall_notMem.mpr fun t ht' => ?_
      exact h₀ ((show Joined x (f t) from ht').trans (ht t).symm)
  constructor
  · apply (realizationChart_isClosed_iff X _).mpr
    intro n a
    rcases h n a with e | e
    · rw [e]; exact isClosed_univ
    · rw [e]; exact isClosed_empty
  · apply isClosed_compl_iff.mp
    apply (realizationChart_isClosed_iff X _).mpr
    intro n a
    rw [Set.preimage_compl]
    rcases h n a with e | e
    · rw [e, Set.compl_univ]; exact isClosed_empty
    · rw [e, Set.compl_empty]; exact isClosed_univ

private def zeroComponentRetraction : FractionSpace R ⟶ TopCat.of (ZeroComponent R) := by
  classical
  let x := classifyingVertex (zeroPair R)
  let S := pathComponent x
  have hS : IsClopen S := isClopen_realization_component x
  let f := S.piecewise id (fun _ => x)
  have hf : Continuous f := continuous_id.piecewise
    (by rw [hS.isOpen.frontier_eq, hS.isClosed.closure_eq, Set.sdiff_self]
        exact Set.eqOn_empty _ _) continuous_const
  have hm (t : FractionSpace R) : f t ∈ S := by
    by_cases ht : t ∈ S
    · simp [f, ht]
    · simp [f, ht, S, mem_pathComponent_self]
  exact TopCat.ofHom ⟨fun t => ⟨f t, hm t⟩, hf.subtype_mk _⟩

private theorem componentInclusion_retraction :
    componentInclusion R ≫ zeroComponentRetraction R = 𝟙 _ := by
  ext x
  change ((zeroComponentRetraction R) x.val).val = x.val
  simp [zeroComponentRetraction, x.property]

theorem componentInclusion_homology_injective (A : ModuleCat.{u} ℤ) (q : ℕ) :
    Function.Injective (((SimplicialHomologySpec.singularHomology ℤ q).obj A).map
      (componentInclusion R)) := by
  let H := (SimplicialHomologySpec.singularHomology ℤ q).obj A
  have e : H.map (componentInclusion R) ≫ H.map (zeroComponentRetraction R) = 𝟙 _ := by
    rw [← H.map_comp, componentInclusion_retraction, H.map_id]
  intro a b h
  have w := congrArg (fun f : H.obj (TopCat.of (ZeroComponent R)) ⟶ _ => f a) e
  have v := congrArg (fun f : H.obj (TopCat.of (ZeroComponent R)) ⟶ _ => f b) e
  exact w.symm.trans ((congrArg (H.map (zeroComponentRetraction R)) h).trans v)

/-- Completed degree labels the actual path components of the stabilization. -/
def completedDegree (h : componentCompletion.{u}) (x : FractionSpace R) :
    Completion (Projectives R) :=
  (h (E := Projectives R)).choose (ZerothHomotopy.mk x)

theorem completedDegree_zeroComponent (h : componentCompletion.{u}) (x : ZeroComponent R) :
    completedDegree R h x.val = 0 := by
  have hx : ZerothHomotopy.mk x.val = ZerothHomotopy.mk (classifyingVertex (zeroPair R)) :=
    Quotient.sound (s := pathSetoid _) x.property.symm
  unfold completedDegree
  rw [hx]
  exact ((h (E := Projectives R)).choose_spec.1 _ _).trans (by
    change _root_.Specs.KTheoryFoundations.MonoidCompletion.mk _ _ = _
    exact (MonoidCompletion.mk_eq_sub _ _).trans (sub_self _))

theorem completedDegree_core_vertex (h : componentCompletion.{u}) (P : Projectives R) :
    completedDegree R h ((classifyingSpace.map
      (inclusion (E := Projectives R)).toCatHom).hom (classifyingVertex (⟨P⟩ : Core (Projectives R)))) =
        MonoidCompletion.of (isoClass P) :=
  (h (E := Projectives R)).choose_spec.2.2.1 P

theorem completedDegree_secondTranslation (h : componentCompletion.{u})
    (T : Projectives R) (x : FractionSpace R) :
    completedDegree R h ((classifyingSpace.map (secondTranslation T).toCatHom).hom x) =
      MonoidCompletion.of (isoClass T) + completedDegree R h x := by
  let F := secondTranslation T
  obtain ⟨p, hp⟩ := (h (E := Projectives R)).choose_spec.2.2.2 (ZerothHomotopy.mk x)
  have he : p = Specs.C07.pair (p.obj false) (p.obj true) := by
    ext b
    cases b <;> rfl
  let L := p.obj false
  let P := p.obj true
  have hfp : F.obj p = Specs.C07.pair L (T ⊞ P) := by
    ext b
    cases b <;> rfl
  have hF := congrArg (piZeroMap (classifyingSpace.map F.toCatHom).hom) hp
  change ZerothHomotopy.mk ((classifyingSpace.map F.toCatHom).hom (classifyingVertex p)) =
    ZerothHomotopy.mk ((classifyingSpace.map F.toCatHom).hom x) at hF
  have hpoint : (classifyingSpace.map F.toCatHom).hom (classifyingVertex p) =
      classifyingVertex (F.obj p) := (Topology.basedClassifyingMap F p).point
  rw [hpoint] at hF
  unfold completedDegree
  rw [← hF, ← hp, hfp]
  have hpair (A B : Projectives R) :
      (h (E := Projectives R)).choose (component (Specs.C07.pair A B)) =
        MonoidCompletion.of (isoClass B) - MonoidCompletion.of (isoClass A) :=
    ((h (E := Projectives R)).choose_spec.1 A B).trans (MonoidCompletion.mk_eq_sub _ _)
  change (h (E := Projectives R)).choose (component (Specs.C07.pair L (T ⊞ P))) =
    MonoidCompletion.of (isoClass T) + (h (E := Projectives R)).choose (component p)
  have hpx : (h (E := Projectives R)).choose (component p) =
      MonoidCompletion.of (isoClass P) - MonoidCompletion.of (isoClass L) :=
    (congrArg ((h (E := Projectives R)).choose ∘ component) he).trans (hpair L P)
  rw [hpair, hpx, isoClass_add, map_add, add_sub_assoc]

end Grading

section ScalarChange

omit [HasFiniteBiproducts (Projectives R)]

variable {S : Type u} [Ring S]

set_option backward.isDefEq.respectTransparency false in
theorem telescope_toStable_natural (f : R →+* S) :
    telescopeMap R f ⋙ toStable S =
      toStable R ⋙ groupFunctor (StableGL.map f) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro n m a
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change StableGL.ofFinite m.rank (FiniteGL.map f m.rank a.matrix) =
    StableGL.map f (StableGL.ofFinite m.rank a.matrix)
  exact (StableGL.map_ofFinite f a.matrix).symm

private abbrev tensorUnderlying (f : R →+* S) :=
  underlying R ⋙ Specs.BaseChange.functor.{u,u,u} f

private def freeTensorIso (f : R →+* S) (n : ℕ) :
    (tensorUnderlying R f).obj (freeObject R n) ≅ (underlying S).obj (freeObject S n) :=
  (Specs.BaseChange.functor f).mapIso (coordinates R n).toModuleIso ≪≫
    (KTheoryFoundations.BaseChange.columnsEquiv f n).toModuleIso ≪≫
    (coordinates S n).symm.toModuleIso

private theorem freeTensorIso_coordinates (f : R →+* S) (n : ℕ)
    (p : (underlying R).obj (freeObject R n)) (s : S) (i : Fin n) :
    coordinates S n ((freeTensorIso R f n).hom (Specs.BaseChange.tmul f p s)) i =
      f (coordinates R n p i) * s := by
  simp only [freeTensorIso, Iso.trans_hom, Functor.mapIso_hom, LinearEquiv.toModuleIso_hom]
  change coordinates S n ((coordinates S n).symm
    (KTheoryFoundations.BaseChange.columnsEquiv f n
      (Specs.BaseChange.map f (coordinates R n).toModuleIso.hom
        (Specs.BaseChange.tmul f p s)))) i = _
  rw [LinearEquiv.apply_symm_apply, Specs.BaseChange.map_tmul]
  exact KTheoryFoundations.BaseChange.columnsEquiv_tmul f n _ s i

private theorem scalarPresentation_exists (f : R →+* S) (P : Projectives R) :
    ∃ Q : Projectives S,
      Nonempty ((underlying S).obj Q ≅ (tensorUnderlying R f).obj P) := by
  let P' : KTheoryFoundations.FiniteProjective.{u,u} R :=
    ⟨(underlying R).obj P, quotientModule_finite R P.obj, P.property⟩
  let Q' := (KTheoryFoundations.BaseChange.projectiveFunctor f).obj P'
  let F := projectiveComparison.{u,0} S
  let Q := F.objPreimage Q'
  refine ⟨Q, ⟨?_⟩⟩
  exact (ULift.moduleEquiv.symm.toModuleIso : (underlying S).obj Q ≅ _) ≪≫
    (Specs.inclusion S).mapIso (F.objObjPreimageIso Q')

private abbrev TensorPresentation (f : R →+* S) (P : Projectives R) :=
  Σ Q : Projectives S, (underlying S).obj Q ≅ (tensorUnderlying R f).obj P

private def freeTensorPresentation (f : R →+* S) (n : ℕ) :
    TensorPresentation R f (freeObject R n) :=
  ⟨freeObject S n, (freeTensorIso R f n).symm⟩

private theorem eq_freeObject (P : Projectives R) (h : P.obj.2 = ⊥) :
    P = freeObject R P.obj.1 := by
  rcases P with ⟨⟨n, J⟩, hP⟩
  change J = ⊥ at h
  subst J
  rfl

private def scalarPresentation (f : R →+* S) (P : Projectives R) :
    TensorPresentation R f P := by
  classical
  exact if h : P.obj.2 = ⊥ then
    (eq_freeObject R P h).symm ▸ freeTensorPresentation R f P.obj.1
  else
    ⟨(scalarPresentation_exists R f P).choose,
      (scalarPresentation_exists R f P).choose_spec.some⟩

private theorem scalarPresentation_free (f : R →+* S) (n : ℕ) :
    scalarPresentation R f (freeObject R n) = freeTensorPresentation R f n := by
  unfold scalarPresentation
  rw [dite_eq_left (show (freeObject R n).obj.2 = ⊥ from rfl)]
  rfl

private abbrev scalarProjectivesMap (f : R →+* S) {P Q : Projectives R} (a : P ⟶ Q) :
    (scalarPresentation R f P).1 ⟶ (scalarPresentation R f Q).1 :=
  (underlying S).preimage
    ((scalarPresentation R f P).2.hom ≫ (tensorUnderlying R f).map a ≫
      (scalarPresentation R f Q).2.inv)

private theorem underlying_scalarProjectivesMap (f : R →+* S) {P Q : Projectives R}
    (a : P ⟶ Q) :
    (underlying S).map (scalarProjectivesMap R f a) =
      (scalarPresentation R f P).2.hom ≫ (tensorUnderlying R f).map a ≫
        (scalarPresentation R f Q).2.inv :=
  Functor.map_preimage _ _

/-- Scalar extension in the small projective model with its chosen free
presentations sent to the free presentations of the same ranks. -/
def scalarProjectives (f : R →+* S) : Projectives R ⥤ Projectives S where
  obj P := (scalarPresentation R f P).1
  map a := scalarProjectivesMap R f a
  map_id P := by
    apply (underlying S).map_injective
    rw [underlying_scalarProjectivesMap, (tensorUnderlying R f).map_id, Category.id_comp,
      Iso.hom_inv_id, (underlying S).map_id]
  map_comp a b := by
    apply (underlying S).map_injective
    rw [(underlying S).map_comp, underlying_scalarProjectivesMap R f (a ≫ b),
      underlying_scalarProjectivesMap R f a, underlying_scalarProjectivesMap R f b,
      (tensorUnderlying R f).map_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

def scalarProjectives_tensor (f : R →+* S) :
    scalarProjectives R f ⋙ underlying S ≅ tensorUnderlying R f :=
  NatIso.ofComponents (fun P => (scalarPresentation R f P).2) (fun {P Q} a => by
    change (underlying S).map (scalarProjectivesMap R f a) ≫
      (scalarPresentation R f Q).2.hom = _
    rw [underlying_scalarProjectivesMap]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl)

instance scalarProjectives_additive (f : R →+* S) : (scalarProjectives R f).Additive where
  map_add {P Q a b} := by
    apply (underlying S).map_injective
    change (underlying S).map (scalarProjectivesMap R f (a + b)) =
      (underlying S).map (scalarProjectivesMap R f a + scalarProjectivesMap R f b)
    rw [(underlying S).map_add, underlying_scalarProjectivesMap R f (a + b),
      underlying_scalarProjectivesMap R f a, underlying_scalarProjectivesMap R f b]
    let : (Specs.BaseChange.functor.{u,u,u} f).Additive :=
      inferInstanceAs (KTheoryFoundations.BaseChange.functor f).Additive
    rw [(tensorUnderlying R f).map_add, Preadditive.add_comp, Preadditive.comp_add]

theorem scalarProjectives_free (f : R →+* S) (n : ℕ) :
    (scalarProjectives R f).obj (freeObject R n) = freeObject S n :=
  congrArg Sigma.fst (scalarPresentation_free R f n)

theorem scalarProjectives_columns (f : R →+* S) (n : ℕ)
    (p : (underlying R).obj (freeObject R n)) (s : S) (i : Fin n) :
    coordinates S n ((underlying S).map (eqToHom (scalarProjectives_free R f n))
      (((scalarProjectives_tensor R f).app (freeObject R n)).inv
        (Specs.BaseChange.tmul f p s))) i = f (coordinates R n p i) * s := by
  have aux (d : TensorPresentation R f (freeObject R n))
      (h : d = freeTensorPresentation R f n) :
      coordinates S n ((underlying S).map (eqToHom (congrArg Sigma.fst h))
        (d.2.inv (Specs.BaseChange.tmul f p s))) i = f (coordinates R n p i) * s := by
    subst d
    rw [eqToHom_refl, (underlying S).map_id]
    exact freeTensorIso_coordinates R f n p s i
  exact aux _ (scalarPresentation_free R f n)

end ScalarChange

section MapFractions

variable {E D : Type u} [SmallCategory E] [SmallCategory D]
  [Preadditive E] [Preadditive D] [HasFiniteBiproducts E] [HasFiniteBiproducts D]
  (F : E ⥤ D) [F.Additive]

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

private abbrev mapFractionObject (X : Fractions E) : Fractions D :=
  ⟨fun b => F.obj (X.obj b)⟩

private abbrev mapFractionRep {X Y : Fractions E} (a : Slots.Rep X Y) :
    Slots.Rep (mapFractionObject F X) (mapFractionObject F Y) :=
  ⟨F.obj a.summand, fun b => (F.mapBiprod a.summand (X.obj b)).symm ≪≫ F.mapIso (a.leg b)⟩

omit [HasFiniteBiproducts D] in
private theorem mapBiprod_natural_inv {A B C G : E} (a : A ⟶ C) (b : B ⟶ G) :
    biprod.map (F.map a) (F.map b) ≫ (F.mapBiprod C G).inv =
      (F.mapBiprod A B).inv ≫ F.map (biprod.map a b) := by
  apply biprod.hom_ext'
  · simp only [Functor.mapBiprod_inv, biprod.inl_map_assoc,
      biprod.inl_desc, biprod.inl_desc_assoc, ← F.map_comp, biprod.inl_map]
  · simp only [Functor.mapBiprod_inv, biprod.inr_map_assoc,
      biprod.inr_desc, biprod.inr_desc_assoc, ← F.map_comp, biprod.inr_map]

@[reassoc]
private theorem map_inl_comp_mapBiprod (A B : E) :
    F.map (biprod.inl : A ⟶ A ⊞ B) ≫ (F.mapBiprod A B).hom = biprod.inl := by
  rw [Functor.mapBiprod_hom, comp_lift]
  simp [← F.map_comp]

@[reassoc]
private theorem map_inr_comp_mapBiprod (A B : E) :
    F.map (biprod.inr : B ⟶ A ⊞ B) ≫ (F.mapBiprod A B).hom = biprod.inr := by
  rw [Functor.mapBiprod_hom, comp_lift]
  simp [← F.map_comp]

private theorem mapFractionRep_related {X Y : Fractions E} {a b : Slots.Rep X Y}
    (h : Slots.Related a b) : Slots.Related (mapFractionRep F a) (mapFractionRep F b) := by
  obtain ⟨e, he⟩ := h
  refine ⟨F.mapIso e, fun i => ?_⟩
  simp only [mapFractionRep, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, ← Category.assoc]
  rw [← F.map_id, mapBiprod_natural_inv, Category.assoc, ← F.map_comp, he]

private theorem mapFractionRep_id (X : Fractions E) :
    Slots.Related (mapFractionRep F (Slots.isoRep (fun i => Iso.refl (X.obj i))))
      (Slots.isoRep (fun i => Iso.refl ((mapFractionObject F X).obj i))) := by
  refine ⟨(F.map_isZero (isZero_zero E)).iso (isZero_zero D), fun b => ?_⟩
  simp only [mapFractionRep, Slots.isoRep, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom,
    Functor.mapIso_hom, Category.comp_id, leftUnit_hom, biprod.map_snd, Functor.mapBiprod_inv]
  apply biprod.hom_ext'
  · simp [← F.map_comp]
  · simp [← F.map_comp]

private theorem mapFractionRep_comp {X Y Z : Fractions E}
    (a : Slots.Rep X Y) (b : Slots.Rep Y Z) :
    Slots.Related (mapFractionRep F (Slots.compRep a b))
      (Slots.compRep (mapFractionRep F a) (mapFractionRep F b)) := by
  refine ⟨F.mapBiprod _ _, fun i => ?_⟩
  simp only [mapFractionRep, Slots.compRep, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.map_comp, Functor.mapBiprod_inv, biprod.mapIso_hom, Iso.refl_hom]
  apply biprod.hom_ext'
  · apply (cancel_epi (F.mapBiprod b.summand a.summand).inv).mp
    apply biprod.hom_ext'
    · simp only [Functor.mapBiprod_inv, biprod.inl_map_assoc, biprod.inl_desc_assoc,
        assoc_as_desc, map_inl_comp_mapBiprod_assoc, ← F.map_comp, Category.id_comp]
    · simp only [Category.assoc, Functor.mapBiprod_inv, biprod.inl_map_assoc, biprod.inr_map_assoc,
        biprod.inl_desc_assoc, biprod.inr_desc_assoc, assoc_as_desc, map_inr_comp_mapBiprod_assoc,
        ← F.map_comp]
  · simp only [Category.assoc, biprod.inr_map_assoc, biprod.inr_desc_assoc, assoc_as_desc,
      ← F.map_comp, Category.id_comp]

/-- Apply an additive functor to both slots and to every common-summand
representative, using the canonical biproduct comparison. -/
def mapFractions : Fractions E ⥤ Fractions D where
  obj := mapFractionObject F
  map := Quotient.map (mapFractionRep F) (fun _ _ => mapFractionRep_related F)
  map_id X := Slots.arrow_eq_iff.mpr (mapFractionRep_id F X)
  map_comp := fun f g => Quotient.inductionOn₂ f g
    (fun a b => Slots.arrow_eq_iff.mpr (mapFractionRep_comp F a b))

end MapFractions

section HomologyEquality

omit [HasFiniteBiproducts (Projectives R)] in
private theorem freeAutomorphism_bijective (n : ℕ) :
    Function.Bijective (freeAutomorphism R (n := n)) := by
  constructor
  · intro g h e
    apply (FiniteGL.columnEquiv R n).injective
    apply LinearEquiv.ext
    intro x
    have eq := congrArg (fun a : freeObject R n ≅ freeObject R n =>
      coordinates R n ((underlying R).map a.hom ((coordinates R n).symm x))) e
    rw [freeAutomorphism_coordinates, freeAutomorphism_coordinates,
      LinearEquiv.apply_symm_apply] at eq
    simpa only [FiniteGL.columnEquiv_apply] using! eq
  · intro e
    let c := coordinates R n
    let d := c.symm.trans (((underlying R).mapIso e).toLinearEquiv.trans c)
    let g := (FiniteGL.columnEquiv R n).symm d
    refine ⟨g, ?_⟩
    apply Iso.ext
    apply (underlying R).map_injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply c.injective
    change coordinates R n ((underlying R).map (freeAutomorphism R g).hom x) =
      c ((underlying R).map e.hom x)
    rw [freeAutomorphism_coordinates, ← FiniteGL.columnEquiv_apply]
    change ((FiniteGL.columnEquiv R n) ((FiniteGL.columnEquiv R n).symm d)) (c x) = _
    rw [MulEquiv.apply_symm_apply]
    change c ((underlying R).map e.hom (c.symm (c x))) = _
    rw [LinearEquiv.symm_apply_apply]

private def freeAutEquiv (n : ℕ) :
    FiniteGL R n ≃ (freeObject R n ≅ freeObject R n) :=
  Equiv.ofBijective _ (freeAutomorphism_bijective R n)

omit [HasFiniteBiproducts (Projectives R)] in
private theorem freeAutEquiv_symm_id (n : ℕ) :
    (freeAutEquiv R n).symm (Iso.refl _) = 1 := by
  apply (freeAutEquiv R n).injective
  rw [Equiv.apply_symm_apply]
  exact (freeAutomorphism_one R n).symm

omit [HasFiniteBiproducts (Projectives R)] in
private theorem freeAutEquiv_symm_trans (n : ℕ) (e d : freeObject R n ≅ freeObject R n) :
    (freeAutEquiv R n).symm (e ≪≫ d) =
      (freeAutEquiv R n).symm d * (freeAutEquiv R n).symm e := by
  apply (freeAutEquiv R n).injective
  rw [Equiv.apply_symm_apply]
  change e ≪≫ d = freeAutomorphism R _
  rw [freeAutomorphism_mul]
  change e ≪≫ d = (freeAutEquiv R n) ((freeAutEquiv R n).symm e) ≪≫
    (freeAutEquiv R n) ((freeAutEquiv R n).symm d)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private def basisIso (n : ℕ) (P : Projectives R) (h : Nonempty (P ≅ freeObject R n)) :
    P ≅ freeObject R n := by
  classical
  exact if e : P = freeObject R n then eqToIso e else h.some

omit [HasFiniteBiproducts (Projectives R)] in
private theorem basisIso_self (n : ℕ) (h : Nonempty (freeObject R n ≅ freeObject R n)) :
    basisIso R n (freeObject R n) h = Iso.refl _ := by
  unfold basisIso
  rw [dite_eq_left rfl]
  rfl

private def coreToFiniteMatrix (n : ℕ) {P Q : Core (Projectives R)} (a : P ⟶ Q) :
    FiniteGL R n := by
  classical
  exact if h : Nonempty (P.of ≅ freeObject R n) then
    (freeAutEquiv R n).symm
      ((basisIso R n P.of h).symm ≪≫ a.iso ≪≫
        basisIso R n Q.of (h.map fun e => a.iso.symm ≪≫ e))
  else 1

private def coreToFiniteGroup (n : ℕ) :
    Core (Projectives R) ⥤ GroupCategory (FiniteGL R n) where
  obj _ := groupObject _
  map a := coreToFiniteMatrix R n a
  map_id P := by
    classical
    change coreToFiniteMatrix R n (𝟙 P) = 1
    unfold coreToFiniteMatrix
    split
    · rw [show (𝟙 P : P ⟶ P).iso = Iso.refl P.of from rfl]
      simp [freeAutEquiv_symm_id]
    · rfl
  map_comp {P Q Z} a b := by
    classical
    change coreToFiniteMatrix R n (a ≫ b) =
      coreToFiniteMatrix R n b * coreToFiniteMatrix R n a
    unfold coreToFiniteMatrix
    by_cases h : Nonempty (P.of ≅ freeObject R n)
    · have hQ : Nonempty (Q.of ≅ freeObject R n) := h.map (a.iso.symm ≪≫ ·)
      rw [dite_eq_left h, dite_eq_left hQ, dite_eq_left h]
      rw [← freeAutEquiv_symm_trans]
      congr 1
      apply Iso.ext
      simp only [Iso.trans_hom, Category.assoc, Iso.symm_hom, Iso.hom_inv_id_assoc]
      rfl
    · have hQ : ¬ Nonempty (Q.of ≅ freeObject R n) := fun e => h (e.map (a.iso ≪≫ ·))
      rw [dite_eq_right h, dite_eq_right hQ, dite_eq_right h, mul_one]

omit [HasFiniteBiproducts (Projectives R)] in
private theorem freeCoreStage_retraction (n : ℕ) :
    freeCoreStage R n ⋙ coreToFiniteGroup R n = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun X => Subsingleton.elim _ _) ?_
  intro X Y g
  cases X
  cases Y
  change coreToFiniteMatrix R n ((freeCoreStage R n).map g) = 𝟙 _ ≫ g ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  change coreToFiniteMatrix R n (P := freeCoreObject R n) (Q := freeCoreObject R n)
    ⟨freeAutomorphism R g⟩ = g
  unfold coreToFiniteMatrix
  rw [dite_eq_left ⟨Iso.refl _⟩, basisIso_self]
  simp only [Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
  exact (freeAutEquiv R n).symm_apply_apply g

omit [HasFiniteBiproducts (Projectives R)] in
theorem freeCoreStage_homology_injective (A : ModuleCat.{u} ℤ) (q n : ℕ) :
    Function.Injective ((classifyingHomology A q).map (freeCoreStage R n).toCatHom) := by
  let H := classifyingHomology A q
  have e : H.map (freeCoreStage R n).toCatHom ≫ H.map (coreToFiniteGroup R n).toCatHom = 𝟙 _ := by
    rw [← H.map_comp]
    change H.map ((freeCoreStage R n ⋙ coreToFiniteGroup R n).toCatHom) = _
    rw [freeCoreStage_retraction]
    exact H.map_id _
  intro x y h
  have hx := congrArg (fun f : H.obj (Cat.of (GroupCategory (FiniteGL R n))) ⟶ _ => f x) e
  have hy := congrArg (fun f : H.obj (Cat.of (GroupCategory (FiniteGL R n))) ⟶ _ => f y) e
  exact hx.symm.trans ((congrArg (H.map (coreToFiniteGroup R n).toCatHom) h).trans hy)

end HomologyEquality

section StageEquality

set_option backward.isDefEq.respectTransparency false in
theorem freeStages_restrict (n : ℕ) :
    stage R n ⋙ (freeStages R).functor = freeStage R n := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y a
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change stageAddition R (le_refl n) ≫ stageAction R a = stageAction R a
  rw [show stageAddition R (le_refl n) = 𝟙 _ from stageAddition_id R n, Category.id_comp]

abbrev stageHomologyIntoComponent (A : ModuleCat.{u} ℤ) (q n : ℕ) :=
  ((SimplicialHomologySpec.singularHomology ℤ q).obj A).map
    (classifyingSpace.map (stage R n).toCatHom ≫ TopCat.ofHom (intoZeroComponent R).map)

theorem stageHomologyIntoComponent_comp (A : ModuleCat.{u} ℤ) (q n : ℕ) :
    stageHomologyIntoComponent R A q n ≫
      ((SimplicialHomologySpec.singularHomology ℤ q).obj A).map (componentInclusion R) =
    (classifyingHomology A q).map (freeStage R n).toCatHom := by
  let H := (SimplicialHomologySpec.singularHomology ℤ q).obj A
  change H.map _ ≫ H.map _ = _
  rw [← H.map_comp, Category.assoc, intoZeroComponent_factor, ← classifyingSpace.map_comp]
  change (classifyingHomology A q).map (stage R n ⋙ (freeStages R).functor).toCatHom = _
  rw [freeStages_restrict]

private theorem coreHomology_block (A : ModuleCat.{u} ℤ) (q : ℕ) {n m : ℕ} (h : n ≤ m) :
    let H := classifyingHomology A q
    H.map (freeCoreStage R n).toCatHom ≫ H.map (addCore (freeObject R (m - n))).toCatHom =
      H.map (groupFunctor (blockGL (R := R) h)).toCatHom ≫ H.map (freeCoreStage R m).toCatHom := by
  intro H
  obtain ⟨K⟩ := Topology.classifyingNatTrans (freeCoreStage_block R h).hom
  rw [← H.map_comp, ← H.map_comp]
  exact homology_homotopic (A := A) (q := q) K

set_option backward.isDefEq.respectTransparency false in
/-- Equality of free representatives in the zero component is detected by a
finite block stabilization, using the prescribed fraction homology localization. -/
theorem stageHomologyIntoComponent_eq_iff (hloc : homologyLocalization.{u})
    (A : ModuleCat.{u} ℤ) (q n m : ℕ)
    (x : ((SimplicialHomologySpec.singularHomology ℤ q).obj A).obj (BG (FiniteGL R n)))
    (y : ((SimplicialHomologySpec.singularHomology ℤ q).obj A).obj (BG (FiniteGL R m))) :
    stageHomologyIntoComponent R A q n x = stageHomologyIntoComponent R A q m y ↔
      ∃ (k : ℕ) (hn : n ≤ k) (hm : m ≤ k),
        (classifyingHomology A q).map (groupFunctor (blockGL (R := R) hn)).toCatHom x =
          (classifyingHomology A q).map (groupFunctor (blockGL (R := R) hm)).toCatHom y := by
  let H := classifyingHomology A q
  let Ht := (SimplicialHomologySpec.singularHomology ℤ q).obj A
  let J := Ht.map (componentInclusion R)
  let S (k : ℕ) := H.map (freeStage R k).toCatHom
  let C (k : ℕ) := H.map (freeCoreStage R k).toCatHom
  let D {i j : ℕ} (h : i ≤ j) := H.map (groupFunctor (blockGL (R := R) h)).toCatHom
  have hJ (k : ℕ) (z : H.obj (Cat.of (GroupCategory (FiniteGL R k)))) :
      J (stageHomologyIntoComponent R A q k z) = S k z :=
    congrArg (fun f : H.obj (Cat.of (GroupCategory (FiniteGL R k))) ⟶ _ => f z)
      (stageHomologyIntoComponent_comp R A q k)
  have hSD {i j : ℕ} (h : i ≤ j) (z : H.obj (Cat.of (GroupCategory (FiniteGL R i)))) :
      S i z = S j (D h z) :=
    congrArg (fun f : H.obj (Cat.of (GroupCategory (FiniteGL R i))) ⟶ _ => f z)
      (stageHomology_stabilization R A q h)
  have hDD {i j k : ℕ} (h : i ≤ j) (g : j ≤ k)
      (z : H.obj (Cat.of (GroupCategory (FiniteGL R i)))) :
      D g (D h z) = D (h.trans g) z := by
    have hfun : groupFunctor (blockGL (R := R) h) ⋙ groupFunctor (blockGL g) =
        groupFunctor (blockGL (h.trans g)) := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro P Q a
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      change blockGL g (blockGL h a) = blockGL (h.trans g) a
      exact DirectedSystem.map_map' (fun _ _ l => blockGL (R := R) l) h g a
    have hh : D h ≫ D g = D (h.trans g) := by
      change H.map _ ≫ H.map _ = H.map _
      rw [← H.map_comp]
      change H.map (groupFunctor (blockGL h) ⋙ groupFunctor (blockGL g)).toCatHom = _
      rw [hfun]
    exact congrArg (fun f : H.obj (Cat.of (GroupCategory (FiniteGL R i))) ⟶ _ => f z) hh
  rw [← (componentInclusion_homology_injective R A q).eq_iff, hJ, hJ]
  constructor
  · intro e
    let p := max n m
    let hn : n ≤ p := le_max_left _ _
    let hm : m ≤ p := le_max_right _ _
    let x' := D hn x
    let y' := D hm y
    have e' : S p x' = S p y' := (hSD hn x).symm.trans (e.trans (hSD hm y))
    let T := H.map (secondTranslation (freeObject R p)).toCatHom
    let I := H.map (inclusion (E := Projectives R)).toCatHom
    have hTD (z : H.obj (Cat.of (GroupCategory (FiniteGL R p)))) :
        T (S p z) = I (C p z) :=
      congrArg (fun f : H.obj (Cat.of (GroupCategory (FiniteGL R p))) ⟶ _ => f z)
        (stageHomology_clear_denominator R A q p)
    have ee : I (C p x') = I (C p y') :=
      (hTD x').symm.trans ((congrArg T e').trans (hTD y'))
    obtain ⟨a, ha⟩ := ((localization_at_free_classes R hloc A q).2 (C p x') (C p y')).mp ee
    let k := p + a
    let hp : p ≤ k := Nat.le_add_right _ _
    have hka : k - p = a := Nat.add_sub_cancel_left p a
    have hcore := coreHomology_block R A q hp
    dsimp only at hcore
    rw [hka] at hcore
    have hcore' (z : H.obj (Cat.of (GroupCategory (FiniteGL R p)))) :
        H.map (addCore (freeObject R a)).toCatHom (C p z) = C k (D hp z) :=
      congrArg (fun f : H.obj (Cat.of (GroupCategory (FiniteGL R p))) ⟶ _ => f z) hcore
    have eqk : D hp x' = D hp y' := freeCoreStage_homology_injective R A q k
      ((hcore' x').symm.trans (ha.trans (hcore' y')))
    exact ⟨k, hn.trans hp, hm.trans hp, (hDD hn hp x).symm.trans (eqk.trans (hDD hm hp y))⟩
  · rintro ⟨k, hn, hm, eqk⟩
    exact (hSD hn x).trans ((congrArg (S k) eqk).trans (hSD hm y).symm)

end StageEquality

section ScalarExtension

variable {S : Type u} [Ring S] [HasFiniteBiproducts (Projectives S)]

private theorem scalarFreePair (f : R →+* S) (n : ℕ) :
    (mapFractions (scalarProjectives R f)).obj (freePair R n) = freePair S n := by
  apply congrArg Slots.mk
  funext b
  cases b <;> exact scalarProjectives_free R f n

private theorem scalarFractions_mem_zero (f : R →+* S) (x : ZeroComponent R) :
    (classifyingSpace.map (mapFractions (scalarProjectives R f)).toCatHom).hom x.val ∈
      pathComponent (classifyingVertex (zeroPair S)) := by
  let F := mapFractions (scalarProjectives R f)
  let G := (classifyingSpace.map F.toCatHom).hom
  have h₀ : G (classifyingVertex (zeroPair R)) = classifyingVertex (zeroPair S) :=
    (Topology.basedClassifyingMap F (zeroPair R)).point.trans
      (congrArg (fun p => classifyingVertex p) (scalarFreePair R f 0))
  change Joined (classifyingVertex (zeroPair S)) (G x.val)
  rw [← h₀]
  exact x.property.map G.continuous

private def scalarZeroComponent (f : R →+* S) : BasedMap (zeroPoint R) (zeroPoint S) where
  map :=
    { toFun := fun x => ⟨_, scalarFractions_mem_zero R f x⟩
      continuous_toFun := (((classifyingSpace.map (mapFractions
        (scalarProjectives R f)).toCatHom).hom.continuous).comp continuous_subtype_val).subtype_mk _ }
  point := by
    apply Subtype.ext
    let F := mapFractions (scalarProjectives R f)
    exact (Topology.basedClassifyingMap F (zeroPair R)).point.trans
      (congrArg (fun p => classifyingVertex p) (scalarFreePair R f 0))

/-- Extension of scalars on the projective stabilization restricts to its
zero component, with the standard free-coordinate comparison. -/
def scalarExtension (f : R →+* S) : ScalarExtension R f where
  projectives := scalarProjectives R f
  additive := inferInstance
  tensorIso := scalarProjectives_tensor R f
  onFreeObjects := scalarProjectives_free R f
  onColumns := scalarProjectives_columns R f
  fractions := mapFractions (scalarProjectives R f)
  onObjects _ := rfl
  onArrows a := by
    change Slots.arrow (mapFractionRep (scalarProjectives R f) a) =
      𝟙 _ ≫ Slots.arrow (mapFractionRep (scalarProjectives R f) a) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  onZeroComponent := scalarZeroComponent R f
  componentComparison := rfl

end ScalarExtension

section FiniteNerves

omit [HasFiniteBiproducts (Projectives R)]

private abbrev Rank := ULift.{u} ℕ

set_option backward.isDefEq.respectTransparency false in
private def finiteGroupDiagram : Rank.{u} ⥤ Cat.{u,u} where
  obj n := Cat.of (GroupCategory (FiniteGL R n.down))
  map h := (groupFunctor (blockGL (R := R) h.le)).toCatHom
  map_id n := by
    apply Cat.Hom.ext
    change groupFunctor (blockGL (R := R) (le_refl n.down)) =
      𝟭 (GroupCategory (FiniteGL R n.down))
    refine CategoryTheory.Functor.ext (fun x => Subsingleton.elim _ _) ?_
    intro X Y a
    cases X
    cases Y
    change blockGL (le_refl n.down) a = 𝟙 _ ≫ a ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact DirectedSystem.map_self' (fun _ _ h => blockGL (R := R) h) a
  map_comp h k := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro X Y a
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (DirectedSystem.map_map' (fun _ _ l => blockGL (R := R) l) h.le k.le a).symm

set_option backward.isDefEq.respectTransparency false in
private def stableGroupCocone : Cocone (finiteGroupDiagram R) where
  pt := Cat.of (GroupCategory (StableGL R))
  ι.app n := (groupFunctor (StableGL.ofFinite n.down)).toCatHom
  ι.naturality i j h := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro X Y a
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact StableGL.ofFinite_blockGL h.le a

set_option backward.isDefEq.respectTransparency false in
private theorem stable_simplex_lifts (d : ℕ) (a : ComposableArrows (GroupCategory (StableGL R)) d) :
    ∃ (n : ℕ) (b : ComposableArrows (GroupCategory (FiniteGL R n)) d),
      b ⋙ groupFunctor (StableGL.ofFinite n) = a := by
  classical
  let I := Σ i : Fin (d + 1), Σ j : Fin (d + 1), i ⟶ j
  let : Finite I := inferInstance
  let : Fintype I := Fintype.ofFinite I
  have h (i : I) := StableGL.exists_ofFinite (a.map i.2.2 : StableGL R)
  choose r b hb using h
  let n := Finset.univ.sup r
  let l (i : I) : r i ≤ n := Finset.le_sup (Finset.mem_univ i)
  let m (i : I) : FiniteGL R n := blockGL (l i) (b i)
  have hm (i : I) : StableGL.ofFinite n (m i) = a.map i.2.2 :=
    (StableGL.ofFinite_blockGL (l i) (b i)).trans (hb i).symm
  let B : ComposableArrows (GroupCategory (FiniteGL R n)) d :=
    { obj := fun _ => groupObject _
      map := fun {i j} g => m ⟨i, j, g⟩
      map_id i := by
        change m ⟨i, i, 𝟙 i⟩ = 1
        apply StableGL.ofFinite_injective
        rw [hm, map_one]
        exact a.map_id _
      map_comp {i j k} f g := by
        change m ⟨i, k, f ≫ g⟩ = m ⟨j, k, g⟩ * m ⟨i, j, f⟩
        apply StableGL.ofFinite_injective
        rw [hm, map_mul, hm, hm]
        exact a.map_comp f g }
  refine ⟨n, B, CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) ?_⟩
  intro i j f
  cases a.obj i
  cases a.obj j
  change StableGL.ofFinite n (m ⟨i, j, f⟩) = 𝟙 _ ≫ a.map f ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact hm ⟨i, j, f⟩

set_option backward.isDefEq.respectTransparency false in
private theorem stable_simplex_injective (n d : ℕ) :
    Function.Injective (fun b : ComposableArrows (GroupCategory (FiniteGL R n)) d =>
      b ⋙ groupFunctor (StableGL.ofFinite n)) := by
  intro a b h
  refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) ?_
  intro i j f
  have he : StableGL.ofFinite n (a.map f) = StableGL.ofFinite n (b.map f) :=
    congrArg (fun t : ComposableArrows (GroupCategory (StableGL R)) d => (t.map f : StableGL R)) h
  have e : (a.map f : FiniteGL R n) = b.map f := StableGL.ofFinite_injective n he
  cases a.obj i
  cases a.obj j
  cases b.obj i
  cases b.obj j
  change (a.map f : FiniteGL R n) = 𝟙 _ ≫ b.map f ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  exact e

/-- Every finite simplex of the stable nerve comes from a finite rank, and the
canonical maps exhibit the stable nerve as the filtered colimit. -/
def stableNerveIsColimit : IsColimit (nerveFunctor.mapCocone (stableGroupCocone R)) := by
  let c := nerveFunctor.mapCocone (stableGroupCocone R)
  apply evaluationJointlyReflectsColimits
  intro d
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro a
    obtain ⟨n, b, hb⟩ := stable_simplex_lifts R d.unop.len a
    exact ⟨ULift.up n, b, hb.symm⟩
  · intro n a b e
    have h := stable_simplex_injective R n.down d.unop.len e
    exact ⟨n, 𝟙 n, by rw [h]⟩

end FiniteNerves

section ComponentHomology

open HomologicalComplex

private def componentFiber (X : TopCat.{u}) (c : PiZero X) : Set X :=
  fun x => ZerothHomotopy.mk x = c

private abbrev componentSpace (X : TopCat.{u}) (c : PiZero X) :=
  TopCat.of (componentFiber X c)

private abbrev componentLeg (X : TopCat.{u}) (c : PiZero X) : componentSpace X c ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

private def componentsHomeomorph (X : TopCat.{u})
    (hc : ∀ c : PiZero X, IsOpen (componentFiber X c)) :
    (Σ c : PiZero X, componentSpace X c) ≃ₜ X := by
  let e : (Σ c : PiZero X, componentSpace X c) ≃ X :=
    { toFun := fun p => p.2.val
      invFun := fun x => ⟨ZerothHomotopy.mk x, ⟨x, rfl⟩⟩
      left_inv := by rintro ⟨c, x, rfl⟩; rfl
      right_inv _ := rfl }
  refine e.toHomeomorphOfContinuousOpen (continuous_sigma (fun _ => continuous_subtype_val)) ?_
  intro U hU
  have eq : e '' U = ⋃ c : PiZero X, (fun z : componentSpace X c => z.val) ''
      ((@Sigma.mk (PiZero X) (fun i => componentSpace X i) c) ⁻¹' U) := by
    ext x
    constructor
    · rintro ⟨⟨c, z⟩, hz, rfl⟩
      exact Set.mem_iUnion.mpr ⟨c, z, hz, rfl⟩
    · intro hx
      obtain ⟨c, z, hz, rfl⟩ := Set.mem_iUnion.mp hx
      exact ⟨⟨c, z⟩, hz, rfl⟩
  rw [eq]
  exact isOpen_iUnion fun c =>
    (hc c).isOpenEmbedding_subtypeVal.isOpenMap _ (isOpen_sigma_iff.mp hU c)

private theorem realization_component_fiber_isOpen (X : SSet.{u}) (c : PiZero (realization.obj X)) :
    IsOpen (componentFiber (realization.obj X) c) := by
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
  convert (isClopen_realization_component x).2 using 1
  ext t
  exact ⟨fun h => Quotient.exact (s := pathSetoid _) h.symm,
    fun h => (Quotient.sound (s := pathSetoid _) h).symm⟩

private abbrev unnormalizedSingular (A : ModuleCat.{u} ℤ) (q : ℕ) :=
  P202Specs.SingularChains.chainFunctor ℤ A ⋙ homologyFunctor _ _ q

private def singularNormalizationIso (A : ModuleCat.{u} ℤ) (q : ℕ) :
    (SimplicialHomologySpec.singularHomology ℤ q).obj A ≅
      unnormalizedSingular A q := by
  let L := TopCat.toSSet ⋙
    (SimplicialObject.whiskering _ _).obj (P202Specs.SingularChains.finsuppFunctor ℤ A)
  let ι := Functor.whiskerLeft L (AlgebraicTopology.inclusionOfMooreComplex _)
  let H := homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) q
  let e : (SimplicialHomologySpec.singularHomology ℤ q).obj A ⟶
      unnormalizedSingular A q := Functor.whiskerRight ι H
  haveI (X : TopCat.{u}) : IsIso (e.app X) := by
    have hι : QuasiIso (ι.app X) :=
      AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex.quasiIso_hom
    exact (isoOfQuasiIsoAt (ι.app X) q).isIso_hom
  exact NatIso.ofComponents (fun X => asIso (e.app X)) (fun f => e.naturality f)

set_option backward.isDefEq.respectTransparency false in
private def unnormalizedHomologyCoproduct (A : ModuleCat.{u} ℤ) (q : ℕ)
    {I : Type u} (X : I → TopCat.{u}) :
    IsColimit ((unnormalizedSingular A q).mapCocone (TopCat.sigmaCofan X)) := by
  let : HasExactColimitsOfShape (Discrete I) (ModuleCat.{u} ℤ) :=
    P202.OrdinaryHomologyAxioms.moduleExactCoproducts (I := I) ℤ
  let K := P202Specs.SingularChains.chainFunctor ℤ A
  let c := K.mapCocone (TopCat.sigmaCofan X)
  have hc : IsColimit c :=
    (isColimitMapCoconeCofanMkEquiv K X (TopCat.sigmaι X)).symm
      (P202.OrdinaryHomologyAxioms.chainIsColimit X ℤ A)
  exact P202.OrdinaryHomologyAxioms.complexHomologyIsColimit _ _ hc q

set_option backward.isDefEq.respectTransparency false in
private def singularHomologyCoproduct (A : ModuleCat.{u} ℤ) (q : ℕ)
    {I : Type u} (X : I → TopCat.{u}) :
    IsColimit (((SimplicialHomologySpec.singularHomology ℤ q).obj A).mapCocone
      (TopCat.sigmaCofan X)) := by
  let H := (SimplicialHomologySpec.singularHomology ℤ q).obj A
  let K := unnormalizedSingular A q
  let e := singularNormalizationIso A q
  let D := Discrete.functor X
  let s := TopCat.sigmaCofan X
  let c := (Cocone.precompose (Functor.isoWhiskerLeft D e).hom).obj (K.mapCocone s)
  let hc : IsColimit c := (IsColimit.precomposeHomEquiv (Functor.isoWhiskerLeft D e) _).2
    (unnormalizedHomologyCoproduct A q X)
  refine IsColimit.ofIsoColimit hc (Cocone.ext (e.symm.app s.pt) (fun j => ?_))
  change (e.hom.app (D.obj j) ≫ K.map (s.ι.app j)) ≫ e.inv.app s.pt = H.map (s.ι.app j)
  have h : K.map (s.ι.app j) ≫ e.inv.app s.pt = e.inv.app (D.obj j) ≫ H.map (s.ι.app j) :=
    e.inv.naturality (s.ι.app j)
  rw [Category.assoc, h, Iso.hom_inv_id_app_assoc]

/-- Homology of a realization is the direct sum of the homology of its path components,
using their actual inclusion maps. -/
def realizationComponentHomologyIsColimit (A : ModuleCat.{u} ℤ) (q : ℕ) (X : SSet.{u}) :
    let Y := realization.obj X
    let H := (SimplicialHomologySpec.singularHomology ℤ q).obj A
    IsColimit (Cofan.mk (H.obj Y) (fun c : PiZero Y => H.map (componentLeg Y c))) := by
  intro Y H
  let X' := componentSpace Y
  let e : TopCat.of (Σ c, X' c) ≅ Y :=
    TopCat.isoOfHomeo (componentsHomeomorph Y (realization_component_fiber_isOpen X))
  have hc : IsColimit (Cofan.mk (H.obj (TopCat.of (Σ i, X' i)))
      (fun i => H.map (TopCat.sigmaι X' i))) :=
    (isColimitMapCoconeCofanMkEquiv _ _ _)
      (singularHomologyCoproduct A q X')
  exact hc.ofIsoColimit (Cocone.ext (H.mapIso e) (fun j => by
    change H.map (TopCat.sigmaι X' j.as) ≫ H.map e.hom = H.map (componentLeg Y j.as)
    rw [← H.map_comp]
    rfl))

end ComponentHomology

section CoreComponents

open private realizationChart realizationChart_zero realizationChart_map
  realizationLift realizationLift_chart realizationChart_continuous_iff realizationChart_naturality
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private abbrev CoreSpace := classifyingSpace.obj (Cat.of (Core (Projectives R)))

private def classOnSimplex {d : SimplexCategory} (a : (nerve (Core (Projectives R))).obj (op d)) :
    IsoClasses (Projectives R) := isoClass (a.obj 0).of

omit [HasFiniteBiproducts (Projectives R)] in
private theorem classOnSimplex_map {d e : SimplexCategory} (φ : e ⟶ d)
    (a : (nerve (Core (Projectives R))).obj (op d)) :
    classOnSimplex R ((nerve (Core (Projectives R))).map φ.op a) = classOnSimplex R a := by
  change isoClass (a.obj (φ.toOrderHom 0)).of = isoClass (a.obj 0).of
  exact isoClass_eq.mpr ⟨(a.map (homOfLE (Fin.zero_le (φ.toOrderHom 0)))).iso.symm⟩

private def classOnCoreSpace : CoreSpace R → IsoClasses (Projectives R) :=
  realizationLift (nerve (Core (Projectives R))) (fun a _ => classOnSimplex R a)
    (fun φ a _ => classOnSimplex_map R φ a)

omit [HasFiniteBiproducts (Projectives R)] in
private theorem classOnCoreSpace_chart {d : SimplexCategory}
    (a : (nerve (Core (Projectives R))).obj (op d)) (t : StdSimplex ℝ (Fin (d.len + 1))) :
    classOnCoreSpace R (realizationChart a t) = classOnSimplex R a :=
  realizationLift_chart _ _ a t

set_option maxHeartbeats 600000 in
omit [HasFiniteBiproducts (Projectives R)] in
private theorem classOnCoreSpace_vertex (P : Projectives R) :
    classOnCoreSpace R (classifyingVertex (⟨P⟩ : Core (Projectives R))) = isoClass P := by
  let X := nerve (Core (Projectives R))
  let a : X _⦋0⦌ := nerveEquiv.symm (⟨P⟩ : Core (Projectives R))
  let t : StdSimplex ℝ (Fin 1) := StdSimplex.single 0
  have h : classOnCoreSpace R (realizationChart (X := X) a t) = isoClass P :=
    classOnCoreSpace_chart R (d := ⦋0⦌) a t
  have hv : realizationChart (X := X) a t = vertex a := realizationChart_zero a t
  rw [hv] at h
  exact h

omit [HasFiniteBiproducts (Projectives R)] in
private theorem classOnCoreSpace_eq_of_joined {x y : CoreSpace R} (h : Joined x y) :
    classOnCoreSpace R x = classOnCoreSpace R y := by
  let : TopologicalSpace (IsoClasses (Projectives R)) := ⊥
  let : DiscreteTopology (IsoClasses (Projectives R)) := ⟨rfl⟩
  let : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected
      ⟨0, by simp⟩)
  have hf : Continuous (classOnCoreSpace R) := by
    apply (realizationChart_continuous_iff _ _).2
    intro d a
    have hw : classOnCoreSpace R ∘ realizationChart a = fun _ => classOnSimplex R a :=
      funext (classOnCoreSpace_chart R a)
    rw [hw]
    exact continuous_const
  have hR := (isPathConnected_range (h.somePath.map hf).continuous).isConnected.isPreconnected.subsingleton
  exact hR ⟨0, (h.somePath.map hf).source⟩ ⟨1, (h.somePath.map hf).target⟩

private theorem classifying_point_joined_vertex {C : Type u} [SmallCategory C]
    (x : classifyingSpace.obj (Cat.of C)) : ∃ P : C, Joined (classifyingVertex P) x := by
  let X := nerve C
  obtain ⟨d, a, ⟨t⟩, rfl⟩ := Topology.exists_simplexMap_eq X x
  let φ : ⦋0⦌ ⟶ d := SimplexCategory.const _ _ 0
  let b := X.map φ.op a
  let P := nerveEquiv b
  have hv : realizationChart a ((StdSimplex.single (0 : Fin 1)).map φ) =
      classifyingVertex P := by
    rw [← realizationChart_map, realizationChart_zero]
    exact congrArg (fun a : X _⦋0⦌ => vertex a) (nerveEquiv.symm_apply_apply b).symm
  refine ⟨P, ?_⟩
  rw [← hv]
  exact (PathConnectedSpace.joined _ t).map (realizationChart a).continuous

private abbrev CoreOfClass (c : IsoClasses (Projectives R)) : ObjectProperty (Core (Projectives R)) :=
  fun P => isoClass P.of = c

private def coreOfClassNerve (c : IsoClasses (Projectives R)) :
    (nerve (Core (Projectives R))).Subcomplex where
  obj _ := fun a => classOnSimplex R a = c
  map φ := fun a ha => (classOnSimplex_map R φ.unop a).trans ha

private def coreOfClassNerveIso (c : IsoClasses (Projectives R)) :
    nerve ((CoreOfClass R c).FullSubcategory) ≅ (coreOfClassNerve R c : SSet.{u}) := by
  let F := (CoreOfClass R c).ι
  let φ : nerve ((CoreOfClass R c).FullSubcategory) ⟶ (coreOfClassNerve R c : SSet.{u}) :=
    Subfunctor.lift (nerveMap F) (by
      intro d a ha
      obtain ⟨b, rfl⟩ := ha
      exact (b.obj 0).property)
  have h : IsIso φ := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    constructor
    · intro a b h
      have e : a ⋙ F = b ⋙ F := congrArg Subtype.val h
      have eo (j) : a.obj j = b.obj j := by
        have w : (a.obj j).obj = (b.obj j).obj := CategoryTheory.Functor.congr_obj e j
        cases ha : a.obj j
        cases hb : b.obj j
        rw [ha, hb] at w
        cases w
        rfl
      refine CategoryTheory.Functor.ext eo (fun i j g => ?_)
      apply F.map_injective
      simp only [F.map_comp, eqToHom_map]
      exact CategoryTheory.Functor.congr_hom e g
    · rintro ⟨a, ha⟩
      let b : (nerve ((CoreOfClass R c).FullSubcategory)).obj d :=
        { obj := fun j => ⟨a.obj j,
            (isoClass_eq.mpr ⟨(a.map (homOfLE (Fin.zero_le j))).iso.symm⟩).trans ha⟩
          map g := ObjectProperty.homMk (a.map g)
          map_id j := F.map_injective (a.map_id _)
          map_comp f g := F.map_injective (a.map_comp _ _) }
      exact ⟨b, Subtype.ext (by rfl)⟩
  exact asIso φ


private abbrev coreVertexDegree (P : Projectives R) : PiZero (CoreSpace R) :=
  ZerothHomotopy.mk (classifyingVertex (⟨P⟩ : Core (Projectives R)))

omit [HasFiniteBiproducts (Projectives R)] in
private theorem classOnCoreSpace_mem_component (P : Projectives R) (x : CoreSpace R) :
    classOnCoreSpace R x = isoClass P ↔ x ∈ componentFiber (CoreSpace R) (coreVertexDegree R P) := by
  constructor
  · intro hx
    obtain ⟨Q, hQ⟩ := classifying_point_joined_vertex x
    have hqp := classOnCoreSpace_eq_of_joined R hQ
    rw [classOnCoreSpace_vertex, hx] at hqp
    obtain ⟨e⟩ := isoClass_eq.mp hqp
    have ht : Joined (classifyingVertex (⟨P⟩ : Core (Projectives R))) (classifyingVertex Q) :=
      ⟨Topology.classifyingEdge ⟨e.symm⟩⟩
    exact Quotient.sound (s := pathSetoid _) (ht.trans hQ).symm
  · intro hx
    have h : Joined x (classifyingVertex (⟨P⟩ : Core (Projectives R))) :=
      Quotient.exact (s := pathSetoid _) hx
    exact (classOnCoreSpace_eq_of_joined R h).trans (classOnCoreSpace_vertex R P)

omit [HasFiniteBiproducts (Projectives R)] in
private theorem realizedCoreOfClass_range (P : Projectives R) :
    Set.range (realization.map (coreOfClassNerve R (isoClass P)).ι).hom =
      componentFiber (CoreSpace R) (coreVertexDegree R P) := by
  let X := nerve (Core (Projectives R))
  let A := coreOfClassNerve R (isoClass P)
  ext x
  change x ∈ Set.range (realization.map A.ι).hom ↔
    (x : CoreSpace R) ∈ componentFiber (CoreSpace R) (coreVertexDegree R P)
  refine Iff.trans ?_ (classOnCoreSpace_mem_component R P x)
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨d, a, ⟨t⟩, rfl⟩ := Topology.exists_simplexMap_eq (A : SSet) z
    change classOnCoreSpace R (realization.map A.ι (realizationChart a t)) = _
    rw [realizationChart_naturality, classOnCoreSpace_chart]
    exact a.property
  · intro hx
    obtain ⟨d, a, ⟨t⟩, rfl⟩ := Topology.exists_simplexMap_eq X x
    have hw : classOnSimplex R a = isoClass P :=
      (classOnCoreSpace_chart R a t).symm.trans hx
    refine ⟨realizationChart (X := (A : SSet)) ⟨a, hw⟩ t, ?_⟩
    rw [realizationChart_naturality]
    rfl

private def realizedCoreOfClass (P : Projectives R) :
    classifyingSpace.obj (Cat.of ((CoreOfClass R (isoClass P)).FullSubcategory)) ≅
      componentSpace (CoreSpace R) (coreVertexDegree R P) :=
  realization.mapIso (coreOfClassNerveIso R (isoClass P)) ≪≫
    TopCat.isoOfHomeo
      ((Topology.realizationSubcomplexClosedEmbedding
        (coreOfClassNerve R (isoClass P))).isEmbedding.toHomeomorph.trans
          (Homeomorph.setCongr (realizedCoreOfClass_range R P)))

omit [HasFiniteBiproducts (Projectives R)] in
private theorem realizedCoreOfClass_inclusion (P : Projectives R) :
    (realizedCoreOfClass R P).hom ≫ componentLeg (CoreSpace R) (coreVertexDegree R P) =
      classifyingSpace.map (CoreOfClass R (isoClass P)).ι.toCatHom := by
  change realization.map (coreOfClassNerveIso R (isoClass P)).hom ≫
    realization.map (coreOfClassNerve R (isoClass P)).ι = _
  rw [← realization.map_comp]
  rfl

private def freeCoreStageInClass (n : ℕ) :
    GroupCategory (FiniteGL R n) ⥤ (CoreOfClass R (isoClass (freeObject R n))).FullSubcategory :=
  (CoreOfClass R (isoClass (freeObject R n))).lift (freeCoreStage R n) (fun _ => rfl)

private instance freeCoreStageInClass_isEquivalence (n : ℕ) :
    (freeCoreStageInClass R n).IsEquivalence where
  full := ⟨fun g => ⟨(freeAutEquiv R n).symm g.hom.iso, by
    apply ObjectProperty.hom_ext
    apply Core.hom_ext
    exact congrArg Iso.hom ((freeAutEquiv R n).apply_symm_apply g.hom.iso)⟩⟩
  faithful := ⟨fun h => (freeAutEquiv R n).injective
    (congrArg (fun g => g.hom.iso) h)⟩
  essSurj := ⟨fun Q => ⟨groupObject _, (isoClass_eq.mp Q.property).map
    (fun e => ObjectProperty.isoMk (CoreOfClass R _) (Core.isoMk e.symm))⟩⟩

private theorem classifying_map_homology_isIso {X Y : TopCat.{u}} (f : X ⟶ Y)
    (h : P202Specs.Topology.HasHomotopyInverse f.hom) (A : ModuleCat.{u} ℤ) (q : ℕ) :
    IsIso (((SimplicialHomologySpec.singularHomology ℤ q).obj A).map f) := by
  let H := (SimplicialHomologySpec.singularHomology ℤ q).obj A
  obtain ⟨g, ⟨l⟩, ⟨r⟩⟩ := h
  let g' : Y ⟶ X := TopCat.ofHom g
  refine ⟨H.map g', ?_, ?_⟩
  · rw [← H.map_comp, ← H.map_id]
    exact homology_homotopic (A := A) (q := q) (f := f ≫ g') (g := 𝟙 _) l
  · rw [← H.map_comp, ← H.map_id]
    exact homology_homotopic (A := A) (q := q) (f := g' ≫ f) (g := 𝟙 _) r

omit [HasFiniteBiproducts (Projectives R)] in
/-- Each free component of the core has the homology of the actual finite stage,
via the column action of its matrices. -/
theorem freeCoreStage_component_homology (A : ModuleCat.{u} ℤ) (q n : ℕ)
    (x : ((SimplicialHomologySpec.singularHomology ℤ q).obj A).obj
      (componentSpace (CoreSpace R) (coreVertexDegree R (freeObject R n)))) :
    ∃ y : ((SimplicialHomologySpec.singularHomology ℤ q).obj A).obj (BG (FiniteGL R n)),
      (classifyingHomology A q).map (freeCoreStage R n).toCatHom y =
        ((SimplicialHomologySpec.singularHomology ℤ q).obj A).map
          (componentLeg (CoreSpace R) (coreVertexDegree R (freeObject R n))) x := by
  let H := (SimplicialHomologySpec.singularHomology ℤ q).obj A
  let F := freeCoreStageInClass R n
  let f := classifyingSpace.map F.toCatHom
  let e := realizedCoreOfClass R (freeObject R n)
  let : IsIso (H.map f) :=
    classifying_map_homology_isIso f (Topology.classifyingEquivalence F.asEquivalence) A q
  let j := componentLeg (CoreSpace R) (coreVertexDegree R (freeObject R n))
  let y := (inv (H.map f)) (H.map e.inv x)
  refine ⟨y, ?_⟩
  have w : (classifyingHomology A q).map (freeCoreStage R n).toCatHom =
      H.map f ≫ H.map e.hom ≫ H.map j := by
    rw [← H.map_comp, realizedCoreOfClass_inclusion, ← H.map_comp, ← classifyingSpace.map_comp]
    rfl
  rw [w]
  change H.map j (H.map e.hom (H.map f (inv (H.map f) (H.map e.inv x)))) = H.map j x
  congr 1
  have h₁ := congrArg (fun k : H.obj (classifyingSpace.obj (Cat.of ((CoreOfClass R (isoClass (freeObject R n))).FullSubcategory))) ⟶ _ => k (H.map e.inv x))
    (IsIso.inv_hom_id (H.map f))
  have h₂ := congrArg (fun k : H.obj (componentSpace (CoreSpace R) (coreVertexDegree R (freeObject R n))) ⟶ _ => k x)
    (show H.map e.inv ≫ H.map e.hom = 𝟙 _ by rw [← H.map_comp, e.inv_hom_id, H.map_id])
  exact (congrArg (H.map e.hom) h₁).trans h₂
end CoreComponents

section StageSurjectivity

private abbrev singularH (A : ModuleCat.{u} ℤ) (q : ℕ) :=
  (SimplicialHomologySpec.singularHomology ℤ q).obj A

private def mapComponent {X Y : TopCat.{u}} (f : X ⟶ Y) (c : PiZero X) {d : PiZero Y}
    (h : piZeroMap f.hom c = d) : componentSpace X c ⟶ componentSpace Y d :=
  TopCat.ofHom ⟨fun x => ⟨f.hom x.val, (congrArg (piZeroMap f.hom) x.property).trans h⟩,
    (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem homology_mapComponent_leg (H : TopCat.{u} ⥤ ModuleCat.{u} ℤ)
    {X Y : TopCat.{u}} (f : X ⟶ Y) (c : PiZero X) {d : PiZero Y}
    (h : piZeroMap f.hom c = d) :
    H.map (componentLeg X c) ≫ H.map f =
      H.map (mapComponent f c h) ≫ H.map (componentLeg Y d) := by
  rw [← H.map_comp, ← H.map_comp]
  rfl

private abbrev zeroFractionClass : PiZero (FractionSpace R) := component (zeroPair R)

private def zeroComponentIso :
    TopCat.of (ZeroComponent R) ≅ componentSpace (FractionSpace R) (zeroFractionClass R) where
  hom := TopCat.ofHom ⟨fun x => ⟨x.val, Quotient.sound (s := pathSetoid _) x.property.symm⟩,
    continuous_subtype_val.subtype_mk _⟩
  inv := TopCat.ofHom ⟨fun x => ⟨x.val, (Quotient.exact (s := pathSetoid _) x.property).symm⟩,
    continuous_subtype_val.subtype_mk _⟩
  hom_inv_id := by ext x; rfl
  inv_hom_id := by ext x; rfl

omit [HasFiniteBiproducts (Projectives R)] in
private theorem coreComponent_hasVertex (i : PiZero (CoreSpace R)) :
    ∃ P : Projectives R, coreVertexDegree R P = i := by
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective i
  obtain ⟨P, hP⟩ := classifying_point_joined_vertex x
  exact ⟨P.of, Quotient.sound (s := pathSetoid _) hP⟩

private theorem coreComponent_add_to_free (A : ModuleCat.{u} ℤ) (q a k : ℕ)
    (P : Projectives R) (e : freeObject R a ⊞ P ≅ freeObject R k)
    (x : (singularH A q).obj (componentSpace (CoreSpace R) (coreVertexDegree R P))) :
    ∃ w : (singularH A q).obj (BG (FiniteGL R k)),
      (classifyingHomology A q).map (freeCoreStage R k).toCatHom w =
        (classifyingHomology A q).map (addCore (freeObject R a)).toCatHom
          ((singularH A q).map (componentLeg (CoreSpace R) (coreVertexDegree R P)) x) := by
  let F := addCore (freeObject R a)
  let f := classifyingSpace.map F.toCatHom
  let H := singularH A q
  have hf : piZeroMap f.hom (coreVertexDegree R P) = coreVertexDegree R (freeObject R k) := by
    change ZerothHomotopy.mk (f.hom (classifyingVertex (⟨P⟩ : Core (Projectives R)))) = _
    have he : f.hom (classifyingVertex (⟨P⟩ : Core (Projectives R))) =
        classifyingVertex (F.obj ⟨P⟩) := (Topology.basedClassifyingMap F ⟨P⟩).point
    rw [he]
    exact Quotient.sound (s := pathSetoid _) ⟨Topology.classifyingEdge ⟨e⟩⟩
  obtain ⟨w, hw⟩ := freeCoreStage_component_homology R A q k
    (H.map (mapComponent f _ hf) x)
  refine ⟨w, hw.trans ?_⟩
  exact congrArg (fun g : H.obj (componentSpace (CoreSpace R) (coreVertexDegree R P)) ⟶ _ =>
    g x) (homology_mapComponent_leg H f _ hf).symm

private abbrev coreHomologyInclusion (A : ModuleCat.{u} ℤ) (q : ℕ) :=
  (classifyingHomology A q).map (inclusion (E := Projectives R)).toCatHom

private abbrev coreHomologyTranslation (A : ModuleCat.{u} ℤ) (q : ℕ) (P : Projectives R) :=
  (classifyingHomology A q).map (addCore P).toCatHom

private abbrev fractionHomologyTranslation (A : ModuleCat.{u} ℤ) (q : ℕ) (P : Projectives R) :=
  (classifyingHomology A q).map (secondTranslation P).toCatHom

private theorem translationHomology_facts (h : homologyLocalization.{u})
    (A : ModuleCat.{u} ℤ) (q : ℕ) :
    (∀ P : Projectives R, Function.Bijective (fractionHomologyTranslation R A q P)) ∧
    (∀ P Q T : Projectives R, isoClass P + isoClass Q = isoClass T →
      fractionHomologyTranslation R A q Q ≫ fractionHomologyTranslation R A q P =
        fractionHomologyTranslation R A q T) ∧
    (∀ P : Projectives R, coreHomologyInclusion R A q ≫ fractionHomologyTranslation R A q P =
      coreHomologyTranslation R A q P ≫ coreHomologyInclusion R A q) := by
  obtain ⟨ρ, σ, hρ, hσ, F, hF, hloc⟩ := h (E := Projectives R) A q
  let := representationModule _ ρ
  let := representationModule _ σ
  let := hloc
  have core_action (P : Projectives R) (x : CoreHomology (E := Projectives R) A q) :
      classElement R P • x = coreHomologyTranslation R A q P x := by
    rw [classElement_smul, hρ]
  have fraction_action (P : Projectives R) (x : FractionHomology (E := Projectives R) A q) :
      classElement R P • x = fractionHomologyTranslation R A q P x := by
    rw [classElement_smul, hσ]
  refine ⟨fun P => ?_, fun P Q T hP => ?_, fun P => ?_⟩
  · let s : classDenominators (Projectives R) := ⟨classElement R P, ⟨_, rfl⟩⟩
    have hs := (Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units F s)
    change Function.Bijective (fun x => classElement R P • x) at hs
    simpa only [fraction_action] using hs
  · have hw : classElement R P * classElement R Q = classElement R T := by
      unfold classElement
      rw [← map_mul]
      exact congrArg (MonoidAlgebra.of ℤ _ ∘ Multiplicative.ofAdd) hP
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change fractionHomologyTranslation R A q P (fractionHomologyTranslation R A q Q x) =
      fractionHomologyTranslation R A q T x
    rw [← fraction_action, ← fraction_action, ← mul_smul, hw, fraction_action]
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change fractionHomologyTranslation R A q P (coreHomologyInclusion R A q x) =
      coreHomologyInclusion R A q (coreHomologyTranslation R A q P x)
    rw [← fraction_action, ← core_action]
    change classElement R P • ((classifyingHomology A q).map (inclusion (E := Projectives R)).toCatHom x) =
      (classifyingHomology A q).map (inclusion (E := Projectives R)).toCatHom (classElement R P • x)
    rw [← hF, ← hF, map_smul]

private theorem stageHomologyIntoComponent_stabilization (A : ModuleCat.{u} ℤ) (q : ℕ)
    {n m : ℕ} (h : n ≤ m) :
    (classifyingHomology A q).map (groupFunctor (blockGL (R := R) h)).toCatHom ≫
      stageHomologyIntoComponent R A q m = stageHomologyIntoComponent R A q n := by
  let H := singularH A q
  have : Mono (H.map (componentInclusion R)) :=
    ConcreteCategory.mono_of_injective _ (componentInclusion_homology_injective R A q)
  apply (cancel_mono (H.map (componentInclusion R))).mp
  rw [Category.assoc, stageHomologyIntoComponent_comp, stageHomologyIntoComponent_comp]
  exact (stageHomology_stabilization R A q h).symm

set_option backward.isDefEq.respectTransparency false in
/-- Clearing a free denominator of a class in the zero component leaves only
numerators of the corresponding completed degree. These summands enter the
free sequence after further free addition. -/
theorem stageHomologyIntoComponent_surjective (hcomp : componentCompletion.{u})
    (hloc : homologyLocalization.{u}) (A : ModuleCat.{u} ℤ) (q : ℕ)
    (y : (singularH A q).obj (TopCat.of (ZeroComponent R))) :
    ∃ (n : ℕ) (w : (singularH A q).obj (BG (FiniteGL R n))),
      stageHomologyIntoComponent R A q n w = y := by
  let H := singularH A q
  let S₀ := CoreSpace R
  let Y := FractionSpace R
  let I := classifyingSpace.map (inclusion (E := Projectives R)).toCatHom
  let TSpace (n : ℕ) := classifyingSpace.map (secondTranslation (freeObject R n)).toCatHom
  let c := completionKZeroEquiv R
  let e : PiZero Y → Specs.KZero R := c ∘ (hcomp (E := Projectives R)).choose
  let r := Specs.KZero.freeClass R
  let j₀ := zeroFractionClass R
  let E₀ := H.mapIso (zeroComponentIso R)
  let U (i : PiZero S₀) := H.map (componentLeg S₀ i)
  let V (j : PiZero Y) := H.map (componentLeg Y j)
  let C (n : ℕ) := H.obj (BG (FiniteGL R n))
  let J (n : ℕ) : C n ⟶ H.obj (componentSpace Y j₀) :=
    stageHomologyIntoComponent R A q n ≫ E₀.hom
  have hzero : e j₀ = 0 := by
    change c (completedDegree R hcomp (zeroPoint R).val) = 0
    rw [completedDegree_zeroComponent, map_zero]
  have hr (n : ℕ) : c (MonoidCompletion.of (isoClass (freeObject R n))) = n • r :=
    completionKZeroEquiv_free R n
  have hI (n : ℕ) : J n ≫ V j₀ = (classifyingHomology A q).map (freeStage R n).toCatHom := by
    change (stageHomologyIntoComponent R A q n ≫ H.map (zeroComponentIso R).hom) ≫
      H.map (componentLeg Y j₀) = _
    rw [Category.assoc, ← H.map_comp]
    exact stageHomologyIntoComponent_comp R A q n
  obtain ⟨hbij, hmul, heq⟩ := translationHomology_facts R hloc A q
  let T (n : ℕ) : H.obj Y ≃ₗ[ℤ] H.obj Y :=
    LinearEquiv.ofBijective (H.map (TSpace n)).hom (hbij (freeObject R n))
  have hT (n : ℕ) (z : H.obj Y) : T n z = H.map (TSpace n) z := rfl
  have hTmul (m a : ℕ) (b : H.obj Y) : T (m + a) b = T a (T m b) := by
    have h : isoClass (freeObject R a) + isoClass (freeObject R m) =
        isoClass (freeObject R (m + a)) := by
      rw [isoClass_free_rank R a, isoClass_free_rank R m, isoClass_free_rank R (m + a),
        add_nsmul, add_comm]
    exact congrArg (fun f : H.obj Y ⟶ H.obj Y => f b)
      (hmul (freeObject R a) (freeObject R m) _ h).symm
  have hJ (n : ℕ) (z : C n) :
      T n (V j₀ (J n z)) =
        H.map I ((classifyingHomology A q).map (freeCoreStage R n).toCatHom z) := by
    have h := congrArg (fun f : C n ⟶ H.obj Y => f z)
      (congrArg (fun f => f ≫ H.map (TSpace n)) (hI n))
    exact h.trans (congrArg (fun f : C n ⟶ H.obj Y => f z)
      (stageHomology_clear_denominator R A q n))
  have hU := realizationComponentHomologyIsColimit A q (nerve (Core (Projectives R)))
  have hV := realizationComponentHomologyIsColimit A q (nerve (ProjectiveFractions R))
  have hsurj := GradedLocalization.stageSurjectivity U V hU hV
    (e ∘ piZeroMap I.hom) e r j₀ hzero (H.map I) T C J
      (fun i => ⟨piZeroMap I.hom i, rfl, H.map (mapComponent I i rfl),
        homology_mapComponent_leg H I i rfl⟩) hTmul
  have htranslate (n : ℕ) (j : PiZero Y) :
      ∃ k, e k = e j + n • r ∧
        ∃ t, V j ≫ ModuleCat.ofHom (T n).toLinearMap = t ≫ V k := by
    refine ⟨piZeroMap (TSpace n).hom j, ?_, H.map (mapComponent (TSpace n) j rfl),
      homology_mapComponent_leg H (TSpace n) j rfl⟩
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective j
    change c (completedDegree R hcomp ((TSpace n).hom x)) =
      c (completedDegree R hcomp x) + n • r
    rw [completedDegree_secondTranslation, map_add, hr, add_comm]
  have hmono : Monotone (fun n => LinearMap.range (J n).hom) := by
    intro n m h x hx
    obtain ⟨z, rfl⟩ := hx
    refine ⟨(classifyingHomology A q).map (groupFunctor (blockGL (R := R) h)).toCatHom z, ?_⟩
    have hmaps :
        (classifyingHomology A q).map (groupFunctor (blockGL (R := R) h)).toCatHom ≫ J m = J n := by
      dsimp only [J]
      rw [← Category.assoc, stageHomologyIntoComponent_stabilization]
    exact congrArg (fun f : C n ⟶ H.obj (componentSpace Y j₀) => f z) hmaps
  have hstage (m : ℕ) (i : PiZero S₀) (hi : e (piZeroMap I.hom i) = m • r)
      (x : (H.obj (componentSpace S₀ i))) :
      ∃ (a : ℕ) (w : C (m + a)), T a (H.map I (U i x)) = T (m + a) (V j₀ (J (m + a) w)) := by
    obtain ⟨P, rfl⟩ := coreComponent_hasVertex R i
    have hP : MonoidCompletion.of (isoClass P) =
        MonoidCompletion.of (isoClass (freeObject R m)) :=
      c.injective ((congrArg c (completedDegree_core_vertex R hcomp P)).symm.trans
        (hi.trans (hr m).symm))
    obtain ⟨a, ha⟩ := exists_common_free_stage R freeStability (fun _ : Unit => P) m (fun _ => hP)
    obtain ⟨b⟩ := ha ()
    obtain ⟨w, hw⟩ := coreComponent_add_to_free R A q a (m + a) P b x
    refine ⟨a, w, ?_⟩
    rw [hJ, hw, hT]
    exact congrArg (fun f : H.obj S₀ ⟶ H.obj Y => f (U (coreVertexDegree R P) x))
      (heq (freeObject R a))
  obtain ⟨n, w, hw⟩ := hsurj htranslate hmono (fun y => (localization_at_free_classes R hloc A q).1
    (V j₀ y)) hstage (E₀.hom y)
  exact ⟨n, w, (ConcreteCategory.bijective_of_isIso E₀.hom).1 hw⟩

end StageSurjectivity

section StableComparison

private abbrev telescopeStableMap : BasedMap (telescopePoint R) (stablePoint R) :=
  Topology.basedClassifyingMap (toStable R) (stageObject R 0)

omit [HasFiniteBiproducts (Projectives R)] in
private theorem telescopeStable_hasBasedInverse :
    ∃ e : BasedHomotopyEquiv (telescopePoint R) (stablePoint R),
      e.forward = telescopeStableMap R :=
  Plus.pointedRealizationComparison
    (X := nerve (Telescope R)) (Y := nerve (GroupCategory (StableGL R)))
    (nerveEquiv.symm (stageObject R 0)) (nerveEquiv.symm (groupObject (StableGL R)))
    (telescopeStableMap R) (telescope_toStable_weak R)

/-- The comparison with the canonical stable general linear group, using the
based inverse of the telescope projection. -/
def comparison : Comparison R where
  zeroFree := freeObject_zero_isZero R
  stages := freeStages R
  intoComponent := intoZeroComponent R
  factor := intoZeroComponent_factor R
  stableModel := (telescopeStable_hasBasedInverse R).choose
  stableModel_forward :=
    congrArg (fun f => f.map) (telescopeStable_hasBasedInverse R).choose_spec

omit [HasFiniteBiproducts (Projectives R)] in
set_option backward.isDefEq.respectTransparency false in
private theorem stage_toStable (n : ℕ) :
    stage R n ⋙ toStable R = groupFunctor (StableGL.ofFinite n) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro X Y f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem comparison_onStage (A : ModuleCat.{u} ℤ) (q n : ℕ) :
    (classifyingHomology A q).map (groupFunctor (StableGL.ofFinite (R := R) n)).toCatHom ≫
      (singularH A q).map (TopCat.ofHom (comparison R).map.map) =
        stageHomologyIntoComponent R A q n := by
  let H := singularH A q
  let d := comparison R
  let e := d.stableModel
  let a := classifyingSpace.map (stage R n).toCatHom
  let b := TopCat.ofHom e.forward.map
  let c := TopCat.ofHom e.backward.map
  let j := TopCat.ofHom (intoZeroComponent R).map
  have hb : classifyingSpace.map (groupFunctor (StableGL.ofFinite (R := R) n)).toCatHom =
      a ≫ b := by
    change _ = a ≫ TopCat.ofHom d.stableModel.forward.map
    rw [d.stableModel_forward]
    change _ = classifyingSpace.map (stage R n).toCatHom ≫ classifyingSpace.map (toStable R).toCatHom
    rw [← classifyingSpace.map_comp]
    change _ = classifyingSpace.map (stage R n ⋙ toStable R).toCatHom
    rw [stage_toStable]
  have he : H.map (b ≫ c) = 𝟙 _ := by
    rw [← H.map_id]
    exact homology_homotopic (A := A) (q := q) (f := b ≫ c) (g := 𝟙 _) e.left.toHomotopy
  change H.map (classifyingSpace.map _ ) ≫ H.map (c ≫ j) = H.map (a ≫ j)
  rw [hb, ← H.map_comp, Category.assoc a b, ← Category.assoc b c,
    H.map_comp a, H.map_comp (b ≫ c), he, Category.id_comp, H.map_comp a]

set_option backward.isDefEq.respectTransparency false in
theorem comparison_homology : (comparison R).Homology := by
  intro q
  let H := integralH q
  let L := H.map (TopCat.ofHom (comparison R).map.map)
  let W (n : ℕ) := (classifyingHomology integralCoefficients q).map
    (groupFunctor (StableGL.ofFinite (R := R) n)).toCatHom
  let J := stageHomologyIntoComponent R integralCoefficients q
  have hW (z : H.obj (BG (StableGL R))) :
      ∃ (n : ℕ) (w : H.obj (BG (FiniteGL R n))), W n w = z := by
    obtain ⟨i, w, hw⟩ := Plus.FilteredRealizationHomology.exists_stage
      (stableNerveIsColimit R) integralCoefficients q z
    exact ⟨i.down, w, hw⟩
  have hL (n : ℕ) (w : H.obj (BG (FiniteGL R n))) : L (W n w) = J n w :=
    congrArg (fun f : H.obj (BG (FiniteGL R n)) ⟶ _ => f w)
      (comparison_onStage R integralCoefficients q n)
  have hJ := stageHomologyIntoComponent_surjective R StabilizationHomology.componentCompletion
    StabilizationHomology.homologyLocalization integralCoefficients q
  have hEq := stageHomologyIntoComponent_eq_iff R StabilizationHomology.homologyLocalization
    integralCoefficients q
  refine ⟨(ConcreteCategory.isIso_iff_bijective (f := L)).mpr ⟨?_, ?_⟩, hJ, hEq⟩
  · intro z z' e
    obtain ⟨n, w, rfl⟩ := hW z
    obtain ⟨m, w', rfl⟩ := hW z'
    rw [hL, hL] at e
    obtain ⟨k, hn, hm, h⟩ := (hEq n m w w').mp e
    exact (Plus.FilteredRealizationHomology.stage_eq_iff
      (stableNerveIsColimit R) integralCoefficients q
      (i := ULift.up n) (j := ULift.up m) w w').mpr
        ⟨ULift.up k, homOfLE hn, homOfLE hm, h⟩
  · intro y
    obtain ⟨n, w, hw⟩ := hJ y
    exact ⟨W n w, (hL n w).trans hw⟩

end StableComparison

section ScalarNaturality

open Specs.StableLinear (finiteMap)

variable {S : Type u} [Ring S] [HasFiniteBiproducts (Projectives S)]

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

private abbrev scalarFreeIso (f : R →+* S) (n : ℕ) :=
  eqToIso (scalarProjectives_free R f n)

omit [HasFiniteBiproducts (Projectives R)] [HasFiniteBiproducts (Projectives S)] in
private theorem scalar_freeAutomorphism (f : R →+* S) {n : ℕ} (g : FiniteGL R n) :
    (scalarProjectives R f).mapIso (freeAutomorphism R g) ≪≫ scalarFreeIso R f n =
      scalarFreeIso R f n ≪≫ freeAutomorphism S (finiteMap f n g) :=
  ScalarColumnComparison.finiteGLComparison
    (U_R := underlying R) (U_S := underlying S)
    (P := freeObject R) (Q := freeObject S) (r := coordinates R) (s := coordinates S)
    (scalarProjectives_tensor R f) (scalarFreeIso R f) (scalarProjectives_columns R f)
    n g _ _ (freeAutomorphism_coordinates R g) (freeAutomorphism_coordinates S (finiteMap f n g))

private theorem scalar_freeBlockSum (f : R →+* S) {n m : ℕ} (h : n ≤ m) :
    ((scalarProjectives R f).mapBiprod (freeObject R (m - n)) (freeObject R n)).inv ≫
      (scalarProjectives R f).map (freeBlockSum R h).hom ≫ (scalarFreeIso R f m).hom =
        biprod.map (scalarFreeIso R f (m - n)).hom (scalarFreeIso R f n).hom ≫
          (freeBlockSum S h).hom := by
  have he := ScalarColumnComparison.blockSumComparison
    (U_R := underlying R) (U_S := underlying S)
    (P := freeObject R) (Q := freeObject S) (r := coordinates R) (s := coordinates S)
    (scalarProjectives_tensor R f) (scalarFreeIso R f) (scalarProjectives_columns R f)
    h (freeBlockSum R h) (freeBlockSum S h) (freeBlockSum_spec R h) (freeBlockSum_spec S h)
  rw [he, Iso.inv_hom_id_assoc]

private abbrev freeStageRep {n m : ℕ} (h : n ≤ m) (g : FiniteGL R m) :
    Slots.Rep (freePair R n) (freePair R m) :=
  ⟨freeObject R (m - n), fun b => match b with
    | false => freeBlockSum R h
    | true => freeBlockSum R h ≪≫ freeAutomorphism R g⟩

private theorem freeStages_map {n m : Telescope R} (a : n ⟶ m) :
    (freeStages R).functor.map a = Slots.arrow (freeStageRep R a.rankLE a.matrix) := by
  have he := (freeStages R).onArrows a.rankLE a.matrix
  change (freeStages R).functor.map a = 𝟙 _ ≫
    Slots.arrow (freeStageRep R a.rankLE a.matrix) ≫ 𝟙 _ at he
  simpa only [Category.id_comp, Category.comp_id] using he

private def scalarFreePairLeg (f : R →+* S) (n : ℕ) (b : Bool) :
    ((mapFractions (scalarProjectives R f)).obj (freePair R n)).obj b ≅
      (freePair S n).obj b := by
  cases b <;> exact scalarFreeIso R f n

private theorem scalarFreePair_eqToHom (f : R →+* S) (n : ℕ) :
    eqToHom (scalarFreePair R f n) = Slots.isoArrow (scalarFreePairLeg R f n) := by
  have cast {X Y : ProjectiveFractions S} (h : X = Y) :
      eqToHom h = Slots.isoArrow (fun b => eqToIso (congrArg (fun X => X.obj b) h)) := by
    subst Y
    rfl
  rw [cast]
  apply congrArg Slots.isoArrow
  funext b
  cases b <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem scalarFreeStage_arrow (f : R →+* S) {n m : ℕ} (h : n ≤ m)
    (g : FiniteGL R m) :
    (mapFractions (scalarProjectives R f)).map (Slots.arrow (freeStageRep R h g)) ≫
      eqToHom (scalarFreePair R f m) =
        eqToHom (scalarFreePair R f n) ≫ Slots.arrow (freeStageRep S h (finiteMap f m g)) := by
  let F := scalarProjectives R f
  change Slots.arrow (mapFractionRep F (freeStageRep R h g)) ≫ eqToHom (scalarFreePair R f m) = _
  rw [scalarFreePair_eqToHom, scalarFreePair_eqToHom, Slots.pre_iso, Slots.post_iso]
  apply Slots.arrow_eq_iff.mpr
  refine ⟨scalarFreeIso R f (m - n), ?_⟩
  intro b
  have hb := (scalar_freeBlockSum R f h).symm
  cases b
  · simp only [scalarFreePairLeg, freeStageRep, mapFractionRep, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, Functor.mapIso_hom, biprod.mapIso_hom, Category.assoc,
      Slots.map_comp_map_assoc, Category.comp_id, Category.id_comp]
    exact hb
  · have hg := congrArg Iso.hom (scalar_freeAutomorphism R f g)
    simp only [Iso.trans_hom, Functor.mapIso_hom] at hg
    simp only [scalarFreePairLeg, freeStageRep, mapFractionRep, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, Functor.mapIso_hom, Functor.map_comp, biprod.mapIso_hom,
      Category.assoc, Slots.map_comp_map_assoc, Category.comp_id, Category.id_comp]
    rw [hg]
    simpa only [Category.assoc] using! congrArg
      (fun k => k ≫ (freeAutomorphism S (finiteMap f m g)).hom) hb

/-- The scalar functor carries the prescribed telescope arrows to the entrywise
images, with the same free rank in both slots. -/
private theorem freeStages_natural (f : R →+* S) :
    (freeStages R).functor ⋙ (scalarExtension R f).fractions =
      telescopeMap R f ⋙ (freeStages S).functor := by
  refine CategoryTheory.Functor.ext (fun n => scalarFreePair R f n.rank) ?_
  intro n m a
  change (mapFractions (scalarProjectives R f)).map ((freeStages R).functor.map a) =
    eqToHom (scalarFreePair R f n.rank) ≫
      (freeStages S).functor.map ((telescopeMap R f).map a) ≫
        eqToHom (scalarFreePair R f m.rank).symm
  rw [freeStages_map, freeStages_map]
  apply (cancel_mono (eqToHom (scalarFreePair R f m.rank))).mp
  change (mapFractions (scalarProjectives R f)).map (Slots.arrow (freeStageRep R a.rankLE a.matrix)) ≫
      eqToHom (scalarFreePair R f m.rank) =
    (eqToHom (scalarFreePair R f n.rank) ≫
      Slots.arrow (freeStageRep S a.rankLE (finiteMap f m.rank a.matrix)) ≫
        eqToHom (scalarFreePair R f m.rank).symm) ≫ eqToHom (scalarFreePair R f m.rank)
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact scalarFreeStage_arrow R f a.rankLE a.matrix

private abbrev telescopeScalarMap (f : R →+* S) :
    BasedMap (telescopePoint R) (telescopePoint S) :=
  Topology.basedClassifyingMap (telescopeMap R f) (stageObject R 0)

private abbrev stableScalarMap (f : R →+* S) : C(BG (StableGL R), BG (StableGL S)) :=
  (classifyingSpace.map (groupFunctor (Specs.StableLinear.map f)).toCatHom).hom

private theorem scalarComponent_square (f : R →+* S) :
    (scalarExtension R f).onZeroComponent.map.comp (intoZeroComponent R).map =
      (intoZeroComponent S).map.comp (telescopeScalarMap R f).map := by
  have h : classifyingSpace.map (freeStages R).functor.toCatHom ≫
      classifyingSpace.map (scalarExtension R f).fractions.toCatHom =
      classifyingSpace.map (telescopeMap R f).toCatHom ≫
        classifyingSpace.map (freeStages S).functor.toCatHom := by
    rw [← classifyingSpace.map_comp, ← classifyingSpace.map_comp]
    change classifyingSpace.map ((freeStages R).functor ⋙ (scalarExtension R f).fractions).toCatHom =
      classifyingSpace.map (telescopeMap R f ⋙ (freeStages S).functor).toCatHom
    rw [freeStages_natural R f]
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun g : TelescopeSpace R ⟶ FractionSpace S => g.hom x) h

omit [HasFiniteBiproducts (Projectives R)] [HasFiniteBiproducts (Projectives S)] in
private theorem scalarStable_square (f : R →+* S) :
    (telescopeStableMap S).map.comp (telescopeScalarMap R f).map =
      (stableScalarMap R f).comp (telescopeStableMap R).map := by
  have h : classifyingSpace.map (telescopeMap R f).toCatHom ≫
        classifyingSpace.map (toStable S).toCatHom =
      classifyingSpace.map (toStable R).toCatHom ≫
        classifyingSpace.map (groupFunctor (Specs.StableLinear.map f)).toCatHom := by
    rw [← classifyingSpace.map_comp, ← classifyingSpace.map_comp]
    change classifyingSpace.map (telescopeMap R f ⋙ toStable S).toCatHom =
      classifyingSpace.map (toStable R ⋙ groupFunctor (Specs.StableLinear.map f)).toCatHom
    rw [telescope_toStable_natural R f]
  exact congrArg (fun g : TelescopeSpace R ⟶ BG (StableGL S) => g.hom) h

open private basedHomotopyPrecomp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.PointedRealizationComparison

theorem comparison_natural (f : R →+* S) : (comparison R).Natural R (comparison S) f := by
  let d := comparison R
  let e := comparison S
  let a := scalarExtension R f
  let t := telescopeScalarMap R f
  let k := t.comp d.stableModel.backward
  have h₁ := (basedHomotopyPrecomp e.stableModel.left k).symm.compContinuousMap e.intoComponent.map
  have h₂ := d.stableModel.right.compContinuousMap (e.map.map.comp (stableScalarMap R f))
  refine ⟨a, ⟨(h₁.cast ?_ ?_).trans h₂⟩⟩
  · apply ContinuousMap.ext
    intro x
    exact DFunLike.congr_fun (scalarComponent_square R f).symm (d.stableModel.backward.map x)
  · have h : e.stableModel.forward.map.comp t.map =
        (stableScalarMap R f).comp d.stableModel.forward.map := by
      rw [e.stableModel_forward, d.stableModel_forward]
      exact scalarStable_square R f
    apply ContinuousMap.ext
    intro x
    exact congrArg (fun y => e.intoComponent.map (e.stableModel.backward.map y))
      (DFunLike.congr_fun h (d.stableModel.backward.map x))

end ScalarNaturality

/-- Integral homology equivalence from the canonical stable classifying space to
the zero component of the stabilization, natural under extension of scalars. -/
theorem freeComparison : FreeStabilizationSpec.freeComparison.{u} :=
  ⟨comparison, comparison_homology, fun f => comparison_natural _ f⟩

end KTheoryFoundations.FreeStabilization
