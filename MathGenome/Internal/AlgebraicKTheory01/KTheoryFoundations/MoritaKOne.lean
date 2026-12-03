import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveAutomorphismPresentation
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.MoritaProjectiveRestriction
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.MatrixCornerEquivalence
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.MoritaKOne
import Batteries.Tactic.OpenPrivate

/-! Morita invariance of the first algebraic K-group. -/

noncomputable section

universe u v w x y z

namespace KTheoryFoundations.MoritaKOne

open CategoryTheory CategoryTheory.Limits MulOpposite
open ProjectiveAutomorphismPresentation
open Specs.MoritaKOne (Induced expand)

variable {R : Type u} {S : Type v} {T : Type y} [Ring R] [Ring S] [Ring T]

section Presentation

private abbrev asHom {P : FiniteProjective.{u,w} R} (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj) : P ⟶ P :=
  (ObjectProperty.isoMk (IsFiniteProjective R) (X := P) (Y := P) a.toModuleIso).hom

private def mapAut (F : FiniteProjective.{u,w} R ⥤ FiniteProjective.{v,x} S)
    {P : FiniteProjective.{u,w} R} (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj) :
    (F.obj P).obj ≃ₗ[Sᵐᵒᵖ] (F.obj P).obj :=
  ((F ⋙ FiniteProjective.inclusion S).mapIso
    ((IsFiniteProjective R).isoMk (X := P) (Y := P) a.toModuleIso)).toLinearEquiv

private theorem hom_ext_of_apply {P Q : FiniteProjective.{u,w} R} {f g : P ⟶ Q}
    (h : ∀ p : P.obj, f.hom p = g.hom p) : f = g := by
  apply (FiniteProjective.inclusion R).map_injective
  exact ModuleCat.hom_ext (LinearMap.ext h)

private theorem apply_of_hom_eq {P Q : FiniteProjective.{u,w} R} {f g : P ⟶ Q}
    (h : f = g) (p : P.obj) : f.hom p = g.hom p :=
  congrArg (fun k : P ⟶ Q => k.hom p) h

private theorem mapAut_comm (F : FiniteProjective.{u,w} R ⥤ FiniteProjective.{v,x} S)
    {P Q : FiniteProjective.{u,w} R} {a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj}
    {b : Q.obj ≃ₗ[Rᵐᵒᵖ] Q.obj} {f : P ⟶ Q}
    (h : ∀ p : P.obj, f.hom (a p) = b (f.hom p)) (q : (F.obj P).obj) :
    (F.map f).hom (mapAut F a q) = mapAut F b ((F.map f).hom q) := by
  have hc : asHom a ≫ f = f ≫ asHom b := hom_ext_of_apply h
  have hm := F.congr_map hc
  rw [F.map_comp, F.map_comp] at hm
  exact apply_of_hom_eq hm q

private theorem mapAut_mul (F : FiniteProjective.{u,w} R ⥤ FiniteProjective.{v,x} S)
    {P : FiniteProjective.{u,w} R} (a b : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj) :
    mapAut F (a * b) = mapAut F a * mapAut F b := by
  ext1 p
  exact apply_of_hom_eq (F.map_comp (asHom b) (asHom a)) p

private theorem mapAut_mapAut
    (F : FiniteProjective.{u,w} R ⥤ FiniteProjective.{v,x} S)
    (G : FiniteProjective.{v,x} S ⥤ FiniteProjective.{y,z} T)
    {P : FiniteProjective.{u,w} R} (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj) :
    mapAut G (mapAut F a) = mapAut (F ⋙ G) a := by
  ext1 p
  rfl

private theorem mapAut_naturality
    {F G : FiniteProjective.{u,w} R ⥤ FiniteProjective.{v,x} S}
    (e : F ≅ G) {P : FiniteProjective.{u,w} R} (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj) :
    let b := ((FiniteProjective.inclusion S).mapIso (e.app P)).toLinearEquiv
    (mapAut F a).trans b = b.trans (mapAut G a) := by
  ext1 p
  exact apply_of_hom_eq (e.hom.naturality (asHom a)) p

set_option maxHeartbeats 600000 in
private theorem mapAut_directSum (F : FiniteProjective.{u,w} R ⥤ FiniteProjective.{v,x} S)
    [F.Additive] [PreservesLimitsOfShape (Discrete WalkingPair) F]
    (P Q : FiniteProjective.{u,w} R) (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj)
    (b : Q.obj ≃ₗ[Rᵐᵒᵖ] Q.obj) :
    ∃ e : (F.obj (FiniteProjective.directSum P Q)).obj ≃ₗ[Sᵐᵒᵖ]
      (FiniteProjective.directSum (F.obj P) (F.obj Q)).obj,
      (mapAut F (P := FiniteProjective.directSum P Q) (a.prodCongr b)).trans e =
        e.trans ((mapAut F a).prodCongr (mapAut F b)) := by
  let := preservesBinaryBiproducts_of_preservesBinaryProducts F
  let H := (isBinaryBilimitOfPreserves F (FiniteProjective.directSumBilimit P Q)).isLimit
  let K := (FiniteProjective.directSumBilimit (F.obj P) (F.obj Q)).isLimit
  let e := H.conePointUniqueUpToIso K
  refine ⟨((FiniteProjective.inclusion S).mapIso e).toLinearEquiv, ?_⟩
  have hfst (p : (F.obj (FiniteProjective.directSum P Q)).obj) :
      (e.hom.hom p).1 = (F.map (FiniteProjective.directSumBicone P Q).fst).hom p :=
    apply_of_hom_eq (H.conePointUniqueUpToIso_hom_comp K ⟨WalkingPair.left⟩) p
  have hsnd (p : (F.obj (FiniteProjective.directSum P Q)).obj) :
      (e.hom.hom p).2 = (F.map (FiniteProjective.directSumBicone P Q).snd).hom p :=
    apply_of_hom_eq (H.conePointUniqueUpToIso_hom_comp K ⟨WalkingPair.right⟩) p
  ext1 p
  apply Prod.ext
  · change (e.hom.hom (mapAut F (P := FiniteProjective.directSum P Q) (a.prodCongr b) p)).1 =
      mapAut F a (e.hom.hom p).1
    rw [hfst, hfst]
    exact mapAut_comm F
      (P := FiniteProjective.directSum P Q) (Q := P)
      (a := a.prodCongr b) (b := a) (f := (FiniteProjective.directSumBicone P Q).fst)
      (fun _ => rfl) p
  · change (e.hom.hom (mapAut F (P := FiniteProjective.directSum P Q) (a.prodCongr b) p)).2 =
      mapAut F b (e.hom.hom p).2
    rw [hsnd, hsnd]
    exact mapAut_comm F
      (P := FiniteProjective.directSum P Q) (Q := Q)
      (a := a.prodCongr b) (b := b) (f := (FiniteProjective.directSumBicone P Q).snd)
      (fun _ => rfl) p

private def presentationMap (F : FiniteProjective.{u,w} R ⥤ FiniteProjective.{v,x} S)
    [F.Additive] [PreservesLimitsOfShape (Discrete WalkingPair) F] :
    Presentation.{u,w} R →+ Presentation.{v,x} S :=
  ProjectiveAutomorphismPresentation.lift (fun P a => generator (F.obj P) (mapAut F a))
    (by
      intro P Q a b e h
      refine generator_iso S _ _ _ _
        ((F ⋙ FiniteProjective.inclusion S).mapIso
          ((IsFiniteProjective R).isoMk (X := P) (Y := Q) e.toModuleIso)).toLinearEquiv ?_
      ext1 p
      exact mapAut_comm F (f := ObjectProperty.homMk (X := P) (Y := Q) e.toModuleIso.hom)
        (fun q => LinearEquiv.congr_fun h q) p)
    (fun P a b => by dsimp only; rw [mapAut_mul, generator_mul])
    (by
      intro P Q a b
      obtain ⟨e, he⟩ := mapAut_directSum F P Q a b
      exact (generator_iso S _ _ _ _ e he).trans (generator_directSum S _ _ _ _))

@[simp]
private theorem presentationMap_generator (F : FiniteProjective.{u,w} R ⥤ FiniteProjective.{v,x} S)
    [F.Additive] [PreservesLimitsOfShape (Discrete WalkingPair) F]
    (P : FiniteProjective.{u,w} R) (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj) :
    presentationMap F (generator P a) = generator (F.obj P) (mapAut F a) :=
  lift_generator _ _ _ _ P a

private theorem presentationMap_inverse
    (E : FiniteProjective.{u,w} R ≌ FiniteProjective.{v,x} S)
    [E.functor.Additive] [E.inverse.Additive] :
    Function.LeftInverse (presentationMap E.inverse) (presentationMap E.functor) := by
  have h : (presentationMap E.inverse).comp (presentationMap E.functor) = AddMonoidHom.id _ := by
    apply ProjectiveAutomorphismPresentation.hom_ext
    intro P a
    simp only [AddMonoidHom.comp_apply, presentationMap_generator, AddMonoidHom.id_apply,
      mapAut_mapAut]
    exact generator_iso R _ _ _ _
      ((FiniteProjective.inclusion R).mapIso (E.unitIso.symm.app P)).toLinearEquiv
      (mapAut_naturality E.unitIso.symm a)
  exact fun q => DFunLike.congr_fun h q

private theorem moritaInvarianceAux
    (E : RightModuleCat.{u,max u w} R ≌ RightModuleCat.{v,max v x} S) :
    ∃ k : Additive (KOne R) ≃+ Additive (KOne S), Induced E.functor k := by
  let e := Morita.finiteProjectiveEquivalence E
  let : e.functor.Additive := Morita.finiteProjectiveEquivalence_additive E
  let : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let h : Presentation.{u,max u w} R ≃+ Presentation.{v,max v x} S :=
    { presentationMap e.functor with
      invFun := presentationMap e.inverse
      left_inv := presentationMap_inverse e
      right_inv := by
        let : e.symm.functor.Additive := ‹e.inverse.Additive›
        let : e.symm.inverse.Additive := ‹e.functor.Additive›
        exact presentationMap_inverse e.symm }
  obtain ⟨kR, hkR, _⟩ := presentation.{u,w} R
  obtain ⟨kS, hkS, _⟩ := presentation.{v,x} S
  refine ⟨kR.symm.trans (h.trans kS), fun P => (e.functor.obj P).property, ?_⟩
  intro P a
  have hg : h (generator P a) = generator (e.functor.obj P) (mapAut e.functor a) :=
    presentationMap_generator e.functor P a
  change kS (h (kR.symm (ProjectiveAutomorphismClass.automorphismClass a))) =
    ProjectiveAutomorphismClass.automorphismClass (mapAut e.functor a)
  rw [← hkR P a, AddEquiv.symm_apply_apply, hg, hkS]

/-- A Morita equivalence transports finite projective automorphism classes in `K₁`. -/
theorem moritaInvariance : Specs.MoritaKOne.MoritaInvariance.{u,v,w,x} := by
  intro R S _ _ E
  exact moritaInvarianceAux E

end Presentation

section BlockExpansion

open Specs.MatrixCorner (MatrixRing)
open Matrix

/-- Finite invertible matrices over a matrix ring expand entry by entry in block order. -/
theorem expansionEntries : Specs.MoritaKOne.ExpansionEntries.{u} := by
  intro R _ n m g i j a b
  change g.val (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1
      (finProdFinEquiv.symm (finProdFinEquiv (j, b))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, a))).2
      (finProdFinEquiv.symm (finProdFinEquiv (j, b))).2 = _
  simp only [Equiv.symm_apply_apply]

private theorem blockIndex_lt {m m' n : ℕ} (i : Fin m') (a : Fin n) :
    (finProdFinEquiv (i, a) : ℕ) < m * n ↔ (i : ℕ) < m := by
  change (a : ℕ) + n * (i : ℕ) < m * n ↔ (i : ℕ) < m
  rw [Nat.mul_comm m n]
  constructor
  · intro h
    by_contra! hi
    have := Nat.mul_le_mul_left n hi
    omega
  · intro h
    have hi := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at hi
    have ha := a.isLt
    omega

/-- Expansion commutes with the stabilizations, including the initial size zero. -/
theorem expansionStabilization : Specs.MoritaKOne.ExpansionStabilization.{u} := by
  intro R _ n _ m m' h g
  apply Units.ext
  ext p q
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
  rw [expansionEntries, blockGL_apply, blockGL_apply]
  have cut (k : Fin m') (c : Fin n) (hk : (k : ℕ) < m) :
      (⟨(finProdFinEquiv (k, c) : ℕ), (blockIndex_lt k c).2 hk⟩ : Fin (m * n)) =
        finProdFinEquiv ((⟨k, hk⟩ : Fin m), c) := rfl
  by_cases hi : (i : ℕ) < m <;> by_cases hj : (j : ℕ) < m
  · rw [dite_eq_left hi, dite_eq_left hj, dite_eq_left ((blockIndex_lt i a).2 hi),
      dite_eq_left ((blockIndex_lt j b).2 hj), cut, cut, expansionEntries]
  · rw [dite_eq_left hi, dite_eq_right hj, dite_eq_left ((blockIndex_lt i a).2 hi),
      dite_eq_right (mt (blockIndex_lt j b).1 hj)]
    rfl
  · rw [dite_eq_right hi, ite_eq_left hj, dite_eq_right (mt (blockIndex_lt i a).1 hi),
      ite_eq_left ((blockIndex_lt j b).2 hj)]
    rfl
  · rw [dite_eq_right hi, ite_eq_right hj, dite_eq_right (mt (blockIndex_lt i a).1 hi),
      ite_eq_right (mt (blockIndex_lt j b).1 hj)]
    by_cases hij : i = j <;> by_cases hab : a = b <;>
      simp [Matrix.one_apply, hij, hab]

private def stableExpansionHom (R : Type u) [Ring R] (n : ℕ) [NeZero n] :
    StableGL (MatrixRing R n) →* StableGL R :=
  StableGL.lift (fun m => (StableGL.ofFinite (m * n)).comp (expand R n m).toMonoidHom) (by
    intro m m' h g
    change StableGL.ofFinite (m' * n) (expand R n m' (blockGL h g)) =
      StableGL.ofFinite (m * n) (expand R n m g)
    rw [expansionStabilization, StableGL.ofFinite_blockGL])

private theorem stableExpansionHom_ofFinite (R : Type u) [Ring R] (n : ℕ) [NeZero n] (m : ℕ)
    (g : FiniteGL (MatrixRing R n) m) :
    stableExpansionHom R n (StableGL.ofFinite m g) =
      StableGL.ofFinite (m * n) (expand R n m g) :=
  rfl

private theorem stableExpansionHom_bijective (R : Type u) [Ring R] (n : ℕ) [NeZero n] :
    Function.Bijective (stableExpansionHom R n) := by
  constructor
  · intro x y hxy
    obtain ⟨m, g, rfl⟩ := StableGL.exists_ofFinite x
    obtain ⟨m', g', rfl⟩ := StableGL.exists_ofFinite y
    let k := max m m'
    have hm : m ≤ k := le_max_left _ _
    have hm' : m' ≤ k := le_max_right _ _
    rw [← StableGL.ofFinite_blockGL hm g, ← StableGL.ofFinite_blockGL hm' g'] at hxy ⊢
    simp only [stableExpansionHom_ofFinite] at hxy
    exact congrArg (StableGL.ofFinite k)
      ((expand R n k).injective (StableGL.ofFinite_injective (k * n) hxy))
  · intro x
    obtain ⟨m, g, rfl⟩ := StableGL.exists_ofFinite x
    have hm : m ≤ m * n := Nat.le_mul_of_pos_right m (NeZero.pos n)
    refine ⟨StableGL.ofFinite m ((expand R n m).symm (blockGL hm g)), ?_⟩
    rw [stableExpansionHom_ofFinite, MulEquiv.apply_symm_apply, StableGL.ofFinite_blockGL]

end BlockExpansion

section Corner

open Matrix
open Specs.MatrixCorner (MatrixRing e)
open MatrixCorner (cornerVal equivalence cornerImage cornerAction cornerMap)
open ProjectiveAutomorphismClass (class_eq_of_intertwining)

private abbrev matrixFree (R : Type u) [Ring R] (n m : ℕ) :
    RightModuleCat.{u,u} (MatrixRing R n) :=
  (FiniteProjective.freeColumns (MatrixRing R n) m).obj

private theorem cornerColumn_fixed (R : Type u) [Ring R] (n : ℕ) [NeZero n] (m : ℕ)
    (z : (equivalence R n).functor.obj (matrixFree R n m)) (i : Fin m) :
    cornerVal z i * e R n = cornerVal z i := by
  have hz := Set.mem_range_self (f := cornerVal (P := matrixFree R n m)) z
  rw [(cornerImage R n (matrixFree R n m)).2.1] at hz
  obtain ⟨p, hp⟩ := hz
  have hpi : p i * e R n = cornerVal z i := congrFun hp i
  rw [← hpi, mul_assoc, (Specs.MatrixCorner.e_idempotent R n).eq]

private def cornerColumnsMap (R : Type u) [Ring R] (n : ℕ) [NeZero n] (m : ℕ) :
    (equivalence R n).functor.obj (matrixFree R n m) →ₗ[Rᵐᵒᵖ] (Fin (m * n) → R) where
  toFun z p := cornerVal z (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 0
  map_add' _ _ := rfl
  map_smul' r z := by
    funext p
    let i := (finProdFinEquiv.symm p).1
    let a := (finProdFinEquiv.symm p).2
    have h : cornerVal (r • z) i = cornerVal z i * single (0 : Fin n) 0 (unop r) :=
      congrFun (cornerAction R n (matrixFree R n m) (unop r) z) i
    exact (congrArg (fun A : MatrixRing R n => A a 0) h).trans
      (mul_single_apply_same _ _ _ _ _)

private theorem cornerColumnsMap_apply (R : Type u) [Ring R] (n : ℕ) [NeZero n] (m : ℕ)
    (z : (equivalence R n).functor.obj (matrixFree R n m)) (i : Fin m) (a : Fin n) :
    cornerColumnsMap R n m z (finProdFinEquiv (i, a)) = cornerVal z i a 0 := by
  change cornerVal z (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, a))).2 0 = _
  simp only [Equiv.symm_apply_apply]

private theorem cornerColumnsMap_bijective (R : Type u) [Ring R] (n : ℕ) [NeZero n] (m : ℕ) :
    Function.Bijective (cornerColumnsMap R n m) := by
  constructor
  · intro z z' h
    apply (cornerImage R n (matrixFree R n m)).1
    funext i
    refine (cornerColumn_fixed R n m z i).symm.trans
      (Eq.trans ?_ (cornerColumn_fixed R n m z' i))
    ext a b
    by_cases hb : b = 0
    · subst b
      have ha := congrFun h (finProdFinEquiv (i, a))
      rw [cornerColumnsMap_apply, cornerColumnsMap_apply] at ha
      simp only [e, mul_single_apply_same, mul_one, ha]
    · simp [e, mul_single_apply_of_ne, hb]
  · intro w
    let p : matrixFree R n m := fun i => Matrix.of fun a _ => w (finProdFinEquiv (i, a))
    have h : op (e R n) • p ∈ Set.range (cornerVal (P := matrixFree R n m)) := by
      rw [(cornerImage R n (matrixFree R n m)).2.1]
      exact ⟨p, rfl⟩
    obtain ⟨z, hz⟩ := h
    refine ⟨z, ?_⟩
    funext q
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [cornerColumnsMap_apply, hz]
    change (p i * e R n) a 0 = _
    simp [e, p, mul_single_apply_same]

/-- In the first-column coordinates of the corner, a free matrix acts by block expansion. -/
theorem cornerFreeComparison : Specs.MoritaKOne.CornerFreeComparison.{u} := by
  intro R _ n _ m
  let b := LinearEquiv.ofBijective (cornerColumnsMap R n m) (cornerColumnsMap_bijective R n m)
  refine ⟨b, cornerColumnsMap_apply R n m, ?_⟩
  intro g
  ext1 z
  funext p
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
  let F := (equivalence R n).functor
  let f := (FiniteGL.columnEquiv (MatrixRing R n) m g).toModuleIso.hom
  change cornerColumnsMap R n m (F.map f z) (finProdFinEquiv (i, a)) =
    FiniteGL.columnEquiv R (m * n) (expand R n m g) (cornerColumnsMap R n m z)
      (finProdFinEquiv (i, a))
  rw [cornerColumnsMap_apply]
  have hmap : cornerVal (F.map f z) = f (cornerVal z) := cornerMap R n f z
  refine (congrArg (fun x : matrixFree R n m => x i a 0) hmap).trans ?_
  change (FiniteGL.columnEquiv (MatrixRing R n) m g (cornerVal z) i) a 0 = _
  rw [FiniteGL.columnEquiv_apply, FiniteGL.columnEquiv_apply]
  simp only [Matrix.mulVec_apply_eq_sum, Matrix.sum_apply, Matrix.mul_apply]
  rw [← finProdFinEquiv.bijective.sum_comp]
  simp only [cornerColumnsMap_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro c _
  rw [expansionEntries R n m g i j a c]

open private class_columnEquiv from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ProjectiveAutomorphismPresentation

/-- The corner's map on `K₁` is the abelianization of cofinal block expansion. -/
theorem cornerStableComparison : Specs.MoritaKOne.CornerStableComparison.{u} := by
  intro R _ n _
  let S := MatrixRing R n
  let C := equivalence.{u,u} R n
  let E := MulEquiv.ofBijective (stableExpansionHom R n) (stableExpansionHom_bijective R n)
  obtain ⟨k, hk⟩ := moritaInvarianceAux C
  refine ⟨E, stableExpansionHom_ofFinite R n, ?_⟩
  have hEq : k = E.abelianizationCongr.toAdditive := by
    ext q
    obtain ⟨s, hs⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq : KOne.addClass s = q := congrArg Additive.ofMul hs
    rw [← hq]
    obtain ⟨m, g, rfl⟩ := StableGL.exists_ofFinite s
    obtain ⟨h, hclass⟩ := hk
    obtain ⟨b, _, hb⟩ := cornerFreeComparison R n m
    let P := FiniteProjective.freeColumns S m
    let : Module.Finite Rᵐᵒᵖ (C.functor.obj P.obj) := (h P).1
    let : Module.Projective Rᵐᵒᵖ (C.functor.obj P.obj) := (h P).2
    change k (KOne.addClass (StableGL.ofFinite m g)) =
      KOne.addClass (StableGL.ofFinite (m * n) (expand R n m g))
    rw [← class_columnEquiv g, hclass P]
    let : Module.Finite Rᵐᵒᵖ (Specs.freeColumns R (m * n)).obj :=
      (Specs.freeColumns R (m * n)).property.1
    let : Module.Projective Rᵐᵒᵖ (Specs.freeColumns R (m * n)).obj :=
      (Specs.freeColumns R (m * n)).property.2
    exact (class_eq_of_intertwining _ _ b (hb g)).trans (class_columnEquiv _)
  exact hEq ▸ hk

end Corner

end KTheoryFoundations.MoritaKOne
