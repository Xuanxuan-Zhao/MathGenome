import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineKoszulAugmentationRestriction
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
import Batteries.Tactic.OpenPrivate
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Regular.Flat
import MathGenome.Internal.HomologicalAlgebraDeepening.Specs.DerivedFormalization.ProjectiveTopForms
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.Functoriality

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped AlgebraicGeometry TensorProduct ChangeOfRings
open _root_.AdvCommAlg.Koszul _root_.AdvCommAlg.Koszul.SelfDuality
open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel
open Specs.SchemeFoundations.AffineKoszulAugmentationRestriction
open Specs.SchemeFoundations.AffineModuleOperations (PullbackComparisonType
  IsPullbackAdjunctionComparison)
open Specs.SchemeFoundations.ConormalAffineSections (chartSections)
open Scheme.Modules

universe u

namespace SchemeFoundations.AffineKoszulAugmentationRestriction

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000
set_option linter.style.haveILetI false

variable {X Z : Scheme.{u}} {i : Z ⟶ X} {U V : X.affineOpens}

private theorem restrictedIdeal [IsClosedImmersion i] (h : V ≤ U) (B : Presentation i U) :
    Ideal.ofList (B.generators.map (sectionRestriction h).hom) = RingHom.ker (i.app V.1).hom := by
  rw [← Ideal.map_ofList, B.ideal_eq, ← i.ker_apply U, ← i.ker_apply V]
  exact i.ker.map_ideal h

private def restrictedPresentation [IsClosedImmersion i] (h : V ≤ U)
    (hne : Nonempty (i ⁻¹ᵁ V.1)) (B : Presentation i U) : Presentation i V where
  generators := B.generators.map (sectionRestriction h).hom
  ideal_eq := restrictedIdeal h B
  regular := by
    letI := (sectionRestriction h).hom.toAlgebra
    have hf : (sectionRestriction h).hom.Flat := by
      have eq : (𝟙 X : X ⟶ X).appLE U.1 V.1 h = sectionRestriction h := by
        simp only [sectionRestriction, Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]
        rfl
      rw [← eq]
      exact Scheme.Hom.flat_appLE (𝟙 X) U.2 V.2 h
    letI : Module.Flat (A U) (A V) := hf
    refine ⟨B.regular.1.of_flat, ?_⟩
    rw [Ideal.smul_top_eq_map]
    change (⊤ : Ideal (A V)) ≠ Ideal.map (RingHom.id (A V)) _
    rw [Ideal.map_id, restrictedIdeal h B]
    letI := hne
    apply Ne.symm
    exact RingHom.ker_ne_top (i.app V.1).hom

open _root_.DerivedFormalization.ProjectiveTopForms (exteriorMap exteriorMap_ιMulti)

section Algebra

variable {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)

private def coordinateMap {n m : ℕ} (hm : n = m) :
    (Fin n → R) →ₛₗ[f] (Fin m → S) where
  toFun v j := f (v (Fin.cast hm.symm j))
  map_add' v w := funext fun j => map_add f (v (Fin.cast hm.symm j)) (w (Fin.cast hm.symm j))
  map_smul' a v := funext fun j => map_mul f a (v (Fin.cast hm.symm j))

private theorem coordinateMap_basis {n m : ℕ} (hm : n = m) (j : Fin n) :
    coordinateMap f hm (Pi.basisFun R _ j) = Pi.basisFun S _ (Fin.cast hm j) := by
  subst m
  ext k
  simp only [coordinateMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.cast_refl,
    Pi.basisFun_apply, Pi.single_apply, id_eq]
  split <;> simp_all

private def exteriorScalarIso (n m : ℕ) (hm : n = m) (q : ℕ) :
    (ModuleCat.extendScalars f).obj (ModuleCat.of R (⋀[R]^q (Fin n → R))) ≅
      ModuleCat.of S (⋀[S]^q (Fin m → S)) := by
  subst m
  letI := f.toAlgebra
  exact (((((Pi.basisFun R (Fin n)).exteriorPower q).baseChange S).equiv
    ((Pi.basisFun S (Fin n)).exteriorPower q) (Equiv.refl _))).toModuleIso

private theorem exteriorScalarIso_tmul (n m : ℕ) (hm : n = m) (q : ℕ)
    (b : S) (w : ⋀[R]^q (Fin n → R)) :
    (exteriorScalarIso f n m hm q).hom (b ⊗ₜ[R, f] w) =
      b • exteriorMap f (coordinateMap f hm) q w := by
  subst m
  letI := f.toAlgebra
  let M := ModuleCat.of R (⋀[R]^q (Fin n → R))
  let N := ModuleCat.of S (⋀[S]^q (Fin n → S))
  let g : M ⟶ (ModuleCat.restrictScalars f).obj N :=
    ModuleCat.ofHom (show M →ₗ[R] (ModuleCat.restrictScalars f).obj N from
      { toFun := exteriorMap f (coordinateMap f rfl) q
        map_add' := map_add _
        map_smul' := fun a z => by
          change exteriorMap f (coordinateMap f rfl) q (a • z) =
            f a • exteriorMap f (coordinateMap f rfl) q z
          exact map_smulₛₗ _ _ _ })
  let k := ((ModuleCat.extendRestrictScalarsAdj f).homEquiv M N).symm g
  have hk (a : S) (z : M) : k (a ⊗ₜ[R, f] z) = a • g z := rfl
  have he : (exteriorScalarIso f n n rfl q).hom = k := by
    apply ModuleCat.hom_ext
    apply (((Pi.basisFun R (Fin n)).exteriorPower q).baseChange S).ext
    intro J
    let bR := (Pi.basisFun R (Fin n)).exteriorPower q
    let bS := (Pi.basisFun S (Fin n)).exteriorPower q
    change ((bR.baseChange S).equiv bS (Equiv.refl _)) ((bR.baseChange S) J) =
      k ((bR.baseChange S) J)
    rw [Module.Basis.equiv_apply, Module.Basis.baseChange_apply]
    change bS J = k ((1 : S) ⊗ₜ[R, f] bR J)
    rw [hk]
    change bS J = (1 : S) • exteriorMap f (coordinateMap f rfl) q (bR J)
    simp only [bR, bS, one_smul, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorMap_ιMulti, Function.comp_def, coordinateMap_basis, Fin.cast_refl, id_eq]
  rw [he, hk]
  rfl

private theorem listForm_map (x : List R) (v : Fin x.length → R) :
    listForm (x.map f) (coordinateMap f (List.length_map (f := f) (as := x)).symm v) =
      f (listForm x v) := by
  let y := x.map f
  let m : x.length = y.length := (List.length_map (f := f) (as := x)).symm
  letI : Module R S := Module.compHom S f
  let lhs : (Fin x.length → R) →ₗ[R] S := {
    toFun := fun v => listForm y (coordinateMap f m v)
    map_add' := by simp
    map_smul' := by intro a v; rw [map_smulₛₗ, _root_.map_smul]; rfl }
  let rhs : (Fin x.length → R) →ₗ[R] S := {
    toFun := fun v => f (listForm x v)
    map_add' := by simp
    map_smul' := by intro a v; rw [_root_.map_smul, smul_eq_mul, map_mul]; rfl }
  have he : lhs = rhs := by
    apply (Pi.basisFun R _).ext
    intro j
    change listForm y (coordinateMap f m (Pi.basisFun R _ j)) = f (listForm x (Pi.basisFun R _ j))
    rw [coordinateMap_basis, listForm_basis, listForm_basis]
    simp [y, List.get_eq_getElem]
  exact LinearMap.congr_fun he v

private theorem differential_mapScalars (x : List R) (q : ℕ)
    (w : ⋀[R]^(q+1) (Fin x.length → R)) :
    differential (listForm (x.map f)) q
        (exteriorMap f (coordinateMap f (List.length_map (f := f) (as := x)).symm) (q+1) w) =
      exteriorMap f (coordinateMap f (List.length_map (f := f) (as := x)).symm) q
        (differential (listForm x) q w) := by
  have hw : w ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R (q+1))) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hw using Submodule.span_induction with
  | zero => simp
  | add v w _ _ hv hw => simp [hv, hw]
  | smul a w _ hw => simp [hw, map_smulₛₗ]
  | mem w hw =>
      obtain ⟨v, rfl⟩ := hw
      simp only [exteriorMap_ιMulti, differential_ιMulti, map_sum, map_smulₛₗ,
        map_pow, map_neg, map_one, Function.comp_def, listForm_map f]

end Algebra

open private pullbackComparison pullbackComparison_adjunction from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
open Specs.SchemeFoundations.AffineModuleOperations (pushforwardSectionsIso)

private def sheafBaseChange (h : V ≤ U) :
    tilde.functor (A U) ⋙ restriction h ≅ extended h ⋙ tilde.functor (A V) :=
  Functor.isoWhiskerLeft _ (restrictFunctorIsoPullback (inclusion h)) ≪≫
    pullbackComparison (sectionRestriction h)

private theorem sheafBaseChange_numerator (h : V ≤ U) (M : ModuleCat (A U)) (m : M) :
    ((sheafBaseChange h).hom.app M).app ⊤ (restrictGlobal h _ (tilde.toOpen M ⊤ m)) =
      tilde.toOpen ((extended h).obj M) ⊤ ((1 : A V) ⊗ₜ[A U, (sectionRestriction h).hom] m) := by
  let φ := sectionRestriction h
  let j := inclusion h
  let N := tilde ((extended h).obj M)
  let a := pullbackPushforwardAdjunction j
  let r := restrictAdjunction j
  let k : (Scheme.Modules.pullback j).obj (tilde M) ⟶ N := (pullbackComparison φ).hom.app M
  have hb := pullbackComparison_adjunction φ M N (𝟙 N)
  have hb' := congrArg (fun g : M ⟶ _ => g m) hb
  change (a.homEquiv _ _ (k ≫ 𝟙 N)).app ⊤ (tilde.toOpen M ⊤ m) =
    tilde.toOpen ((extended h).obj M) ⊤ ((1 : A V) ⊗ₜ[A U, (sectionRestriction h).hom] m) at hb'
  have hk : k ≫ 𝟙 N = k := Category.comp_id k
  erw [hk] at hb'
  let l := (restrictFunctorIsoPullback j).hom.app (tilde M) ≫ k
  have hc : r.homEquiv (tilde M) N l = a.homEquiv (tilde M) N k := by
    dsimp only [l]
    rw [Adjunction.homEquiv_naturality_right, restrictFunctorIsoPullback,
      Adjunction.homEquiv_leftAdjointUniq_hom_app]
    exact (a.homEquiv_unit (tilde M) N k).symm
  let evaluate (g : tilde M ⟶ (pushforward j).obj N) := g.app ⊤ (tilde.toOpen M ⊤ m)
  exact (congrArg evaluate (r.homEquiv_unit (tilde M) N l)).symm.trans
    ((congrArg evaluate hc).trans hb')

private theorem restrictGlobal_natural (h : V ≤ U) {M N : (chart U).Modules} (f : M ⟶ N)
    (s : Γ(M, ⊤)) :
    ((restriction h).map f).app ⊤ (restrictGlobal h M s) = restrictGlobal h N (f.app ⊤ s) := by
  let W := inclusion h ''ᵁ (⊤ : (chart V).Opens)
  exact congrArg (fun g : Γ(M, ⊤) ⟶ Γ(N, W) => g s)
    (f.mapPresheaf.naturality (homOfLE (show W ≤ ⊤ from le_top)).op)

private theorem composedRestriction_section (h : V ≤ U) (M : X.Modules)
    (s : Γ(M, U.1)) :
    (chartSections V M).hom (((composedRestriction h).hom.app M).app ⊤
      (restrictGlobal h _ ((chartSections U M).inv s))) =
    M.presheaf.map (homOfLE h).op s := by
  change (M.presheaf.map _ ≫ M.presheaf.map _ ≫ M.presheaf.map _ ≫
    M.presheaf.map _ ≫ M.presheaf.map _) s = _
  simp only [← M.presheaf.map_comp]
  congr 2

private abbrev scalarTerm (h : V ≤ U) (B : Presentation i U)
    [IsClosedImmersion i] (hne : Nonempty (i ⁻¹ᵁ V.1)) (q : ℕ) :
    (extended h).obj ((listComplex B.generators).X q) ≅
      (listComplex (restrictedPresentation h hne B).generators).X q :=
  exteriorScalarIso (sectionRestriction h).hom _ _ (List.length_map _).symm q

private theorem scalarTerm_comm (h : V ≤ U) (B : Presentation i U)
    [IsClosedImmersion i] (hne : Nonempty (i ⁻¹ᵁ V.1)) (q : ℕ) :
    (scalarTerm h B hne (q+1)).hom ≫ (listComplex (restrictedPresentation h hne B).generators).d
        (q+1) q =
      (extended h).map ((listComplex B.generators).d (q+1) q) ≫ (scalarTerm h B hne q).hom := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro w
  simp only [ModuleCat.comp_apply, ModuleCat.ExtendScalars.map_tmul]
  simp only [listComplex, complex, ChainComplex.of_d]
  change differential (listForm (B.generators.map (sectionRestriction h).hom)) q
      ((scalarTerm h B hne (q+1)).hom ((1 : A V) ⊗ₜ[A U, (sectionRestriction h).hom] w)) =
    (scalarTerm h B hne q).hom ((1 : A V) ⊗ₜ[A U, (sectionRestriction h).hom]
      differential (listForm B.generators) q w)
  rw [show (scalarTerm h B hne (q+1)).hom ((1 : A V) ⊗ₜ[A U, (sectionRestriction h).hom] w) =
      (1 : A V) • exteriorMap (sectionRestriction h).hom (coordinateMap (sectionRestriction h).hom
        (List.length_map _).symm) (q+1) w from exteriorScalarIso_tmul _ _ _ _ _ _ _]
  rw [show (scalarTerm h B hne q).hom ((1 : A V) ⊗ₜ[A U, (sectionRestriction h).hom]
      differential (listForm B.generators) q w) =
      (1 : A V) • exteriorMap (sectionRestriction h).hom (coordinateMap (sectionRestriction h).hom
        (List.length_map _).symm) q (differential (listForm B.generators) q w) from
      exteriorScalarIso_tmul _ _ _ _ _ _ _]
  simp only [one_smul]
  exact differential_mapScalars _ _ _ _

private def termComparison (h : V ≤ U) (B : Presentation i U)
    [IsClosedImmersion i] (hne : Nonempty (i ⁻¹ᵁ V.1)) (q : ℕ) :
    ((restrictionComplex h).obj (koszul B)).X (-(q : ℤ)) ≅
      (koszul (restrictedPresentation h hne B)).X (-(q : ℤ)) :=
  (restriction h).mapIso (degree B q) ≪≫ (sheafBaseChange h).app _ ≪≫
    (tilde.functor (A V)).mapIso (scalarTerm h B hne q) ≪≫
    (degree (restrictedPresentation h hne B) q).symm

private theorem degree_d (B : Presentation i U) (q : ℕ) :
    (koszul B).d (-((q+1 : ℕ) : ℤ)) (-(q : ℤ)) =
      (degree B (q+1)).hom ≫ (tilde.functor (A U)).map
        ((listComplex B.generators).d (q+1) q) ≫ (degree B q).inv :=
  extend_d_eq _ _ rfl rfl

private theorem termComparison_comm (h : V ≤ U) (B : Presentation i U)
    [IsClosedImmersion i] (hne : Nonempty (i ⁻¹ᵁ V.1)) (q : ℕ) :
    (termComparison h B hne (q+1)).hom ≫ (koszul (restrictedPresentation h hne B)).d
        (-((q+1 : ℕ) : ℤ)) (-(q : ℤ)) =
      ((restrictionComplex h).obj (koszul B)).d (-((q+1 : ℕ) : ℤ)) (-(q : ℤ)) ≫
        (termComparison h B hne q).hom := by
  let D := restrictedPresentation h hne B
  change _ ≫ (koszul D).d _ _ = (restriction h).map ((koszul B).d _ _) ≫ _
  rw [degree_d D q, degree_d B q]
  dsimp only [termComparison, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom]
  rw [(restriction h).map_comp, (restriction h).map_comp]
  simp only [D, Category.assoc, Iso.inv_hom_id_assoc]
  have cancel : (restriction h).map (degree B q).inv ≫ (restriction h).map (degree B q).hom =
      𝟙 _ := ((restriction h).mapIso (degree B q)).inv_hom_id
  rw [reassoc_of% cancel]
  rw [← (tilde.functor (A V)).map_comp_assoc, scalarTerm_comm, Functor.map_comp]
  simp only [Category.assoc]
  have t := (sheafBaseChange h).hom.naturality ((listComplex B.generators).d (q+1) q)
  rw [Functor.comp_map, Functor.comp_map] at t
  rw [← reassoc_of% t]

private theorem koszul_positive (B : Presentation i U) (p : ℤ) (hp : 0 < p) :
    IsZero ((koszul B).X p) :=
  isZero_extend_X _ _ _ (fun j hj => by simp [ComplexShape.embeddingDownNat] at hj; omega)

private def comparisonDegree (h : V ≤ U) (B : Presentation i U)
    [IsClosedImmersion i] (hne : Nonempty (i ⁻¹ᵁ V.1)) (p : ℤ) :
    ((restrictionComplex h).obj (koszul B)).X p ≅ (koszul (restrictedPresentation h hne B)).X p :=
  match p with
  | .ofNat 0 => termComparison h B hne 0
  | .ofNat (n+1) => ((restriction h).map_isZero (koszul_positive B _ (Int.natCast_succ_pos n))).iso
      (koszul_positive (restrictedPresentation h hne B) _ (Int.natCast_succ_pos n))
  | .negSucc n => termComparison h B hne (n+1)

private theorem comparisonDegree_neg (h : V ≤ U) (B : Presentation i U)
    [IsClosedImmersion i] (hne : Nonempty (i ⁻¹ᵁ V.1)) (q : ℕ) :
    comparisonDegree h B hne (-(q : ℤ)) = termComparison h B hne q := by
  cases q <;> rfl

private def comparison (h : V ≤ U) (B : Presentation i U)
    [IsClosedImmersion i] (hne : Nonempty (i ⁻¹ᵁ V.1)) :
    (restrictionComplex h).obj (koszul B) ≅ koszul (restrictedPresentation h hne B) :=
  Hom.isoOfComponents (comparisonDegree h B hne) (by
    intro p j hpj
    have hj : p + 1 = j := hpj
    by_cases hj' : 0 < j
    · exact (koszul_positive (restrictedPresentation h hne B) j hj').eq_of_tgt _ _
    · let n := j.natAbs
      have e₁ : -((n+1 : ℕ) : ℤ) = p := by dsimp [n]; omega
      have e₂ : -(n : ℤ) = j := by dsimp [n]; omega
      rw [← e₁, ← e₂, comparisonDegree_neg, comparisonDegree_neg]
      exact termComparison_comm h B hne n)

private theorem comparison_term (h : V ≤ U) (B : Presentation i U)
    [IsClosedImmersion i] (hne : Nonempty (i ⁻¹ᵁ V.1)) (q : ℕ) :
    (comparison h B hne).hom.f (-(q : ℤ)) ≫
        (degree (restrictedPresentation h hne B) q).hom =
      (restriction h).map (degree B q).hom ≫
        ((sheafBaseChange h).hom.app ((listComplex B.generators).X q)) ≫
        (tilde.functor (A V)).map (scalarTerm h B hne q).hom := by
  change (comparisonDegree h B hne (-(q : ℤ))).hom ≫ _ = _
  rw [comparisonDegree_neg]
  simp [termComparison]

open private toOpen_map_apply from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel

/-- Maps from an associated module restricted to the new affine chart are
determined by the restrictions of the original numerators. -/
private theorem restricted_tilde_hom_ext (h : V ≤ U) {M : ModuleCat (A U)}
    {N : (chart V).Modules} {f g : (restriction h).obj (tilde M) ⟶ N}
    (eq : ∀ m : M, f.app ⊤ (restrictGlobal h _ (tilde.toOpen M ⊤ m)) =
      g.app ⊤ (restrictGlobal h _ (tilde.toOpen M ⊤ m))) : f = g := by
  let r := restrictAdjunction (inclusion h)
  apply (r.homEquiv _ _).injective
  apply ((tilde.adjunction (R := A U)).homEquiv _ _).injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  rw [Adjunction.homEquiv_unit r, Adjunction.homEquiv_unit r]
  exact eq m

private abbrev zeroTerm (B : Presentation i U) :=
  (listComplex B.generators).X 0

private abbrev augmentationTerm (B : Presentation i U) (a : Augmentation B) :
    tilde (zeroTerm B) ⟶ (restrict U).obj (closedUnit i) :=
  (degree B 0).inv ≫ a.map.f 0 ≫
    (restrict U).map (singleObjXSelf (.up ℤ) 0 (closedUnit i)).hom

private def zeroWedge (R : Type u) [CommRing R] (n : ℕ) (r : R) :
    ⋀[R]^0 (Fin n → R) :=
  r • exteriorPower.ιMulti R 0 Fin.elim0

private theorem zeroWedge_eval (R : Type u) [CommRing R] (n : ℕ) (r : R) :
    exteriorPower.zeroEquiv R (Fin n → R) (zeroWedge R n r) = r := by
  simp [zeroWedge, exteriorPower.zeroEquiv_ιMulti]

private theorem augmentationTerm_numerator (B : Presentation i U) (a : Augmentation B) (r : A U) :
    (chartSections U (closedUnit i)).hom
      ((augmentationTerm B a).app ⊤ (tilde.toOpen (zeroTerm B) ⊤
        (zeroWedge (A U) B.generators.length r))) = i.app U.1 r := by
  have eq : augmentationTerm B a =
      (tilde.functor (A U)).map (augmentationZero B.generators) ≫ a.quotientIso.hom := by
    dsimp only [augmentationTerm]
    rw [a.map_zero, Iso.inv_hom_id_assoc]
  rw [eq]
  change (chartSections U (closedUnit i)).hom
    (a.quotientIso.hom.app ⊤ ((tilde.map (augmentationZero B.generators)).app ⊤
      (tilde.toOpen _ ⊤ (zeroWedge (A U) B.generators.length r)))) = _
  rw [toOpen_map_apply]
  have hz : (augmentationZero B.generators) (zeroWedge (A U) B.generators.length r) =
      Ideal.Quotient.mk _ r :=
    congrArg (Ideal.Quotient.mk _) (zeroWedge_eval (A U) B.generators.length r)
  rw [hz]
  exact a.quotient_formula r

private theorem scalarTerm_zero (h : V ≤ U) (B : Presentation i U)
    [IsClosedImmersion i] (hne : Nonempty (i ⁻¹ᵁ V.1)) (r : A U) :
    (scalarTerm h B hne 0).hom
      ((1 : A V) ⊗ₜ[A U, (sectionRestriction h).hom] zeroWedge (A U) B.generators.length r) =
    zeroWedge (A V) (restrictedPresentation h hne B).generators.length (sectionRestriction h r) := by
  have e := exteriorScalarIso_tmul (sectionRestriction h).hom B.generators.length
    (restrictedPresentation h hne B).generators.length (List.length_map _).symm 0
    1 (zeroWedge (A U) B.generators.length r)
  refine e.trans ?_
  simp only [one_smul, zeroWedge, map_smulₛₗ, exteriorMap_ιMulti]
  rfl

private theorem augmentationTerm_comm (h : V ≤ U) (B : Presentation i U)
    [IsClosedImmersion i] (hne : Nonempty (i ⁻¹ᵁ V.1))
    (a : Augmentation B) (d : Augmentation (restrictedPresentation h hne B)) :
    (sheafBaseChange h).hom.app (zeroTerm B) ≫
        (tilde.functor (A V)).map (scalarTerm h B hne 0).hom ≫
          augmentationTerm (restrictedPresentation h hne B) d =
      (restriction h).map (augmentationTerm B a) ≫
        (composedRestriction h).hom.app (closedUnit i) := by
  let D := restrictedPresentation h hne B
  let C := closedUnit i
  apply restricted_tilde_hom_ext h
  intro w
  let r := exteriorPower.zeroEquiv (A U) (Fin B.generators.length → A U) w
  have hw : w = zeroWedge (A U) B.generators.length r :=
    (exteriorPower.zeroEquiv (A U) (Fin B.generators.length → A U)).injective
      (zeroWedge_eval _ _ r).symm
  rw [hw]
  apply (chartSections V C).addCommGroupIsoToAddEquiv.injective
  let s := tilde.toOpen (zeroTerm B) ⊤ (zeroWedge (A U) B.generators.length r)
  change (chartSections V C).hom ((augmentationTerm D d).app ⊤
      ((tilde.map (scalarTerm h B hne 0).hom).app ⊤
        (((sheafBaseChange h).hom.app (zeroTerm B)).app ⊤ (restrictGlobal h _ s)))) =
    (chartSections V C).hom (((composedRestriction h).hom.app C).app ⊤
      (((restriction h).map (augmentationTerm B a)).app ⊤ (restrictGlobal h _ s)))
  rw [sheafBaseChange_numerator, toOpen_map_apply, scalarTerm_zero, augmentationTerm_numerator,
    restrictGlobal_natural]
  let v := (augmentationTerm B a).app ⊤ s
  have hc := composedRestriction_section h C ((chartSections U C).hom v)
  have hv : (chartSections U C).inv ((chartSections U C).hom v) = v :=
    (chartSections U C).addCommGroupIsoToAddEquiv.symm_apply_apply v
  rw [hv, augmentationTerm_numerator] at hc
  rw [hc]
  exact congrArg (fun f : A U ⟶ Γ(Z, i ⁻¹ᵁ V.1) => f r)
    (i.naturality (homOfLE h).op)

private theorem augmentation_comm (h : V ≤ U) (B : Presentation i U) [IsClosedImmersion i]
    (hne : Nonempty (i ⁻¹ᵁ V.1)) (a : Augmentation B)
    (d : Augmentation (restrictedPresentation h hne B)) :
    (comparison h B hne).hom ≫ d.map =
      (restrictionComplex h).map a.map ≫ (restrictedAugmentationTarget (i := i) h).hom := by
  let D := restrictedPresentation h hne B
  let R := restriction h
  let C := closedUnit i
  apply HomologicalComplex.hom_ext
  intro p
  by_cases hp : p = 0
  · subst p
    let z := (singleObjXSelf (.up ℤ) 0 C).hom
    change (comparison h B hne).hom.f 0 ≫ d.map.f 0 =
      R.map (a.map.f 0) ≫ (composedRestriction h).hom.app _
    apply (cancel_mono ((restrict V).map z)).mp
    simp only [Category.assoc]
    rw [← (composedRestriction h).hom.naturality z]
    change _ = R.map (a.map.f 0) ≫ R.map ((restrict U).map z) ≫
      (composedRestriction h).hom.app C
    apply (cancel_epi (R.map (degree B 0).inv)).mp
    have e0 : (comparison h B hne).hom.f 0 ≫ (degree D 0).hom =
        R.map (degree B 0).hom ≫ (sheafBaseChange h).hom.app (zeroTerm B) ≫
          (tilde.functor (A V)).map (scalarTerm h B hne 0).hom := comparison_term h B hne 0
    have e1 := congrArg (fun f => f ≫ (degree D 0).inv) e0
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at e1
    rw [e1]
    simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id]
    exact augmentationTerm_comm h B hne a d
  · exact ((restrict V).map_isZero (isZero_single_obj_X (.up ℤ) 0 C p hp)).eq_of_tgt _ _

theorem refinement : refinementType.{u} := by
  intro X Z i hi U V h hne B a
  let D := restrictedPresentation h hne B
  obtain ⟨d⟩ := AffineRegularImmersionKoszulModel.augmentation i V D
  refine ⟨D, rfl, d, pullbackComparison (sectionRestriction h), comparison h B hne,
    scalarTerm h B hne, pullbackComparison_adjunction _, ?_, ?_, augmentation_comm h B hne a d, ?_⟩
  · intro q b v
    have et := exteriorScalarIso_tmul (sectionRestriction h).hom B.generators.length
      D.generators.length (List.length_map _).symm q b (exteriorPower.ιMulti (A U) q v)
    rw [exteriorMap_ιMulti] at et
    exact et
  · intro q
    exact comparison_term h B hne q
  · intro r
    rw [comparison_term h B hne]
    change (tilde.map (scalarTerm h B hne B.generators.length).hom).app ⊤
        (((sheafBaseChange h).hom.app _).app ⊤
          (((restriction h).map (degree B B.generators.length).hom).app ⊤
            (restrictGlobal h _ ((degree B B.generators.length).inv.app ⊤
              (tilde.toOpen _ ⊤ (r • orderedWedge B.generators)))))) = _
    rw [restrictGlobal_natural]
    simp only [← AddCommGrpCat.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    have en := sheafBaseChange_numerator h ((listComplex B.generators).X B.generators.length)
      (r • orderedWedge B.generators)
    erw [en]
    rw [toOpen_map_apply]
    congr 1
    have et := exteriorScalarIso_tmul (sectionRestriction h).hom B.generators.length
      D.generators.length (List.length_map _).symm B.generators.length 1
      (r • orderedWedge B.generators)
    simp only [one_smul, map_smulₛₗ, orderedWedge, exteriorMap_ιMulti,
      Function.comp_def, coordinateMap_basis] at et
    exact et

end SchemeFoundations.AffineKoszulAugmentationRestriction
