import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AmbientProjectiveTraceDuality
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveCanonicalForms
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveSingleTwistPairing
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveTwistDevissage
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveTwistResolution
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections
import MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.DerivedHomAdjunction
import Mathlib.Algebra.Category.ModuleCat.Projective

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.AmbientProjectiveTraceDuality

open Specs.SchemeFoundations.AmbientProjectiveTraceDuality
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.DerivedSchemeSections (derivedBaseSectionsValue)
open SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open AdvancedHomologicalAlgebra.CechToCohomology
  (intComputationDerivedIso natResolutionPlus natResolutionPlusι)

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false

variable {A : CommRingCat.{u}} {n : ℕ}

private theorem sections_negative (M : ProjectiveComparison A n) (F : (P M.p).Modules)
    (r : ℤ) (hr : r < 0) :
    IsZero ((DerivedCategory.homologyFunctor _ r).obj ((RGamma M).obj (sheafStalk F))) := by
  let S := sections (⊤ : (P M.p).Opens) ⋙ baseScalars (structuralMap M) ⊤
  let I := injectiveResolution F
  let L := (S.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex
  let e := intComputationDerivedIso S F (natResolutionPlus I) (natResolutionPlusι I)
    (inferInstanceAs (QuasiIso I.ι')) (fun i => inferInstanceAs (Injective (I.cochainComplex.X i)))
  have hz : IsZero (L.X r) := by
    change IsZero (S.obj (I.cochainComplex.X r))
    exact S.map_isZero (I.cochainComplex.isZero_of_isStrictlyGE 0 r hr)
  have hL : IsZero (L.homology r) :=
    (exactAt_iff_isZero_homology _ _).mp ((L.sc r).exact_of_isZero_X₂ hz)
  apply hL.of_iso
  exact (DerivedCategory.Plus.homologyFunctor _ r).mapIso e ≪≫
    (DerivedCategory.homologyFunctorFactors _ r).app L

private theorem traceTwist_zero (M : ProjectiveComparison A n) (hn : n ≠ 0) :
    IsZero (H M.p (traceDegree n) 0) := by
  have : IsEmpty (Lower n (traceDegree n)) := ⟨fun a => by
    have ha := a.property.resolve_left hn
    have hs : 0 ≤ ∑ i, a.val.val i := Finset.sum_nonneg (fun i _ => ha i)
    rw [a.val.property] at hs
    simp [traceDegree] at hs
    omega⟩
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact (M.lower (traceDegree n)).injective.subsingleton

private theorem trace_source_concentrated (M : ProjectiveComparison A n)
    (e : TopForms M ≅ CanonicalTwist M) (r : ℤ) (hr : r ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ r).obj ((RGamma M).obj (shiftedTopForms M))) := by
  let W := sheafStalk (TopForms M)
  let F := DerivedCategory.homologyFunctor (ModuleCat.{u} A)
  let E := (F r).mapIso (((RGamma M).commShiftIso (n : ℤ)).app W) ≪≫
    ((F 0).shiftIso (n : ℤ) r ((n : ℤ) + r) rfl).app ((RGamma M).obj W)
  apply IsZero.of_iso _ E
  by_cases h : (n : ℤ) + r < 0
  · exact sections_negative M (TopForms M) ((n : ℤ) + r) h
  · let q := ((n : ℤ) + r).toNat
    have hq : (q : ℤ) = (n : ℤ) + r := Int.toNat_of_nonneg (le_of_not_gt h)
    have hqn : q ≠ n := by omega
    rw [← hq]
    apply IsZero.of_iso _ (sectionCohomology M q (TopForms M) ≪≫
      (baseCohomologyFunctor M q).mapIso e)
    by_cases hq0 : q = 0
    · rw [hq0]
      exact traceTwist_zero M (by omega)
    · exact M.vanishes q (traceDegree n) hq0 hqn

/-- A map from a complex concentrated in degree zero to a degree-zero stalk
is uniquely prescribed by its degree-zero cohomology map. -/
private theorem existsUnique_stalk_map {C : Type*} [Category* C] [Abelian C]
    (X : DerivedCategory C) (Y : C)
    (h : ∀ r : ℤ, r ≠ 0 → IsZero ((DerivedCategory.homologyFunctor C r).obj X))
    (l : (DerivedCategory.homologyFunctor C 0).obj X ⟶ Y) :
    ∃ t : X ⟶ (DerivedCategory.singleFunctor C 0).obj Y,
      (DerivedCategory.homologyFunctor C 0).map t ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).hom.app Y = l ∧
      ∀ t', (DerivedCategory.homologyFunctor C 0).map t' ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).hom.app Y = l → t' = t := by
  let : X.IsGE 0 := (DerivedCategory.isGE_iff X 0).mpr (fun r hr => h r hr.ne)
  let : X.IsLE 0 := (DerivedCategory.isLE_iff X 0).mpr (fun r hr => h r hr.ne')
  obtain ⟨V, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X 0
  let F := DerivedCategory.homologyFunctor C 0
  let S := DerivedCategory.singleFunctor C 0
  let a := (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).hom
  let m : V ⟶ Y := (DerivedCategory.singleFunctorCompHomologyFunctorIso C 0).inv.app V ≫ F.map e.inv ≫ l
  let t := e.hom ≫ S.map m
  have ht : F.map t ≫ a.app Y = l := by
    rw [Functor.map_comp, Category.assoc]
    change F.map e.hom ≫ (S ⋙ F).map m ≫ a.app Y = l
    rw [a.naturality m]
    change F.map e.hom ≫ a.app V ≫ m = l
    simp [m, a]
  refine ⟨t, ht, fun t' ht' => ?_⟩
  have ht'₂ : F.map t' = F.map t := (cancel_mono (a.app Y)).mp (ht'.trans ht.symm)
  obtain ⟨m', hm'⟩ := S.map_surjective (e.inv ≫ t')
  have hm : m' = m := by
    apply (cancel_epi (a.app V)).mp
    change a.app V ≫ (𝟭 C).map m' = a.app V ≫ (𝟭 C).map m
    rw [← a.naturality m', ← a.naturality m]
    change F.map (S.map m') ≫ a.app Y = F.map (S.map m) ≫ a.app Y
    rw [hm', Functor.map_comp, ht'₂]
    have hc : F.map e.inv ≫ F.map e.hom = 𝟙 _ := by
      rw [← F.map_comp, e.inv_hom_id, F.map_id]
    simp only [t, Functor.map_comp, ← Category.assoc, hc]
    rw [Category.id_comp]
  rw [hm] at hm'
  simpa [t] using congrArg (e.hom ≫ ·) hm'.symm

theorem coefficientTrace : CoefficientTraceStatement.{u} := by
  intro k _ n M e _
  let h := trace_source_concentrated M e
  exact ⟨h, existsUnique_stalk_map _ _ h (traceOnCohomology M e)⟩

private theorem traceExponent_unique (a : Upper n (traceDegree n)) : a = traceExponent n := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  rcases a.property with h | h
  · subst n
    change Fin 1 at i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change a.val.val 0 = (-1 : ℤ)
    simpa [traceDegree, Index] using a.val.property
  · have hle (j : Index n) (_ : j ∈ (Finset.univ : Finset (Index n))) :
        a.val.val j ≤ (-1 : ℤ) := by have := h j; omega
    have hsum : ∑ j : Index n, a.val.val j = ∑ _j : Index n, (-1 : ℤ) := by
      rw [a.val.property]
      simp [traceDegree, Index]
    exact (Finset.sum_eq_sum_iff_of_le hle).mp hsum i (Finset.mem_univ i)

private theorem coefficient_isIso (M : ProjectiveComparison A n) : IsIso (coefficient M) := by
  have : Subsingleton (Upper n (traceDegree n)) :=
    ⟨fun a b => (traceExponent_unique a).trans (traceExponent_unique b).symm⟩
  let e := (M.upper (traceDegree n)).trans
    (Finsupp.uniqueLinearEquiv A A (traceExponent n))
  let f : H M.p (traceDegree n) n ≅ ModuleCat.of A A := e.toModuleIso
  have hf : f.hom = coefficient M := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  rw [← hf]
  infer_instance

/-- The normalized coefficient trace is an isomorphism to the scalar stalk. -/
theorem coefficientTrace_isIso (M : ProjectiveComparison A n) (e : TopForms M ≅ CanonicalTwist M)
    (t : (RGamma M).obj (shiftedTopForms M) ⟶ scalarStalk A)
    (ht : IsCoefficientTrace M e t) : IsIso t := by
  apply (DerivedCategory.isIso_iff (ModuleCat.{u} A) t).mpr
  intro i
  by_cases hi : i = 0
  · subst i
    have : IsIso (coefficient M) := coefficient_isIso M
    have : IsIso (traceOnCohomology M e) := by
      unfold traceOnCohomology
      infer_instance
    have hcomp : IsIso ((DerivedCategory.homologyFunctor _ 0).map t ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).hom.app
          (ModuleCat.of A A)) := ht.symm ▸ inferInstanceAs (IsIso (traceOnCohomology M e))
    exact IsIso.of_isIso_comp_right _
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).hom.app
        (ModuleCat.of A A))
  · have h := trace_source_concentrated M e i hi
    have h' : IsZero ((DerivedCategory.homologyFunctor _ i).obj (scalarStalk A)) := by
      rcases lt_or_gt_of_ne hi with h | h
      · exact DerivedCategory.isZero_of_isGE _ 0 _ h
      · exact DerivedCategory.isZero_of_isLE _ 0 _ h
    exact h.isIso h' _


section Field

variable {k : Type u} [Field k]

private abbrev Vect := ModuleCat.{u} k
private abbrev Cochains := CochainComplex (Vect (k := k)) ℤ

private theorem vectorSpace_projective (V : Vect (k := k)) : Projective V := by
  let : Module.Projective k V := Module.Projective.of_basis (Module.Free.chooseBasis k V)
  exact inferInstanceAs (Projective (ModuleCat.of k V))

private abbrev zeroDifferential (V : ℤ → Vect (k := k)) : Cochains (k := k) where
  X := V
  d _ _ := 0
  shape _ _ _ := rfl
  d_comp_d' _ _ _ _ _ := zero_comp

private theorem zeroDifferential_projective (V : ℤ → Vect (k := k)) :
    (zeroDifferential V).IsKProjective := by
  classical
  constructor
  intro L f hL
  have prev (i : ℤ) : (ComplexShape.up ℤ).prev i = i - 1 :=
    (ComplexShape.up ℤ).prev_eq' (show i - 1 + 1 = i by omega)
  have closed (i : ℤ) : f.f i ≫ (L.sc i).g = 0 := by
    change f.f i ≫ L.d i ((ComplexShape.up ℤ).next i) = 0
    rw [f.comm i ((ComplexShape.up ℤ).next i)]
    exact zero_comp
  let s (i : ℤ) : (zeroDifferential V).X i ⟶ L.X ((ComplexShape.up ℤ).prev i) :=
    let : Projective ((zeroDifferential V).X i) := vectorSpace_projective (V i)
    (hL i).liftFromProjective (f.f i) (closed i)
  have hs (i : ℤ) : s i ≫ L.d ((ComplexShape.up ℤ).prev i) i = f.f i := by
    let : Projective ((zeroDifferential V).X i) := vectorSpace_projective (V i)
    exact (hL i).liftFromProjective_comp (f.f i) (closed i)
  let h (i j : ℤ) : (zeroDifferential V).X i ⟶ L.X j :=
    if h : j = (ComplexShape.up ℤ).prev i then s i ≫ eqToHom (congrArg L.X h.symm) else 0
  refine ⟨⟨h, ?_, ?_⟩⟩
  · intro i j hij
    have ne : j ≠ (ComplexShape.up ℤ).prev i := by
      intro e
      apply hij
      change j + 1 = i
      rw [e, prev]
      omega
    simp only [h, dite_eq_right ne]
  · intro i
    have hz : dNext i h = 0 := by
      change (0 : (zeroDifferential V).X i ⟶ (zeroDifferential V).X ((ComplexShape.up ℤ).next i)) ≫ _ = 0
      exact zero_comp
    change f.f i = dNext i h + h i ((ComplexShape.up ℤ).prev i) ≫
      L.d ((ComplexShape.up ℤ).prev i) i + (0 : (zeroDifferential V).X i ⟶ L.X i)
    rw [hz, zero_add, add_zero]
    simpa [h] using (hs i).symm

private def zeroDifferentialHomology (V : ℤ → Vect (k := k)) (i : ℤ) :
    (zeroDifferential V).homology i ≅ V i :=
  ((zeroDifferential V).isoHomologyπ ((ComplexShape.up ℤ).prev i) i rfl rfl).symm ≪≫
    (zeroDifferential V).iCyclesIso i ((ComplexShape.up ℤ).next i) rfl rfl

private theorem zeroDifferentialHomology_natural {V W : ℤ → Vect (k := k)}
    (f : zeroDifferential V ⟶ zeroDifferential W) (i : ℤ) :
    homologyMap f i ≫ (zeroDifferentialHomology W i).hom =
      (zeroDifferentialHomology V i).hom ≫ f.f i := by
  rw [← cancel_epi ((zeroDifferential V).homologyπ i)]
  simp only [zeroDifferentialHomology, Iso.trans_hom, Iso.symm_hom, iCyclesIso_hom]
  rw [← Category.assoc _ (homologyMap f i), homologyπ_naturality, Category.assoc,
    isoHomologyπ_hom_inv_id_assoc]
  simpa only [Category.assoc, isoHomologyπ_hom_inv_id_assoc] using cyclesMap_i f i

private abbrev gradedPieces (K : Cochains (k := k)) (i : ℤ) := K.homology i

/-- Choose cycle representatives of each cohomology module. This gives a
quasi-isomorphism from the same graded vector space with zero differential. -/
private def splitCochain (K : Cochains (k := k)) : zeroDifferential (gradedPieces K) ⟶ K where
  f i :=
    letI := vectorSpace_projective (K.homology i)
    Projective.factorThru (𝟙 (K.homology i)) (K.homologyπ i) ≫ K.iCycles i
  comm' i j _ := by simp [zeroDifferential]

private theorem splitCochain_quasiIso (K : Cochains (k := k)) : QuasiIso (splitCochain K) := by
  rw [quasiIso_iff]
  intro i
  have eq : homologyMap (splitCochain K) i = (zeroDifferentialHomology (gradedPieces K) i).hom := by
    apply (cancel_epi ((zeroDifferential (gradedPieces K)).homologyπ i)).mp
    rw [homologyπ_naturality]
    have := vectorSpace_projective (K.homology i)
    let s := Projective.factorThru (𝟙 (K.homology i)) (K.homologyπ i)
    have hc : cyclesMap (splitCochain K) i = (zeroDifferential (gradedPieces K)).iCycles i ≫ s := by
      apply (cancel_mono (K.iCycles i)).mp
      rw [cyclesMap_i]
      rfl
    rw [hc]
    simp [zeroDifferentialHomology, s, Category.assoc]
  rw [quasiIsoAt_iff_isIso_homologyMap]
  rw [eq]
  infer_instance

local notation "Dk" => DerivedCategory (Vect (k := k))
local notation "Hk" => DerivedCategory.homologyFunctor (Vect (k := k))

private def splitDerived (X : Dk) :
    DerivedCategory.Q.obj (zeroDifferential (gradedPieces (DerivedCategory.Q.objPreimage X))) ≅ X :=
  let K := DerivedCategory.Q.objPreimage X
  letI := splitCochain_quasiIso K
  asIso (DerivedCategory.Q.map (splitCochain K)) ≪≫ DerivedCategory.Q.objObjPreimageIso X

private def gradedIdent (V : ℤ → Vect (k := k)) (i : ℤ) :
    (Hk i).obj (DerivedCategory.Q.obj (zeroDifferential V)) ≅ V i :=
  (DerivedCategory.homologyFunctorFactors _ i).app _ ≪≫ zeroDifferentialHomology V i

private theorem gradedIdent_natural {V W : ℤ → Vect (k := k)}
    (f : zeroDifferential V ⟶ zeroDifferential W) (i : ℤ) :
    (Hk i).map (DerivedCategory.Q.map f) ≫ (gradedIdent W i).hom =
      (gradedIdent V i).hom ≫ f.f i := by
  have e := (DerivedCategory.homologyFunctorFactors (Vect (k := k)) i).hom.naturality f
  change (Hk i).map (DerivedCategory.Q.map f) ≫ _ = _ ≫ homologyMap f i at e
  change (Hk i).map (DerivedCategory.Q.map f) ≫
    (DerivedCategory.homologyFunctorFactors (Vect (k := k)) i).hom.app _ ≫ _ = _
  rw [← Category.assoc, e, Category.assoc, zeroDifferentialHomology_natural]
  rfl

private theorem gradedDerived_map_surjective (V W : ℤ → Vect (k := k)) :
    Function.Surjective (DerivedCategory.Q.map :
      (zeroDifferential V ⟶ zeroDifferential W) →
        (DerivedCategory.Q.obj (zeroDifferential V) ⟶ DerivedCategory.Q.obj (zeroDifferential W))) := by
  intro f
  let := zeroDifferential_projective V
  let Qh := DerivedCategory.Qh (C := Vect (k := k))
  let q := HomotopyCategory.quotient (Vect (k := k)) (.up ℤ)
  let e := DerivedCategory.quotientCompQhIso (Vect (k := k))
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective (zeroDifferential V)
    (q.obj (zeroDifferential W))).surjective
      ((e.inv.app (zeroDifferential V)) ≫ f ≫ (e.hom.app (zeroDifferential W)))
  obtain ⟨h, rfl⟩ := q.map_surjective g
  refine ⟨h, ?_⟩
  have he := e.hom.naturality h
  change DerivedCategory.Q.map h ≫ e.hom.app _ = e.hom.app _ ≫ Qh.map (q.map h) at he
  apply (cancel_mono (e.hom.app (zeroDifferential W))).mp
  rw [he, hg]
  change e.hom.app (zeroDifferential V) ≫ e.inv.app (zeroDifferential V) ≫ _ = _
  simp

/-- Over a field, a morphism in the derived category is uniquely determined
by its maps on cohomology, and every degreewise linear family is realized. -/
theorem cohomologyMaps_bijective (X Y : Dk) :
    Function.Bijective (fun f : X ⟶ Y => fun i : ℤ => (Hk i).map f) := by
  let e := splitDerived X
  let e' := splitDerived Y
  constructor
  · intro f g h
    obtain ⟨a, ha⟩ := gradedDerived_map_surjective _ _ (e.hom ≫ f ≫ e'.inv)
    obtain ⟨b, hb⟩ := gradedDerived_map_surjective _ _ (e.hom ≫ g ≫ e'.inv)
    have hab : a = b := by
      apply HomologicalComplex.Hom.ext
      funext i
      apply (cancel_epi ((gradedIdent (k := k) (gradedPieces (DerivedCategory.Q.objPreimage X)) i).hom)).mp
      rw [← gradedIdent_natural a, ← gradedIdent_natural b, ha, hb]
      simp only [Functor.map_comp, congrFun h i]
    rw [hab, hb] at ha
    exact (cancel_mono e'.inv).mp ((cancel_epi e.hom).mp (by simpa [Category.assoc] using ha.symm))
  · intro f
    let V := gradedPieces (DerivedCategory.Q.objPreimage X)
    let W := gradedPieces (DerivedCategory.Q.objPreimage Y)
    let a : zeroDifferential V ⟶ zeroDifferential W :=
      { f := fun i => (gradedIdent V i).inv ≫
          (Hk i).map e.hom ≫ f i ≫ (Hk i).map e'.inv ≫ (gradedIdent W i).hom
        comm' := fun _ _ _ => by simp [zeroDifferential] }
    refine ⟨e.inv ≫ DerivedCategory.Q.map a ≫ e'.hom, ?_⟩
    funext i
    have ha := gradedIdent_natural a i
    dsimp [a] at ha
    simp only [Iso.hom_inv_id_assoc] at ha
    have he : (Hk i).map (DerivedCategory.Q.map a) =
        (Hk i).map e.hom ≫ f i ≫ (Hk i).map e'.inv := by
      apply (cancel_mono (gradedIdent W i).hom).mp
      simpa only [Category.assoc] using ha
    have hx : (Hk i).map e.inv ≫ (Hk i).map e.hom = 𝟙 _ := by
      rw [← Functor.map_comp, e.inv_hom_id, (Hk i).map_id]
    have hy : (Hk i).map e'.inv ≫ (Hk i).map e'.hom = 𝟙 _ := by
      rw [← Functor.map_comp, e'.inv_hom_id, (Hk i).map_id]
    simp only [Functor.map_comp, he]
    have hx' := reassoc_of% hx
    simp only [Category.assoc, hx']
    simp only [hy, Category.comp_id]

private def liftCohomologyMap {X Y : Dk}
    (f : ∀ i : ℤ, (Hk i).obj X ⟶ (Hk i).obj Y) : X ⟶ Y :=
  (Equiv.ofBijective _ (cohomologyMaps_bijective X Y)).symm f

private theorem liftCohomologyMap_homology {X Y : Dk}
    (f : ∀ i : ℤ, (Hk i).obj X ⟶ (Hk i).obj Y) (i : ℤ) :
    (Hk i).map (liftCohomologyMap f) = f i :=
  congrFun ((Equiv.ofBijective _ (cohomologyMaps_bijective X Y)).apply_symm_apply f) i

/-- Degreewise natural linear maps lift to a natural transformation
with those cohomology maps. -/
def liftCohomologyNatural {C : Type*} [Category* C] {F G : C ⥤ Dk}
    (h : ∀ i : ℤ, F ⋙ Hk i ⟶ G ⋙ Hk i) : F ⟶ G where
  app X := liftCohomologyMap (fun i => (h i).app X)
  naturality {X Y} f := by
    apply (cohomologyMaps_bijective (F.obj X) (G.obj Y)).injective
    funext i
    change (Hk i).map (F.map f ≫ liftCohomologyMap (fun j => (h j).app Y)) =
      (Hk i).map (liftCohomologyMap (fun j => (h j).app X) ≫ G.map f)
    rw [(Hk i).map_comp, (Hk i).map_comp, liftCohomologyMap_homology, liftCohomologyMap_homology]
    exact (h i).naturality f

@[simp]
theorem liftCohomologyNatural_homology {C : Type*} [Category* C] {F G : C ⥤ Dk}
    (h : ∀ i : ℤ, F ⋙ Hk i ⟶ G ⋙ Hk i) (X : C) (i : ℤ) :
    (Hk i).map ((liftCohomologyNatural h).app X) = (h i).app X :=
  liftCohomologyMap_homology _ _

end Field

section Restriction

open Specs.SchemeFoundations.DerivedSheafHom

/-- Restricting modules along a scheme isomorphism is an equivalence,
with the inverse obtained by restricting along the inverse morphism. -/
private def restrictionEquiv {X Y : Scheme.{u}} (e : X ≅ Y) : Y.Modules ≌ X.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.restrictFunctor e.hom)
    (Scheme.Modules.restrictFunctor e.inv)
    ((Scheme.Modules.restrictFunctorId (X := Y)).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.inv_hom_id.symm ≪≫
      Scheme.Modules.restrictFunctorComp e.inv e.hom)
    ((Scheme.Modules.restrictFunctorComp e.hom e.inv).symm ≪≫
      Scheme.Modules.restrictFunctorCongr e.hom_inv_id ≪≫
      Scheme.Modules.restrictFunctorId)

private def exactIsoDerived {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {F G : C ⥤ D} [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteLimits G]
    [PreservesFiniteColimits F] [PreservesFiniteColimits G] (e : F ≅ G) :
    F.mapDerivedCategory ≅ G.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ)) _ _ _ _
    (Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e (.up ℤ)) DerivedCategory.Q)

private def onTopDerivedEquiv (X : Scheme.{u}) : DC X ≌ DC (⊤ : X.Opens).toScheme := by
  let e := restrictionEquiv X.topIso
  let F := onOpen (⊤ : X.Opens)
  let G := e.inverse
  let : G.IsEquivalence := e.isEquivalence_inverse
  letI : PreservesFiniteLimits G := inferInstance
  letI : PreservesFiniteColimits G := inferInstance
  letI := preservesBinaryBiproducts_of_preservesBinaryProducts G
  letI : G.Additive := Functor.additive_of_preservesBinaryBiproducts _
  letI : e.inverse.Additive := inferInstanceAs G.Additive
  letI : e.functor.Additive := inferInstanceAs F.Additive
  letI : PreservesFiniteLimits e.functor := inferInstanceAs (PreservesFiniteLimits F)
  letI : PreservesFiniteColimits e.functor := inferInstanceAs (PreservesFiniteColimits F)
  letI : PreservesFiniteLimits e.inverse := inferInstanceAs (PreservesFiniteLimits G)
  letI : PreservesFiniteColimits e.inverse := inferInstanceAs (PreservesFiniteColimits G)
  exact CategoryTheory.Equivalence.mk F.mapDerivedCategory G.mapDerivedCategory
    ((Functor.mapDerivedCategoryIdIso _).symm ≪≫ exactIsoDerived e.unitIso ≪≫
      (Functor.mapDerivedCategoryCompIso F G).symm)
    (Functor.mapDerivedCategoryCompIso G F ≪≫ exactIsoDerived e.counitIso ≪≫
      Functor.mapDerivedCategoryIdIso _)

private def onTopFullyFaithful (X : Scheme.{u}) : (onOpenDerived (⊤ : X.Opens)).FullyFaithful :=
  (onTopDerivedEquiv X).fullyFaithfulFunctor

variable {k : Type u} [Field k]
variable (M : ProjectiveComparison (CommRingCat.of k) n)
variable {H : InternalMaps.{u}} {S : SignedModel H} {D : DerivedModel H S}
variable (C : SectionsComparison D)

private def globalRepresentative (G : DerivedCategory.Bounded (P M.p).Modules) (r : ℤ)
    (a : (DerivedCategory.homologyFunctor (ModuleCat.{u} k) r).obj
      ((sourceFunctor M D).obj (op G))) :
    DerivedCategory.Bounded.ι.obj G ⟶ (DerivedCategory.Plus.ι.obj (shiftedTopForms M))⟦r⟧ :=
  let U : (P M.p).Opens := ⊤
  let J := onOpenDerived U
  (onTopFullyFaithful (P M.p)).preimage
    (baseComparison C (structuralMap M) U G (shiftedTopForms M) r a ≫
      (J.commShiftIso r).inv.app _)

private theorem globalRepresentative_spec (G : DerivedCategory.Bounded (P M.p).Modules) (r : ℤ)
    (a : (DerivedCategory.homologyFunctor (ModuleCat.{u} k) r).obj
      ((sourceFunctor M D).obj (op G))) :
    Represents M C G r a (globalRepresentative M C G r a) := by
  dsimp only [Represents, globalRepresentative]
  rw [Functor.FullyFaithful.map_preimage, Category.assoc, Iso.inv_hom_id_app]
  exact Category.comp_id _

/-- The normalized comparison on the terminal open determines a unique
global derived morphism for every hypercohomology class. -/
theorem existsUnique_globalRepresentative
    (G : DerivedCategory.Bounded (P M.p).Modules) (r : ℤ)
    (a : (DerivedCategory.homologyFunctor (ModuleCat.{u} k) r).obj
      ((sourceFunctor M D).obj (op G))) :
    ∃! b, Represents M C G r a b := by
  refine ⟨globalRepresentative M C G r a, globalRepresentative_spec M C G r a, ?_⟩
  intro b hb
  apply (onTopFullyFaithful (P M.p)).map_injective
  apply (cancel_mono (((onOpenDerived (⊤ : (P M.p).Opens)).commShiftIso r).hom.app
    (DerivedCategory.Plus.ι.obj (shiftedTopForms M)))).mp
  exact hb.trans (globalRepresentative_spec M C G r a).symm

private theorem baseComparison_precomp {G G' : DerivedCategory.Bounded (P M.p).Modules}
    (f : G' ⟶ G) (r : ℤ)
    (a : (DerivedCategory.homologyFunctor (ModuleCat.{u} k) r).obj
      ((sourceFunctor M D).obj (op G))) :
    baseComparison C (structuralMap M) ⊤ G' (shiftedTopForms M) r
      ((DerivedCategory.homologyFunctor _ r).map ((sourceFunctor M D).map f.op) a) =
    (onOpenDerived (⊤ : (P M.p).Opens)).map (DerivedCategory.Bounded.ι.map f) ≫
      baseComparison C (structuralMap M) ⊤ G (shiftedTopForms M) r a := by
  let U : (P M.p).Opens := ⊤
  let W := shiftedTopForms M
  let p := structuralMap M
  let K := (D.rHom (P M.p)).obj (op G, W)
  let K' := (D.rHom (P M.p)).obj (op G', W)
  let g : K ⟶ K' := (D.rHom (P M.p)).map (f.op, 𝟙 W)
  let e := (C.baseIso p U r).hom
  have he := e.naturality g
  change (baseHypercohomology p U r).map g ≫ e.app K' =
    e.app K ≫ (baseScalars p U).map ((hypercohomology U r).map g) at he
  have hea := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom he) a
  change e.app K' ((baseHypercohomology p U r).map g a) =
    (hypercohomology U r).map g (e.app K a) at hea
  change C.comparison U G' W r (e.app K' ((baseHypercohomology p U r).map g a)) =
    (onOpenDerived U).map (DerivedCategory.Bounded.ι.map f) ≫ C.comparison U G W r (e.app K a)
  rw [hea]
  have hn := C.naturality U f (𝟙 W) r (e.app K a)
  rw [(DerivedCategory.Plus.ι (C := (P M.p).Modules)).map_id, (onOpenDerived U).map_id,
    (shiftFunctor (DC U.toScheme) r).map_id] at hn
  simpa only [Category.comp_id] using hn

private theorem globalRepresentative_precomp {G G' : DerivedCategory.Bounded (P M.p).Modules}
    (f : G' ⟶ G) (r : ℤ)
    (a : (DerivedCategory.homologyFunctor (ModuleCat.{u} k) r).obj
      ((sourceFunctor M D).obj (op G))) :
    globalRepresentative M C G' r
      ((DerivedCategory.homologyFunctor _ r).map ((sourceFunctor M D).map f.op) a) =
    DerivedCategory.Bounded.ι.map f ≫ globalRepresentative M C G r a := by
  let J := onOpenDerived (⊤ : (P M.p).Opens)
  apply (onTopFullyFaithful (P M.p)).map_injective
  change J.map _ = J.map _
  apply (cancel_mono ((J.commShiftIso r).hom.app (DerivedCategory.Plus.ι.obj (shiftedTopForms M)))).mp
  have h := globalRepresentative_spec M C G r a
  have h' := globalRepresentative_spec M C G' r
      ((DerivedCategory.homologyFunctor _ r).map ((sourceFunctor M D).map f.op) a)
  dsimp only [Represents] at h h'
  rw [h', J.map_comp, Category.assoc]
  change _ = (onOpenDerived (⊤ : (P M.p).Opens)).map (DerivedCategory.Bounded.ι.map f) ≫
    ((onOpenDerived (⊤ : (P M.p).Opens)).map (globalRepresentative M C G r a) ≫ _)
  rw [h]
  exact baseComparison_precomp M C f r a

private theorem mapShifted_precomp {G G' : DerivedCategory.Bounded (P M.p).Modules}
    (f : G' ⟶ G) (r : ℤ)
    (b : DerivedCategory.Bounded.ι.obj G ⟶
      (DerivedCategory.Plus.ι.obj (shiftedTopForms M))⟦r⟧) :
    mapShifted M r (DerivedCategory.Bounded.ι.map f ≫ b) =
      (RGamma M).map ((boundedToPlus (P M.p)).map f) ≫ mapShifted M r b := by
  let j := DerivedCategory.Plus.ι (C := (P M.p).Modules)
  dsimp only [mapShifted]
  have h : j.preimage ((DerivedCategory.Bounded.ι.map f ≫ b) ≫
        (j.commShiftIso r).inv.app (shiftedTopForms M)) =
        (boundedToPlus (P M.p)).map f ≫
          j.preimage (b ≫ (j.commShiftIso r).inv.app (shiftedTopForms M)) := by
    apply j.map_injective
    rw [Functor.map_preimage, j.map_comp, Functor.map_preimage]
    exact Category.assoc _ _ _
  rw [h, (RGamma M).map_comp, Category.assoc]

open Specs.DerivedFormalization.DerivedHomModels (Models rHomValue)
open Specs.DerivedFormalization.DerivedHomAdjunction (Cohomology)

variable {L : Models.{u,u} k} (E : Cohomology L)

private abbrev scalarComparison (G : DerivedCategory.Bounded (P M.p).Modules) (r : ℤ) :=
  E.equiv ((RGamma M).obj ((boundedToPlus (P M.p)).obj G))
    (scalarStalk (CommRingCat.of k)) r

/-- Lifts degreewise realizations of the trace formula to a natural
transformation, using the field splitting and precomposition. -/
private theorem assembleTraceMap
    (t : (RGamma M).obj (shiftedTopForms M) ⟶ scalarStalk (CommRingCat.of k))
    (l : ∀ (G : DerivedCategory.Bounded (P M.p).Modules) (r : ℤ),
      (DerivedCategory.homologyFunctor (ModuleCat.{u} k) r).obj ((sourceFunctor M D).obj (op G)) ⟶
      (DerivedCategory.homologyFunctor (ModuleCat.{u} k) r).obj ((targetFunctor M L).obj (op G)))
    (hl : ∀ G r a, scalarComparison M E G r (l G r a) =
      mapShifted M r (globalRepresentative M C G r a) ≫ (shiftFunctor _ r).map t) :
    ∃ T : sourceFunctor M D ⟶ targetFunctor M L, RealizesTrace M D C L E t T := by
  let F := sourceFunctor M D
  let B := targetFunctor M L
  let Hk (r : ℤ) := DerivedCategory.homologyFunctor (ModuleCat.{u} k) r
  let η (r : ℤ) : F ⋙ Hk r ⟶ B ⋙ Hk r :=
    { app := fun G => l G.unop r
      naturality := by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro a
        apply (scalarComparison M E V.unop r).injective
        let φ := f.unop
        change scalarComparison M E V.unop r (l V.unop r ((Hk r).map (F.map φ.op) a)) =
          scalarComparison M E V.unop r ((Hk r).map (B.map φ.op) (l U.unop r a))
        rw [hl, globalRepresentative_precomp M C, mapShifted_precomp M]
        have h := E.natural ((RGamma M).map ((boundedToPlus (P M.p)).map φ))
          (𝟙 (scalarStalk (CommRingCat.of k))) r (l U.unop r a)
        change scalarComparison M E V.unop r ((Hk r).map (B.map φ.op) (l U.unop r a)) = _ at h
        rw [h, hl, (shiftFunctor _ r).map_id]
        simp only [Category.assoc, Category.comp_id] }
  refine ⟨liftCohomologyNatural η, ?_⟩
  intro G r a
  refine ⟨globalRepresentative M C G r a, globalRepresentative_spec M C G r a, ?_⟩
  change scalarComparison M E G r ((Hk r).map ((liftCohomologyNatural η).app (op G)) a) = _
  rw [liftCohomologyNatural_homology]
  exact hl G r a

end Restriction

section DerivedScalars

open CategoryTheory.Functor

variable {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]
  {R S : Type*} [Ring R] [Ring S] [Linear R C] [Linear S E]
  (F : C ⥤ E) [F.Additive]

private theorem derivedPlusQ_map_smul {C : Type*} [Category* C] [Abelian C]
    {R : Type*} [Ring R] [Linear R C] {I J : CochainComplex.Plus C}
    (r : R) (f : I ⟶ J) :
    DerivedCategory.Plus.Q.map (r • f) = r • DerivedCategory.Plus.Q.map f := by
  apply (DerivedCategory.Plus.ι (C := C)).map_injective
  change DerivedCategory.Q.map (r • f.hom) = r • DerivedCategory.Q.map f.hom
  exact (DerivedCategory.Q (C := C)).map_smul r f.hom

/-- Deriving an additive functor preserves a given identification of two
scalar actions. It is enough to check the actions on the original modules. -/
theorem rightDerivedPlus_map_scalar [EnoughInjectives C] (r : R) (s : S)
    (h : ∀ V : C, F.map (r • 𝟙 V) = s • 𝟙 (F.obj V))
    {X Y : DerivedCategory.Plus C} (f : X ⟶ Y) :
    F.rightDerivedFunctorPlus.map (r • f) = s • F.rightDerivedFunctorPlus.map f := by
  let T := F.rightDerivedFunctorPlus
  have hId (X : DerivedCategory.Plus C) : T.map (r • 𝟙 X) = s • 𝟙 (T.obj X) := by
    obtain ⟨n, hn⟩ := X.property
    have : X.IsGE n := (X.isGE_ι_obj_iff n).mp hn
    obtain ⟨J, _, ⟨e⟩⟩ := X.exists_injective_nonempty_iso n
    let I := (InjectiveObject.ι C).mapCochainComplexPlus.obj J
    let K := DerivedCategory.Plus.Q.obj I
    have hI : F.mapCochainComplexPlus.map (r • 𝟙 I) =
        s • 𝟙 (F.mapCochainComplexPlus.obj I) := by
      apply ObjectProperty.hom_ext
      apply HomologicalComplex.Hom.ext
      funext i
      exact h (I.obj.X i)
    have u : IsIso (F.rightDerivedFunctorPlusUnit.app I) := by
      rw [Functor.rightDerivedFunctorPlusUnit_app]
      infer_instance
    have hK : T.map (r • 𝟙 K) = s • 𝟙 (T.obj K) := by
      have he := F.rightDerivedFunctorPlusUnit.naturality (r • 𝟙 I)
      change DerivedCategory.Plus.Q.map (F.mapCochainComplexPlus.map (r • 𝟙 I)) ≫
          F.rightDerivedFunctorPlusUnit.app I =
        F.rightDerivedFunctorPlusUnit.app I ≫ T.map (DerivedCategory.Plus.Q.map (r • 𝟙 I)) at he
      apply (cancel_epi (F.rightDerivedFunctorPlusUnit.app I)).mp
      rw [hI, derivedPlusQ_map_smul, derivedPlusQ_map_smul,
        (DerivedCategory.Plus.Q (C := E)).map_id, (DerivedCategory.Plus.Q (C := C)).map_id] at he
      rw [← he]
      calc
        (s • 𝟙 _) ≫ F.rightDerivedFunctorPlusUnit.app I =
            s • F.rightDerivedFunctorPlusUnit.app I := by
          rw [Linear.smul_comp]
          exact congrArg (s • ·) (Category.id_comp _)
        _ = F.rightDerivedFunctorPlusUnit.app I ≫ (s • 𝟙 _) := by
          rw [Linear.comp_smul]
          exact congrArg (s • ·) (Category.comp_id _).symm
    have hX : r • 𝟙 X = e.inv ≫ (r • 𝟙 K) ≫ e.hom := by
      simp only [Linear.smul_comp, Linear.comp_smul]
      congr 1
      rw [Category.id_comp e.hom, e.inv_hom_id]
    change T.map (r • 𝟙 X) = s • 𝟙 (T.obj X)
    rw [hX, T.map_comp, T.map_comp, hK]
    simp only [Linear.smul_comp, Linear.comp_smul]
    congr 1
    rw [Category.id_comp (T.map e.hom), ← T.map_comp, e.inv_hom_id, T.map_id]
  change T.map (r • f) = s • T.map f
  rw [show r • f = (r • 𝟙 X) ≫ f by simp, T.map_comp, hId]
  simp

/-- An exact functor preserves the identified scalar actions on the derived
category whenever it preserves them on the original objects. -/
theorem exactDerived_map_scalar [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (r : R) (s : S) (h : ∀ V : C, F.map (r • 𝟙 V) = s • 𝟙 (F.obj V))
    {X Y : DerivedCategory C} (f : X ⟶ Y) :
    F.mapDerivedCategory.map (r • f) = s • F.mapDerivedCategory.map f := by
  let T := F.mapDerivedCategory
  have hId (X : DerivedCategory C) : T.map (r • 𝟙 X) = s • 𝟙 (T.obj X) := by
    let I := DerivedCategory.Q.objPreimage X
    let K := DerivedCategory.Q.obj I
    let e := DerivedCategory.Q.objObjPreimageIso X
    let u := (F.mapDerivedCategoryFactors.app I).hom
    have hI : (F.mapHomologicalComplex (.up ℤ)).map (r • 𝟙 I) =
        s • 𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj I) := by
      apply HomologicalComplex.Hom.ext
      funext i
      exact h (I.X i)
    have hK : T.map (r • 𝟙 K) = s • 𝟙 (T.obj K) := by
      have he := F.mapDerivedCategoryFactors.hom.naturality (r • 𝟙 I)
      change T.map (DerivedCategory.Q.map (r • 𝟙 I)) ≫ u =
        u ≫ DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map (r • 𝟙 I)) at he
      rw [hI, (DerivedCategory.Q (C := C)).map_smul, (DerivedCategory.Q (C := E)).map_smul,
        (DerivedCategory.Q (C := C)).map_id, (DerivedCategory.Q (C := E)).map_id] at he
      apply (cancel_mono u).mp
      rw [he]
      simp
    have hX : r • 𝟙 X = e.inv ≫ (r • 𝟙 K) ≫ e.hom := by
      simp only [Linear.smul_comp, Linear.comp_smul]
      congr 1
      rw [Category.id_comp e.hom, e.inv_hom_id]
    change T.map (r • 𝟙 X) = s • 𝟙 (T.obj X)
    rw [hX, T.map_comp, T.map_comp, hK]
    simp only [Linear.smul_comp, Linear.comp_smul]
    congr 1
    rw [Category.id_comp (T.map e.hom), ← T.map_comp, e.inv_hom_id, T.map_id]
  change T.map (r • f) = s • T.map f
  rw [show r • f = (r • 𝟙 X) ≫ f by simp, T.map_comp, hId]
  simp

end DerivedScalars

section SchemeScalars

open Specs.SchemeFoundations.DerivedSheafHom
open Specs.DerivedFormalization.DerivedHomModels (Models)
open Specs.DerivedFormalization.DerivedHomAdjunction (Cohomology)

set_option linter.style.haveILetI false

variable {X : Scheme.{u}}

private abbrev constants (p : X ⟶ Spec A) : A →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ ⊤ le_top).hom

private theorem sectionMap_scalar {L : Linear Γ(X, ⊤) X.Modules} (hL : ScalarOnMaps X L)
    (p : X ⟶ Spec A) (r : A) (F : X.Modules) :
    letI := L
    (sections (⊤ : X.Opens) ⋙ baseScalars p ⊤).map (constants p r • 𝟙 F) =
      r • 𝟙 ((sections (⊤ : X.Opens) ⋙ baseScalars p ⊤).obj F) := by
  letI := L
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y : Γ(F, (⊤ : X.Opens)) := x
  have ht := hL (𝟙 F) (constants p r) ⊤ y
  change (constants p r • 𝟙 F).app ⊤ y = constants p r • y
  rw [ht]
  have hid : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ := Subsingleton.elim _ _
  rw [hid, X.presheaf.map_id]
  rfl

private theorem RGamma_map_scalar (M : ProjectiveComparison A n)
    {L : Linear Γ(P M.p, ⊤) (P M.p).Modules} (hL : ScalarOnMaps (P M.p) L) (r : A)
    {V W : DerivedCategory.Plus (P M.p).Modules} :
    letI := L
    ∀ f : V ⟶ W, (RGamma M).map (constants (structuralMap M) r • f) =
      r • (RGamma M).map f := by
  letI := L
  intro f
  let F := sections (⊤ : (P M.p).Opens) ⋙ baseScalars (structuralMap M) ⊤
  change DerivedCategory.Plus.ι.map (F.rightDerivedFunctorPlus.map
    (constants (structuralMap M) r • f)) = _
  rw [rightDerivedPlus_map_scalar F _ r (sectionMap_scalar hL (structuralMap M) r)]
  rfl

private theorem onTop_map_scalar
    {L : Linear Γ(X, ⊤) X.Modules} {L' : Linear Γ((⊤ : X.Opens).toScheme, ⊤)
      (⊤ : X.Opens).toScheme.Modules}
    (hL : ScalarOnMaps X L) (hL' : ScalarOnMaps (⊤ : X.Opens).toScheme L')
    (r : Γ(X, ⊤)) {V W : DC X} :
    letI := L
    letI := L'
    ∀ f : V ⟶ W, (onOpenDerived (⊤ : X.Opens)).map (r • f) =
      (⊤ : X.Opens).topIso.inv r • (onOpenDerived (⊤ : X.Opens)).map f := by
  letI := L
  letI := L'
  let U : X.Opens := ⊤
  let S := onOpen U
  intro f
  apply exactDerived_map_scalar S r (U.topIso.inv r) _ f
  intro F
  ext W x
  have h := hL (𝟙 F) r (U.ι ''ᵁ W) x
  have h' := hL' (𝟙 (S.obj F)) (U.topIso.inv r) W x
  change (r • 𝟙 F).app (U.ι ''ᵁ W) x =
    (F.restrictAppIso U.ι W).hom ((U.topIso.inv r • 𝟙 (S.obj F)).app W x)
  rw [h, h', Scheme.Modules.smul_restrictAppIso_hom_apply, Scheme.Opens.ι_appIso]
  simp only [Scheme.Modules.Hom.id_app, Iso.refl_inv]
  let y : Γ(F, U.ι ''ᵁ W) := x
  change X.presheaf.map (homOfLE (show U.ι ''ᵁ W ≤ ⊤ from le_top)).op r • y =
    X.presheaf.map (U.ι.opensFunctor.map (homOfLE (show W ≤ ⊤ from le_top))).op
      (X.presheaf.map (eqToHom U.ι_image_top).op r) • y
  rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]
  rfl

variable {k : Type u} [Field k]
variable (M : ProjectiveComparison (CommRingCat.of k) n)
variable {H : InternalMaps.{u}} {S : SignedModel H} {D : DerivedModel H S}
variable (C : SectionsComparison D)

private abbrev sourceCohomology (G : DerivedCategory.Bounded (P M.p).Modules) (r : ℤ) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} k) r).obj ((sourceFunctor M D).obj (op G))

private theorem globalRepresentative_add (G : DerivedCategory.Bounded (P M.p).Modules)
    (r : ℤ) (a b : sourceCohomology M (D := D) G r) :
    globalRepresentative M C G r (a + b) =
      globalRepresentative M C G r a + globalRepresentative M C G r b := by
  apply (onTopFullyFaithful (P M.p)).map_injective
  dsimp only [globalRepresentative]
  rw [Functor.map_add, Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage,
    Functor.FullyFaithful.map_preimage, map_add, Preadditive.add_comp]

private theorem globalRepresentative_smul (G : DerivedCategory.Bounded (P M.p).Modules)
    (r : ℤ) (a : sourceCohomology M (D := D) G r) (s : k) :
    letI := C.linear (P M.p)
    globalRepresentative M C G r (s • a) =
      constants (structuralMap M) s • globalRepresentative M C G r a := by
  let U : (P M.p).Opens := ⊤
  letI := C.linear (P M.p)
  letI := C.linear U.toScheme
  apply (onTopFullyFaithful (P M.p)).map_injective
  change (onOpenDerived U).map (globalRepresentative M C G r (s • a)) =
    (onOpenDerived U).map (constants (structuralMap M) s • globalRepresentative M C G r a)
  rw [onTop_map_scalar (C.scalarOnMaps (P M.p)) (C.scalarOnMaps U.toScheme)]
  dsimp only [globalRepresentative]
  rw [Functor.FullyFaithful.map_preimage, Functor.FullyFaithful.map_preimage, ← Linear.smul_comp]
  let E := baseComparison C (structuralMap M) U G (shiftedTopForms M) r
  have h := E.map_smul s a
  exact congrArg (· ≫ ((onOpenDerived U).commShiftIso r).inv.app
    (DerivedCategory.Plus.ι.obj (shiftedTopForms M))) h

private theorem mapShifted_add {G : DerivedCategory.Bounded (P M.p).Modules}
    (r : ℤ) (a b : DerivedCategory.Bounded.ι.obj G ⟶
      (DerivedCategory.Plus.ι.obj (shiftedTopForms M))⟦r⟧) :
    mapShifted M r (a + b) = mapShifted M r a + mapShifted M r b := by
  let j := DerivedCategory.Plus.ι (C := (P M.p).Modules)
  let g := (j.commShiftIso r).inv.app (shiftedTopForms M)
  let lift := j.preimage (X := (boundedToPlus (P M.p)).obj G) (Y := (shiftedTopForms M)⟦r⟧)
  dsimp only [mapShifted]
  have h : lift ((a + b) ≫ g) = lift (a ≫ g) + lift (b ≫ g) := by
    dsimp only [lift]
    apply j.map_injective
    rw [j.map_add, Functor.map_preimage, Functor.map_preimage, Functor.map_preimage,
      Preadditive.add_comp]
  dsimp only [lift] at h
  let : (RGamma M).Additive := by
    unfold RGamma derivedBaseSectionsValue
    infer_instance
  rw [h, (RGamma M).map_add, Preadditive.add_comp]

private theorem mapShifted_smul {G : DerivedCategory.Bounded (P M.p).Modules}
    (r : ℤ) (a : DerivedCategory.Bounded.ι.obj G ⟶
      (DerivedCategory.Plus.ι.obj (shiftedTopForms M))⟦r⟧) (s : k) :
    letI := C.linear (P M.p)
    mapShifted M r (constants (structuralMap M) s • a) = s • mapShifted M r a := by
  letI := C.linear (P M.p)
  let j := DerivedCategory.Plus.ι (C := (P M.p).Modules)
  let g := (j.commShiftIso r).inv.app (shiftedTopForms M)
  let s' := constants (structuralMap M) s
  let lift := j.preimage (X := (boundedToPlus (P M.p)).obj G) (Y := (shiftedTopForms M)⟦r⟧)
  dsimp only [mapShifted]
  have h : lift ((s' • a) ≫ g) = s' • lift (a ≫ g) := by
    dsimp only [lift]
    apply j.map_injective
    rw [Functor.map_preimage, j.map_smul, Functor.map_preimage, Linear.smul_comp]
  dsimp only [lift] at h
  rw [h, RGamma_map_scalar M (C.scalarOnMaps (P M.p)), Linear.smul_comp]

/-- Applying derived sections and composing with the shifted coefficient
trace defines a natural derived morphism with the specified cohomology. -/
theorem existsTraceMap {L : Models.{u,u} k} (E : Cohomology L)
    (t : (RGamma M).obj (shiftedTopForms M) ⟶ scalarStalk (CommRingCat.of k)) :
    ∃ T : sourceFunctor M D ⟶ targetFunctor M L, RealizesTrace M D C L E t T := by
  letI := C.linear (P M.p)
  let h (G : DerivedCategory.Bounded (P M.p).Modules) (r : ℤ) :
      sourceCohomology M (D := D) G r →ₗ[k]
        (DerivedCategory.homologyFunctor (ModuleCat.{u} k) r).obj ((targetFunctor M L).obj (op G)) :=
    { toFun := fun a => (scalarComparison M E G r).symm
        (mapShifted M r (globalRepresentative M C G r a) ≫ (shiftFunctor _ r).map t)
      map_add' := by
        intro a b
        rw [globalRepresentative_add M C, mapShifted_add M, Preadditive.add_comp, map_add]
      map_smul' := by
        intro s a
        rw [globalRepresentative_smul M C, mapShifted_smul M C, Linear.smul_comp, map_smul]
        rfl }
  apply assembleTraceMap M C E t (fun G r => ModuleCat.ofHom (h G r))
  intro G r a
  exact (scalarComparison M E G r).apply_symm_apply _

/-- The terminal-open comparison gives a bijection on the actual global
morphisms representing hypercohomology classes. -/
private theorem globalRepresentative_bijective
    (G : DerivedCategory.Bounded (P M.p).Modules) (r : ℤ) :
    Function.Bijective (globalRepresentative M C G r) := by
  let U : (P M.p).Opens := ⊤
  let J := onOpenDerived U
  let e := baseComparison C (structuralMap M) U G (shiftedTopForms M) r
  constructor
  · intro a b h
    apply e.injective
    have ha := globalRepresentative_spec M C G r a
    have hb := globalRepresentative_spec M C G r b
    change J.map (globalRepresentative M C G r a) ≫ (J.commShiftIso r).hom.app _ = e a at ha
    change J.map (globalRepresentative M C G r b) ≫ (J.commShiftIso r).hom.app _ = e b at hb
    rw [← ha, ← hb, h]
  · intro b
    obtain ⟨a, ha⟩ := e.surjective (J.map b ≫ (J.commShiftIso r).hom.app _)
    have hb : Represents M C G r a b := ha.symm
    exact ⟨a, (ExistsUnique.unique (existsUnique_globalRepresentative M C G r a)
      (globalRepresentative_spec M C G r a) hb)⟩

/-- Perfection on shifted Hom groups implies invertibility of any map
realizing the normalized derived trace formula. -/
theorem isIso_traceMap_of_bijective {L : Models.{u,u} k} (E : Cohomology L)
    (t : (RGamma M).obj (shiftedTopForms M) ⟶ scalarStalk (CommRingCat.of k))
    {T : sourceFunctor M D ⟶ targetFunctor M L} (hT : RealizesTrace M D C L E t T)
    (G : DerivedCategory.Bounded (P M.p).Modules)
    (h : ∀ r : ℤ, Function.Bijective
      (fun b : DerivedCategory.Bounded.ι.obj G ⟶
        (DerivedCategory.Plus.ι.obj (shiftedTopForms M))⟦r⟧ =>
        mapShifted M r b ≫ (shiftFunctor _ r).map t)) :
    IsIso (T.app (op G)) := by
  apply (DerivedCategory.isIso_iff (ModuleCat.{u} k) _).mpr
  intro r
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hh (a : sourceCohomology M (D := D) G r) :
      scalarComparison M E G r ((DerivedCategory.homologyFunctor _ r).map (T.app (op G)) a) =
        mapShifted M r (globalRepresentative M C G r a) ≫ (shiftFunctor _ r).map t := by
    obtain ⟨b, hb, hm⟩ := hT G r a
    have he := ExistsUnique.unique (existsUnique_globalRepresentative M C G r a) hb
      (globalRepresentative_spec M C G r a)
    simpa only [he] using hm
  have heq : (fun a : sourceCohomology M (D := D) G r =>
      (DerivedCategory.homologyFunctor _ r).map (T.app (op G)) a) =
      (scalarComparison M E G r).symm ∘
        ((fun b => mapShifted M r b ≫ (shiftFunctor _ r).map t) ∘
          globalRepresentative M C G r) := by
    funext a
    apply (scalarComparison M E G r).injective
    simpa only [Function.comp_apply, LinearEquiv.apply_symm_apply] using hh a
  change Function.Bijective (fun a : sourceCohomology M (D := D) G r =>
    (DerivedCategory.homologyFunctor _ r).map (T.app (op G)) a)
  rw [heq]
  exact (scalarComparison M E G r).symm.bijective.comp
    ((h r).comp (globalRepresentative_bijective M C G r))

/-- The comparison in the bounded-below category uses the same map as the
formula on morphisms in the full derived category. -/
private theorem tracePairing_of_plus {G : DerivedCategory.Bounded (P M.p).Modules}
    (t : (RGamma M).obj (shiftedTopForms M) ⟶ scalarStalk (CommRingCat.of k)) (r : ℤ)
    (h : letI : (RGamma M).CommShift ℤ := by unfold RGamma derivedBaseSectionsValue; infer_instance
      Function.Bijective
      (fun b : (boundedToPlus (P M.p)).obj G ⟶ (shiftedTopForms M)⟦r⟧ =>
        (RGamma M).map b ≫ ((RGamma M).commShiftIso r).hom.app (shiftedTopForms M) ≫
          (shiftFunctor _ r).map t)) :
    Function.Bijective
      (fun b : DerivedCategory.Bounded.ι.obj G ⟶
        (DerivedCategory.Plus.ι.obj (shiftedTopForms M))⟦r⟧ =>
        mapShifted M r b ≫ (shiftFunctor _ r).map t) := by
  letI : (RGamma M).CommShift ℤ := by unfold RGamma derivedBaseSectionsValue; infer_instance
  let j := DerivedCategory.Plus.ι (C := (P M.p).Modules)
  let X := (boundedToPlus (P M.p)).obj G
  let W := shiftedTopForms M
  let e : (DerivedCategory.Bounded.ι.obj G ⟶ (j.obj W)⟦r⟧) ≃ (X ⟶ W⟦r⟧) :=
    ((Iso.homCongr (Iso.refl (j.obj X)) ((j.commShiftIso r).app W)).symm).trans
      (Functor.FullyFaithful.ofFullyFaithful j).homEquiv.symm
  have he (b : DerivedCategory.Bounded.ι.obj G ⟶ (j.obj W)⟦r⟧) :
      e b = j.preimage (b ≫ (j.commShiftIso r).inv.app W) := by
    change j.preimage _ = _
    simp [Iso.homCongr_symm]
  have hh := h.comp e.bijective
  convert hh using 1
  funext b
  change mapShifted M r b ≫ (shiftFunctor _ r).map t =
    (RGamma M).map (e b) ≫ ((RGamma M).commShiftIso r).hom.app W ≫ (shiftFunctor _ r).map t
  rw [he, mapShifted, Category.assoc]

/-- The shifted pairing transports along an isomorphism of the receiving
objects when the trace is transported by its inverse. -/
private theorem tracePairing_of_iso {G W W' : DerivedCategory.Plus (P M.p).Modules}
    (i : W ≅ W') (t : (RGamma M).obj W ⟶ scalarStalk (CommRingCat.of k)) (r : ℤ)
    (h : letI : (RGamma M).CommShift ℤ := by unfold RGamma derivedBaseSectionsValue; infer_instance
      Function.Bijective
      (fun b : G ⟶ W'⟦r⟧ =>
        (RGamma M).map b ≫ ((RGamma M).commShiftIso r).hom.app W' ≫
          (shiftFunctor _ r).map ((RGamma M).map i.inv ≫ t))) :
    letI : (RGamma M).CommShift ℤ := by unfold RGamma derivedBaseSectionsValue; infer_instance
    Function.Bijective
      (fun b : G ⟶ W⟦r⟧ =>
        (RGamma M).map b ≫ ((RGamma M).commShiftIso r).hom.app W ≫
          (shiftFunctor _ r).map t) := by
  letI : (RGamma M).CommShift ℤ := by unfold RGamma derivedBaseSectionsValue; infer_instance
  let s := shiftFunctor (DerivedCategory.Plus (P M.p).Modules) r
  let F := RGamma M
  let c := (F.commShiftIso r).hom
  let I : (G ⟶ W⟦r⟧) ≃ (G ⟶ W'⟦r⟧) :=
    Iso.homCongr (Iso.refl G) (s.mapIso i)
  convert h.comp I.bijective using 1
  funext b
  symm
  change F.map (𝟙 G ≫ b ≫ s.map i.hom) ≫ c.app W' ≫
    (shiftFunctor _ r).map (F.map i.inv ≫ t) = _
  rw [Category.id_comp, F.map_comp, (shiftFunctor _ r).map_comp]
  have he : F.map (s.map i.hom) ≫ c.app W' =
      c.app W ≫ (shiftFunctor _ r).map (F.map i.hom) := c.naturality i.hom
  simp only [Category.assoc]
  rw [← Category.assoc (F.map (s.map i.hom)), he]
  have hm : F.map i.hom ≫ F.map i.inv ≫ t = t := by
    rw [← Category.assoc, ← F.map_comp, i.hom_inv_id, F.map_id, Category.id_comp]
  simp only [Category.assoc, ← Functor.map_comp, hm]
  rfl

/-- Precomposition with an isomorphism transports perfection to an
isomorphic input. -/
private theorem tracePairing_of_sourceIso
    {G G' : DerivedCategory.Bounded (P M.p).Modules} (i : G' ≅ G)
    (t : (RGamma M).obj (shiftedTopForms M) ⟶ scalarStalk (CommRingCat.of k)) (r : ℤ)
    (h : Function.Bijective
      (fun b : DerivedCategory.Bounded.ι.obj G' ⟶
        (DerivedCategory.Plus.ι.obj (shiftedTopForms M))⟦r⟧ =>
        mapShifted M r b ≫ (shiftFunctor _ r).map t)) :
    Function.Bijective
      (fun b : DerivedCategory.Bounded.ι.obj G ⟶
        (DerivedCategory.Plus.ι.obj (shiftedTopForms M))⟦r⟧ =>
        mapShifted M r b ≫ (shiftFunctor _ r).map t) := by
  let F := boundedToPlus (P M.p) ⋙ RGamma M
  let W := (DerivedCategory.Plus.ι.obj (shiftedTopForms M))⟦r⟧
  let V := (scalarStalk (CommRingCat.of k))⟦r⟧
  let E : (DerivedCategory.Bounded.ι.obj G ⟶ W) ≃
      (DerivedCategory.Bounded.ι.obj G' ⟶ W) :=
    Iso.homCongr (DerivedCategory.Bounded.ι.mapIso i.symm) (Iso.refl _)
  let E' : (F.obj G ⟶ V) ≃ (F.obj G' ⟶ V) :=
    Iso.homCongr (F.mapIso i.symm) (Iso.refl _)
  let f (b : DerivedCategory.Bounded.ι.obj G ⟶ W) :=
    mapShifted M r b ≫ (shiftFunctor _ r).map t
  apply (Function.Bijective.of_comp_iff' E'.bijective f).mp
  have hh := h.comp E.bijective
  have he : (fun b => mapShifted M r b ≫ (shiftFunctor _ r).map t) ∘ E = E' ∘ f := by
    ext b
    change mapShifted M r (DerivedCategory.Bounded.ι.map i.hom ≫ b ≫ 𝟙 W) ≫
      (shiftFunctor _ r).map t = F.map i.hom ≫ f b ≫ 𝟙 V
    rw [Category.comp_id, Category.comp_id, mapShifted_precomp M]
    exact Category.assoc _ _ _
  rwa [he] at hh

/-- Assembly with the signed scalar Hom model once the shifted Hom
pairing is perfect on coherent sheaf stalks. -/
theorem existsTraceDuality_of_bijective
    (t : (RGamma M).obj (shiftedTopForms M) ⟶ scalarStalk (CommRingCat.of k))
    (h : ∀ F : (P M.p).Modules, Specs.SchemeFoundations.CoherentModules.IsCoherent F →
      ∀ r : ℤ,
        let G := (singleBounded (P M.p) 0 ⋙ boundedQ (P M.p)).obj F
        Function.Bijective (fun b : DerivedCategory.Bounded.ι.obj G ⟶
          (DerivedCategory.Plus.ι.obj (shiftedTopForms M))⟦r⟧ =>
          mapShifted M r b ≫ (shiftFunctor _ r).map t)) :
    ∃ (L : Models.{u,u} k) (E : Cohomology L) (T : sourceFunctor M D ⟶ targetFunctor M L),
      RealizesTrace M D C L E t T ∧
      ∀ F : (P M.p).Modules, Specs.SchemeFoundations.CoherentModules.IsCoherent F →
        IsIso (T.app (op ((singleBounded (P M.p) 0 ⋙ boundedQ (P M.p)).obj F))) := by
  let L : Models.{u,u} k := DerivedFormalization.DerivedHomModels.models k
  obtain ⟨E⟩ := DerivedFormalization.DerivedHomAdjunction.cohomology L
  obtain ⟨T, hT⟩ := existsTraceMap M C E t
  exact ⟨L, E, T, hT, fun F hF => isIso_traceMap_of_bijective M C E t hT _ (h F hF)⟩

/-- A bounded augmentation which is a quasi-isomorphism becomes an
isomorphism after passing to the bounded derived category. -/
private theorem boundedQ_map_isIso {X : Scheme.{u}} {K K' : BoundedComplex X}
    (q : K ⟶ K') (hq : QuasiIso q.hom) : IsIso ((boundedQ X).map q) := by
  have : IsIso (DerivedCategory.Bounded.ι.map ((boundedQ X).map q)) := by
    change IsIso (DerivedCategory.Q.map q.hom)
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso X.Modules q.hom).mpr hq
  exact isIso_of_reflects_iso _ DerivedCategory.Bounded.ι

end SchemeScalars

theorem canonicalForms : CanonicalFormsStatement.{u} :=
  SchemeFoundations.AmbientProjectiveCanonicalForms.canonicalForms

theorem traceDuality : TraceDualityStatement.{u} := by
  intro k _ n M H S D C e t _ ht
  let X := P M.p
  let W := shiftedTopForms M
  let V := scalarStalk (CommRingCat.of k)
  let i : W ≅ (sheafStalk (CanonicalTwist M))⟦(n : ℤ)⟧ :=
    (shiftFunctor (DerivedCategory.Plus X.Modules) (n : ℤ)).mapIso
      ((DerivedCategory.Plus.singleFunctor X.Modules 0).mapIso e)
  letI : IsIso t := coefficientTrace_isIso M e t ht
  let τ := (RGamma M).map i.inv ≫ t
  letI : IsIso τ := by
    dsimp only [τ]
    infer_instance
  have htwist (a r : ℤ) : Function.Bijective
      (fun b : sheafStalk (modelTwist M.p a) ⟶ W⟦r⟧ =>
        Specs.SchemeFoundations.AmbientProjectiveTwistDevissage.traceOnHom M t r b) :=
    tracePairing_of_iso M i t r
      (SchemeFoundations.AmbientProjectiveSingleTwistPairing.singleTwistPairing k n M τ a r)
  apply existsTraceDuality_of_bijective M C t
  intro F hF r
  obtain ⟨K, q, hq, hK⟩ :=
    SchemeFoundations.AmbientProjectiveTwistResolution.finiteTwistResolution k n M F hF
  have hK' :=
    SchemeFoundations.AmbientProjectiveTwistDevissage.twistDevissage k n M W V t htwist K hK r
  letI := boundedQ_map_isIso q hq
  exact tracePairing_of_sourceIso M
    (asIso ((Specs.SchemeFoundations.DerivedSheafHom.boundedQ X).map q)) t r
    (tracePairing_of_plus M t r hK')

end SchemeFoundations.AmbientProjectiveTraceDuality
