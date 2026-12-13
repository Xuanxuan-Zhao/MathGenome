import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHom
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Normality.RegularLocalLowDimension
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Koszul
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.Koszul.PolynomialExample
import MathGenome.Internal.AdvancedCommutativeAlgebra.AdvCommAlg.CohenMacaulay.RegularLocalStructure
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TwistTrace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveTraceDuality
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology
import Batteries.Tactic.OpenPrivate

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.AmbientProjectiveTraceDuality
open Specs.GeoVolumeTwo.TwistTrace
open SchemeFoundations.AmbientProjectiveTraceDuality
open private sections_negative traceTwist_zero coefficient_isIso existsUnique_stalk_map from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveTraceDuality

universe u
namespace GeoVolumeTwo.TwistTrace
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
variable {A : CommRingCat.{u}} {n : ℕ} (M : ProjectiveComparison A n)

/-- Derived sections of the twist, shifted by the relative dimension. -/
def shiftedCohomology (q : ℕ) (i : ℤ) (h : (n : ℤ) + i = q) :
    (DerivedCategory.homologyFunctor _ i).obj ((RGamma M).obj (omega M)) ≅
      H M.p (traceDegree n) q :=
  (DerivedCategory.homologyFunctor _ i).mapIso
    (((RGamma M).commShiftIso (n : ℤ)).app (sheafStalk (CanonicalTwist M))) ≪≫
  ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).shiftIso (n : ℤ) i q h).app _ ≪≫
  sectionCohomology M q (CanonicalTwist M)

theorem concentrated (i : ℤ) (hi : i ≠ 0) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj ((RGamma M).obj (omega M))) := by
  rcases lt_or_ge ((n : ℤ) + i) 0 with h | h
  · apply (sections_negative M (CanonicalTwist M) _ h).of_iso
    exact (DerivedCategory.homologyFunctor _ i).mapIso
      (((RGamma M).commShiftIso (n : ℤ)).app (sheafStalk (CanonicalTwist M))) ≪≫
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).shiftIso
        (n : ℤ) i ((n : ℤ) + i) rfl).app _
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le h
  apply IsZero.of_iso _ (shiftedCohomology M q i hq)
  cases q with
  | zero => exact traceTwist_zero M (by omega)
  | succ q => exact M.vanishes _ _ (Nat.succ_ne_zero _) (by omega)

theorem traceExists :
    ∃ t : (RGamma M).obj (omega M) ⟶ scalarStalk A, Normalized M t ∧ IsIso t := by
  let e := shiftedCohomology M n 0 (add_zero _)
  obtain ⟨t, ht, _⟩ := existsUnique_stalk_map _ _ (concentrated M) (e.hom ≫ coefficient M)
  refine ⟨t, ?_, (DerivedCategory.isIso_iff _ t).mpr ?_⟩
  · unfold Normalized
    have he := ht
    simp only [e, shiftedCohomology, Iso.trans_hom, Category.assoc] at he
    exact he
  intro i
  by_cases hi : i = 0
  · subst i
    have := coefficient_isIso M
    have hc : IsIso ((DerivedCategory.homologyFunctor _ 0).map t ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} A) 0).hom.app
          (ModuleCat.of A A)) := by rw [ht]; infer_instance
    apply IsIso.of_isIso_comp_right _ ((DerivedCategory.singleFunctorCompHomologyFunctorIso
      (ModuleCat.{u} A) 0).hom.app (ModuleCat.of A A))
  apply (concentrated M i hi).isIso
  rcases lt_or_gt_of_ne hi with h | h
  · exact DerivedCategory.isZero_of_isGE _ 0 _ h
  · exact DerivedCategory.isZero_of_isLE _ 0 _ h

theorem orderedTrace : Specs.GeoVolumeTwo.TwistTrace.orderedTrace.{u} := by
  intro A n
  obtain ⟨M, h⟩ := SchemeFoundations.ProjectiveTwistCohomology.projectiveTwistCohomology A n
  exact ⟨M, h, traceExists M⟩

open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.FiniteTwistPresentations (TwistSum)
open Specs.SchemeFoundations.DerivedSchemeSections (derivedBaseSectionsValue)
open SchemeFoundations.AmbientProjectiveTwistDevissage
open private Good good_iso good_shift good_of_terms compare_biproduct from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveTwistDevissage
open private boundedQ_map_isIso onTopFullyFaithful from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveTraceDuality

set_option maxHeartbeats 800000
variable (d : ℕ) (t : (RGamma M).obj (omega M) ⟶ scalarStalk A)

def PerfectOn (G : DerivedCategory.Plus (P M.p).Modules) : Prop :=
  ∀ r : ℤ, Function.Bijective (fun b : G ⟶ (W M d)⟦r⟧ =>
    (RGamma M).map b ≫ ((RGamma M).commShiftIso r).hom.app _ ≫
      (shiftFunctor _ r).map (shiftedTrace M d t))

open Specs.DerivedFormalization.DerivedHomModels (Models)
open Specs.DerivedFormalization.DerivedHomAdjunction (Cohomology)

private theorem square_bijective {X Y B Z U : Type*} (f : X → Y)
    (α : X ≃ U) (β : B ≃ U) (γ : Y ≃ Z) (g : B → Z) (hg : Function.Bijective g)
    (h : ∀ x, ∃ b, β b = α x ∧ γ (f x) = g b) : Function.Bijective f := by
  have he : f = γ.symm ∘ g ∘ β.symm ∘ α := by
    funext x
    obtain ⟨b, hb, hx⟩ := h x
    simp only [Function.comp_apply, ← hb, Equiv.symm_apply_apply, ← hx]
  rw [he]
  exact γ.symm.bijective.comp (hg.comp (β.symm.bijective.comp α.bijective))

theorem iso_of_perfect {I : InternalMaps.{u}} {S : SignedModel I} {D : DerivedModel I S}
    {C : SectionsComparison D} {L : Models.{u,u} A} {E : Cohomology L}
    {T : geometric M d D ⟶ scalar M d L} (hT : Induced M d D C L E t T)
    (G : DerivedCategory.Bounded (P M.p).Modules)
    (h : PerfectOn M d t ((boundedToPlus (P M.p)).obj G)) :
    IsIso (T.app (op G)) := by
  apply (DerivedCategory.isIso_iff _ _).mpr
  intro r
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  let j := DerivedCategory.Plus.ι (C := (P M.p).Modules)
  let J := onOpenDerived (⊤ : (P M.p).Opens)
  let β : ((boundedToPlus (P M.p)).obj G ⟶ (W M d)⟦r⟧) ≃
      derivedMorphisms (⊤ : (P M.p).Opens) G (W M d) r :=
    (Functor.FullyFaithful.ofFullyFaithful j).homEquiv.trans
      ((((j.commShiftIso r).app (W M d)).homToEquiv).trans
        ((onTopFullyFaithful (P M.p)).homEquiv.trans
          (((J.commShiftIso r).app (j.obj (W M d))).homToEquiv)))
  exact square_bijective _
    (baseComparison C (structuralMap M) ⊤ G (W M d) r).toEquiv β
    (E.equiv ((RGamma M).obj ((boundedToPlus (P M.p)).obj G))
      ((scalarStalk A)⟦(d : ℤ)⟧) r).toEquiv _ (h r) (hT G r)

open Specs.SchemeFoundations.FiniteTwistPresentations
open SchemeFoundations.AmbientProjectiveTwistResolution
open private freeProjection_matrix quotientProjection_mk polynomialQuotientMap from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
open private HasTwistResolution sheafMatrix sheafMatrix_exact augmentation_exact
  augmentation_epi hasTwistResolution_of_chain transportResolution from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveTwistResolution

/-- A homogeneous free resolution with its augmentation lifted to the
chosen generators. The length is not required to be minimal. -/
def MatrixResolution {m p : ℕ} {a : Fin m → ℤ} {b : Fin p → ℤ}
    (B : PolynomialMatrix A n a b) : Prop :=
  ∃ (r : ℕ → ℕ) (s : ∀ i, Fin (r i) → ℤ) (N : ℕ)
    (L : PolynomialMatrix A n a (s 0))
    (δ : ∀ i, PolynomialMatrix A n (s i) (s (i+1))),
    (∀ i, N < i → r i = 0) ∧
    Function.Surjective ((LinearMap.range B.linear).mkQ.comp L.linear) ∧
    Function.Exact (δ 0).linear ((LinearMap.range B.linear).mkQ.comp L.linear) ∧
    ∀ i, Function.Exact (δ (i+1)).linear (δ i).linear

theorem sheafify_resolution [IsNoetherianRing A] {F : (P M.p).Modules}
    (hf : Specs.SchemeFoundations.CoherentModules.IsCoherent F)
    (Q : Presentation M F) (h : MatrixResolution Q.B) :
    HasTwistResolution (P M.p) (modelTwist M.p) F := by
  obtain ⟨r,s,N,L,δ,hr,he,h₀,hex⟩ := h
  let ε := (polynomialQuotientMap Q.B).comp L.linear
  have hl : ∀ x, polynomialQuotientMap Q.B (L.linear x) = ε x := fun _ => rfl
  obtain ⟨w, hw⟩ := augmentation_exact M Q L hl hf (δ 0) h₀
  have := augmentation_epi M Q L hl hf he (by
    intro j x
    simp only [ε, LinearMap.comp_apply, quotientProjection_mk, freeProjection_matrix])
  choose sq exactness using fun i => sheafMatrix_exact M (δ i) (δ (i+1)) (hex i)
  exact hasTwistResolution_of_chain _ F s (fun i => sheafMatrix M (δ i)) sq _ w hw exactness hr

theorem resolution_of_matrices
    (h : ∀ (A : CommRingCat.{u}) [IsRegularLocalRing A] (n m p : ℕ)
      (a : Fin m → ℤ) (b : Fin p → ℤ) (B : PolynomialMatrix A n a b),
      MatrixResolution B) : Specs.GeoVolumeTwo.TwistTrace.resolution.{u} := by
  intro A _ n M
  obtain ⟨M', hp⟩ := SchemeFoundations.FiniteTwistPresentations.finiteTwistPresentation A n
  apply (transportResolution (congrArg Over.left (model_eq A n M.p)) M.actual_twist).mp
  apply (transportResolution (congrArg Over.left (model_eq A n M'.p)) M'.actual_twist).mpr
  intro F hf
  obtain ⟨Q⟩ := hp F hf
  exact sheafify_resolution M' hf Q (h A n _ _ _ _ Q.B)

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
private theorem good_resolution {X : Scheme.{u}}
    (R : DerivedCategory.Plus X.Modules ⥤ DerivedCategory (ModuleCat.{u} A))
    [R.CommShift ℤ] [R.Additive] [R.IsTriangulated]
    {Y : DerivedCategory.Plus X.Modules} {Z : DerivedCategory (ModuleCat.{u} A)}
    (τ : R.obj Y ⟶ Z) (U : ℤ → X.Modules)
    (ht : ∀ a, Good R τ (sheafStalk (U a)))
    (G : X.Modules) (K : BoundedComplex X)
    (q : K ⟶ (singleBounded X 0).obj G) (hq : QuasiIso q.hom)
    (hk : ∀ i, ∃ (m : ℕ) (a : Fin m → ℤ), Nonempty (K.obj.X i ≅ biproduct (fun j => U (a j)))) :
    Good R τ ((boundedToPlus X).obj ((singleBounded X 0 ⋙ boundedQ X).obj G)) := by
  have := boundedQ_map_isIso q hq
  let e := (boundedToPlus X).mapIso (asIso ((boundedQ X).map q))
  refine good_iso R τ e.symm ?_
  obtain ⟨⟨l, hl⟩, ⟨h, hh⟩⟩ := K.property
  refine good_of_terms R τ K.obj l h hl hh ?_
  intro i
  obtain ⟨m, a, ⟨f⟩⟩ := hk i
  let S := DerivedCategory.Plus.singleFunctor X.Modules 0
  let p := ((DerivedCategory.Plus.singleFunctors X.Modules).shiftIso
    (-i) i 0 (neg_add_cancel i)).symm.app (K.obj.X i)
  refine good_iso R τ p (good_shift R τ (good_iso R τ (S.mapIso f) ?_) (-i))
  let V (j : Fin m) := U (a j)
  let : HasFiniteBiproducts X.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  refine good_iso R τ (S.mapBiproduct V) ?_
  intro r
  exact compare_biproduct R (S.obj ∘ V) _ (fun j => ht (a j) r)
/-- The finite extension step works even if the base has nonprojective modules. -/
theorem perfect_of_resolution
    (ht : ∀ a, PerfectOn M d t (sheafStalk (modelTwist M.p a)))
    (G : (P M.p).Modules) (K : BoundedComplex (P M.p))
    (q : K ⟶ (singleBounded (P M.p) 0).obj G) (hq : QuasiIso q.hom)
    (hk : ∀ i, ∃ (m : ℕ) (a : Fin m → ℤ), Nonempty (K.obj.X i ≅ TwistSum M.p a)) :
    PerfectOn M d t ((boundedToPlus (P M.p)).obj
      ((singleBounded (P M.p) 0 ⋙ boundedQ (P M.p)).obj G)) := by
  let R := RGamma M
  let τ := shiftedTrace M d t
  have : R.Additive := by unfold R RGamma derivedBaseSectionsValue; infer_instance
  have : R.IsTriangulated := by unfold R RGamma derivedBaseSectionsValue; infer_instance
  exact good_resolution R τ (modelTwist M.p) ht G K q hq hk

theorem coherent_iso [IsRegularLocalRing A]
    (res : Specs.GeoVolumeTwo.TwistTrace.resolution.{u})
    (ht : ∀ a, PerfectOn M d t (sheafStalk (modelTwist M.p a)))
    {I : InternalMaps.{u}} {S : SignedModel I} {D : DerivedModel I S}
    {C : SectionsComparison D} {L : Models.{u,u} A} {E : Cohomology L}
    {T : geometric M d D ⟶ scalar M d L} (hT : Induced M d D C L E t T)
    (G : (P M.p).Modules) (hG : Specs.SchemeFoundations.CoherentModules.IsCoherent G) :
    IsIso (T.app (op ((singleBounded (P M.p) 0 ⋙ boundedQ (P M.p)).obj G))) := by
  obtain ⟨K, q, hq, hk⟩ := res A n M G hG
  exact iso_of_perfect M d t hT _ (perfect_of_resolution M d t ht G K q hq hk)


section Parameters
open AdvCommAlg.Koszul.PolynomialExample RingTheory.Sequence
variable {R : Type u} [CommRing R] (r : ℕ)

def parameters (x : List R) : List (MvPolynomial (Fin r) R) :=
  variableList R r ++ x.map MvPolynomial.C

theorem parameterIdeal (x : List R) :
    Ideal.ofList (parameters r x) =
      Ideal.comap (MvPolynomial.eval (fun _ : Fin r => (0 : R))) (Ideal.ofList x) := by
  let f := MvPolynomial.eval (fun _ : Fin r => (0 : R))
  have hs : Function.Surjective f := fun a => ⟨MvPolynomial.C a, MvPolynomial.eval_C a⟩
  have hk : Ideal.ofList (variableList R r) = Ideal.comap f ⊥ := by
    ext p
    change p ∈ AdvCommAlg.Koszul.listIdeal (variableList R r) ↔ f p = 0
    rw [← Ideal.Quotient.eq_zero_iff_mem,
      ← (quotientCoefficientsEquiv (A := R) (r := r)).injective.eq_iff,
      map_zero, quotientCoefficientsEquiv_mk]
  have hm : Ideal.map f (Ideal.ofList (x.map MvPolynomial.C)) = Ideal.ofList x := by
    rw [Ideal.map_ofList, List.map_map]
    simp [f, Function.comp_def]
  unfold parameters
  rw [Ideal.ofList_append, hk, sup_comm, ← Ideal.comap_map_of_surjective f hs, hm]

theorem parameters_regular (x : List R) (hx : IsRegular R x) :
    IsRegular (MvPolynomial (Fin r) R) (parameters r x) := by
  constructor
  · refine (isWeaklyRegular_append_iff _ _ _).mpr ⟨variableList_weaklyRegular R r, ?_⟩
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    change IsWeaklyRegular (PolynomialRing R r ⧸ AdvCommAlg.Koszul.listIdeal (variableList R r))
      (x.map (algebraMap R (PolynomialRing R r)))
    rw [isWeaklyRegular_map_algebraMap_iff,
      (quotientCoefficientsEquiv (A := R) (r := r)).toLinearEquiv.isWeaklyRegular_congr]
    exact hx.toIsWeaklyRegular
  · rw [Ideal.smul_eq_mul, Ideal.mul_top, parameterIdeal]
    intro h
    have h1 := (Ideal.eq_top_iff_one _).mp h.symm
    rw [Ideal.mem_comap, map_one] at h1
    apply hx.top_ne_smul
    rw [Ideal.smul_eq_mul, Ideal.mul_top, (Ideal.eq_top_iff_one _).mpr h1]

theorem residueResolution (R : Type u) [CommRing R] [IsRegularLocalRing R] (r : ℕ) :
    ∃ x : List R, Ideal.ofList x = IsLocalRing.maximalIdeal R ∧
      ringKrullDim R = (x.length : WithBot ℕ∞) ∧
      Ideal.ofList (parameters r x) =
        Ideal.comap (MvPolynomial.eval (fun _ : Fin r => (0 : R))) (IsLocalRing.maximalIdeal R) ∧
      Koszul.Resolution (parameters r x) := by
  obtain ⟨x,hx,hd,hr⟩ := AdvCommAlg.CohenMacaulay.exists_regular_generators R
  exact ⟨x,hx,hd,by rw [parameterIdeal, hx], Koszul.regular _ (parameters_regular r x hr)⟩

end Parameters
end GeoVolumeTwo.TwistTrace
open Specs.SchemeFoundations.FiniteTwistPresentations
open SchemeFoundations.FiniteTwistPresentations
open SchemeFoundations.AmbientProjectiveTwistResolution
open private freeProjection_matrix freeProjection freeProjection_mem sum_freeProjection polyProjection polyProjection_coeff total from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations
open private total_eq_degree polynomialMatrix_linear_single polynomialMatrixOfLinear polynomialMatrixOfLinear_linear from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveTwistResolution
namespace GeoVolumeTwo.TwistTrace
set_option backward.isDefEq.respectTransparency false
variable {A : CommRingCat.{u}} {n m p : ℕ} {a : Fin m → ℤ} {b : Fin p → ℤ}

private theorem minimal_generators {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (K : Submodule R V) (hK : K.FG) (S : Set V) (hs : Submodule.span R S = K) :
    ∃ (r : ℕ) (v : Fin r → V), (∀ j, v j ∈ S) ∧ Submodule.span R (Set.range v) = K ∧
      ∀ c : Fin r → R, (∑ j, c j • v j) = 0 → ∀ j, ¬ IsUnit (c j) := by
  classical
  obtain ⟨s, hsub, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).mp
    (hs.symm ▸ hK : (Submodule.span R S).FG)
  let U := s.powerset.filter (fun t : Finset V => Submodule.span R (t : Set V) = K)
  obtain ⟨t,ht,hmin⟩ := U.exists_min_image Finset.card
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr le_rfl, hspan.symm.trans hs⟩⟩
  obtain ⟨hts,he⟩ := Finset.mem_filter.mp ht
  have hts' := Finset.mem_powerset.mp hts
  let e := t.equivFin.symm
  let v (j : Fin t.card) : V := e j
  have hv : Set.range v = (t : Set V) := by
    ext x
    exact ⟨by rintro ⟨i,rfl⟩; exact (e i).property,
      fun hx => ⟨e.symm ⟨x,hx⟩, by simp [v]⟩⟩
  refine ⟨t.card,v,fun j => hsub (hts' (e j).property), by rw [hv,he], ?_⟩
  intro c hc j hj
  let L := Submodule.span R (↑(t.erase (v j)) : Set V)
  have hm : v j ∈ t := (e j).property
  have hmem : v j ∈ L := by
    apply (L.smul_mem_iff_of_isUnit hj).mp
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)] at hc
    rw [eq_neg_of_add_eq_zero_right hc]
    apply L.neg_mem
    refine L.sum_mem fun i hi => L.smul_mem _ (Submodule.subset_span ?_)
    exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hi).1
      (e.injective (Subtype.ext h)), (e i).property⟩
  have hl : L = K := by
    rw [← he]
    refine le_antisymm (Submodule.span_mono (Finset.erase_subset _ _)) (Submodule.span_le.mpr ?_)
    intro x hx
    by_cases h : x = v j
    · exact h.symm ▸ hmem
    exact Submodule.subset_span (Finset.mem_erase.mpr ⟨h,hx⟩)
  exact (Finset.card_erase_lt_of_mem hm).not_ge
    (hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      ((Finset.erase_subset _ _).trans hts'), hl⟩))

private theorem project_constant (f : Polynomial A n) :
    polyProjection 0 f = MvPolynomial.C (MvPolynomial.eval (fun _ => 0) f) := by
  ext e
  rw [polyProjection_coeff, total_eq_degree, MvPolynomial.eval_zero', MvPolynomial.coeff_C]
  by_cases h : e = 0
  · subst e; simp [MvPolynomial.constantCoeff_eq]
  · simp [h, Ne.symm h, Finsupp.degree_eq_zero_iff]

def ClosedDegrees (a : Fin m → ℤ)
    (K : Submodule (Polynomial A n) (Fin m → Polynomial A n)) : Prop :=
  ∀ d x, x ∈ K → freeProjection a d x ∈ K

abbrev vertex (A : CommRingCat.{u}) [IsLocalRing A] (n : ℕ) :=
  Ideal.comap (MvPolynomial.eval (fun _ : Fin (n+1) => (0 : A))) (IsLocalRing.maximalIdeal A)

private theorem cover [IsRegularLocalRing A]
    (K : Submodule (Polynomial A n) (Fin m → Polynomial A n)) (hk : ClosedDegrees a K) :
    ∃ (p : ℕ) (b : Fin p → ℤ) (B : PolynomialMatrix A n a b),
      LinearMap.range B.linear = K ∧ LinearMap.ker B.linear ≤ vertex A n • ⊤ := by
  classical
  let S := {x | x ∈ K ∧ ∃ d, x ∈ freeDegree a d}
  have hs : Submodule.span (Polynomial A n) S = K := by
    refine le_antisymm (Submodule.span_le.mpr fun _ h => h.1) ?_
    intro x hx
    rw [← sum_freeProjection a x]
    exact Submodule.sum_mem _ fun d _ =>
      Submodule.subset_span ⟨hk d x hx, d, freeProjection_mem a d x⟩
  obtain ⟨r,v,hv,hspan,hmin⟩ := minimal_generators K (IsNoetherian.noetherian K) S hs
  choose w hw using fun j => (hv j).2
  let B : PolynomialMatrix A n a (fun j => -w j) :=
    ⟨fun i j => v j i, fun i j => by
      rw [sub_neg_eq_add, add_comm]
      exact hw j i⟩
  have hlin (x : Fin r → Polynomial A n) : B.linear x = ∑ j, x j • v j := by
    funext i
    simp [B, PolynomialMatrix.linear, Finset.sum_apply, mul_comm]
  refine ⟨r,_,B,?_,?_⟩
  · rw [← hspan]
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨x,rfl⟩
      rw [hlin]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_range_self j))
    · rintro _ ⟨j,rfl⟩
      exact ⟨Pi.single j 1, polynomialMatrix_linear_single B j⟩
  intro x hx
  have hm (j : Fin r) : x j ∈ vertex A n := by
    change ¬ IsUnit (MvPolynomial.eval (fun _ => 0) (x j))
    intro hu
    let y := freeProjection (fun l => -w l) (w j) x
    have hy : B.linear y = 0 := by
      unfold y
      rw [← freeProjection_matrix B, LinearMap.mem_ker.mp hx, map_zero]
    rw [hlin] at hy
    apply hmin y hy j
    change IsUnit (polyProjection (w j + -w j) (x j))
    rw [add_neg_cancel, project_constant]
    exact hu.map MvPolynomial.C
  have eq : x = ∑ j, x j • Pi.single j (1 : Polynomial A n) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hm i) Submodule.mem_top

section Homology
open AdvCommAlg.Koszul
open scoped TensorProduct
variable {R : Type u} [CommRing R] (z : List R)

abbrev KH (V : Type u) [AddCommGroup V] [Module R V] (i : ℕ) :=
  ((tensorComplexFunctor (listComplex z)).obj (ModuleCat.of R V)).homology i

local instance tensorZeros :
    (tensorComplexFunctor.{u,u} (listComplex z)).PreservesZeroMorphisms where
  map_zero V W := by
    apply HomologicalComplex.Hom.ext
    funext i
    apply ModuleCat.hom_ext
    exact TensorProduct.map_zero_right (LinearMap.id (R := R) (M := ((listComplex z).X i)))

private theorem freeKH (hz : RingTheory.Sequence.IsRegular R z)
    (V : Type u) [AddCommGroup V] [Module R V] [Module.Free R V]
    (i : ℕ) (hi : 0 < i) : IsZero (KH z V i) := by
  apply IsZero.of_iso _ ((HomologicalComplex.homologyFunctor _ _ i).mapIso
    (eqToIso (tensorCoefficient_complex_eq (ModuleCat.of R V) z)))
  have hr : RingTheory.Sequence.IsWeaklyRegular V z :=
    ((TensorProduct.lid R V).isWeaklyRegular_congr z).mp
      hz.toIsWeaklyRegular.isWeaklyRegular_rTensor
  exact SchemeFoundations.RegularKoszulResolution.coefficientAcyclicity V z hr i hi

private theorem tensorExact (S : ShortComplex (ModuleCat.{u} R)) (h : S.ShortExact) :
    (S.map (tensorComplexFunctor (listComplex z))).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  let P := (listComplex z).X i
  have : Module.Free R P := (listComplex_finiteFree z i).1
  exact ModuleCat.shortComplex_shortExact _
    (Module.Flat.lTensor_exact (M := P)
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp h.exact))
    (Module.Flat.lTensor_preserves_injective_linearMap S.f.hom h.moduleCat_injective_f)
    (LinearMap.lTensor_surjective P h.moduleCat_surjective_g)

private theorem zeroOnReduction {V W : ModuleCat.{u} R} (f : V ⟶ W)
    (hf : ∀ x, f x ∈ listSubmodule W z) :
    HomologicalComplex.homologyMap ((tensorComplexFunctor (listComplex z)).map f) 0 = 0 := by
  let F := (tensorComplexFunctor (listComplex z)).map f
  let Y := (tensorComplexFunctor (listComplex z)).obj W
  let e := coefficientZeroEquiv W z
  have hb (w : ((⋀[R]^0 (Fin z.length → R)) ⊗[R] V)) :
      e (F.f 0 w) ∈ listSubmodule W z := by
    change e (TensorProduct.map LinearMap.id f.hom w) ∈ _
    induction w using TensorProduct.inductionOn with
    | tmul a x =>
      rw [TensorProduct.map_tmul]
      exact Submodule.smul_mem _ (exteriorPower.zeroEquiv R _ a) (hf x)
    | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
  have hop : HomologicalComplex.opcyclesMap F 0 = 0 := by
    apply (cancel_epi (((tensorComplexFunctor (listComplex z)).obj V).pOpcycles 0)).mp
    rw [HomologicalComplex.p_opcyclesMap, comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro w
    obtain ⟨v, hv⟩ := (show e (F.f 0 w) ∈ LinearMap.range
      (e.toLinearMap.comp (coefficientDifferential W z 0)) by
        rw [degreeZeroBoundary_range]; exact hb w)
    have he : Y.d 1 0 v = F.f 0 w := e.injective hv
    change Y.pOpcycles 0 (F.f 0 w) = 0
    rw [← he]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (Y.d_pOpcycles (i := 1) (j := 0))) v
  apply (cancel_mono (Y.homologyι 0)).mp
  rw [HomologicalComplex.homologyι_naturality, hop, comp_zero, zero_comp]


private theorem shiftKH (hz : RingTheory.Sequence.IsRegular R z)
    {F G : Type u} [AddCommGroup F] [Module R F] [Module.Free R F]
    [AddCommGroup G] [Module R G] (f : F →ₗ[R] G)
    (K : Submodule R G) (he : LinearMap.range f = K)
    (hmin : LinearMap.ker f ≤ listIdeal z • ⊤)
    (i : ℕ) (hi : IsZero (KH z K (i+1))) : IsZero (KH z (LinearMap.ker f) i) := by
  let g := f.codRestrict K fun x => he ▸ LinearMap.mem_range_self f x
  let S : ShortComplex (ModuleCat R) := ShortComplex.mk
    (ModuleCat.ofHom (LinearMap.ker f).subtype) (ModuleCat.ofHom g)
    (by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; exact Subtype.ext (LinearMap.mem_ker.mp x.property))
  have hs : S.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro x
      change g x = 0 ↔ ∃ y : LinearMap.ker f, y.val = x
      exact ⟨fun hx => ⟨⟨x,congrArg Subtype.val hx⟩, rfl⟩,
        by rintro ⟨y,rfl⟩; exact Subtype.ext y.property⟩
    · exact Subtype.val_injective
    · intro y
      obtain ⟨x,hx⟩ := show y.val ∈ LinearMap.range f by rw [he]; exact y.property
      exact ⟨x,Subtype.ext hx⟩
  have hex := (tensorExact z S hs).homology_exact₁ (i+1) i rfl
  apply hex.isZero_X₂ (hi.eq_of_src _ _)
  cases i with
  | zero => exact zeroOnReduction z S.f (fun x => hmin x.property)
  | succ j => exact (freeKH z hz F _ (Nat.succ_pos j)).eq_of_tgt _ _

private theorem khBound (V : Type u) [AddCommGroup V] [Module R V] (i : ℕ) (hi : z.length < i) :
    IsZero (KH z V i) := by
  apply IsZero.of_iso _ ((HomologicalComplex.homologyFunctor _ _ i).mapIso
    (eqToIso (tensorCoefficient_complex_eq (ModuleCat.of R V) z)))
  exact (HomologicalComplex.ExactAt.of_isZero
    (ModuleCat.isZero_iff_subsingleton.mpr (coefficientComplex_vanish V z i hi))).isZero_homology

private theorem khZero [IsDomain R] [IsNoetherianRing R] (hz : listIdeal z ≠ ⊤)
    (K : Submodule R (Fin m → R)) (h : IsZero (KH z K 0)) : K = ⊥ := by
  have h' : IsZero (homology K z 0) := h.of_iso
    ((HomologicalComplex.homologyFunctor _ _ 0).mapIso
      (eqToIso (tensorCoefficient_complex_eq (ModuleCat.of R K) z))).symm
  have hq := ModuleCat.isZero_iff_subsingleton.mp h'
  have hx : Subsingleton (K ⧸ listSubmodule K z) :=
    (homologyZeroEquiv K z).symm.injective.subsingleton
  have ht : (⊤ : Submodule R K) ≤ listIdeal z • ⊤ :=
    fun x _ => (Submodule.Quotient.mk_eq_zero (listSubmodule K z)).mp (Subsingleton.elim _ _)
  obtain ⟨c,hc,hkill⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (listIdeal z) _ (IsNoetherian.noetherian _) ht
  have hne : c ≠ 0 := by
    rintro rfl
    apply hz
    rw [Ideal.eq_top_iff_one]
    simpa using hc
  apply eq_bot_iff.mpr
  intro x hx
  have he : c • x = 0 := congrArg Subtype.val (hkill ⟨x,hx⟩ Submodule.mem_top)
  exact (smul_eq_zero.mp he).resolve_left hne
end Homology

/-- Each stage remembers a graded submodule of the current shifted free term. -/
structure Stage (A : CommRingCat.{u}) (n : ℕ) where
  rank : ℕ
  weights : Fin rank → ℤ
  syzygy : Submodule (Polynomial A n) (Fin rank → Polynomial A n)
  closed : ClosedDegrees weights syzygy

namespace Stage
variable [IsRegularLocalRing A] (s : Stage A n)

structure Step where
  r : ℕ
  w : Fin r → ℤ
  mat : PolynomialMatrix A n s.weights w
  image : LinearMap.range mat.linear = s.syzygy
  minimal : LinearMap.ker mat.linear ≤ vertex A n • ⊤
  stop : s.syzygy = ⊥ → r = 0

def step : Step s := by
  classical
  by_cases h : s.syzygy = ⊥
  · let B : PolynomialMatrix A n s.weights (Fin.elim0 : Fin 0 → ℤ) :=
      ⟨fun _ j => j.elim0, fun _ j => j.elim0⟩
    refine ⟨0,Fin.elim0,B,?_,?_,fun _ => rfl⟩
    · rw [h, LinearMap.range_eq_bot]
      exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero]; rfl
    · intro x _
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _
  · apply Classical.choice
    obtain ⟨r,w,B,he,hm⟩ := cover s.syzygy s.closed
    exact ⟨⟨r,w,B,he,hm,fun hz => (h hz).elim⟩⟩

def nextStage : Stage A n where
  rank := s.step.r
  weights := s.step.w
  syzygy := LinearMap.ker s.step.mat.linear
  closed d x hx := by
    rw [LinearMap.mem_ker, ← freeProjection_matrix, LinearMap.mem_ker.mp hx, map_zero]

def chain : ℕ → Stage A n
  | 0 => s
  | i+1 => (chain i).nextStage

theorem chain_exact (i : ℕ) : Function.Exact (s.chain (i+1)).step.mat.linear
    (s.chain i).step.mat.linear := by
  intro x
  change x ∈ LinearMap.ker (s.chain i).step.mat.linear ↔
    x ∈ LinearMap.range (s.chain (i+1)).step.mat.linear
  rw [(s.chain (i+1)).step.image]
  rfl

open AdvCommAlg.Koszul

theorem terminates : ∃ N, ∀ i, N < i → (s.chain i).rank = 0 := by
  obtain ⟨x,hx,_,hr⟩ := AdvCommAlg.CohenMacaulay.exists_regular_generators A
  let z := parameters (n+1) x
  have hz := parameters_regular (n+1) x hr
  have he : listIdeal z = vertex A n := by
    change Ideal.ofList (parameters (n+1) x) = _
    rw [parameterIdeal, hx]
  have hp : listIdeal z ≠ ⊤ := by
    intro h
    apply hz.top_ne_smul
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
    exact h.symm
  have hd : ∀ i q : ℕ, z.length < i + q → IsZero (KH z (s.chain i).syzygy q) := by
    intro i
    induction i with
    | zero => exact fun q h => khBound z _ q (by omega)
    | succ i ih =>
      intro q h
      have hm := (s.chain i).step.minimal
      rw [← he] at hm
      exact shiftKH z hz _ _ (s.chain i).step.image hm q (ih (q+1) (by omega))
  let : IsDomain A := AdvCommAlg.Normality.regularLocal_isDomain A
  refine ⟨z.length + 1, ?_⟩
  rintro (_|i) hi
  · omega
  exact (s.chain i).step.stop (khZero z hp _ (hd i 0 (by omega)))

end Stage

theorem matrixResolution [IsRegularLocalRing A] (B : PolynomialMatrix A n a b) :
    MatrixResolution B := by
  let s : Stage A n := ⟨m, a, LinearMap.range B.linear, by
    rintro d _ ⟨x,rfl⟩
    exact ⟨_, (freeProjection_matrix B d x).symm⟩⟩
  obtain ⟨N,hN⟩ := s.terminates
  let L : PolynomialMatrix A n a a := polynomialMatrixOfLinear LinearMap.id
    (fun _ _ h => h)
  have he : L.linear = LinearMap.id := polynomialMatrixOfLinear_linear _ _
  refine ⟨fun i => (s.chain i).rank, fun i => (s.chain i).weights, N,
    L, fun i => (s.chain i).step.mat, hN, ?_, ?_, s.chain_exact⟩
  · change Function.Surjective ((LinearMap.range B.linear).mkQ.comp L.linear)
    rw [he,LinearMap.comp_id]
    exact Submodule.mkQ_surjective _
  · intro x
    change (LinearMap.range B.linear).mkQ (L.linear x) = 0 ↔
      x ∈ LinearMap.range s.step.mat.linear
    rw [he,LinearMap.id_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,s.step.image]

theorem resolution : Specs.GeoVolumeTwo.TwistTrace.resolution.{u} :=
  resolution_of_matrices fun _ _ _ _ _ _ _ B => matrixResolution B

end GeoVolumeTwo.TwistTrace
open SchemeFoundations.AmbientProjectiveSingleTwistPairing
open private outsideEndpoints cohomologyPairing from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveSingleTwistPairing
namespace GeoVolumeTwo.TwistTrace
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

section Detect
open DerivedCategory
variable {C : Type*} [Category* C] [Abelian C]

private theorem same_degree (i : ℤ) (P Q : C) :
    Function.Bijective (fun f : (singleFunctor C i).obj P ⟶ (singleFunctor C i).obj Q =>
      (homologyFunctor C i).map f) := by
  let S := singleFunctor C i
  let H := homologyFunctor C i
  let e := singleFunctorCompHomologyFunctorIso C i
  apply (Function.Bijective.of_comp_iff _ ((Functor.FullyFaithful.ofFullyFaithful S).homEquiv
    (X := P) (Y := Q)).bijective).mp
  change Function.Bijective (fun f : P ⟶ Q => (S ⋙ H).map f)
  have he : (fun f : P ⟶ Q => (S ⋙ H).map f) =
      ⇑(Iso.homCongr (e.symm.app P) (e.symm.app Q)) := by
    funext f
    change (S ⋙ H).map f = e.hom.app P ≫ (𝟭 C).map f ≫ e.inv.app Q
    rw [← e.hom.naturality_assoc]
    simp [S, H]
  rw [he]
  exact Equiv.bijective _

private theorem detects (X Y : DerivedCategory C) (i j : ℤ)
    (hx : ∀ q, q ≠ i → IsZero ((homologyFunctor C q).obj X))
    (hy : ∀ q, q ≠ j → IsZero ((homologyFunctor C q).obj Y))
    (hp : Projective ((homologyFunctor C i).obj X)) :
    Function.Bijective (fun f : X ⟶ Y => (homologyFunctor C j).map f) := by
  let : X.IsGE i := (isGE_iff X i).mpr fun q h => hx q h.ne
  let : X.IsLE i := (isLE_iff X i).mpr fun q h => hx q h.ne'
  let : Y.IsGE j := (isGE_iff Y j).mpr fun q h => hy q h.ne
  let : Y.IsLE j := (isLE_iff Y j).mpr fun q h => hy q h.ne'
  obtain ⟨P,⟨a⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X i
  obtain ⟨V,⟨b⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Y j
  by_cases hij : i = j
  · subst j
    let H := homologyFunctor C i
    let e := Iso.homCongr (H.mapIso a) (H.mapIso b)
    apply (Function.Bijective.of_comp_iff' e.bijective _).mp
    convert (same_degree i P V).comp (Iso.homCongr a b).bijective using 1
    funext f
    simp [e, H, Iso.homCongr_apply]
  have hz (f : X ⟶ Y) : f = 0 := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact TStructure.t.zero f i j h
    have : Projective P := Projective.of_iso ((homologyFunctor C i).mapIso a ≪≫
      (singleFunctorCompHomologyFunctorIso C i).app P) hp
    let e := a ≪≫ (singleFunctorIsoCompQ C i).app P
    let g := b ≪≫ (singleFunctorIsoCompQ C j).app V
    rw [← cancel_epi e.inv, ← cancel_mono g.hom, comp_zero, zero_comp]
    exact from_singleFunctor_obj_eq_zero_of_projective _ j h
  let : Subsingleton (X ⟶ Y) := ⟨fun f g => (hz f).trans (hz g).symm⟩
  let : Subsingleton ((homologyFunctor C j).obj X ⟶ (homologyFunctor C j).obj Y) :=
    ⟨fun _ _ => (hx j (Ne.symm hij)).eq_of_src _ _⟩
  exact Function.bijective_of_subsingleton' _
end Detect
variable {A : CommRingCat.{u}} {n : ℕ} (M : ProjectiveComparison A n)

private theorem twist_projective (a : ℤ) :
    let X := (RGamma M).obj (sheafStalk (modelTwist M.p a))
    ∃ i : ℤ, (∀ q, q ≠ i → IsZero ((DerivedCategory.homologyFunctor _ q).obj X)) ∧
      Projective ((DerivedCategory.homologyFunctor _ i).obj X) := by
  by_cases ha : 0 ≤ a
  · refine ⟨0, ?_, ?_⟩
    · intro q hq
      by_cases h : q = (n : ℤ)
      · subst q
        have : IsEmpty (Upper n a) := ⟨fun x => by
          have ht := x.property.resolve_left (by omega)
          have hs := Finset.sum_neg (s := Finset.univ) (fun i _ => ht i)
            Finset.univ_nonempty
          rw [x.val.property] at hs
          omega⟩
        apply IsZero.of_iso _ (sectionCohomology M n (modelTwist M.p a))
        exact ModuleCat.isZero_iff_subsingleton.mpr (M.upper a).injective.subsingleton
      exact outsideEndpoints M a q hq h
    · have : Module.Free A (H M.p a 0) := Module.Free.of_equiv (M.lower a).symm
      exact Projective.of_iso (sectionCohomology M 0 (modelTwist M.p a)).symm
        (inferInstanceAs (Projective (H M.p a 0)))
  · refine ⟨n, ?_, ?_⟩
    · intro q hq
      by_cases h : q = 0
      · subst q
        have : IsEmpty (Lower n a) := ⟨fun x => by
          have ht := x.property.resolve_left (by omega)
          have hs : 0 ≤ ∑ i, x.val.val i := Finset.sum_nonneg (fun i _ => ht i)
          rw [x.val.property] at hs
          omega⟩
        apply IsZero.of_iso _ (sectionCohomology M 0 (modelTwist M.p a))
        exact ModuleCat.isZero_iff_subsingleton.mpr (M.lower a).injective.subsingleton
      exact outsideEndpoints M a q h hq
    · have : Module.Free A (H M.p a n) := Module.Free.of_equiv (M.upper a).symm
      exact Projective.of_iso (sectionCohomology M n (modelTwist M.p a)).symm
        (inferInstanceAs (Projective (H M.p a n)))

private theorem twist_map (a j : ℤ) :
    Function.Bijective (fun b : sheafStalk (modelTwist M.p a) ⟶
      (sheafStalk (CanonicalTwist M))⟦j⟧ => (RGamma M).map b) := by
  let X := sheafStalk (modelTwist M.p a)
  let Y := sheafStalk (CanonicalTwist M)
  let R := RGamma M
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0
  let F := R ⋙ H
  let i := (n : ℤ) - j
  have h : j + i = (n : ℤ) := by unfold i; omega
  have hy (q : ℤ) (hq : q ≠ i) :
      IsZero ((DerivedCategory.homologyFunctor _ q).obj (R.obj (Y⟦j⟧))) := by
    let k := j + q - n
    have hk : k ≠ 0 := by unfold k; unfold i at hq; omega
    exact (concentrated M k hk).of_iso (((F.shiftIso j q (j+q) rfl).app Y) ≪≫
      ((F.shiftIso (n : ℤ) k (j+q) (by unfold k; omega)).app Y).symm)
  obtain ⟨l, hl, hp⟩ := twist_projective M a
  have hd := detects (R.obj X) (R.obj (Y⟦j⟧)) l i hl hy hp
  let e := ((F.shiftIso j i (n : ℤ) h).app Y).homToEquiv (Z := (F.shift i).obj X)
  apply (Function.Bijective.of_comp_iff' hd _).mp
  apply (Function.Bijective.of_comp_iff' e.bijective _).mp
  exact cohomologyPairing M a i j h

private theorem change_target {C D : Type*} [Category* C] [Category* D] (R : C ⥤ D)
    (X : C) {Y Z : C} (e : Y ≅ Z)
    (h : Function.Bijective (fun f : X ⟶ Y => R.map f)) :
    Function.Bijective (fun f : X ⟶ Z => R.map f) := by
  apply (Function.Bijective.of_comp_iff _ (e.homToEquiv (Z := X)).bijective).mp
  convert ((R.mapIso e).homToEquiv (Z := R.obj X)).bijective.comp h using 1
  funext f
  exact R.map_comp f e.hom

theorem perfect_twist (d : ℕ) (t : (RGamma M).obj (omega M) ⟶ scalarStalk A)
    [IsIso t] (a : ℤ) : PerfectOn M d t (sheafStalk (modelTwist M.p a)) := by
  intro r
  let X := sheafStalk (modelTwist M.p a)
  let Y := sheafStalk (CanonicalTwist M)
  let e : Y⟦(n : ℤ) + d + r⟧ ≅ (W M d)⟦r⟧ :=
    (shiftFunctorAdd _ ((n : ℤ) + d) r).app Y ≪≫
      (shiftFunctor _ r).mapIso ((shiftFunctorAdd _ (n : ℤ) (d : ℤ)).app Y)
  have ht : IsIso (shiftedTrace M d t) := by unfold shiftedTrace; infer_instance
  let g := ((RGamma M).commShiftIso r).app (W M d) ≪≫
    (shiftFunctor _ r).mapIso (asIso (shiftedTrace M d t))
  exact (g.homToEquiv (Z := (RGamma M).obj X)).bijective.comp
    (change_target (RGamma M) X e (twist_map M a _))

open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.CoherentModules (IsCoherent)
theorem perfect_coherent [IsRegularLocalRing A] (d : ℕ)
    (t : (RGamma M).obj (omega M) ⟶ scalarStalk A) [IsIso t]
    (F : (P M.p).Modules) (hf : IsCoherent F) :
    PerfectOn M d t ((boundedToPlus (P M.p)).obj
      ((singleBounded (P M.p) 0 ⋙ boundedQ (P M.p)).obj F)) := by
  obtain ⟨K,q,hq,hk⟩ := resolution A n M F hf
  exact perfect_of_resolution M d t (perfect_twist M d t) F K q hq hk

end GeoVolumeTwo.TwistTrace
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.AmbientProjectiveTraceDuality
open Specs.GeoVolumeTwo.TwistTrace
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.CoherentModules (IsCoherent)
open Specs.DerivedFormalization.DerivedHomModels (Models)
open Specs.DerivedFormalization.DerivedHomAdjunction (Cohomology)
open SchemeFoundations.AmbientProjectiveTraceDuality
open private onTopFullyFaithful constants onTop_map_scalar RGamma_map_scalar from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveTraceDuality
namespace GeoVolumeTwo.TwistTrace
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A : CommRingCat.{u}} {n : ℕ} (M : ProjectiveComparison A n) (d : ℕ)
  {I : InternalMaps.{u}} {S : SignedModel I} {D : DerivedModel I S}
  (C : SectionsComparison D) {L : Models.{u,u} A} (E : Cohomology L)
  (t : (RGamma M).obj (omega M) ⟶ scalarStalk A)
  (G : DerivedCategory.Bounded (P M.p).Modules) (r : ℤ)

abbrev classes (D : DerivedModel I S) :=
  (DerivedCategory.homologyFunctor (ModuleCat.{u} A) r).obj ((geometric M d D).obj (op G))

def onTop :
    ((boundedToPlus (P M.p)).obj G ⟶ (W M d)⟦r⟧) ≃
      derivedMorphisms (⊤ : (P M.p).Opens) G (W M d) r :=
  let j := DerivedCategory.Plus.ι (C := (P M.p).Modules)
  let J := onOpenDerived (⊤ : (P M.p).Opens)
  (Functor.FullyFaithful.ofFullyFaithful j).homEquiv.trans
    ((((j.commShiftIso r).app (W M d)).homToEquiv).trans
      ((onTopFullyFaithful (P M.p)).homEquiv.trans
        (((J.commShiftIso r).app (j.obj (W M d))).homToEquiv)))

def representative : classes M d G r D ≃ ((boundedToPlus (P M.p)).obj G ⟶ (W M d)⟦r⟧) :=
  (baseComparison C (structuralMap M) ⊤ G (W M d) r).toEquiv.trans (onTop M d G r).symm

theorem rep_spec (x : classes M d G r D) :
    onTop M d G r (representative M d C G r x) =
      baseComparison C (structuralMap M) ⊤ G (W M d) r x :=
  Equiv.apply_symm_apply _ _

theorem rep_add (x y : classes M d G r D) :
    representative M d C G r (x + y) =
      representative M d C G r x + representative M d C G r y := by
  apply (onTop M d G r).injective
  rw [rep_spec, map_add, ← rep_spec, ← rep_spec]
  let j := DerivedCategory.Plus.ι (C := (P M.p).Modules)
  let J := onOpenDerived (⊤ : (P M.p).Opens)
  let f := fun b : (boundedToPlus (P M.p)).obj G ⟶ (W M d)⟦r⟧ =>
    J.map (j.map b ≫ (j.commShiftIso r).hom.app _) ≫ (J.commShiftIso r).hom.app _
  change f _ + f _ = f (_ + _)
  simp [f, Preadditive.add_comp]
  rfl

theorem rep_smul (x : classes M d G r D) (s : A) :
    letI := C.linear (P M.p)
    representative M d C G r (s • x) =
      constants (structuralMap M) s • representative M d C G r x := by
  let U : (P M.p).Opens := ⊤
  let := C.linear (P M.p)
  let := C.linear U.toScheme
  apply (onTop M d G r).injective
  rw [rep_spec]
  let e := baseComparison C (structuralMap M) U G (W M d) r
  refine (e.map_smul s x).trans ?_
  let j := DerivedCategory.Plus.ι (C := (P M.p).Modules)
  let J := onOpenDerived U
  let b := representative M d C G r x
  let c := constants (structuralMap M) s
  change U.topIso.inv c • baseComparison C (structuralMap M) ⊤ G (W M d) r x =
    J.map (j.map (c • b) ≫ (j.commShiftIso r).hom.app _) ≫ (J.commShiftIso r).hom.app _
  rw [← rep_spec, j.map_smul, Linear.smul_comp, onTop_map_scalar
    (C.scalarOnMaps (P M.p)) (C.scalarOnMaps U.toScheme), Linear.smul_comp]
  rfl

theorem rep_precomp {G' : DerivedCategory.Bounded (P M.p).Modules}
    (f : G' ⟶ G) (x : classes M d G r D) :
    representative M d C G' r ((DerivedCategory.homologyFunctor _ r).map
      ((geometric M d D).map f.op) x) =
      (boundedToPlus (P M.p)).map f ≫ representative M d C G r x := by
  apply (onTop M d G' r).injective
  rw [rep_spec]
  let U : (P M.p).Opens := ⊤
  let J := onOpenDerived U
  let j := DerivedCategory.Plus.ι (C := (P M.p).Modules)
  let p := structuralMap M
  let V := W M d
  let g := (D.rHom (P M.p)).map (CategoryTheory.Prod.mkHom f.op (𝟙 V))
  let e := (C.baseIso p U r).hom
  have he := ConcreteCategory.congr_hom (e.naturality g) x
  change e.app _ ((baseHypercohomology p U r).map g x) =
    (hypercohomology U r).map g (e.app _ x) at he
  have hh := C.naturality U f (𝟙 V) r (e.app _ x)
  rw [DerivedCategory.Plus.ι.map_id, J.map_id, (shiftFunctor _ r).map_id,
    Category.comp_id] at hh
  refine (congrArg (C.comparison U G' V r) he).trans (hh.trans ?_)
  change J.map (DerivedCategory.Bounded.ι.map f) ≫
    baseComparison C p U G V r x = _
  rw [← rep_spec]
  let b := representative M d C G r x
  change J.map (j.map ((boundedToPlus (P M.p)).map f)) ≫
      J.map (j.map b ≫ (j.commShiftIso r).hom.app V) ≫ (J.commShiftIso r).hom.app _ =
    J.map (j.map ((boundedToPlus (P M.p)).map f ≫ b) ≫
      (j.commShiftIso r).hom.app V) ≫ (J.commShiftIso r).hom.app _
  simp only [Functor.map_comp, Category.assoc]

def traceClass : classes M d G r D →ₗ[A]
    ((RGamma M).obj ((boundedToPlus (P M.p)).obj G) ⟶ ((scalarStalk A)⟦(d : ℤ)⟧)⟦r⟧) where
  toFun x := (RGamma M).map (representative M d C G r x) ≫
    ((RGamma M).commShiftIso r).hom.app _ ≫ (shiftFunctor _ r).map (shiftedTrace M d t)
  map_add' x y := by
    have : (RGamma M).Additive := by
      unfold RGamma Specs.SchemeFoundations.DerivedSchemeSections.derivedBaseSectionsValue
      infer_instance
    rw [rep_add, Functor.map_add, Preadditive.add_comp]
  map_smul' s x := by
    let := C.linear (P M.p)
    rw [rep_smul, RGamma_map_scalar M (C.scalarOnMaps (P M.p)), Linear.smul_comp]
    rfl

def cohomologyMap : classes M d G r D ⟶
    (DerivedCategory.homologyFunctor _ r).obj ((scalar M d L).obj (op G)) :=
  ModuleCat.ofHom ((E.equiv ((RGamma M).obj ((boundedToPlus (P M.p)).obj G))
    ((scalarStalk A)⟦(d : ℤ)⟧) r).symm.toLinearMap.comp (traceClass M d C t G r))

theorem cohomologyMap_eq (x : classes M d G r D) :
    E.equiv ((RGamma M).obj ((boundedToPlus (P M.p)).obj G))
      ((scalarStalk A)⟦(d : ℤ)⟧) r (cohomologyMap M d C E t G r x) =
        traceClass M d C t G r x :=
  LinearEquiv.apply_symm_apply _ _

theorem cohomologyMap_iso (hp : PerfectOn M d t ((boundedToPlus (P M.p)).obj G)) :
    IsIso (cohomologyMap M d C E t G r) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact (E.equiv ((RGamma M).obj ((boundedToPlus (P M.p)).obj G))
    ((scalarStalk A)⟦(d : ℤ)⟧) r).symm.bijective.comp
    ((hp r).comp (representative M d C G r).bijective)

def traceOnClasses :
    geometric M d D ⋙ DerivedCategory.homologyFunctor _ r ⟶
    scalar M d L ⋙ DerivedCategory.homologyFunctor _ r where
  app G := cohomologyMap M d C E t G.unop r
  naturality U V f := by
    let R := boundedToPlus (P M.p) ⋙ RGamma M
    let Y := (scalarStalk A)⟦(d : ℤ)⟧
    let H := DerivedCategory.homologyFunctor (ModuleCat.{u} A) r
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (E.equiv (R.obj V.unop) Y r).injective
    let g := f.unop
    have hn := E.natural (R.map g) (𝟙 Y) r (cohomologyMap M d C E t U.unop r x)
    rw [(shiftFunctor _ r).map_id, Category.comp_id] at hn
    refine (cohomologyMap_eq M d C E t V.unop r (H.map ((geometric M d D).map g.op) x)).trans ?_
    refine Eq.trans ?_ hn.symm
    refine Eq.trans ?_ (congrArg (R.map g ≫ ·) (cohomologyMap_eq M d C E t U.unop r x).symm)
    unfold H
    simp only [traceClass, LinearMap.coe_mk, AddHom.coe_mk]
    rw [rep_precomp, Functor.map_comp, Category.assoc]
    rfl

theorem traceOnClasses_iso [IsRegularLocalRing A] [IsIso t]
    (F : (P M.p).Modules) (hf : IsCoherent F) :
    IsIso ((traceOnClasses M d C E t r).app
      (op ((singleBounded (P M.p) 0 ⋙ boundedQ (P M.p)).obj F))) :=
  cohomologyMap_iso M d C E t _ r (perfect_coherent M d t F hf)

theorem induced_iff (T : geometric M d D ⟶ scalar M d L) :
    Induced M d D C L E t T ↔
    ∀ i : ℤ, Functor.whiskerRight T (DerivedCategory.homologyFunctor _ i) =
      traceOnClasses M d C E t i := by
  constructor
  · intro ht i
    ext G x
    obtain ⟨b,hb,hx⟩ := ht G.unop i x
    have he : b = representative M d C G.unop i x :=
      (onTop M d G.unop i).injective (hb.trans (rep_spec M d C G.unop i x).symm)
    subst b
    exact (E.equiv _ _ i).injective (hx.trans (cohomologyMap_eq M d C E t G.unop i x).symm)
  · intro ht G i x
    refine ⟨representative M d C G i x, rep_spec M d C G i x, ?_⟩
    have he : (DerivedCategory.homologyFunctor _ i).map (T.app (op G)) =
        cohomologyMap M d C E t G i := NatTrans.congr_app (ht i) (op G)
    rw [he]
    exact cohomologyMap_eq M d C E t G i x

/-- The remaining construction is a simultaneous lift through the homology functors. -/
def HasTraceLift : Prop :=
  ∃ T : geometric M d D ⟶ scalar M d L,
    ∀ i : ℤ, Functor.whiskerRight T (DerivedCategory.homologyFunctor _ i) =
      traceOnClasses M d C E t i

theorem field_lift {k : Type u} [Field k] (M : ProjectiveComparison (CommRingCat.of k) n)
    (d : ℕ) {L : Models.{u,u} k} (E : Cohomology L)
    (t : (RGamma M).obj (omega M) ⟶ scalarStalk (CommRingCat.of k)) :
    HasTraceLift M d C E t := by
  let h := traceOnClasses M d C E t
  refine ⟨liftCohomologyNatural (k := k) h, fun i => ?_⟩
  apply NatTrans.ext
  funext G
  exact liftCohomologyNatural_homology (k := k) h G i

theorem duality_of_lift
    (hl : ∀ (A : CommRingCat.{u}) [IsRegularLocalRing A] (d : ℕ)
      (_ : ringKrullDim A = (d : WithBot ℕ∞)) (n : ℕ)
      (M : ProjectiveComparison A n) (t : (RGamma M).obj (omega M) ⟶ scalarStalk A)
      [IsIso t], TracePairing M.T M.lower M.upper → Normalized M t →
      ∃ (I : InternalMaps.{u}) (S : SignedModel I) (D : DerivedModel I S)
        (C : SectionsComparison D) (L : Models.{u,u} A) (E : Cohomology L),
        HasTraceLift M d C E t) : Specs.GeoVolumeTwo.TwistTrace.duality.{u} := by
  intro A _ d hd n
  obtain ⟨M,hM,t,ht,hi⟩ := orderedTrace A n
  obtain ⟨I,S,D,C,L,E,T,hT⟩ := hl A d hd n M t hM ht
  have h := (induced_iff M d C E t T).mpr hT
  exact ⟨M,t,I,S,D,C,L,E,T,hM,ht,h,fun F hf =>
    iso_of_perfect M d t h _ (perfect_coherent M d t F hf)⟩

end GeoVolumeTwo.TwistTrace
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.AmbientProjectiveTraceDuality
open Specs.GeoVolumeTwo.TwistTrace
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.CoherentModules (IsCoherent)
open Specs.DerivedFormalization.DerivedHomModels (Models)
open Specs.DerivedFormalization.DerivedHomAdjunction (Cohomology)
open SchemeFoundations.AmbientProjectiveTraceDuality
open private onTopFullyFaithful constants onTop_map_scalar RGamma_map_scalar from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveTraceDuality
namespace GeoVolumeTwo.TwistTrace
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem dimensionZeroLift {A : CommRingCat.{u}} [IsRegularLocalRing A]
    (hd : ringKrullDim A = 0) {n : ℕ} (M : ProjectiveComparison A n)
    (t : (RGamma M).obj (omega M) ⟶ scalarStalk A) :
    ∃ (I : InternalMaps.{u}) (S : SignedModel I) (D : DerivedModel I S)
      (C : SectionsComparison D) (L : Models.{u,u} A) (E : Cohomology L),
      HasTraceLift M 0 C E t := by
  obtain ⟨⟨I,S,D,C⟩⟩ := SchemeFoundations.DerivedSheafHom.construction.{u}
  let L : Models.{u,u} A := DerivedFormalization.DerivedHomModels.models A
  obtain ⟨E⟩ := DerivedFormalization.DerivedHomAdjunction.cohomology L
  let : Field A := (AdvCommAlg.Normality.regularLocal_dimension_zero_isField A hd).toField
  exact ⟨I,S,D,C,L,E,field_lift (k := A) C M 0 E t⟩

namespace DG
open CochainComplex.HomComplex
open SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open SchemeFoundations.DerivedSheafHom.Comparison
open private restrictionEquiv sectionMap_scalar from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AmbientProjectiveTraceDuality
open private scalarOnSubopen sectionIso_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomComparison
open SchemeFoundations.DerivedSheafHom
open private parentSignedModel from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHom
variable {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
  {H : Specs.SchemeFoundations.DerivedSheafHomCochains.InternalMaps.{u}}
  (S : Specs.SchemeFoundations.DerivedSheafHomCochains.SignedModel H)
  (K J : Complex X)

abbrev global := sections (⊤ : X.Opens) ⋙ baseScalars p ⊤
abbrev globalComplex := (global p).mapHomologicalComplex (.up ℤ)

def topFF (X : Scheme.{u}) : (onOpen (⊤ : X.Opens)).FullyFaithful :=
  (restrictionEquiv X.topIso).fullyFaithfulFunctor

def restrictCochain (i : ℤ) : Cochain K J i ≃+
    Cochain ((onOpenComplex (⊤ : X.Opens)).obj K)
      ((onOpenComplex (⊤ : X.Opens)).obj J) i where
  toFun z := z.map (onOpen ⊤)
  invFun z := Cochain.mk fun a b h => (topFF X).preimage (z.v a b h)
  left_inv z := by
    apply Cochain.ext
    intro a b h
    exact (topFF X).preimage_map (z.v a b h)
  right_inv z := by
    apply Cochain.ext
    intro a b h
    exact (topFF X).map_preimage (z.v a b h)
  map_add' _ _ := Cochain.map_add _ _ _

def unrestrict (i : ℤ) (x : Γ((totalObj (parentSignedModel S) K J).X i, ⊤)) :
    Cochain K J i :=
  (restrictCochain K J i).symm ((S.sectionIso ⊤ K J).hom.f i x)

theorem restrict_unrestrict (i : ℤ) (x : Γ((totalObj (parentSignedModel S) K J).X i, ⊤)) :
    (unrestrict S K J i x).map (onOpen (⊤ : X.Opens)) = (S.sectionIso ⊤ K J).hom.f i x :=
  (restrictCochain K J i).apply_symm_apply _

theorem top_scalar {F G : X.Modules} (f : F ⟶ G) (a : Γ(X, ⊤)) :
    letI := sectionsLinear X
    letI := sectionsLinear (⊤ : X.Opens).toScheme
    (onOpen (⊤ : X.Opens)).map (a • f) =
      (⊤ : X.Opens).topIso.inv a • (onOpen ⊤).map f := by
  let U : X.Opens := ⊤
  let := sectionsLinear X
  let := sectionsLinear U.toScheme
  ext V y
  change (a • f).app (U.ι ''ᵁ V) y = (G.restrictAppIso U.ι V).hom
    ((U.topIso.inv a • (onOpen U).map f).app V y)
  rw [sectionsLinear_action U.toScheme, sectionsLinear_action X,
    Scheme.Modules.smul_restrictAppIso_hom_apply, ← scalarOnSubopen U V a]
  rfl

theorem unrestrict_smul (i : ℤ) (x : Γ((totalObj (parentSignedModel S) K J).X i, ⊤))
    (a : Γ(X, ⊤)) :
    letI := sectionsLinear X
    unrestrict S K J i (a • x) = a • unrestrict S K J i x := by
  let := sectionsLinear X
  let U : X.Opens := ⊤
  let := sectionsLinear U.toScheme
  apply (restrictCochain K J i).injective
  change (unrestrict S K J i (a • x)).map (onOpen U) =
    (a • unrestrict S K J i x).map (onOpen U)
  rw [restrict_unrestrict, sectionIso_smul, ← restrict_unrestrict]
  apply Cochain.ext
  intro l k h
  rw [Cochain.smul_v, Cochain.map_v, Cochain.map_v, Cochain.smul_v, top_scalar]

theorem global_scalar {F G : X.Modules} (f : F ⟶ G) (s : A) :
    letI := sectionsLinear X
    (global p).map (constants p s • f) = s • (global p).map f := by
  let := sectionsLinear X
  have e : constants p s • f = (constants p s • 𝟙 F) ≫ f := by
    rw [Linear.smul_comp, Category.id_comp]
  rw [e, Functor.map_comp, sectionMap_scalar (sectionsLinear_action X) p s,
    Linear.smul_comp, Category.id_comp]

def applySections (i : ℤ) :
    (global p).obj ((totalObj (parentSignedModel S) K J).X i) →ₗ[A]
      Cochain ((globalComplex p).obj K) ((globalComplex p).obj J) i where
  toFun x := (unrestrict S K J i x).map (global p)
  map_add' x y := by
    unfold unrestrict
    rw [map_add, map_add, Cochain.map_add]
  map_smul' s x := by
    let := sectionsLinear X
    let y : Γ((totalObj (parentSignedModel S) K J).X i, ⊤) := x
    change (unrestrict S K J i (constants p s • y)).map (global p) = _
    rw [unrestrict_smul]
    apply Cochain.ext
    intro l k h
    rw [Cochain.map_v, Cochain.smul_v, global_scalar]
    rfl

open Specs.DerivedFormalization.CochainModels

set_option maxRecDepth 4000
def sectionsHom :
    (globalComplex p).obj (totalObj (parentSignedModel S) K J) ⟶
      internalHomValue ((globalComplex p).obj K) ((globalComplex p).obj J) where
  f i := ConcreteCategory.ofHom (C := ModuleCat.{u} A)
    (X := (global p).obj ((totalObj (parentSignedModel S) K J).X i))
    (Y := (internalHomValue ((globalComplex p).obj K) ((globalComplex p).obj J)).X i)
    (applySections p S K J i)
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let y := ((globalComplex p).obj (totalObj (parentSignedModel S) K J)).d i j x
    have hd : δ i j (unrestrict S K J i x) = unrestrict S K J j y := by
      apply (restrictCochain K J j).injective
      change (δ i j (unrestrict S K J i x)).map (onOpen ⊤) =
        (unrestrict S K J j y).map (onOpen ⊤)
      rw [← δ_map, restrict_unrestrict, restrict_unrestrict]
      have hk := ConcreteCategory.congr_hom ((S.sectionIso (⊤ : X.Opens) K J).hom.comm i j) x
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hk
      exact hk
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, internalHomValue]
    change δ i j ((unrestrict S K J i x).map (global p)) = (unrestrict S K J j y).map (global p)
    rw [δ_map, hd]

theorem sectionsHom_natural {K' J' : Complex X} (f : K' ⟶ K) (g : J ⟶ J') :
    (globalComplex p).map (totalMap (parentSignedModel S) f g) ≫ sectionsHom p S K' J' =
      sectionsHom p S K J ≫ internalHomMapValue ((globalComplex p).map f)
        ((globalComplex p).map g) := by
  apply HomologicalComplex.Hom.ext
  funext i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let y := ((globalComplex p).map (totalMap (parentSignedModel S) f g)).f i x
  have he : unrestrict S K' J' i y =
      ((Cochain.ofHom f).comp (unrestrict S K J i x) (zero_add i)).comp
        (Cochain.ofHom g) (add_zero i) := by
    apply (restrictCochain K' J' i).injective
    change (unrestrict S K' J' i y).map (onOpen ⊤) =
      (((Cochain.ofHom f).comp (unrestrict S K J i x) (zero_add i)).comp
        (Cochain.ofHom g) (add_zero i)).map (onOpen ⊤)
    rw [restrict_unrestrict, Cochain.map_comp, Cochain.map_comp, Cochain.map_ofHom,
      Cochain.map_ofHom, restrict_unrestrict]
    exact ConcreteCategory.congr_hom
      (congrArg (fun h => HomologicalComplex.Hom.f h i) (S.section_naturality ⊤ f g)) x
  change (unrestrict S K' J' i y).map (global p) =
    ((Cochain.ofHom ((globalComplex p).map f)).comp
      ((unrestrict S K J i x).map (global p)) (zero_add i)).comp
      (Cochain.ofHom ((globalComplex p).map g)) (add_zero i)
  rw [he, Cochain.map_comp, Cochain.map_comp, Cochain.map_ofHom, Cochain.map_ofHom]

end DG
end GeoVolumeTwo.TwistTrace
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Specs.SchemeFoundations.DerivedSheafHom
open SchemeFoundations.DerivedSheafHom.LocalizedModels (restrictedIsKInjective ordinaryMapQuasiIso)
open SchemeFoundations.DerivedSheafHom
open private parentSignedModel from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHom
namespace GeoVolumeTwo.TwistTrace.DG
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
variable {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
  {H : Specs.SchemeFoundations.DerivedSheafHomCochains.InternalMaps.{u}}
  (S : Specs.SchemeFoundations.DerivedSheafHomCochains.SignedModel H)

theorem precomp_quasiIso {K K' : Complex X} (f : K ⟶ K') [QuasiIso f] (J : InjectiveComplex X) :
    QuasiIso ((globalComplex p).map (totalMap (parentSignedModel S) f (𝟙 J.obj))) := by
  let U : X.Opens := ⊤
  let := restrictedIsKInjective U J
  let T := forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u}
  apply (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _ T).mp
  let m := totalMap (parentSignedModel S) f (𝟙 J.obj)
  change QuasiIso ((underlyingSections U).map m)
  exact (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (S.sectionIso U K' J.obj) (S.sectionIso U K J.obj)
      (S.section_naturality U f (𝟙 J.obj)).symm)).mpr
        (ordinaryMapQuasiIso ((onOpenComplex U).map f) ((onOpenComplex U).map (𝟙 J.obj)))

open Specs.DerivedFormalization.CochainModels
noncomputable section
abbrev sec (K : Complex X) (J : InjectiveComplex X) :=
  (globalComplex p).obj (totalObj (parentSignedModel S) K J.obj)

def restriction {K K' : Complex X} (f : K ⟶ K') (J : InjectiveComplex X) :
    sec p S K' J ⟶ sec p S K J :=
  (globalComplex p).map (totalMap (parentSignedModel S) f (𝟙 J.obj))

instance {K K' : Complex X} (f : K ⟶ K') [QuasiIso f] (J : InjectiveComplex X) :
    IsIso (DerivedCategory.Q.map (restriction p S f J)) :=
  (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr (precomp_quasiIso p S f J)

def roof {B K : Complex X} (f : B ⟶ K) [QuasiIso f] (J : InjectiveComplex X) :
    DerivedCategory.Q.obj (sec p S B J) ⟶ DerivedCategory.Q.obj
      (internalHomValue ((globalComplex p).obj K) ((globalComplex p).obj J.obj)) :=
  inv (DerivedCategory.Q.map (restriction p S f J)) ≫
    DerivedCategory.Q.map (sectionsHom p S K J.obj)

theorem restriction_comp {K K' K'' : Complex X} (f : K ⟶ K') (g : K' ⟶ K'')
    (J : InjectiveComplex X) :
    restriction p S (f ≫ g) J = restriction p S g J ≫ restriction p S f J := by
  unfold restriction totalMap
  rw [← Functor.map_comp, ← Functor.map_comp]
  apply congrArg (globalComplex p).map
  apply congrArg ((parentSignedModel S).total X).map
  exact Prod.ext rfl (Category.id_comp _).symm
theorem roof_natural {B B' K K' : Complex X} (f : B ⟶ K) (f' : B' ⟶ K')
    [QuasiIso f] [QuasiIso f'] (J : InjectiveComplex X) (u : B' ⟶ B) (v : K' ⟶ K)
    (h : DerivedCategory.Q.map (restriction p S (u ≫ f) J) =
      DerivedCategory.Q.map (restriction p S (f' ≫ v) J)) :
    DerivedCategory.Q.map (restriction p S u J) ≫ roof p S f' J =
      roof p S f J ≫ DerivedCategory.Q.map
        (internalHomMapValue ((globalComplex p).map v) ((globalComplex p).map (𝟙 J.obj))) := by
  rw [restriction_comp, restriction_comp, Functor.map_comp, Functor.map_comp] at h
  have he := sectionsHom_natural p S K J.obj v (𝟙 J.obj)
  unfold roof
  rw [← cancel_epi (DerivedCategory.Q.map (restriction p S f J)),
    ← Category.assoc, h, Category.assoc, IsIso.hom_inv_id_assoc, Category.assoc, IsIso.hom_inv_id_assoc]
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg DerivedCategory.Q.map he

theorem restriction_homotopy {K K' : Complex X} {f g : K ⟶ K'} (h : Homotopy f g)
    (J : InjectiveComplex X) :
    DerivedCategory.Q.map (restriction p S f J) = DerivedCategory.Q.map (restriction p S g J) := by
  obtain ⟨e⟩ := S.homotopy h (Homotopy.refl (𝟙 J.obj))
  exact DerivedCategory.Q_map_eq_of_homotopy _ ((global p).mapHomotopy e)

open SchemeFoundations.DerivedSheafHom.LocalizedModels
open private isKInjective_model Q_map_surjective_to_model from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomLocalizedModels

theorem lift_square {B B' : Complex X} (K K' : Specs.SchemeFoundations.DerivedSheafHom.InjectiveComplex X)
    (f : B ⟶ K.obj) (f' : B' ⟶ K'.obj) [QuasiIso f'] (u : B' ⟶ B) :
    ∃ v : K'.obj ⟶ K.obj, Nonempty (Homotopy (u ≫ f) (f' ≫ v)) := by
  let Q := DerivedCategory.Q (C := X.Modules)
  have : IsIso (Q.map f') := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr inferInstance
  obtain ⟨v,hv⟩ := Q_map_surjective_to_model K'.obj K (inv (Q.map f') ≫ Q.map (u ≫ f))
  have he : Q.map (u ≫ f) = Q.map (f' ≫ v) := by
    change Q.map v = _ at hv
    rw [Q.map_comp f' v, hv, IsIso.hom_inv_id_assoc]
  refine ⟨v, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  let q := HomotopyCategory.quotient X.Modules (.up ℤ)
  let e := DerivedCategory.quotientCompQhIso X.Modules
  let := isKInjective_model K
  apply (CochainComplex.IsKInjective.Qh_map_bijective (q.obj B') K.obj).injective
  apply (cancel_mono (e.hom.app K.obj)).mp
  exact (e.hom.naturality (u ≫ f)).trans
    ((congrArg (e.hom.app B' ≫ ·) he).trans (e.hom.naturality (f' ≫ v)).symm)

end
end GeoVolumeTwo.TwistTrace.DG
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.AmbientProjectiveTraceDuality
open Specs.DerivedFormalization.DerivedHomAdjunction
open Specs.DerivedFormalization.DerivedHomModels
open Specs.DerivedFormalization.Cochains (derivedValue qValue quotientValue)
open Specs.DerivedFormalization.CochainModels (internalHomMapValue)
open DerivedFormalization.DerivedHomModels
open private representative_over from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.DerivedHomModels
namespace GeoVolumeTwo.TwistTrace.DG
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

theorem compare_natural {R : Type u} [CommRing R] (L : Models.{u,u} R)
    {X X' Y Y' : derivedValue.{u} R} (P : Presentation X) (P' : Presentation X')
    (I : Presentation Y) (I' : Presentation Y')
    {x : X' ⟶ X} {y : Y ⟶ Y'} (a : P'.complex ⟶ P.complex)
    (b : I.complex ⟶ I'.complex) (ha : P'.Over P x a) (hb : I.Over I' y b) :
    (qValue R).map (internalHomMapValue a b) ≫ homComparison L P' I' =
      homComparison L P I ≫ (rHomValue L).map (Prod.mkHom x.op y) := by
  let q := quotientValue.{u} R
  have h := modelMap_natural L P.representative P'.representative I.representative
    I'.representative x y (q.map a) (q.map b)
    (representative_over P'.iso P.iso x a (by
      rw [← Category.assoc, ← ha, Category.assoc, Iso.hom_inv_id, Category.comp_id]))
    (representative_over I.iso I'.iso y b (by
      rw [← Category.assoc, ← hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]))
  unfold homComparison
  rw [Category.assoc, ← h]
  dsimp only [Presentation.representative, q]
  rw [L.hom.map_eq a b]
  simp

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
abbrev derivedSections := (global p).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι
abbrev inclInj (K : InjectiveComplex X) : CochainComplex.Plus X.Modules := ⟨K.obj,K.property.1⟩
abbrev inclBdd (B : BoundedComplex X) : CochainComplex.Plus X.Modules := ⟨B.obj,B.property.1⟩

def secUnit (K : CochainComplex.Plus X.Modules) :
    DerivedCategory.Q.obj ((globalComplex p).obj K.obj) ⟶
      (derivedSections p).obj (DerivedCategory.Plus.Q.obj K) :=
  (DerivedCategory.Plus.QCompιIso _).inv.app ((global p).mapCochainComplexPlus.obj K) ≫
    DerivedCategory.Plus.ι.map ((global p).rightDerivedFunctorPlusUnit.app K)

theorem secUnit_natural {K K' : CochainComplex.Plus X.Modules} (f : K ⟶ K') :
    DerivedCategory.Q.map ((globalComplex p).map f.hom) ≫ secUnit p K' =
      secUnit p K ≫ (derivedSections p).map (DerivedCategory.Plus.Q.map f) := by
  have h := (DerivedCategory.Plus.QCompιIso _).inv.naturality
    ((global p).mapCochainComplexPlus.map f)
  unfold secUnit
  change DerivedCategory.Q.map ((globalComplex p).map f.hom) ≫ _ = _ at h
  rw [← Category.assoc, h, Category.assoc, Category.assoc]
  dsimp only [derivedSections, Functor.comp_map]
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (_ ≫ DerivedCategory.Plus.ι.map ·)
    ((global p).rightDerivedFunctorPlusUnit.naturality f)

instance secUnit_iso (K : InjectiveComplex X) : IsIso (secUnit p (inclInj K)) := by
  have h : ∀ r : ℤ, Injective ((inclInj K).obj.X r) := K.property.2
  unfold secUnit
  rw [Functor.rightDerivedFunctorPlusUnit_app]
  infer_instance

open Specs.SchemeFoundations.DerivedSheafHomLocalizedModels (injectiveHomProperty)
open SchemeFoundations.DerivedSheafHom.LocalizedModels (injectiveQ_isLocalization)
open private Q_map_surjective_to_model from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomLocalizedModels

theorem inj_exists (Y : DerivedCategory.Plus X.Modules) :
    ∃ K : InjectiveComplex X, Nonempty ((injectiveQ X).obj K ≅ Y) := by
  have : (injectiveQ X).IsLocalization (injectiveHomProperty X) := injectiveQ_isLocalization X
  obtain ⟨K,e⟩ := (Localization.essSurj (injectiveQ X) (injectiveHomProperty X)).mem_essImage Y
  exact ⟨K,e⟩

theorem replace_exists (B : BoundedComplex X) :
    ∃ (K : InjectiveComplex X) (f : B.obj ⟶ K.obj), QuasiIso f := by
  obtain ⟨K,⟨e⟩⟩ := inj_exists (DerivedCategory.Plus.Q.obj (inclBdd B))
  obtain ⟨f,hf⟩ := Q_map_surjective_to_model B.obj K (DerivedCategory.Plus.ι.map e.inv)
  refine ⟨K,f,(DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp ?_⟩
  rw [hf]
  infer_instance

abbrev bPlus := boundedQ X ⋙ boundedToPlus X

def changeModel {B : BoundedComplex X} {K : InjectiveComplex X} (f : B.obj ⟶ K.obj)
    [QuasiIso f] : bPlus.obj B ≅ (injectiveQ X).obj K := by
  let g : inclBdd B ⟶ inclInj K := (CochainComplex.plus _).homMk f
  have : IsIso (DerivedCategory.Plus.Q.map g) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) g (inferInstanceAs (QuasiIso f))
  exact asIso (DerivedCategory.Plus.Q.map g)

def sourceModel {B : BoundedComplex X} {K : InjectiveComplex X} (f : B.obj ⟶ K.obj)
    [QuasiIso f] : Presentation ((derivedSections p).obj (bPlus.obj B)) :=
  ⟨(globalComplex p).obj K.obj, asIso (secUnit p (inclInj K)) ≪≫
    (derivedSections p).mapIso (changeModel f).symm⟩

theorem source_over {B B' : BoundedComplex X} {K K' : InjectiveComplex X}
    (f : B.obj ⟶ K.obj) (f' : B'.obj ⟶ K'.obj) [QuasiIso f] [QuasiIso f']
    (u : B' ⟶ B) (v : K'.obj ⟶ K.obj) (h : Homotopy (u.hom ≫ f) (f' ≫ v)) :
    (sourceModel p f').Over (sourceModel p f) ((derivedSections p).map (bPlus.map u))
      ((globalComplex p).map v) := by
  let g : inclInj K' ⟶ inclInj K := (CochainComplex.plus _).homMk v
  have he : bPlus.map u ≫ (changeModel f).hom =
      (changeModel f').hom ≫ DerivedCategory.Plus.Q.map g := by
    apply DerivedCategory.Plus.ι.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    change DerivedCategory.Q.map u.hom ≫ DerivedCategory.Q.map f =
      DerivedCategory.Q.map f' ≫ DerivedCategory.Q.map v
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact DerivedCategory.Q_map_eq_of_homotopy _ h
  change DerivedCategory.Q.map ((globalComplex p).map g.hom) ≫
    secUnit p (inclInj K) ≫ (derivedSections p).map (changeModel f).inv =
      (secUnit p (inclInj K') ≫ (derivedSections p).map (changeModel f').inv) ≫ _
  rw [← Category.assoc, secUnit_natural, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  rw [← cancel_epi (changeModel f').hom, ← Category.assoc, ← he, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

variable {H : Specs.SchemeFoundations.DerivedSheafHomCochains.InternalMaps.{u}}
  (S : Specs.SchemeFoundations.DerivedSheafHomCochains.SignedModel H)
  (L : Models.{u,u} A) (J : InjectiveComplex X) {Y : derivedValue.{u} A}
  (e : (derivedSections p).obj ((injectiveQ X).obj J) ≅ Y)

def targetModel : Presentation Y :=
  ⟨(globalComplex p).obj J.obj, asIso (secUnit p (inclInj J)) ≪≫ e⟩

abbrev scal (Y : derivedValue.{u} A) :=
  (boundedToPlus X ⋙ derivedSections p).op ⋙ CategoryTheory.Prod.sectL _ Y ⋙ rHomValue L

def toScalar {B : BoundedComplex X} {K : InjectiveComplex X} (f : B.obj ⟶ K.obj)
    [QuasiIso f] : DerivedCategory.Q.obj (sec p S B.obj J) ⟶
      (scal p L Y).obj (op ((boundedQ X).obj B)) :=
  roof p S f J ≫ homComparison L (sourceModel p f) (targetModel p J e)

theorem toScalar_natural {B B' : BoundedComplex X} {K K' : InjectiveComplex X}
    (f : B.obj ⟶ K.obj) (f' : B'.obj ⟶ K'.obj) [QuasiIso f] [QuasiIso f']
    (u : B' ⟶ B) :
    DerivedCategory.Q.map (restriction p S u.hom J) ≫ toScalar p S L J e f' =
      toScalar p S L J e f ≫ (scal p L Y).map ((boundedQ X).map u).op := by
  obtain ⟨v,⟨h⟩⟩ := lift_square K K' f f' u.hom
  have hv := source_over p f f' u v h
  have hi : (targetModel p J e).Over (targetModel p J e) (𝟙 Y)
      ((globalComplex p).map (𝟙 J.obj)) := by
    unfold Presentation.Over
    rw [(globalComplex p).map_id]
    change (qValue A).map (𝟙 (targetModel p J e).complex) ≫ _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  unfold toScalar
  rw [← Category.assoc, roof_natural p S f f' J u.hom v (restriction_homotopy p S h J),
    Category.assoc, Category.assoc]
  exact congrArg (roof p S f J ≫ ·) (compare_natural L _ _ _ _ _ _ hv hi)

open SchemeFoundations.DerivedSchemeSections
open AdvancedHomologicalAlgebra.AcyclicTermComparison
open SchemeFoundations.DerivedSheafHom.Comparison
open private modelTermFlasque sectionRightComparison from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomComparison
open SchemeFoundations.DerivedSheafHom
open private parentSignedModel from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHom
open Specs.AdvancedHomologicalAlgebra.AcyclicTermComparison (plusStalkValue)
theorem totalAcyclic (B : BoundedComplex X) (i : ℤ) :
    rightAcyclic (global p) ((totalObj (parentSignedModel S) B.obj J.obj).X i) := by
  let F := (totalObj (parentSignedModel S) B.obj J.obj).X i
  have h := sectionRightComparison ⊤ F (modelTermFlasque flasqueHom S B.obj J i)
  apply (rightVanishing X.Modules (ModuleCat.{u} A) (global p) F).mpr
  intro r
  have hz := (rightVanishing X.Modules _ (sections ⊤) F).mp h r
  let j : ℤ := ((r + 1 : ℕ) : ℤ)
  let K := DerivedCategory.Plus.Qh.obj (plusStalkValue F)
  exact (Functor.map_isZero (baseScalars p ⊤) hz).of_iso
    ((baseHypercohomologyIso p ⊤ j).app K)

abbrev totalPlus (B : BoundedComplex X) := (modelPlus (parentSignedModel S) X).obj (op B,J)

instance totalUnitIso (B : BoundedComplex X) : IsIso (secUnit p (totalPlus S J B)) := by
  let K := totalPlus S J B
  have h := rightComparison X.Modules (ModuleCat.{u} A) (global p)
    ((HomotopyCategory.Plus.quotient X.Modules).obj K) (totalAcyclic p S J B)
  let : IsIso ((global p).rightDerivedFunctorPlusUnith.app
    ((HomotopyCategory.Plus.quotient X.Modules).obj K)) := h
  change IsIso (secUnit p K)
  unfold secUnit
  rw [Functor.rightDerivedFunctorPlusUnit_app]
  infer_instance

variable (D : DerivedModel _ (parentSignedModel S)) {Z : DerivedCategory.Plus X.Modules}
  (w : (injectiveQ X).obj J ≅ Z)

abbrev geom (Z : DerivedCategory.Plus X.Modules) :=
  CategoryTheory.Prod.sectL _ Z ⋙ D.rHom X ⋙ derivedSections p

def geomIso (B : BoundedComplex X) :
    DerivedCategory.Q.obj (sec p S B.obj J) ≅ (geom p S D Z).obj (op ((boundedQ X).obj B)) :=
  asIso (secUnit p (totalPlus S J B)) ≪≫
    (derivedSections p).mapIso ((D.model X).app (op B,J)).symm ≪≫
    (derivedSections p).mapIso ((D.rHom X).mapIso ((Iso.refl (op ((boundedQ X).obj B))).prod w))

theorem geomIso_natural {B B' : BoundedComplex X} (u : B' ⟶ B) :
    DerivedCategory.Q.map (restriction p S u.hom J) ≫ (geomIso p S J D w B').hom =
      (geomIso p S J D w B).hom ≫ (geom p S D Z).map ((boundedQ X).map u).op := by
  let g : (op B,J) ⟶ (op B',J) := (u.op, 𝟙 J)
  let a := (modelPlus (parentSignedModel S) X).map g
  let b := ((boundedQ X).map u).op
  have h := (D.model X).inv.naturality g
  change DerivedCategory.Plus.Q.map a ≫ (D.model X).inv.app (op B',J) =
    (D.model X).inv.app (op B,J) ≫ (D.rHom X).map (Prod.mkHom b ((injectiveQ X).map (𝟙 J))) at h
  rw [CategoryTheory.Functor.map_id] at h
  change DerivedCategory.Q.map ((globalComplex p).map a.hom) ≫
    secUnit p _ ≫ (derivedSections p).map ((D.model X).inv.app (op B', J)) ≫
      (derivedSections p).map ((D.rHom X).map (Prod.mkHom (𝟙 _) w.hom)) =
    (secUnit p _ ≫ (derivedSections p).map ((D.model X).inv.app (op B, J)) ≫
      (derivedSections p).map ((D.rHom X).map (Prod.mkHom (𝟙 _) w.hom))) ≫
        (derivedSections p).map ((D.rHom X).map (Prod.mkHom b (𝟙 Z)))
  rw [← Category.assoc, secUnit_natural, Category.assoc, Category.assoc, Category.assoc]
  simp only [← Functor.map_comp]
  rw [← Category.assoc, h, Category.assoc, ← Functor.map_comp]
  simp

theorem extend_on_image {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (Q : C ⥤ D) [Q.EssSurj] (F G : D ⥤ E)
    (m : ∀ B, F.obj (Q.obj B) ⟶ G.obj (Q.obj B))
    (hm : ∀ B B' (f : Q.obj B ⟶ Q.obj B'), F.map f ≫ m B' = m B ≫ G.map f) :
    ∃ T : F ⟶ G, ∀ B, T.app (Q.obj B) = m B := by
  let i := Q.objObjPreimageIso
  let t := fun B => F.map (i B).inv ≫ m (Q.objPreimage B) ≫ G.map (i B).hom
  have ht (B : C) (U : D) (f : Q.obj B ⟶ U) : F.map f ≫ t U = m B ≫ G.map f := by
    unfold t
    rw [← Functor.map_comp_assoc, ← Category.assoc, hm, Category.assoc, ← Functor.map_comp,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hn {U V : D} (f : U ⟶ V) : F.map f ≫ t V = t U ≫ G.map f := by
    apply (cancel_epi (F.map (i U).hom)).mp
    rw [← Functor.map_comp_assoc, ht, ← Category.assoc, ht, Category.assoc, Functor.map_comp]
  refine ⟨⟨t, fun _ _ f => hn f⟩,fun B => ?_⟩
  simpa only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] using
    ht B _ (𝟙 _)

open private boundedQ_essSurj from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomLocalizedModels
open private boundedQ_rightRoof from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomComparison

theorem descend_bounded {E : Type*} [Category* E]
    (F G : (DerivedCategory.Bounded X.Modules)ᵒᵖ ⥤ E)
    (m : ∀ B, F.obj (op ((boundedQ X).obj B)) ⟶ G.obj (op ((boundedQ X).obj B)))
    (hm : ∀ B B' (f : B' ⟶ B), F.map ((boundedQ X).map f).op ≫ m B' =
      m B ≫ G.map ((boundedQ X).map f).op) :
    ∃ T : F ⟶ G, ∀ B, T.app (op ((boundedQ X).obj B)) = m B := by
  have hq : (boundedQ X).EssSurj := boundedQ_essSurj X
  have : (boundedQ X).op.EssSurj := ⟨fun B => ⟨op ((boundedQ X).objPreimage B.unop), ⟨Iso.op ((boundedQ X).objObjPreimageIso B.unop).symm⟩⟩⟩
  refine Exists.imp (fun T h B => h (op B)) (extend_on_image (boundedQ X).op F G (fun B => m B.unop) ?_)
  intro B B' f
  obtain ⟨K,s,g,hs,hg⟩ := boundedQ_rightRoof f.unop
  have h : f ≫ ((boundedQ X).map s).op = ((boundedQ X).map g).op := congrArg Quiver.Hom.op hg
  have : IsIso ((boundedQ X).map s) := hs
  apply (cancel_mono (G.map ((boundedQ X).map s).op)).mp
  rw [Category.assoc, ← hm, ← Functor.map_comp_assoc, h, hm, Category.assoc,
    ← Functor.map_comp, h]

include e w in
theorem comparison_exists :
    ∃ T : geom p S D Z ⟶ scal p L Y,
      ∀ (B : BoundedComplex X) (K : InjectiveComplex X) (f : B.obj ⟶ K.obj) [QuasiIso f],
        (geomIso p S J D w B).hom ≫ T.app (op ((boundedQ X).obj B)) = toScalar p S L J e f := by
  choose K f hf using (replace_exists (X := X))
  let m := fun B => (geomIso p S J D w B).inv ≫ toScalar p S L J e (f B)
  have hm (B B' : BoundedComplex X) (u : B' ⟶ B) :
      (geom p S D Z).map ((boundedQ X).map u).op ≫ m B' =
        m B ≫ (scal p L Y).map ((boundedQ X).map u).op := by
    apply (cancel_epi (geomIso p S J D w B).hom).mp
    unfold m
    rw [← Category.assoc, ← geomIso_natural, Category.assoc, Iso.hom_inv_id_assoc,
      ← Category.assoc, Iso.hom_inv_id_assoc]
    exact toScalar_natural p S L J e _ _ u
  obtain ⟨T,hT⟩ := descend_bounded _ _ m hm
  refine ⟨T, fun B K' f' hf' => ?_⟩
  rw [hT]
  unfold m
  rw [Iso.hom_inv_id_assoc]
  have h := toScalar_natural p S L J e f' (f B) (𝟙 B)
  have hi : restriction p S (𝟙 B.obj) J = 𝟙 _ := by
    unfold restriction totalMap
    exact (congrArg (globalComplex p).map (((parentSignedModel S).total X).map_id
      (op B.obj, J.obj))).trans ((globalComplex p).map_id _)
  change DerivedCategory.Q.map (restriction p S (𝟙 B.obj) J) ≫ _ = _ at h
  rw [hi, CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id,
    op_id, CategoryTheory.Functor.map_id, Category.comp_id] at h
  exact h

end GeoVolumeTwo.TwistTrace.DG
end
noncomputable section
open CategoryTheory Opposite
open Specs.DerivedFormalization.DerivedHomAdjunction
open Specs.DerivedFormalization.DerivedHomModels (Models rHomValue)
open Specs.DerivedFormalization.Cochains
open Specs.DerivedFormalization.CochainModels (internalHomValue internalHomMapValue internalHomCohomologyValue)
open DerivedFormalization.DerivedHomAdjunction
open private existsProjectiveFlat overOfProjective from
  MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.DerivedHomAdjunction
open DerivedFormalization
open private internalHomCohomology_natural from
  MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.ModelQuasiIsoInvariance
namespace GeoVolumeTwo.TwistTrace.DG
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

theorem compare_class {R : Type u} [CommRing R] {L : Models.{u,u} R} (E : Cohomology L)
    {X Y : derivedValue.{u} R} (P : Presentation X) (I : Presentation Y)
    (n : ℤ) (z : (internalHomValue P.complex I.complex).homology n) :
    E.equiv X Y n (((cohomologyFactorsValue R n).inv.app _ ≫
      (derivedCohomologyValue R n).map (homComparison L P I)) z) =
      P.iso.inv ≫ (quotientCompQhIsoValue R).inv.app P.complex ≫
        (qhValue R).map (internalHomCohomologyValue P.complex I.complex n z) ≫
        (quotientCompQhIsoValue R).hom.app (I.complex⟦n⟧) ≫ (shiftedPresentation I n).hom := by
  obtain ⟨P',hP',_⟩ := existsProjectiveFlat X
  obtain ⟨a,ha⟩ := overOfProjective P' P hP' (𝟙 X)
  have hi : I.Over I (𝟙 Y) (𝟙 I.complex) := by
    unfold Presentation.Over
    rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  have hc := compare_natural L P P' I I a (𝟙 _) ha hi
  change _ = _ ≫ (rHomValue L).map (𝟙 (op X,Y)) at hc
  rw [CategoryTheory.Functor.map_id, Category.comp_id] at hc
  let m := internalHomMapValue a (𝟙 I.complex)
  let F := derivedCohomologyValue.{u} R n
  let e := cohomologyFactorsValue.{u} R n
  have hn := e.inv.naturality m
  change HomologicalComplex.homologyMap m n ≫ e.inv.app _ =
    e.inv.app _ ≫ F.map ((qValue R).map m) at hn
  have he : HomologicalComplex.homologyMap m n ≫ e.inv.app _ ≫ F.map (homComparison L P' I) =
      e.inv.app _ ≫ F.map (homComparison L P I) := by
    rw [← Category.assoc, hn, Category.assoc, ← F.map_comp, hc]
  rw [← he, ModuleCat.comp_apply]
  refine (E.on_models P' I hP' n (HomologicalComplex.homologyMap m n z)).trans ?_
  have hz := internalHomCohomology_natural a (𝟙 I.complex) n z
  change internalHomCohomologyValue _ _ n (HomologicalComplex.homologyMap m n z) =
    (quotientValue R).map a ≫ internalHomCohomologyValue _ _ n z ≫
      (quotientValue R).map ((shiftFunctor (compValue.{u} R) n).map (𝟙 I.complex)) at hz
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at hz
  have heq := (quotientCompQhIsoValue R).inv.naturality a
  change (qValue R).map a ≫ (quotientCompQhIsoValue R).inv.app _ =
    (quotientCompQhIsoValue R).inv.app _ ≫ (qhValue R).map ((quotientValue R).map a) at heq
  have hx : P'.iso.inv ≫ (qValue R).map a = P.iso.inv := by
    apply (cancel_mono P.iso.hom).mp
    unfold Presentation.Over at ha
    rw [Category.assoc, ha, Category.comp_id, Iso.inv_hom_id, Iso.inv_hom_id]
  rw [hz, (qhValue R).map_comp]
  simp only [Category.assoc]
  rw [← Category.assoc ((quotientCompQhIsoValue R).inv.app _), ← heq, Category.assoc, ← Category.assoc P'.iso.inv, hx]


open CochainComplex.HomComplex
theorem compare_cocycle {R : Type u} [CommRing R] {L : Models.{u,u} R} (E : Cohomology L)
    {X Y : derivedValue.{u} R} (P : Presentation X) (I : Presentation Y)
    (n : ℤ) (z : Cocycle P.complex I.complex n) :
    E.equiv X Y n (((cohomologyFactorsValue R n).inv.app _ ≫
      (derivedCohomologyValue R n).map (homComparison L P I))
      ((homologyLinearEquiv R P.complex I.complex n).symm (CohomologyClass.mk z))) =
      P.iso.inv ≫ (qValue R).map (Cocycle.equivHomShift.symm z) ≫
        (shiftedPresentation I n).hom := by
  rw [compare_class E]
  let f := Cocycle.equivHomShift.symm z
  have hz : internalHomCohomologyValue P.complex I.complex n
      ((homologyLinearEquiv R P.complex I.complex n).symm (CohomologyClass.mk z)) =
      (quotientValue R).map f := by
    unfold internalHomCohomologyValue
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  have hn := (quotientCompQhIsoValue R).hom.naturality f
  change (qhValue R).map ((quotientValue R).map f) ≫ (quotientCompQhIsoValue R).hom.app _ =
    (quotientCompQhIsoValue R).hom.app _ ≫ (qValue R).map f at hn
  rw [hz]
  change P.iso.inv ≫ (quotientCompQhIsoValue R).inv.app P.complex ≫ (qhValue R).map ((quotientValue R).map f) ≫ (quotientCompQhIsoValue R).hom.app _ ≫ (shiftedPresentation I n).hom = _
  rw [← Category.assoc ((qhValue R).map _), hn, Category.assoc, Iso.inv_hom_id_app_assoc]

end GeoVolumeTwo.TwistTrace.DG
end
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace GeoVolumeTwo.TwistTrace.DG
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
variable {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)

def sectionTransformation :
    ((global p).mapCochainComplexPlus ⋙ CochainComplex.Plus.ι _ ⋙ DerivedCategory.Q) ⟶
      DerivedCategory.Plus.Q ⋙ derivedSections p :=
  Functor.whiskerLeft _ (DerivedCategory.Plus.QCompιIso _).inv ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (global p).rightDerivedFunctorPlusUnit _ ≫
    (Functor.associator _ _ _).hom

instance : NatTrans.CommShift (sectionTransformation p) ℤ := by
  unfold sectionTransformation
  infer_instance

theorem secUnit_shift {K J : CochainComplex.Plus X.Modules} {r : ℤ}
    (f : ShiftedHom K J r) :
    ShiftedHom.map (ShiftedHom.map (ShiftedHom.map f (global p).mapCochainComplexPlus)
      (CochainComplex.Plus.ι _)) DerivedCategory.Q ≫ (shiftFunctor _ r).map (secUnit p J) =
      secUnit p K ≫ ShiftedHom.map (ShiftedHom.map f DerivedCategory.Plus.Q)
        (derivedSections p) := by
  have h := ShiftedHom.map_naturality f (sectionTransformation p)
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map, ShiftedHom.comp_map,
    ShiftedHom.comp_map] at h
  simpa only [sectionTransformation, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Category.id_comp, Category.comp_id, secUnit] using h

open CochainComplex.HomComplex
open Specs.SchemeFoundations.DerivedSheafHom

def shiftedCocycle {K J : CochainComplex.Plus X.Modules} {r : ℤ} (f : ShiftedHom K J r) :
    Cocycle K.obj J.obj r :=
  Cocycle.equivHomShift (ShiftedHom.map f (CochainComplex.Plus.ι _))

def globalCocycle {K J : CochainComplex.Plus X.Modules} {r : ℤ} (f : ShiftedHom K J r) :
    Cocycle ((globalComplex p).obj K.obj) ((globalComplex p).obj J.obj) r :=
  Cocycle.equivHomShift (ShiftedHom.map (ShiftedHom.map f (global p).mapCochainComplexPlus)
    (CochainComplex.Plus.ι _))

theorem globalCocycle_val {K J : CochainComplex.Plus X.Modules} {r : ℤ} (f : ShiftedHom K J r) :
    (globalCocycle p f).1 = (shiftedCocycle f).1.map (global p) := by
  have h := ShiftedHom.map_naturality f (global p).mapCochainComplexPlusCompι.hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map, ShiftedHom.comp_map] at h
  change _ ≫ (shiftFunctor _ r).map (𝟙 _) = (𝟙 _) ≫ _ at h
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h
  unfold globalCocycle
  rw [h]
  apply Cochain.ext
  intro i j h
  subst j
  rw [Cochain.map_v]
  simp [shiftedCocycle, Cocycle.equivHomShift_apply, Cochain.rightUnshift_v _ _ _ _ _ _ _ (add_zero i),
    ShiftedHom.map]

open Specs.DerivedFormalization.DerivedHomAdjunction
open Specs.DerivedFormalization.DerivedHomModels (Models)
open Specs.DerivedFormalization.Cochains

theorem globalCocycle_class {L : Models.{u,u} A} (E : Cohomology L)
    {B : BoundedComplex X} {K J : InjectiveComplex X} (a : B.obj ⟶ K.obj) [QuasiIso a]
    {Y : derivedValue.{u} A} (e : (derivedSections p).obj ((injectiveQ X).obj J) ≅ Y)
    {r : ℤ} (f : ShiftedHom (inclInj K) (inclInj J) r) :
    E.equiv _ _ r (((cohomologyFactorsValue A r).inv.app _ ≫
      (derivedCohomologyValue A r).map (homComparison L (sourceModel p a) (targetModel p J e)))
      ((homologyLinearEquiv A _ _ r).symm (CohomologyClass.mk (globalCocycle p f)))) =
      (derivedSections p).map (changeModel a).hom ≫
        ShiftedHom.map (ShiftedHom.map f DerivedCategory.Plus.Q) (derivedSections p) ≫
          (shiftFunctor _ r).map e.hom := by
  refine (compare_cocycle E (sourceModel p a) (targetModel p J e) r (globalCocycle p f)).trans ?_
  unfold globalCocycle
  erw [AddEquiv.symm_apply_apply]
  let m := ShiftedHom.map (ShiftedHom.map f (global p).mapCochainComplexPlus)
    (CochainComplex.Plus.ι _)
  let g := ShiftedHom.map m DerivedCategory.Q
  let h := ShiftedHom.map (ShiftedHom.map f DerivedCategory.Plus.Q) (derivedSections p)
  have hs : g ≫ (shiftFunctor _ r).map (secUnit p (inclInj J)) =
      secUnit p (inclInj K) ≫ h := secUnit_shift p f
  change ((derivedSections p).map (changeModel a).hom ≫ inv (secUnit p (inclInj K))) ≫
    DerivedCategory.Q.map m ≫ (DerivedCategory.Q.commShiftIso r).hom.app _ ≫
      (shiftFunctor _ r).map (secUnit p (inclInj J) ≫ e.hom) = _
  erw [← Category.assoc (DerivedCategory.Q.map m), (shiftFunctor _ r).map_comp (secUnit p (inclInj J)) e.hom, Category.assoc,
    ← Category.assoc g, hs, Category.assoc, IsIso.inv_hom_id_assoc]

end GeoVolumeTwo.TwistTrace.DG
end

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open Specs.SchemeFoundations.DerivedSheafHom
open SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open SchemeFoundations.DerivedSheafHom.LocalizedModels (injectiveQ_full)
open private Q_map_surjective_to_model from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomLocalizedModels
namespace GeoVolumeTwo.TwistTrace.DG
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} {A : CommRingCat.{u}}
variable {R : Type u} [CommRing R]
abbrev hFun (F : X.Modules ⥤ ModuleCat.{u} R) [F.Additive] (r : ℤ) :=
  F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor _ r

def hUnit (F : X.Modules ⥤ ModuleCat.{u} R) [F.Additive] (r : ℤ)
    (K : CochainComplex.Plus X.Modules) :
    ((F.mapHomologicalComplex (.up ℤ)).obj K.obj).homology r ⟶
    (hFun F r).obj (DerivedCategory.Plus.Q.obj K) :=
  (DerivedCategory.homologyFunctorFactors _ r).inv.app _ ≫
  (DerivedCategory.homologyFunctor _ r).map ((DerivedCategory.Plus.QCompιIso _).inv.app
    (F.mapCochainComplexPlus.obj K)) ≫
  (DerivedCategory.Plus.homologyFunctor _ r).map (F.rightDerivedFunctorPlusUnit.app K)

instance hUnit_iso (F : X.Modules ⥤ ModuleCat.{u} R) [F.Additive] (r : ℤ)
    (J : InjectiveComplex X) : IsIso (hUnit F r (inclInj J)) := by
  have h : ∀ i, Injective ((inclInj J).obj.X i) := J.property.2
  unfold hUnit
  rw [Functor.rightDerivedFunctorPlusUnit_app]
  infer_instance

theorem hUnit_nat (F : X.Modules ⥤ ModuleCat.{u} R) [F.Additive] (r : ℤ)
    {K J : CochainComplex.Plus X.Modules} (f : K ⟶ J) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℤ)).map f.hom) r ≫
      hUnit F r J = hUnit F r K ≫ (hFun F r).map (DerivedCategory.Plus.Q.map f) := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} R) r
  let G := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} R) r
  let g := F.mapCochainComplexPlus.map f
  let e := DerivedCategory.Plus.QCompιIso (ModuleCat.{u} R)
  have h := (DerivedCategory.homologyFunctorFactors _ r).inv.naturality g.hom
  change HomologicalComplex.homologyMap g.hom r ≫ _ = _ ≫ H.map (DerivedCategory.Q.map g.hom) at h
  have h' := e.inv.naturality g
  change DerivedCategory.Q.map g.hom ≫ _ = _ ≫ DerivedCategory.Plus.ι.map
    (DerivedCategory.Plus.Q.map g) at h'
  unfold hUnit
  erw [← Category.assoc, h, Category.assoc, ← Category.assoc (H.map (DerivedCategory.Q.map g.hom)), ← H.map_comp (DerivedCategory.Q.map g.hom), h', H.map_comp]
  have h'' := congrArg G.map (F.rightDerivedFunctorPlusUnit.naturality f)
  dsimp only [Functor.comp_map] at h''
  rw [G.map_comp, G.map_comp] at h''
  simp only [Category.assoc]
  erw [h'']
  rfl

variable (p : X ⟶ Spec A) (U : X.Opens) (r : ℤ)
abbrev withBase := sections U ⋙ baseScalars p U
abbrev overBase := hypercohomology U r ⋙ baseScalars p U
def restrictH (K : CochainComplex.Plus X.Modules) :
    (((withBase p U).mapHomologicalComplex (.up ℤ)).obj K.obj).homology r ≅
      (baseScalars p U).obj (((moduleSections U).obj K.obj).homology r) :=
  (((moduleSections U).obj K.obj).sc r).mapHomologyIso (baseScalars p U)

def hOther (K : CochainComplex.Plus X.Modules) :
    (((withBase p U).mapHomologicalComplex (.up ℤ)).obj K.obj).homology r ⟶
      (overBase p U r).obj (DerivedCategory.Plus.Q.obj K) :=
  (restrictH p U r K).hom ≫ (baseScalars p U).map (hUnit (sections U) r K)

instance hOther_iso (J : InjectiveComplex X) : IsIso (hOther p U r (inclInj J)) := by
  unfold hOther
  infer_instance

theorem hOther_nat {K J : CochainComplex.Plus X.Modules} (f : K ⟶ J) :
    HomologicalComplex.homologyMap (((withBase p U).mapHomologicalComplex (.up ℤ)).map f.hom) r ≫
      hOther p U r J = hOther p U r K ≫ (overBase p U r).map (DerivedCategory.Plus.Q.map f) := by
  let g := (moduleSections U).map f.hom
  have h := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ (.up ℤ) r).map g) (baseScalars p U)
  change HomologicalComplex.homologyMap (((withBase p U).mapHomologicalComplex (.up ℤ)).map f.hom) r ≫
    (restrictH p U r J).hom = (restrictH p U r K).hom ≫
      (baseScalars p U).map (HomologicalComplex.homologyMap g r) at h
  unfold hOther
  rw [← Category.assoc, h, Category.assoc, Category.assoc, Functor.comp_map,
    ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (_ ≫ (baseScalars p U).map ·) (hUnit_nat (sections U) r f)

def injIso (J : InjectiveComplex X) :
    (baseHypercohomology p U r).obj ((injectiveQ X).obj J) ≅
      (overBase p U r).obj ((injectiveQ X).obj J) :=
  (asIso (hUnit (withBase p U) r (inclInj J))).symm ≪≫ asIso (hOther p U r (inclInj J))

theorem injIso_nat (K J : InjectiveComplex X) (f : (injectiveQ X).obj K ⟶ (injectiveQ X).obj J) :
    (baseHypercohomology p U r).map f ≫ (injIso p U r J).hom =
      (injIso p U r K).hom ≫ (overBase p U r).map f := by
  have : (injectiveQ X).Full := injectiveQ_full X
  obtain ⟨g,rfl⟩ := (injectiveQ X).map_surjective f
  let v : inclInj K ⟶ inclInj J := (CochainComplex.plus _).homMk g.hom
  change (hFun (withBase p U) r).map (DerivedCategory.Plus.Q.map v) ≫
    inv (hUnit (withBase p U) r (inclInj J)) ≫ hOther p U r (inclInj J) =
    (inv (hUnit (withBase p U) r (inclInj K)) ≫ hOther p U r (inclInj K)) ≫
      (overBase p U r).map (DerivedCategory.Plus.Q.map v)
  rw [← cancel_epi (hUnit (withBase p U) r (inclInj K)), ← Category.assoc, ← hUnit_nat,
    Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, IsIso.hom_inv_id_assoc, hOther_nat]

theorem normalized_exists :
    ∃ e : baseHypercohomology p U r ≅ overBase p U r, ∀ K : CochainComplex.Plus X.Modules,
      hUnit (withBase p U) r K ≫ e.hom.app (DerivedCategory.Plus.Q.obj K) = hOther p U r K := by
  have : (injectiveQ X).EssSurj := ⟨fun Y => inj_exists Y⟩
  obtain ⟨t,ht⟩ := extend_on_image (injectiveQ X) (baseHypercohomology p U r) (overBase p U r)
    (fun J => (injIso p U r J).hom) (injIso_nat p U r)
  have hi (Y) : IsIso (t.app Y) := by
    obtain ⟨J,⟨e⟩⟩ := inj_exists Y
    have h : t.app Y = (baseHypercohomology p U r).map e.inv ≫ (injIso p U r J).hom ≫ (overBase p U r).map e.hom := by
      rw [← ht, ← t.naturality, ← Functor.map_comp_assoc, e.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [h]
    infer_instance
  have : IsIso t := NatIso.isIso_of_isIso_app _
  refine ⟨asIso t,fun K => ?_⟩
  obtain ⟨J,⟨e⟩⟩ := inj_exists (DerivedCategory.Plus.Q.obj K)
  obtain ⟨g,hg⟩ := Q_map_surjective_to_model K.obj J (DerivedCategory.Plus.ι.map e.inv)
  let f : K ⟶ inclInj J := (CochainComplex.plus _).homMk g
  have hq : QuasiIso g := (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mp (by rw [hg]; infer_instance)
  have : IsIso (DerivedCategory.Plus.Q.map f) :=
    Localization.inverts _ (CochainComplex.Plus.quasiIso _) f hq
  have he : hUnit (withBase p U) r (inclInj J) ≫ t.app (DerivedCategory.Plus.Q.obj (inclInj J)) =
      hOther p U r (inclInj J) := by
    erw [ht J]
    exact IsIso.hom_inv_id_assoc _ _
  apply (cancel_mono ((overBase p U r).map (DerivedCategory.Plus.Q.map f))).mp
  change (hUnit (withBase p U) r K ≫ t.app _) ≫ _ = _
  rw [Category.assoc, ← t.naturality, ← Category.assoc]
  erw [← hUnit_nat (withBase p U) r f, Category.assoc, he, hOther_nat]

def normalized {I : InternalMaps.{u}} {S : SignedModel I} {D : DerivedModel I S}
    (C : SectionsComparison D) : SectionsComparison D :=
  { C with baseIso := fun p U r => (normalized_exists p U r).choose }

open SchemeFoundations.DerivedSheafHom
open private parentSignedModel from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHom
variable {H : Specs.SchemeFoundations.DerivedSheafHomCochains.InternalMaps.{u}}
  (S : Specs.SchemeFoundations.DerivedSheafHomCochains.SignedModel H)
  (D : DerivedModel _ (parentSignedModel S)) (C : SectionsComparison D)
  (B : BoundedComplex X) (J : InjectiveComplex X)

theorem normalized_model :
    hUnit (withBase p ⊤) r (totalPlus S J B) ≫
      (baseHypercohomology p ⊤ r).map ((D.model X).inv.app (op B,J)) ≫
      ((normalized C).baseIso p ⊤ r).hom.app _ =
    (restrictH p ⊤ r (totalPlus S J B)).hom ≫ (baseScalars p ⊤).map (modelSectionMap D ⊤ B J r) := by
  let e := (normalized_exists p ⊤ r).choose
  rw [NatTrans.naturality, ← Category.assoc]
  erw [(normalized_exists p ⊤ r).choose_spec (totalPlus S J B)]
  unfold hOther
  rw [Category.assoc, Functor.comp_map, ← Functor.map_comp]
  unfold hUnit modelSectionMap
  simp only [Category.assoc]
  rfl

end GeoVolumeTwo.TwistTrace.DG
end

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open Specs.SchemeFoundations.DerivedSheafHom
open SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open SchemeFoundations.DerivedSheafHom
open private parentSignedModel from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHom
namespace GeoVolumeTwo.TwistTrace.DG
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
open CochainComplex.HomComplex
theorem map_pi {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (S : ShortComplex C) (F : C ⥤ D) [F.Additive] [F.PreservesLeftHomologyOf S] :
    (S.map F).homologyπ ≫ (S.mapHomologyIso F).hom =
      (S.mapCyclesIso F).hom ≫ F.map S.homologyπ := by
  let d := S.homologyData.left
  rw [d.mapHomologyIso_eq F, d.mapCyclesIso_eq F]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom_assoc]
  change _ ≫ F.map d.π ≫ F.map d.homologyIso.inv =
    _ ≫ F.map d.cyclesIso.inv ≫ F.map S.homologyπ
  rw [← Functor.map_comp, ← Functor.map_comp, d.π_comp_homologyIso_inv]

variable {X : Scheme.{u}} {A : CommRingCat.{u}} (p : X ⟶ Spec A)
  {H : Specs.SchemeFoundations.DerivedSheafHomCochains.InternalMaps.{u}}
  (S : Specs.SchemeFoundations.DerivedSheafHomCochains.SignedModel H)
  (K J : InjectiveComplex X) (r : ℤ)

abbrev scSec := (sec p S K.obj J).sc r

theorem cycle_lift (x : (scSec p S K J r).cycles) :
    ∃ f : ShiftedHom (inclInj K) (inclInj J) r, (shiftedCocycle f).1 =
      unrestrict S K.obj J.obj r ((scSec p S K J r).iCycles x) := by
  let y := (scSec p S K J r).iCycles x
  have hy : (sec p S K.obj J).d r (r+1) y = 0 := by
    change ((sec p S K.obj J).iCycles r ≫ (sec p S K.obj J).d r (r+1)) x = _
    rw [HomologicalComplex.iCycles_d]
    rfl
  let z := unrestrict S K.obj J.obj r y
  have hz : δ r (r+1) z = 0 := by
    apply (restrictCochain K.obj J.obj (r+1)).injective
    rw [map_zero]
    change (δ r (r+1) z).map (onOpen (⊤ : X.Opens)) = _
    unfold z
    rw [← δ_map, restrict_unrestrict]
    have h := ConcreteCategory.congr_hom ((S.sectionIso (⊤ : X.Opens) K.obj J.obj).hom.comm r (r+1)) y
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    change _ = (S.sectionIso ⊤ K.obj J.obj).hom.f (r+1) ((sec p S K.obj J).d r (r+1) y) at h
    rw [hy, map_zero] at h
    exact h
  let c := Cocycle.mk z (r+1) rfl hz
  let i := CochainComplex.Plus.ι X.Modules
  let g : (inclInj K) ⟶ (inclInj J)⟦r⟧ := i.preimage
    (Cocycle.equivHomShift.symm c ≫ (i.commShiftIso r).inv.app (inclInj J))
  refine ⟨g, ?_⟩
  have hg : ShiftedHom.map g i = Cocycle.equivHomShift.symm c := by
    unfold ShiftedHom.map g
    erw [Functor.map_preimage, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rfl
  unfold shiftedCocycle
  rw [hg, AddEquiv.apply_symm_apply]
  rfl

theorem scalar_cycle (x : (scSec p S K J r).cycles)
    (f : ShiftedHom (inclInj K) (inclInj J) r)
    (hf : (shiftedCocycle f).1 = unrestrict S K.obj J.obj r ((scSec p S K J r).iCycles x)) :
    HomologicalComplex.homologyMap (sectionsHom p S K.obj J.obj) r
      ((scSec p S K J r).homologyπ x) =
    (homologyLinearEquiv A _ _ r).symm (CohomologyClass.mk (globalCocycle p f)) := by
  let m := (HomologicalComplex.shortComplexFunctor _ (.up ℤ) r).map (sectionsHom p S K.obj J.obj)
  let d := linearLeftHomologyData A ((globalComplex p).obj K.obj) ((globalComplex p).obj J.obj) r
  let V := (CochainComplex.linearHomComplex A ((globalComplex p).obj K.obj)
    ((globalComplex p).obj J.obj)).sc r
  have he : m.τ₂ ((scSec p S K J r).iCycles x) = (globalCocycle p f).1 := by
    rw [globalCocycle_val, hf]
    rfl
  have hc : ShortComplex.cyclesMap m x = d.cyclesIso.inv (globalCocycle p f) := by
    apply (ModuleCat.mono_iff_injective V.iCycles).mp inferInstance
    change (ShortComplex.cyclesMap m ≫ V.iCycles) x =
      (d.cyclesIso.inv ≫ V.iCycles) (globalCocycle p f)
    erw [ShortComplex.cyclesMap_i, d.cyclesIso_inv_comp_iCycles]
    exact he
  change ((scSec p S K J r).homologyπ ≫ ShortComplex.homologyMap m) x =
    (d.π ≫ d.homologyIso.inv) (globalCocycle p f)
  erw [ShortComplex.homologyπ_naturality, d.π_comp_homologyIso_inv]
  exact congrArg (fun t => V.homologyπ t) hc

variable (B : BoundedComplex X)

theorem geometric_cycle (x : ((sec p S B.obj J).sc r).cycles)
    (z : Cocycle ((onOpenComplex (⊤ : X.Opens)).obj B.obj) ((onOpenComplex ⊤).obj J.obj) r)
    (hz : (S.sectionIso ⊤ B.obj J.obj).hom.f r (((sec p S B.obj J).sc r).iCycles x) = z.1) :
    (restrictH p ⊤ r (totalPlus S J B)).hom (((sec p S B.obj J).sc r).homologyπ x) =
    (modelAbelianHomology (parentSignedModel S) ⊤ B.obj J.obj r).inv
      ((homologyAddEquiv _ _ r).symm (CohomologyClass.mk z)) := by
  let T := ((moduleSections (⊤ : X.Opens)).obj
    (totalObj (parentSignedModel S) B.obj J.obj)).sc r
  let F := baseScalars p (⊤ : X.Opens)
  let G := forget₂ (ModuleCat.{u} Γ(X,⊤)) AddCommGrpCat.{u}
  let y := (T.mapCyclesIso F).hom x
  let v := (T.mapCyclesIso G).inv y
  let m := (HomologicalComplex.shortComplexFunctor _ (.up ℤ) r).map
    (S.sectionIso ⊤ B.obj J.obj).hom
  let L := (onOpenComplex (⊤ : X.Opens)).obj B.obj
  let N := (onOpenComplex (⊤ : X.Opens)).obj J.obj
  let d := leftHomologyData L N r
  let V := (CochainComplex.HomComplex L N).sc r
  have hv : (T.map G).iCycles v = (T.map F).iCycles x := by
    have h : (T.mapCyclesIso G).inv ≫ (T.map G).iCycles = G.map T.iCycles := by
      rw [← T.mapCyclesIso_hom_iCycles G, Iso.inv_hom_id_assoc]
    change ((T.mapCyclesIso G).inv ≫ (T.map G).iCycles) y = _
    rw [h]
    exact ConcreteCategory.congr_hom (T.mapCyclesIso_hom_iCycles F) x
  have hc : ShortComplex.cyclesMap m v = d.cyclesIso.inv z := by
    apply (AddCommGrpCat.mono_iff_injective V.iCycles).mp inferInstance
    change (ShortComplex.cyclesMap m ≫ V.iCycles) v = (d.cyclesIso.inv ≫ V.iCycles) z
    erw [ShortComplex.cyclesMap_i, d.cyclesIso_inv_comp_iCycles]
    exact (congrArg (fun a => m.τ₂ a) hv).trans hz
  have hp : ShortComplex.homologyMap m ((T.map G).homologyπ v) =
      (homologyAddEquiv L N r).symm (CohomologyClass.mk z) := by
    change ((T.map G).homologyπ ≫ ShortComplex.homologyMap m) v =
      (d.π ≫ d.homologyIso.inv) z
    erw [ShortComplex.homologyπ_naturality, d.π_comp_homologyIso_inv]
    exact congrArg (fun a => V.homologyπ a) hc
  have hG : (T.mapHomologyIso G).inv (T.homologyπ y) = (T.map G).homologyπ v := by
    apply (AddCommGrpCat.mono_iff_injective (T.mapHomologyIso G).hom).mp inferInstance
    change ((T.mapHomologyIso G).inv ≫ (T.mapHomologyIso G).hom) _ =
      ((T.map G).homologyπ ≫ (T.mapHomologyIso G).hom) v
    rw [Iso.inv_hom_id, map_pi]
    exact (congrArg (fun a => G.map T.homologyπ (a y)) (T.mapCyclesIso G).inv_hom_id.symm)
  apply (AddCommGrpCat.mono_iff_injective
    (modelAbelianHomology (parentSignedModel S) ⊤ B.obj J.obj r).hom).mp inferInstance
  rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
  change ShortComplex.homologyMap m ((T.mapHomologyIso G).inv
    (((T.map F).homologyπ ≫ (T.mapHomologyIso F).hom) x)) = _
  rw [map_pi]
  exact (congrArg (fun t => ShortComplex.homologyMap m t) hG).trans hp

def localCycle (a : B.obj ⟶ K.obj) (f : ShiftedHom (inclInj K) (inclInj J) r) :
    Cocycle ((onOpenComplex (⊤ : X.Opens)).obj B.obj) ((onOpenComplex ⊤).obj J.obj) r :=
  Cocycle.equivHomShift (ShiftedHom.map
    (show ShiftedHom B.obj J.obj r from a ≫ ShiftedHom.map f (CochainComplex.Plus.ι _))
    (onOpenComplex (⊤ : X.Opens)))

theorem localCycle_val (a : B.obj ⟶ K.obj) (f : ShiftedHom (inclInj K) (inclInj J) r) :
    (localCycle K J r B a f).1 =
      ((Cochain.ofHom a).comp (shiftedCocycle f).1 (zero_add r)).map (onOpen ⊤) := by
  have h : (Cocycle.equivHomShift (ShiftedHom.map (ShiftedHom.map f (CochainComplex.Plus.ι _))
      (onOpenComplex (⊤ : X.Opens)))).1 = (shiftedCocycle f).1.map (onOpen ⊤) := by
    apply Cochain.ext
    intro i j h
    subst j
    rw [Cochain.map_v]
    simp [shiftedCocycle, Cocycle.equivHomShift_apply,
      Cochain.rightUnshift_v _ _ _ _ _ _ _ (add_zero i), ShiftedHom.map, onOpenComplex]
  unfold localCycle
  rw [ShiftedHom.map, Functor.map_comp, Category.assoc, Cocycle.equivHomShift_comp,
    Cocycle.precomp_coe, Cochain.map_comp, Cochain.map_ofHom]
  erw [h]

theorem local_cycle_class (a : B.obj ⟶ K.obj)
    (x : (scSec p S K J r).cycles) (f : ShiftedHom (inclInj K) (inclInj J) r)
    (hf : (shiftedCocycle f).1 = unrestrict S K.obj J.obj r ((scSec p S K J r).iCycles x)) :
    (restrictH p ⊤ r (totalPlus S J B)).hom
      (HomologicalComplex.homologyMap (restriction p S a J) r ((scSec p S K J r).homologyπ x)) =
    (modelAbelianHomology (parentSignedModel S) ⊤ B.obj J.obj r).inv
      ((homologyAddEquiv _ _ r).symm (CohomologyClass.mk (localCycle K J r B a f))) := by
  let m := (HomologicalComplex.shortComplexFunctor _ (.up ℤ) r).map (restriction p S a J)
  have he : HomologicalComplex.homologyMap (restriction p S a J) r ((scSec p S K J r).homologyπ x) =
      ((sec p S B.obj J).sc r).homologyπ (ShortComplex.cyclesMap m x) :=
    ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality m) x
  rw [he]
  apply geometric_cycle
  erw [← ConcreteCategory.comp_apply (ShortComplex.cyclesMap m), ShortComplex.cyclesMap_i,
    ConcreteCategory.comp_apply, localCycle_val, hf, Cochain.map_comp, Cochain.map_ofHom,
    restrict_unrestrict]
  have h := ConcreteCategory.congr_hom
    (congrArg (fun h => HomologicalComplex.Hom.f h r) (S.section_naturality ⊤ a (𝟙 J.obj)))
    ((scSec p S K J r).iCycles x)
  rw [CategoryTheory.Functor.map_id] at h
  refine h.trans ?_
  exact Cochain.comp_id ((Cochain.ofHom ((onOpenComplex (⊤ : X.Opens)).map a)).comp
    ((S.sectionIso ⊤ K.obj J.obj).hom.f r ((scSec p S K J r).iCycles x)) (zero_add r))

end GeoVolumeTwo.TwistTrace.DG
end

noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open Specs.SchemeFoundations.DerivedSheafHom
open SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open SchemeFoundations.DerivedSheafHom
open private parentSignedModel from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHom
namespace GeoVolumeTwo.TwistTrace.DG
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
open CochainComplex.HomComplex
section
variable {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ] [HasShift D ℤ]
 (F : C ⥤ D) [F.CommShift ℤ] {U V W : C} {i : ℤ}
theorem map_pre (a : U ⟶ V) (g : ShiftedHom V W i) :
    ShiftedHom.map (show ShiftedHom U W i from a ≫ g) F = F.map a ≫ ShiftedHom.map g F := by
  rw [ShiftedHom.map, Functor.map_comp, Category.assoc, ShiftedHom.map]
theorem map_post (g : ShiftedHom U V i) (a : V ⟶ W) :
    ShiftedHom.map (show ShiftedHom U W i from g ≫ (shiftFunctor _ i).map a) F =
      ShiftedHom.map g F ≫ (shiftFunctor _ i).map (F.map a) := by
  rw [ShiftedHom.map, Functor.map_comp, Category.assoc, Functor.commShiftIso_hom_naturality,
    ShiftedHom.map, Category.assoc]
end
variable {X : Scheme.{u}} {A : CommRingCat.{u}} (p : X ⟶ Spec A)
  {H : Specs.SchemeFoundations.DerivedSheafHomCochains.InternalMaps.{u}}
  (S : Specs.SchemeFoundations.DerivedSheafHomCochains.SignedModel H)
  (D : DerivedModel _ (parentSignedModel S)) (C : SectionsComparison D)
  {B : BoundedComplex X} {K J : InjectiveComplex X} {r : ℤ}

theorem qShift (f : ShiftedHom (inclInj K) (inclInj J) r) :
    ShiftedHom.map (ShiftedHom.map f DerivedCategory.Plus.Q) DerivedCategory.Plus.ι =
    ShiftedHom.map (ShiftedHom.map f (CochainComplex.Plus.ι _)) DerivedCategory.Q := by
  have h := ShiftedHom.map_naturality f (DerivedCategory.Plus.QCompιIso _).hom
  rw [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp, ShiftedHom.comp_map, ShiftedHom.comp_map] at h
  change _ ≫ (shiftFunctor _ r).map (𝟙 _) = (𝟙 _) ≫ _ at h
  rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] at h
  exact h

def sheafClass (a : B.obj ⟶ K.obj) [QuasiIso a] (f : ShiftedHom (inclInj K) (inclInj J) r) :
    ShiftedHom (bPlus.obj B) ((injectiveQ X).obj J) r :=
  (changeModel a).hom ≫ ShiftedHom.map f DerivedCategory.Plus.Q

theorem localCycle_morphism (a : B.obj ⟶ K.obj) [QuasiIso a]
    (f : ShiftedHom (inclInj K) (inclInj J) r) :
    cocycleMorphism ⊤ B J r (localCycle K J r B a f) =
    ShiftedHom.map (ShiftedHom.map (sheafClass a f) DerivedCategory.Plus.ι)
      (onOpenDerived (⊤ : X.Opens)) := by
  let g : ShiftedHom B.obj J.obj r := a ≫ ShiftedHom.map f (CochainComplex.Plus.ι _)
  let U := (⊤ : X.Opens)
  have h := ShiftedHom.map_naturality_2 g (onOpen U).mapDerivedCategoryFactors
  rw [ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀, ShiftedHom.comp_map, ShiftedHom.comp_map] at h
  have hh : ShiftedHom.map (sheafClass a f) DerivedCategory.Plus.ι =
      ShiftedHom.map g DerivedCategory.Q := by
    unfold sheafClass g
    rw [map_pre, qShift, map_pre]
    rfl
  rw [hh, ← h]
  unfold cocycleMorphism localCycle
  erw [AddEquiv.symm_apply_apply]
  have hi : ((DerivedCategory.Plus.QCompιIso X.Modules).app (inclInj J)).inv = 𝟙 _ := rfl
  simp only [Iso.trans_inv, Functor.mapIso_inv, ShiftedHom.map, Category.assoc]
  erw [hi, (onOpenDerived (⊤ : X.Opens)).map_id, Category.comp_id]
  rfl

abbrev HH (A : CommRingCat.{u}) (r : ℤ) := DerivedCategory.homologyFunctor (ModuleCat.{u} A) r
abbrev factor (A : CommRingCat.{u}) (r : ℤ) := DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) r

variable {Z : DerivedCategory.Plus X.Modules} (w : (injectiveQ X).obj J ≅ Z)

def classIso (a : B.obj ⟶ K.obj) [QuasiIso a] (r : ℤ) :
    (sec p S K.obj J).homology r ≅
      (HH A r).obj ((geom p S D Z).obj (op ((boundedQ X).obj B))) :=
  ((factor A r).app _).symm ≪≫ (HH A r).mapIso
    (asIso (DerivedCategory.Q.map (restriction p S a J)) ≪≫ geomIso p S J D w B)

theorem geometric_action (a : B.obj ⟶ K.obj) [QuasiIso a]
    (x : (scSec p S K J r).cycles) (f : ShiftedHom (inclInj K) (inclInj J) r)
    (hf : (shiftedCocycle f).1 = unrestrict S K.obj J.obj r ((scSec p S K J r).iCycles x)) :
    baseComparison (normalized C) p ⊤ ((boundedQ X).obj B) Z r
      ((classIso p S D w a r).hom ((scSec p S K J r).homologyπ x)) =
    ShiftedHom.map (ShiftedHom.map (sheafClass a f) DerivedCategory.Plus.ι)
      (onOpenDerived (⊤ : X.Opens)) ≫
      (shiftFunctor _ r).map ((onOpenDerived ⊤).map (DerivedCategory.Plus.ι.map w.hom)) := by
  let R := restriction p S a J
  let U := (⊤ : X.Opens)
  let y := (scSec p S K J r).homologyπ x
  let m := (D.rHom X).map (Prod.mkHom (𝟙 (op ((boundedQ X).obj B))) w.hom)
  let b := ((normalized C).baseIso p U r).hom
  let n := (D.model X).inv.app (op B,J)
  let l := (restrictH p U r (totalPlus S J B)).hom
  let t := modelSectionMap D U B J r
  have he : (classIso p S D w a r).hom ≫ b.app _ =
      HomologicalComplex.homologyMap R r ≫ l ≫ (baseScalars p U).map t ≫
        (baseScalars p U).map ((hypercohomology U r).map m) := by
    have hn := (factor A r).inv.naturality R
    change HomologicalComplex.homologyMap R r ≫ _ = _ ≫ (HH A r).map (DerivedCategory.Q.map R) at hn
    change (factor A r).inv.app _ ≫ (HH A r).map (DerivedCategory.Q.map R ≫
      secUnit p (totalPlus S J B) ≫ (derivedSections p).map n ≫ (derivedSections p).map m) ≫ b.app _ = _
    rw [(HH A r).map_comp, Category.assoc ((HH A r).map (DerivedCategory.Q.map R)), ← Category.assoc, ← hn, Category.assoc]
    unfold secUnit
    rw [(HH A r).map_comp, (HH A r).map_comp, (HH A r).map_comp]
    simp only [Category.assoc]
    have hb := b.naturality m
    change (HH A r).map ((derivedSections p).map m) ≫ b.app _ =
      b.app _ ≫ (baseScalars p U).map ((hypercohomology U r).map m) at hb
    rw [hb]
    have h := normalized_model p r S D C B J
    unfold hUnit at h
    simp only [Category.assoc] at h
    have ht := congrArg (· ≫ (baseScalars p U).map ((hypercohomology U r).map m)) h
    simp only [Category.assoc] at ht
    exact congrArg (HomologicalComplex.homologyMap R r ≫ ·) ht
  have h₁ := ConcreteCategory.congr_hom he y
  simp only [ConcreteCategory.comp_apply] at h₁
  let z := l (HomologicalComplex.homologyMap R r y)
  refine (congrArg (C.comparison U ((boundedQ X).obj B) Z r) h₁).trans ?_
  refine (C.naturality U (𝟙 ((boundedQ X).obj B)) w.hom r (t z)).trans ?_
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have hz := local_cycle_class p S K J r B a x f hf
  unfold z t
  erw [hz, C.onCocycle, localCycle_morphism]

open Specs.DerivedFormalization.DerivedHomAdjunction
open Specs.DerivedFormalization.DerivedHomModels (Models)
open Specs.DerivedFormalization.Cochains (derivedValue)
variable {L : Models.{u,u} A} (E : Cohomology L) {Y : derivedValue.{u} A}

theorem scalar_action (e : (derivedSections p).obj ((injectiveQ X).obj J) ≅ Y)
    (T : geom p S D Z ⟶ scal p L Y) (a : B.obj ⟶ K.obj) [QuasiIso a]
    (hT : (geomIso p S J D w B).hom ≫ T.app (op ((boundedQ X).obj B)) = toScalar p S L J e a)
    (x : (scSec p S K J r).cycles) (f : ShiftedHom (inclInj K) (inclInj J) r)
    (hf : (shiftedCocycle f).1 = unrestrict S K.obj J.obj r ((scSec p S K J r).iCycles x)) :
    E.equiv _ _ r ((HH A r).map (T.app (op ((boundedQ X).obj B)))
      ((classIso p S D w a r).hom ((scSec p S K J r).homologyπ x))) =
    ShiftedHom.map (sheafClass a f) (derivedSections p) ≫ (shiftFunctor _ r).map e.hom := by
  let u := sectionsHom p S K.obj J.obj
  let m := homComparison L (sourceModel p a) (targetModel p J e)
  let R := DerivedCategory.Q.map (restriction p S a J)
  let y := (scSec p S K J r).homologyπ x
  have he : (classIso p S D w a r).hom ≫ (HH A r).map (T.app (op ((boundedQ X).obj B))) =
      HomologicalComplex.homologyMap u r ≫ (factor A r).inv.app _ ≫ (HH A r).map m := by
    have hn := (factor A r).inv.naturality u
    change HomologicalComplex.homologyMap u r ≫ _ = _ ≫ (HH A r).map (DerivedCategory.Q.map u) at hn
    change ((factor A r).inv.app _ ≫ (HH A r).map (R ≫ (geomIso p S J D w B).hom)) ≫ _ = _
    rw [Category.assoc, ← Functor.map_comp, Category.assoc, hT]
    change (factor A r).inv.app _ ≫ (HH A r).map (R ≫ (inv R ≫ DerivedCategory.Q.map u) ≫ m) = _
    rw [← Category.assoc R, IsIso.hom_inv_id_assoc, (HH A r).map_comp, ← Category.assoc, ← hn,
      Category.assoc]
  have h := ConcreteCategory.congr_hom he y
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  refine (congrArg (E.equiv _ _ r) h).trans ?_
  unfold y u
  rw [scalar_cycle p S K J r x f hf, sheafClass, map_pre, Category.assoc]
  exact globalCocycle_class p E a e f

def mappedClass (a : B.obj ⟶ K.obj) [QuasiIso a]
    (f : ShiftedHom (inclInj K) (inclInj J) r) : ShiftedHom (bPlus.obj B) Z r :=
  sheafClass a f ≫ (shiftFunctor _ r).map w.hom

theorem action (e : (derivedSections p).obj Z ≅ Y)
    (T : geom p S D Z ⟶ scal p L Y) (a : B.obj ⟶ K.obj) [QuasiIso a]
    (hT : (geomIso p S J D w B).hom ≫ T.app (op ((boundedQ X).obj B)) =
      toScalar p S L J ((derivedSections p).mapIso w ≪≫ e) a)
    (r : ℤ) (y : (HH A r).obj ((geom p S D Z).obj (op ((boundedQ X).obj B)))) :
    ∃ b : ShiftedHom (bPlus.obj B) Z r,
      ShiftedHom.map (ShiftedHom.map b DerivedCategory.Plus.ι) (onOpenDerived (⊤ : X.Opens)) =
        baseComparison (normalized C) p ⊤ ((boundedQ X).obj B) Z r y ∧
      E.equiv _ _ r ((HH A r).map (T.app (op ((boundedQ X).obj B))) y) =
        ShiftedHom.map b (derivedSections p) ≫ (shiftFunctor _ r).map e.hom := by
  obtain ⟨z,rfl⟩ := (classIso p S D w a r).toLinearEquiv.surjective y
  obtain ⟨x,rfl⟩ := (ModuleCat.epi_iff_surjective (scSec p S K J r).homologyπ).mp inferInstance z
  obtain ⟨f,hf⟩ := cycle_lift p S K J r x
  refine ⟨mappedClass w a f, ?_, ?_⟩
  · unfold mappedClass
    rw [map_post, map_post]
    exact (geometric_action p S D C w a x f hf).symm
  · refine (scalar_action p S D w E _ T a hT x f hf).trans ?_
    unfold mappedClass
    rw [map_post, Category.assoc, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp]

end GeoVolumeTwo.TwistTrace.DG
end

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.AmbientProjectiveTraceDuality
open Specs.GeoVolumeTwo.TwistTrace
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.DerivedFormalization.DerivedHomModels (Models)
open Specs.DerivedFormalization.DerivedHomAdjunction (Cohomology)
open SchemeFoundations.DerivedSheafHom
open private parentSignedModel parentInternalMaps parentDerivedModel parentSectionsComparison from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHom
open private boundedQ_essSurj from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomLocalizedModels
namespace GeoVolumeTwo.TwistTrace
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem bounded_ext {X : Scheme.{u}} {E : Type*} [Category* E]
    {F G : (DerivedCategory.Bounded X.Modules)ᵒᵖ ⥤ E} (α β : F ⟶ G)
    (h : ∀ B, α.app (op ((boundedQ X).obj B)) = β.app (op ((boundedQ X).obj B))) :
    α = β := by
  apply NatTrans.ext
  funext Y
  obtain ⟨B,⟨e⟩⟩ := (boundedQ_essSurj X).mem_essImage Y.unop
  let i : Y ≅ op ((boundedQ X).obj B) := Iso.op e
  apply (cancel_mono (G.map i.hom)).mp
  rw [← α.naturality, ← β.naturality, h]

variable {A : CommRingCat.{u}} {n : ℕ} (M : ProjectiveComparison A n) (d : ℕ)
  {H : Specs.SchemeFoundations.DerivedSheafHomCochains.InternalMaps.{u}}
  (S : Specs.SchemeFoundations.DerivedSheafHomCochains.SignedModel H)
  (D : DerivedModel _ (parentSignedModel S)) (C : SectionsComparison D)
  {L : Models.{u,u} A} (E : Cohomology L)
  (t : (RGamma M).obj (omega M) ⟶ scalarStalk A)

theorem traceLift [IsIso t] : HasTraceLift M d (DG.normalized C) E t := by
  let p := structuralMap M
  obtain ⟨J,⟨w⟩⟩ := DG.inj_exists (W M d)
  have : IsIso (shiftedTrace M d t) := by unfold shiftedTrace; infer_instance
  let e := asIso (shiftedTrace M d t)
  obtain ⟨T,hT⟩ := DG.comparison_exists p S L J ((DG.derivedSections p).mapIso w ≪≫ e) D w
  refine ⟨T,fun r => ?_⟩
  apply bounded_ext
  intro B
  obtain ⟨K,a,ha⟩ := DG.replace_exists B
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  let G := (boundedQ (P M.p)).obj B
  obtain ⟨b,hb,hy⟩ := DG.action p S D C w E e T a (hT B K a) r y
  have he : b = representative M d (DG.normalized C) G r y :=
    (onTop M d G r).injective (hb.trans (rep_spec M d (DG.normalized C) G r y).symm)
  apply (E.equiv ((RGamma M).obj ((boundedToPlus (P M.p)).obj G))
    ((scalarStalk A)⟦(d : ℤ)⟧) r).injective
  refine hy.trans ((Eq.trans ?_ (cohomologyMap_eq M d (DG.normalized C) E t G r y).symm))
  rw [he]
  unfold ShiftedHom.map
  rw [Category.assoc]
  rfl

theorem duality : Specs.GeoVolumeTwo.TwistTrace.duality.{u} := by
  apply duality_of_lift
  intro A _ d _ n M t _ _ _
  obtain ⟨⟨H, S, sh, cone, ev⟩⟩ := Cochains.construction.{u}
  obtain ⟨⟨D, O, T, _, V⟩⟩ := SchemeFoundations.DerivedSheafHom.Localization.construction S sh cone ev
  obtain ⟨⟨T', C⟩⟩ := Comparison.construction (H := H) D sh ⟨T⟩
  let L : Models.{u,u} A := DerivedFormalization.DerivedHomModels.models A
  obtain ⟨E⟩ := DerivedFormalization.DerivedHomAdjunction.cohomology L
  let D' := parentDerivedModel D O T' V
  let C' : SectionsComparison D' := parentSectionsComparison O V C
  exact ⟨parentInternalMaps H, parentSignedModel S, D', DG.normalized C', L, E,
    traceLift M d S D' C' E t⟩

end GeoVolumeTwo.TwistTrace
end
