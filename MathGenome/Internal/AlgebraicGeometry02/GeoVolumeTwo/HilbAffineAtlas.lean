import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.HilbAffineAtlas
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.HilbClosed
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.HilbAlgebra
import Mathlib.RingTheory.Extension.Presentation.Basic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GeoVolumeTwo.Hilb
open AlgebraicGeometry.Scheme.IdealSheafData GeoVolumeTwo.HilbAlgebra
universe u
noncomputable section
namespace GeoVolumeTwo.HilbAffineAtlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {k : Type u} [Field k] {r s d : ℕ}
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

lemma comap_global {T U : Scheme.{u}} [IsAffine T] [IsAffine U]
    (I : T.IdealSheafData) (g : U ⟶ T) :
    equivOfIsAffine (I.comap g) = (equivOfIsAffine I).map g.appTop.hom := by
  apply eq_of_forall_ge_iff
  intro K
  obtain ⟨J,rfl⟩ := (equivOfIsAffine (X := U)).surjective K
  refine Iff.trans (show equivOfIsAffine (I.comap g) ≤ equivOfIsAffine J ↔ I.comap g ≤ J from
    (equivOfIsAffine (X := U)).toOrderIso.le_iff_le (x := I.comap g) (y := J)) ?_
  rw [← le_map_iff_comap_le, Ideal.map_le_iff_le_comap]
  have e : equivOfIsAffine (J.map g) = (equivOfIsAffine J).comap g.appTop.hom := ideal_map_of_isAffineHom J g ⟨⊤,isAffineOpen_top T⟩
  change _ ↔ equivOfIsAffine I ≤ (equivOfIsAffine J).comap g.appTop.hom
  rw [← e]
  exact ((equivOfIsAffine (X := T)).toOrderIso.le_iff_le (x := I) (y := J.map g)).symm


open TensorProduct MvPolynomial in
lemma eval_presentation {A R D : CommRingCat.{u}} [Algebra k A] [Algebra k R]
    (j : A ⟶ D) (q : R ⟶ D)
    (sq : IsPushout (CommRingCat.ofHom (algebraMap k A))
      (CommRingCat.ofHom (algebraMap k R)) j q)
    (P : Algebra.Presentation k A (Fin r) (Fin s)) :
    letI := q.hom.toAlgebra
    let e := aeval (fun i => j.hom (P.val i)) (R := R)
    Function.Surjective e ∧ RingHom.ker e =
      Ideal.span (Set.range fun i => MvPolynomial.map (algebraMap k R) (P.relation i)) := by
  algebraize [j.hom, q.hom, j.hom.comp (algebraMap k A)]
  have : IsScalarTower k R D := .of_algebraMap_eq' <| congr($(sq.1.1).hom)
  have : Algebra.IsPushout k R A D := (CommRingCat.isPushout_iff_isPushout.mp sq).symm
  let E := Algebra.IsPushout.equiv k R A D
  let a := aeval (P.toGenerators.baseChange R).val (R := R)
  have he : aeval (fun i => j.hom (P.val i)) (R := R) = E.toAlgHom.comp a := by
    ext i
    rw [aeval_X, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    unfold a
    rw [aeval_X]
    change _ = E (1 ⊗ₜ[k] P.val i)
    rw [Algebra.IsPushout.equiv_tmul, map_one, one_mul]
    rfl
  dsimp only
  rw [he, P.span_range_relation_eq_ker_baseChange R]
  refine ⟨E.surjective.comp (P.toGenerators.baseChange R).aeval_val_surjective, ?_⟩
  ext x
  simp [RingHom.mem_ker, a]

def Rank (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] (d : ℕ) :=
  Module.FinitePresentation R M ∧ Module.Flat R M ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = d

lemma rank_equiv {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) (h : Rank R M d) : Rank R N d := by
  obtain ⟨hp,hf,hr⟩ := h
  exact ⟨.of_equiv e, .of_linearEquiv e.symm, by rw [← Module.rankAtStalk_eq_of_equiv e]; exact hr⟩

lemma rank_quot {R D B : CommRingCat.{u}} (q : R ⟶ D) (j : D ⟶ B)
    (hj : Function.Surjective j.hom)
    (a : letI := q.hom.toAlgebra; Poly R r →ₐ[R] D)
    (ha : Function.Surjective a) :
    ChartRank (q ≫ j) d ↔ Rank R (Poly R r ⧸ Ideal.comap a (RingHom.ker j.hom)) d := by
  letI := q.hom.toAlgebra
  letI := (q ≫ j).hom.toAlgebra
  let b : D →ₐ[R] B := { j.hom with commutes' := fun _ => rfl }
  let e := (Ideal.quotientKerAlgEquivOfSurjective (f := b.comp a) (hj.comp ha)).toLinearEquiv
  exact ⟨rank_equiv e.symm, rank_equiv e⟩

lemma rank_based {R : Type u} [CommRing R] {I : Ideal (Poly R r)} {w : Fin d → Exp r}
    (h : Based I w) : Rank R (Poly R r ⧸ I) d := by
  obtain ⟨b,_⟩ := h
  letI := Module.Free.of_basis b
  letI := Module.Finite.of_basis b
  refine ⟨Module.finitePresentation_of_projective _ _, inferInstance, fun p => ?_⟩
  let := p.nontrivial
  rw [Module.rankAtStalk_eq_finrank_of_free, Module.finrank_eq_card_basis b, Fintype.card_fin]
  rfl

abbrev scalars (T : SchemeOverRing k) : CommRingCat.of k ⟶ Γ(T.left, ⊤) :=
  (Scheme.ΓSpecIso _).inv ≫ T.hom.appTop

local instance alg (T : SchemeOverRing k) : Algebra k Γ(T.left, ⊤) :=
  (scalars T).hom.toAlgebra

variable (Y : SchemeOverRing k) [IsAffine Y.left]
  (P : Algebra.Presentation k Γ(Y.left, ⊤) (Fin r) (Fin s))

abbrev ev (T : SchemeOverRing k) :
    letI := (proj Y T).appTop.hom.toAlgebra
    Poly Γ(T.left, ⊤) r →ₐ[Γ(T.left, ⊤)] Γ(space Y T, ⊤) :=
  letI := (proj Y T).appTop.hom.toAlgebra
  MvPolynomial.aeval (fun i => (pullback.fst Y.hom T.hom).appTop.hom (P.val i))

lemma ev_spec (T : SchemeOverRing k) [IsAffine T.left] :
    Function.Surjective (ev Y P T) ∧ RingHom.ker (ev Y P T) =
    Ideal.span (Set.range fun i => MvPolynomial.map (scalars T).hom (P.relation i)) := by
  have sq : IsPushout (scalars Y) (scalars T) (pullback.fst Y.hom T.hom).appTop (proj Y T).appTop :=
    (isPushout_appTop_of_isPullback (.of_hasPullback Y.hom T.hom)).of_iso
      (Scheme.ΓSpecIso _) (.refl _) (.refl _) (.refl _) (by simp [scalars])
        (by simp [scalars]) (by simp) (by simp)
  exact eval_presentation _ _ sq P

variable {T S : SchemeOverRing k} [IsAffine T.left] [IsAffine S.left]

local instance projAlg (Y T : SchemeOverRing k) : Algebra Γ(T.left, ⊤) Γ(space Y T, ⊤) := (proj Y T).appTop.hom.toAlgebra

def polyIdeal (T : SchemeOverRing k) [IsAffine T.left] (I : (space Y T).IdealSheafData) :
    Ideal (Poly Γ(T.left, ⊤) r) :=
  Ideal.comap (ev Y P T).toRingHom (equivOfIsAffine I)

lemma poly_inj (T : SchemeOverRing k) [IsAffine T.left] :
    Function.Injective (polyIdeal Y P T) := by
  intro I J h
  apply equivOfIsAffine.injective
  have e := congrArg (Ideal.map (ev Y P T).toRingHom) h
  change equivOfIsAffine I = equivOfIsAffine J
  simpa only [polyIdeal, Ideal.map_comap_of_surjective _ (show Function.Surjective
    (ev Y P T).toRingHom from (ev_spec Y P T).1)] using e

lemma poly_sat (T : SchemeOverRing k) [IsAffine T.left] (I : (space Y T).IdealSheafData) :
    Satisfies P.relation (polyIdeal Y P T I) := by
  intro j
  have h : MvPolynomial.map (scalars T).hom (P.relation j) ∈ RingHom.ker (ev Y P T) := by
    rw [(ev_spec Y P T).2]
    exact Ideal.subset_span ⟨j,rfl⟩
  exact show ev Y P T (MvPolynomial.map (scalars T).hom (P.relation j)) ∈ equivOfIsAffine I by rw [RingHom.mem_ker.mp h]; exact zero_mem _

lemma poly_rank (T : SchemeOverRing k) [IsAffine T.left] (I : (space Y T).IdealSheafData) :
    Degree (I.subschemeι ≫ proj Y T) d ↔ Rank Γ(T.left, ⊤) (Poly Γ(T.left, ⊤) r ⧸ polyIdeal Y P T I) d := by
  have e : equivOfIsAffine I = RingHom.ker I.subschemeι.appTop.hom := by
    have h := I.ker_subschemeι
    rw [Scheme.ker_of_isAffine] at h
    exact (congrArg equivOfIsAffine h.symm).trans (equivOfIsAffine.apply_symm_apply _)
  rw [HilbFunctor.affineLocal, Scheme.Hom.comp_appTop, polyIdeal, e]
  exact rank_quot _ _ (IsClosedImmersion.isAffine_surjective_of_isAffine I.subschemeι).2
    (ev Y P T) (ev_spec Y P T).1

lemma poly_exists (T : SchemeOverRing k) [IsAffine T.left] (I : Ideal (Poly Γ(T.left, ⊤) r))
    (h : Satisfies P.relation I) {w : Fin d → Exp r} (b : Based I w) :
    ∃ J : Family Y d T, polyIdeal Y P T J.val = I := by
  let J := equivOfIsAffine.symm (I.map (ev Y P T).toRingHom)
  have e : polyIdeal Y P T J = I := by
    unfold polyIdeal J
    rw [OrderRingIso.apply_symm_apply, Ideal.comap_map_of_surjective (ev Y P T).toRingHom (ev_spec Y P T).1]
    apply sup_eq_left.mpr
    change RingHom.ker (ev Y P T) ≤ I
    rw [(ev_spec Y P T).2, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact h i
  exact ⟨⟨J, (poly_rank Y P T J).mpr (by rw [e]; exact rank_based b)⟩, e⟩

lemma ev_change (f : S ⟶ T) :
    (change Y f).appTop.hom.comp (ev Y P T).toRingHom =
    (ev Y P S).toRingHom.comp (MvPolynomial.map f.left.appTop.hom) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, MvPolynomial.map_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, ev, MvPolynomial.aeval_C]
    have e : change Y f ≫ proj Y T = proj Y S ≫ f.left := pullback.lift_snd _ _ _
    exact DFunLike.congr_fun (congrArg (fun g => g.appTop.hom) e) a
  · intro i
    simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, ev, MvPolynomial.aeval_X]
    have e : change Y f ≫ pullback.fst Y.hom T.hom = pullback.fst Y.hom S.hom :=
      pullback.lift_fst _ _ _
    exact DFunLike.congr_fun (congrArg (fun g => g.appTop.hom) e) (P.val i)

omit [IsAffine T.left] [IsAffine S.left] in
lemma scalars_comp (f : S ⟶ T) : scalars T ≫ f.left.appTop = scalars S := by
  rw [scalars, Category.assoc, ← Scheme.Hom.comp_appTop, Over.w]

lemma poly_change (f : S ⟶ T) (I : (space Y T).IdealSheafData) :
    polyIdeal Y P S (inverseIdeal Y f I) =
      (polyIdeal Y P T I).map (MvPolynomial.map f.left.appTop.hom) := by
  let J := (polyIdeal Y P T I).map (MvPolynomial.map f.left.appTop.hom)
  have h : RingHom.ker (ev Y P S) ≤ J := by
    rw [(ev_spec Y P S).2, Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    dsimp only
    rw [← scalars_comp f, CommRingCat.hom_comp, ← MvPolynomial.map_map]
    exact Ideal.mem_map_of_mem _ (poly_sat Y P T I i)
  have e : J.map (ev Y P S).toRingHom = equivOfIsAffine (inverseIdeal Y f I) := by
    unfold J polyIdeal
    rw [HilbClosed.inverseComap, comap_global, Ideal.map_map, ← ev_change,
      ← Ideal.map_map, Ideal.map_comap_of_surjective (ev Y P T).toRingHom (ev_spec Y P T).1]
  unfold polyIdeal
  rw [← e, Ideal.comap_map_of_surjective (ev Y P S).toRingHom (ev_spec Y P S).1]
  exact sup_eq_left.mpr h

section
variable (k) (A : Type u) [CommRing A] [Algebra k A]

def model : SchemeOverRing k := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k A)))

lemma model_ft (h : Algebra.FiniteType k A) :
    LocallyOfFiniteType (model k A).hom ∧ QuasiCompact (model k A).hom := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) ∧
    QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k A)))
  exact ⟨(HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr h), inferInstance⟩

instance model_affine : IsAffine (model k A).left := inferInstanceAs (IsAffine (Spec (.of A)))

variable {k A}

def coords (g : T ⟶ model k A) : A →ₐ[k] Γ(T.left, ⊤) where
  __ := ((Scheme.ΓSpecIso (.of A)).inv ≫ g.left.appTop).hom
  commutes' x := by
    have e := scalars_comp g
    change ((Scheme.ΓSpecIso _).inv ≫ (Spec.map (CommRingCat.ofHom
      (algebraMap k A))).appTop) ≫ g.left.appTop = _ at e
    rw [← Scheme.ΓSpecIso_inv_naturality, Category.assoc] at e
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom e) x

lemma coords_bij (T : SchemeOverRing k) :
    Function.Bijective (coords (T := T) (A := A)) := by
  constructor
  · intro g h e
    apply Over.OverMorphism.ext
    apply ext_to_Spec (R := A)
    exact CommRingCat.hom_ext (congrArg AlgHom.toRingHom e)
  · intro a
    let φ : CommRingCat.of A ⟶ Γ(T.left, ⊤) := CommRingCat.ofHom a.toRingHom
    let g := ΓSpec.adjunction.homEquiv T.left (Opposite.op (.of A)) φ.op
    have eg : (Scheme.ΓSpecIso (.of A)).inv ≫ g.appTop = φ :=
      ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ
    have e : g ≫ (model k A).hom = T.hom := by
      apply ext_to_Spec (R := k)
      change (Scheme.ΓSpecIso _).inv ≫ (g ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k A))).appTop = scalars T
      rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
        Category.assoc, eg]
      exact CommRingCat.hom_ext (RingHom.ext a.commutes)
    refine ⟨Over.homMk g e, ?_⟩
    exact AlgHom.ext fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eg) x

end

lemma specialize {A R : Type u} [CommRing A] [CommRing R] [Algebra k A] [Algebra k R]
    {J : Ideal (Poly A r)} {w : Fin d → Exp r} {f : Fin s → Poly k r}
    (h : Satisfies f J) (b : Based J w) (φ : A →ₐ[k] R) :
    Satisfies f (J.map (MvPolynomial.map φ.toRingHom)) ∧
    Based (J.map (MvPolynomial.map φ.toRingHom)) w := by
  constructor
  · intro i
    have e : algebraMap k R = φ.toRingHom.comp (algebraMap k A) :=
      (RingHom.ext φ.commutes).symm
    rw [e, ← MvPolynomial.map_map]
    exact Ideal.mem_map_of_mem _ (h i)
  · letI := φ.toRingHom.toAlgebra
    apply (basisAfter_iff J w R).mp
    obtain ⟨b,hb⟩ := b
    exact ⟨b.baseChange R, fun i => by rw [Module.Basis.baseChange_apply,hb]⟩

lemma universal_poly {A : Type u} [CommRing A] [Algebra k A]
    {J : Ideal (Poly A r)} {w : Fin d → Exp r}
    (h : Satisfies P.relation J) (b : Based J w) :
    ∃ F : Family Y d (model k A), ∀ (T : SchemeOverRing k) [IsAffine T.left]
      (g : T ⟶ model k A), polyIdeal Y P T (inverseIdeal Y g F.val) =
        J.map (MvPolynomial.map (coords g).toRingHom) := by
  obtain ⟨hs,hb⟩ := specialize h b (coords (𝟙 (model k A)))
  obtain ⟨F,hF⟩ := poly_exists Y P _ _ hs hb
  refine ⟨F, fun T _ g => ?_⟩
  rw [poly_change, hF, Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro p
  rw [RingHom.comp_apply, MvPolynomial.map_map]
  have e : g.left.appTop.hom.comp (coords (𝟙 (model k A))).toRingHom =
      (coords g).toRingHom := by
    change (((Scheme.ΓSpecIso _).inv ≫ Scheme.Hom.appTop (𝟙 (model k A).left)) ≫ g.left.appTop).hom = _
    simp only [Scheme.Hom.id_appTop]
    rfl
  rw [e]

lemma one_chart (w : Fin d → Exp r) :
    ∃ (H : SchemeOverRing k) (F : Family Y d H),
      (LocallyOfFiniteType H.hom ∧ QuasiCompact H.hom) ∧
      (∀ (T : SchemeOverRing k) [IsAffine T.left],
        Function.Injective (fun g : T ⟶ H => inverseIdeal Y g F.val)) ∧
      ∀ (T : SchemeOverRing k) [IsAffine T.left] (I : (space Y T).IdealSheafData),
        (∃ g : T ⟶ H, inverseIdeal Y g F.val = I) ↔ Based (polyIdeal Y P T I) w := by
  obtain ⟨A,ring,algA,x,J,ft,_,_,hs,hb,_,_,hu⟩ := chart k P.relation w
  obtain ⟨F,hF⟩ := universal_poly Y P hs hb
  refine ⟨model k A, F, model_ft k A ft, ?_, ?_⟩
  · intro T _ g g' e
    have h := (hu _ (J.map (MvPolynomial.map (coords g).toRingHom))).mp (specialize hs hb (coords g))
    apply (coords_bij T).1
    apply h.unique (y₁ := coords g) (y₂ := coords g') rfl
    change inverseIdeal Y g F.val = inverseIdeal Y g' F.val at e
    rw [← hF, ← hF, e]
  · intro T _ I
    constructor
    · rintro ⟨g,rfl⟩
      rw [hF]
      exact (specialize hs hb (coords g)).2
    · intro b
      obtain ⟨φ,e,_⟩ := (hu _ _).mp ⟨poly_sat Y P T I,b⟩
      obtain ⟨g,rfl⟩ := (coords_bij T).2 φ
      exact ⟨g, poly_inj Y P T (by rw [hF,e])⟩


lemma range_iff {U V : Scheme.{u}} [IsAffine U] [IsAffine V] (f : U ⟶ V)
    (W : (Spec Γ(V, ⊤)).Opens) :
    Set.range (PrimeSpectrum.comap f.appTop.hom) ⊆ (W : Set (Spec Γ(V, ⊤))) ↔
    Set.range f ⊆ V.isoSpec.hom ⁻¹ᵁ W := by
  have e (x : U) : PrimeSpectrum.comap f.appTop.hom (U.isoSpec.hom x) =
      V.isoSpec.hom (f x) :=
    congrArg (fun g : U ⟶ Spec Γ(V, ⊤) => g x) (Scheme.isoSpec_hom_naturality f)
  constructor
  · rintro h _ ⟨x,rfl⟩
    exact h ⟨_,e x⟩
  · rintro h _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := U.isoSpec.hom.surjective x
    rw [e]
    exact h ⟨y,rfl⟩

lemma basis_opens (hd : 0 < d) (T : SchemeOverRing k) [IsAffine T.left] (I : Family Y d T) :
    ∃ V : (Fin d → Exp r) → T.left.Opens,
      (∀ p : T.left, ∃ w, Short w ∧ p ∈ V w) ∧
      ∀ w (S : SchemeOverRing k) [IsAffine S.left] (f : S ⟶ T),
        Based (polyIdeal Y P S (inverseIdeal Y f I.val)) w ↔ Set.range f.left ⊆ V w := by
  obtain ⟨hp,hf,hr⟩ := (poly_rank Y P T I.val).mp I.property
  obtain ⟨U,ho,hc,hu⟩ := cover hd _ (polyIdeal Y P T I.val) inferInstance
    Module.Flat.projective_of_finitePresentation hr
  let W : _ → (Spec Γ(T.left, ⊤)).Opens := fun w => ⟨U w,ho w⟩
  refine ⟨fun w => T.left.isoSpec.hom ⁻¹ᵁ W w, fun p => hc (T.left.isoSpec.hom p), ?_⟩
  intro w S _ f
  letI := f.left.appTop.hom.toAlgebra
  rw [poly_change]
  exact (basisAfter_iff _ w Γ(S.left, ⊤)).symm.trans
    ((hu w Γ(S.left, ⊤)).trans (range_iff f.left (W w)))

include P in
lemma atlas_of_presentation (hd : 0 < d) : Specs.GeoVolumeTwo.HilbAffineAtlas.Atlas Y d := by
  classical
  let ι := ULift.{u} {w : Fin d → Exp r // Short w}
  letI : Finite {w : Fin d → Exp r // Short w} := (finite_short r d).to_subtype
  choose H F ft inj chartI using fun i : ι => one_chart Y P i.down.val
  refine ⟨ι, inferInstance, H, F, ft, inj, ?_, ?_⟩
  · intro i T _ I
    obtain ⟨V,_,hv⟩ := basis_opens Y P hd T I
    exact ⟨V i.down.val, fun S _ f => (chartI i S _).trans (hv _ S f)⟩
  · intro K _ p I
    have : IsAffine (Over.mk p).left := inferInstanceAs (IsAffine (Spec (.of K)))
    obtain ⟨V,hc,hv⟩ := basis_opens Y P hd (Over.mk p) I
    obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum K))
    obtain ⟨w,hw,hx⟩ := hc x
    let i : ι := ⟨⟨w,hw⟩⟩
    refine ⟨i, (chartI i (Over.mk p) I.val).mpr ?_⟩
    have b := (hv w _ (𝟙 (Over.mk p))).mpr (by
      intro y _
      have e : y = x := Subsingleton.elim (α := PrimeSpectrum K) _ _
      rw [e]
      exact hx)
    rw [(HilbFunctor.laws Y d).identity] at b
    exact b

theorem affineAtlas : Specs.GeoVolumeTwo.HilbAffineAtlas.AffineAtlas.{u} := by
  intro k _ Y _ hY d hd
  have hf : Y.hom.appTop.hom.FiniteType :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).mp hY
  have ht : Algebra.FiniteType k Γ(Y.left, ⊤) :=
    RingHom.finiteType_algebraMap.mp
      (hf.comp (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of k)).inv.hom
        (ConcreteCategory.bijective_of_isIso _).2))
  have hp := Algebra.FinitePresentation.of_finiteType.mp ht
  obtain ⟨r,s,⟨P⟩⟩ := Algebra.Presentation.exists_presentation_fin k Γ(Y.left, ⊤)
  exact atlas_of_presentation Y P hd

end GeoVolumeTwo.HilbAffineAtlas
