import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Albert.SmoothIdentityCriterion
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Local
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothEtaleLoci
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FibreTangentVectors
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalCurvesOverPerfectFields
import MathGenome.Internal.CommutativeAlgebraDeepening.CommutativeAlgebraNotes.OpenRegularLocus
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations SchemeFoundations.SmoothEtaleLoci
open private regularStalks_of_smooth from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
open private regularStalk_of_etale from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NormalCurvesOverPerfectFields
universe u
namespace GeoVolumeTwo.Local
set_option backward.isDefEq.respectTransparency.types false

theorem differentialComparison_conditional : Specs.GeoVolumeTwo.Local.differentialComparison.{u} :=
  ⟨FibreTangentVectors.tangent_dual, FibreTangentVectors.rational_tangent_dual⟩

theorem smoothCharts_conditional : Specs.GeoVolumeTwo.Local.smoothCharts.{u} := by
  intro X S f
  constructor
  · intro hf
    refine ⟨inferInstance, fun x => ?_⟩
    have h := (smooth_iff_unitJacobianCharts f).mp hf x
    exact ⟨(memSmoothLocusIffJacobianChart f x).mpr h, h⟩
  · exact fun h => (smooth_iff_unitJacobianCharts f).mpr fun x => (h.2 x).2

theorem etaleCharts_conditional : Specs.GeoVolumeTwo.Local.etaleCharts.{u} := by
  intro X S f
  constructor
  · intro hf
    refine ⟨inferInstance, fun x => (memEtaleLocusIffSquareJacobianChart f x).mp ?_⟩
    exact (memEtaleLocus f x).mpr ⟨⊤, trivial, inferInstance⟩
  · intro h
    have ht : etaleLocus f = ⊤ := top_unique fun x _ =>
      (memEtaleLocusIffSquareJacobianChart f x).mpr (h.2 x)
    have he := etaleOnEtaleLocus f
    rw [ht, ← Scheme.topIso_hom] at he
    have hh : Etale (X.topIso.inv ≫ X.topIso.hom ≫ f) := inferInstance
    rw [Iso.inv_hom_id_assoc] at hh
    exact hh

theorem etaleCoordinates_conditional : Specs.GeoVolumeTwo.Local.etaleCoordinates.{u} := by
  intro X S f
  constructor
  · intro hf x
    obtain ⟨V,hV,U,hU,hx,e,h⟩ := Smooth.exists_isStandardSmooth f x
    exact ⟨V,hV,U,hU,hx,e,h.exists_etale_mvPolynomial⟩
  · intro h
    refine (IsZariskiLocalAtSource.iff_exists_resLE (P := @Smooth)).mpr fun x => ?_
    obtain ⟨V,hV,U,hU,hx,e,n,g,hg,het⟩ := h x
    refine ⟨V,U,hx,e,?_⟩
    let : IsAffine V.toScheme := hV
    let : IsAffine U.toScheme := hU
    rw [HasRingHomProperty.iff_of_isAffine (P := @Smooth)]
    apply (RingHom.Smooth.respectsIso.arrow_mk_iso_iff (arrowResLEAppIso f V U e)).mpr
    rw [← hg]
    have hs : g.Smooth := by
      let := g.toAlgebra
      let : Algebra.Etale _ _ := het
      exact inferInstanceAs (Algebra.Smooth _ _)
    exact RingHom.Smooth.comp (RingHom.smooth_algebraMap.mpr (inferInstanceAs
      (Algebra.Smooth Γ(S,V) (MvPolynomial (Fin n) Γ(S,V))))) hs

theorem regular_conditional : Specs.GeoVolumeTwo.Local.regular.{u} := by
  intro k _ _ X hft
  constructor
  · intro h
    exact regularStalks_of_smooth X.hom
  · intro h
    apply (smooth_iff_geometricallyRegularOverField X.hom).mpr
    intro L _ _ _ x
    let : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
    let : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable k L
    let : Algebra.FinitePresentation k L := Algebra.FinitePresentation.of_finiteType.mp inferInstance
    let : Algebra.Etale k L := ⟨inferInstance, inferInstance⟩
    let g := Spec.map (CommRingCat.ofHom (algebraMap k L))
    let : Etale g :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr inferInstance)
    exact regularStalk_of_etale (pullback.fst X.hom g) x (h _)

private theorem regularChart {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (A : CommRingCat.{u})
    (j : Spec A ⟶ X) [IsOpenImmersion j] (p : Spec A)
    (h : IsRegularLocalRing (X.presheaf.stalk (j p))) :
    ∃ W : X.Opens, j p ∈ W ∧ ∀ x : W.toScheme, IsRegularLocalRing (W.toScheme.presheaf.stalk x) := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (j ≫ f)
  let := φ.hom.toAlgebra
  have hft : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
  let : Algebra.FiniteType k A :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hft
  let V : (Spec A).Opens :=
    ⟨_, CommutativeAlgebraNotes.Excellence.isOpen_regularLocus_field k A⟩
  have hp : p ∈ V := by
    let : IsRegularLocalRing ((Spec A).presheaf.stalk p) :=
      IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap p)).commRingCatIsoToRingEquiv
    exact IsRegularLocalRing.of_ringEquiv (Spec.stalkIso A p).commRingCatIsoToRingEquiv
  let W := j ''ᵁ V
  refine ⟨W, ⟨p,hp,rfl⟩, fun x => ?_⟩
  obtain ⟨q,hq,he⟩ := x.2
  let : IsRegularLocalRing (Localization.AtPrime q.asIdeal) := hq
  let : IsRegularLocalRing ((Spec A).presheaf.stalk q) :=
    IsRegularLocalRing.of_ringEquiv (Spec.stalkIso A q).commRingCatIsoToRingEquiv.symm
  have hx : IsRegularLocalRing (X.presheaf.stalk (W.ι x)) := by
    change IsRegularLocalRing (X.presheaf.stalk x.val)
    rw [← he]
    exact IsRegularLocalRing.of_ringEquiv (asIso (j.stalkMap q)).commRingCatIsoToRingEquiv.symm
  exact IsRegularLocalRing.of_ringEquiv (asIso (W.ι.stalkMap x)).commRingCatIsoToRingEquiv

theorem regularAt_conditional : Specs.GeoVolumeTwo.Local.regularAt.{u} := by
  intro k _ _ X _ x
  refine Iff.trans ?_ (memSmoothLocus X.hom x).symm
  constructor
  · intro hx
    obtain ⟨i,y,rfl⟩ := X.left.affineCover.exists_eq x
    let e := (X.left.affineCover.X i).isoSpec
    let j := e.inv ≫ X.left.affineCover.f i
    have he : j (e.hom y) = X.left.affineCover.f i y := by
      simp [j, ← Scheme.Hom.comp_apply]
    obtain ⟨W,hW,h⟩ := regularChart X.hom _ j (e.hom y) (by rwa [he])
    exact ⟨W, he ▸ hW, (@regular_conditional k _ _ (Over.mk (W.ι ≫ X.hom)) (inferInstanceAs (LocallyOfFiniteType (W.ι ≫ X.hom)))).mpr h⟩
  · rintro ⟨W,hx,h⟩
    let y : W.toScheme := ⟨x,hx⟩
    let := regularStalks_of_smooth (W.ι ≫ X.hom) y
    exact IsRegularLocalRing.of_ringEquiv (asIso (W.ι.stalkMap y)).commRingCatIsoToRingEquiv.symm

private lemma nilpotentKernelIso :
    RingHom.RespectsIso (fun {_ _} [_] [_] f => IsNilpotent (RingHom.ker f)) := by
  constructor
  · intro R S T _ _ _ f e hf
    simpa only [RingHom.ker_equiv_comp] using hf
  · rintro R S T _ _ _ f e ⟨n,hn⟩
    refine ⟨n, ?_⟩
    have he : RingHom.ker (f.comp e.toRingHom) = (RingHom.ker f).map e.symm.toRingHom := by
      rw [← RingHom.comap_ker]
      exact (Ideal.map_comap_of_equiv e.symm).symm
    rw [he, ← Ideal.map_pow, hn]
    exact Ideal.map_bot

private lemma affineLift {X S Z T : Scheme.{u}} [IsAffine X] [IsAffine S] [IsAffine Z]
    [IsAffine T] (f : X ⟶ S) (i : Z ⟶ T) [IsClosedImmersion i] (a : Z ⟶ X) (b : T ⟶ S)
    (hf : f.appTop.hom.FormallySmooth) (hi : IsNilpotent (RingHom.ker i.appTop.hom))
    (h : a ≫ f = i ≫ b) : ∃ l : T ⟶ X, i ≫ l = a ∧ l ≫ f = b := by
  have he := congrArg Scheme.Hom.appTop h
  simp only [Scheme.Hom.comp_appTop] at he
  let := f.appTop.hom.toAlgebra
  let := b.appTop.hom.toAlgebra
  let := (i.appTop.hom.comp b.appTop.hom).toAlgebra
  let q : Γ(T,⊤) →ₐ[Γ(S,⊤)] Γ(Z,⊤) := { i.appTop.hom with commutes' := fun _ => rfl }
  let r : Γ(X,⊤) →ₐ[Γ(S,⊤)] Γ(Z,⊤) := { a.appTop.hom with commutes' := fun x => congr($(he) x) }
  let : Algebra.FormallySmooth Γ(S,⊤) Γ(X,⊤) := hf
  have hq := (IsClosedImmersion.isAffine_surjective_of_isAffine i).2
  let l := Algebra.FormallySmooth.liftOfSurjective r q hq hi
  let m := CommRingCat.ofHom l.toRingHom
  have hm : m ≫ i.appTop = a.appTop := CommRingCat.hom_ext <| RingHom.ext fun x =>
    Algebra.FormallySmooth.liftOfSurjective_apply r q hq hi x
  have hn : f.appTop ≫ m = b.appTop := CommRingCat.hom_ext <| RingHom.ext l.commutes
  refine ⟨T.isoSpec.hom ≫ Spec.map m ≫ X.isoSpec.inv, ?_, ?_⟩
  · rw [← Category.assoc, ← Scheme.isoSpec_hom_naturality, Category.assoc,
      ← Category.assoc (Spec.map _), ← Spec.map_comp, hm, Scheme.isoSpec_hom_naturality_assoc,
      Iso.hom_inv_id, Category.comp_id]
  · rw [Category.assoc, Category.assoc, ← Scheme.isoSpec_inv_naturality,
      ← Category.assoc (Spec.map _), ← Spec.map_comp, hn, Scheme.isoSpec_hom_naturality_assoc,
      Iso.hom_inv_id, Category.comp_id]

private lemma thickSurj {Z T : Scheme.{u}} (i : Z ⟶ T) [IsClosedImmersion i]
    (hi : IsNilpotent i.ker) : Function.Surjective i := by
  obtain ⟨n,hn⟩ := hi
  have : IsDominant i := by
    rw [isDominant_iff, denseRange_iff_closure_range, ← i.support_ker,
      ← i.ker.support_pow (n+1) (by simp), pow_succ, hn]
    simp
  exact i.surjective

theorem smoothLifting_conditional : Specs.GeoVolumeTwo.Local.smoothLifting.{u} := by
  intro X S f
  constructor
  · intro hf
    refine ⟨inferInstance, ?_⟩
    intro Z T i _ hi a b hab t
    obtain ⟨z,rfl⟩ := thickSurj i hi t
    obtain ⟨V,hV,U,hU,hz,e,-⟩ := Smooth.exists_isStandardSmooth f (a z)
    obtain ⟨N,hN,hpre⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp (a ⁻¹ᵁ U).isOpen
    have hb : i z ∈ b ⁻¹ᵁ V := by
      change (i ≫ b) z ∈ V
      rw [← hab]
      exact e hz
    have hn : i z ∈ N := show z ∈ i ⁻¹' N from by rw [hpre]; exact hz
    obtain ⟨W,hW,ht,hw⟩ := exists_isAffineOpen_mem_and_subset
      (U := b ⁻¹ᵁ V ⊓ (⟨N,hN⟩ : T.Opens)) (x := i z) ⟨hb,hn⟩
    have eu : i ⁻¹ᵁ W ≤ a ⁻¹ᵁ U := fun y hy => by
      change y ∈ (↑(a ⁻¹ᵁ U) : Set Z)
      rw [← hpre]
      exact (hw hy).2
    have ev : W ≤ b ⁻¹ᵁ V := hw.trans inf_le_left
    let j := i.resLE W (i ⁻¹ᵁ W) le_rfl
    let g := f.resLE V U e
    let : IsAffine V.toScheme := hV
    let : IsAffine U.toScheme := hU
    let : IsAffine W.toScheme := hW
    let : IsAffine (i ⁻¹ᵁ W).toScheme := hW.preimage i
    let : IsClosedImmersion j := by
      unfold j
      rw [Scheme.Hom.resLE_eq_morphismRestrict]
      infer_instance
    have hj : IsNilpotent (RingHom.ker j.appTop.hom) := by
      apply (nilpotentKernelIso.arrow_mk_iso_iff (arrowResLEAppIso i W (i ⁻¹ᵁ W) le_rfl)).mpr
      rw [Scheme.Hom.appLE_eq_app]
      obtain ⟨n,hn⟩ := hi
      refine ⟨n, ?_⟩
      change i.ker ^ n = ⊥ at hn
      change RingHom.ker (i.app W).hom ^ n = ⊥
      simpa only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.Hom.ker_apply,
        Scheme.IdealSheafData.ideal_bot, Pi.bot_apply] using
        congrArg (fun I : T.IdealSheafData => I.ideal ⟨W,hW⟩) hn
    have hg : g.appTop.hom.FormallySmooth :=
      (RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff (arrowResLEAppIso f V U e)).mpr
        (f.smooth_appLE hV hU e).formallySmooth
    obtain ⟨l,hl,hl'⟩ := affineLift g j (a.resLE U _ eu) (b.resLE V _ ev) hg hj (by
      apply (cancel_mono V.ι).mp
      simp [g,j,hab])
    refine ⟨W,ht,l ≫ U.ι, ?_, ?_⟩
    · rw [← Category.assoc, hl, Scheme.Hom.resLE_comp_ι]
    · rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι f e, ← Category.assoc, hl',
        Scheme.Hom.resLE_comp_ι]
  · rintro ⟨hfp,h⟩
    apply (smooth_iff_formallySmoothMorphism f hfp).mpr
    intro Z T i hi
    let : IsClosedImmersion i := hi.1
    exact h i ⟨2,hi.2⟩

private lemma etaleExt {X S D E : Scheme.{u}} (f : X ⟶ S) [Etale f]
    (j : E ⟶ D) [Surjective j] {g h : D ⟶ X}
    (eq : j ≫ g = j ≫ h) (w : g ≫ f = h ≫ f) : g = h := by
  let d := pullback.diagonal f
  let m := pullback.lift g h w
  have e : j ≫ m = (j ≫ g) ≫ d := by
    apply pullback.hom_ext <;> simp [m,d,eq]
  have hr : Set.range m ⊆ Set.range d := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := j.surjective x
    exact ⟨(j ≫ g) y, congr($(e.symm) y)⟩
  have he := IsOpenImmersion.lift_fac d m hr
  have eg := congrArg (fun a => a ≫ pullback.fst f f) he
  have eh := congrArg (fun a => a ≫ pullback.snd f f) he
  simp only [m,d, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, Category.comp_id, pullback.lift_fst, pullback.lift_snd] at eg eh
  exact eg.symm.trans eh

private lemma liftRestrict {Z T X D : Scheme.{u}} (i : Z ⟶ T) (a : Z ⟶ X)
    (W : T.Opens) (l : W.toScheme ⟶ X)
    (hl : i.resLE W (i ⁻¹ᵁ W) le_rfl ≫ l = (i ⁻¹ᵁ W).ι ≫ a)
    (p : D ⟶ Z) (q : D ⟶ W.toScheme) (w : p ≫ i = q ≫ W.ι) :
    q ≫ l = p ≫ a := by
  let r := p.resLE (i ⁻¹ᵁ W) ⊤ (by
    intro x _
    change (p ≫ i) x ∈ W
    rw [w]
    exact (q x).2)
  have hr : r ≫ i.resLE W (i ⁻¹ᵁ W) le_rfl = D.topIso.hom ≫ q := by
    apply (cancel_mono W.ι).mp
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, w, Category.assoc]
    rfl
  apply (cancel_epi D.topIso.hom).mp
  rw [← Category.assoc, ← hr, Category.assoc, hl, ← Category.assoc, Scheme.Hom.resLE_comp_ι,
    Category.assoc]
  rfl

theorem etaleLifting_conditional : Specs.GeoVolumeTwo.Local.etaleLifting.{u} := by
  intro X S f
  constructor
  · intro hf
    refine ⟨inferInstance, ?_⟩
    intro Z T i _ hi a b hab
    let : Surjective i := ⟨thickSurj i hi⟩
    choose W hw l hl hb using (smoothLifting_conditional f).mp inferInstance |>.2 i hi a b hab
    have hc : TopologicalSpace.IsOpenCover W :=
      TopologicalSpace.IsOpenCover.mk (top_unique fun t _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨t,hw t⟩)
    let C := T.openCoverOfIsOpenCover W hc
    have compat (x y : T) : pullback.fst (W x).ι (W y).ι ≫ l x =
        pullback.snd (W x).ι (W y).ι ≫ l y := by
      let m := pullback.fst (W x).ι (W y).ι ≫ (W x).ι
      let p := pullback.fst i m
      let q := pullback.snd i m
      apply etaleExt f q
      · rw [← Category.assoc, ← Category.assoc]
        have he : p ≫ i = q ≫ m := pullback.condition
        exact (liftRestrict i a _ _ (hl x) p _ (by rw [Category.assoc]; exact he)).trans
          (liftRestrict i a _ _ (hl y) p _ (by rw [Category.assoc, ← pullback.condition]; exact he)).symm
      · rw [Category.assoc, Category.assoc, hb, hb, pullback.condition_assoc]
    let L := C.glueMorphisms l compat
    have hL (x : T) : (W x).ι ≫ L = l x := C.ι_glueMorphisms l compat x
    have ea : i ≫ L = a := by
      apply Scheme.hom_ext_of_forall
      intro z
      refine ⟨i ⁻¹ᵁ W (i z), hw _, ?_⟩
      rw [← Scheme.Hom.resLE_comp_ι_assoc i (e := le_rfl), hL, hl]
    have eb : L ≫ f = b := by
      apply C.hom_ext
      intro x
      change (W x).ι ≫ L ≫ f = (W x).ι ≫ b
      rw [← Category.assoc, hL, hb]
    exact ⟨L, ⟨ea,eb⟩, fun m hm =>
      FormallyUnramified.hom_ext i hi f (hm.1.trans ea.symm) (hm.2.trans eb.symm)⟩
  · rintro ⟨hfp,h⟩
    have hs : Smooth f := by
      apply (smoothLifting_conditional f).mpr
      refine ⟨hfp, ?_⟩
      intro Z T i _ hi a b hab t
      obtain ⟨l,⟨ha,hb⟩,-⟩ := h i hi a b hab
      refine ⟨⊤,trivial,T.topIso.hom ≫ l, ?_, ?_⟩
      · rw [Scheme.topIso_hom, Scheme.Hom.resLE_comp_ι_assoc, ha]
      · rw [Category.assoc,hb,Scheme.topIso_hom]
    apply Etale.iff_flat_and_formallyUnramified.mpr
    refine ⟨inferInstance, (EtaleMorphisms.formallyUnramifiedIffSquareZeroUniqueness f hfp).mpr ?_, hfp⟩
    intro Z T i hi a b ha hb
    let : IsClosedImmersion i := hi.1
    exact (h i ⟨2,hi.2⟩ (i ≫ a) (a ≫ f) (Category.assoc ..)).unique
      ⟨rfl,rfl⟩ ⟨ha.symm,hb.symm⟩

open Specs.SchemeFoundations.FibreTangentVectors
open private squareZeroThickening_spec from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothJacobianCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X Y : SchemeOverRing k}

private lemma dualThickening (K : Type u) [Field K] :
    IsSquareZeroThickening (Spec.map (reduction (K := CommRingCat.of K))) :=
  squareZeroThickening_spec _ (fun x => ⟨TrivSqZeroExt.inl x, rfl⟩)
    (TrivSqZeroExt.kerIdeal_sq K K)

private lemma tangentRange (p : FieldPoint X K) (W : X.left.Opens)
    (hp : p.left (IsLocalRing.closedPoint K) ∈ W) :
    Set.range p.left ⊆ Set.range W.ι := by
  rintro _ ⟨y,rfl⟩
  have he : y = IsLocalRing.closedPoint K := Subsingleton.elim (α := ↥(Spec (CommRingCat.of K))) _ _
  subst y
  exact ⟨⟨_,hp⟩,rfl⟩

private lemma tangentRangeLift (p : FieldPoint X K) (W : X.left.Opens)
    (hp : p.left (IsLocalRing.closedPoint K) ∈ W) (t : Tangent p) :
    Set.range t.val ⊆ Set.range W.ι := by
  let i := Spec.map (reduction (K := CommRingCat.of K))
  let : IsClosedImmersion i := (dualThickening K).1
  rintro _ ⟨y,rfl⟩
  obtain ⟨z,rfl⟩ := thickSurj i ⟨2,(dualThickening K).2⟩ y
  apply tangentRange p W hp
  exact ⟨z,congr($(t.property.1.symm) z)⟩

theorem tangentSurjectiveOfSmoothAt (f : X ⟶ Y) (p : FieldPoint X K)
    (h : p.left (IsLocalRing.closedPoint K) ∈ smoothLocus f.left) :
    Function.Surjective (tangentMap f p) := by
  obtain ⟨W,hp,hW⟩ := (memSmoothLocus _ _).mp h
  let a := IsOpenImmersion.lift W.ι p.left (tangentRange p W hp)
  have ha : a ≫ W.ι = p.left := IsOpenImmersion.lift_fac ..
  let i := Spec.map (reduction (K := CommRingCat.of K))
  let : IsClosedImmersion i := (dualThickening K).1
  have hi := thickSurj i ⟨2,(dualThickening K).2⟩
  intro t
  have e : a ≫ W.ι ≫ f.left = i ≫ t.val := by
    rw [← Category.assoc,ha,t.property.1]
    rfl
  obtain ⟨U,hu,l,hl,hl'⟩ := (smoothLifting_conditional _).mp hW |>.2 i
    ⟨2,(dualThickening K).2⟩ a t.val e (i (IsLocalRing.closedPoint K))
  have ht : U = ⊤ := top_unique fun y _ => by
    obtain ⟨z,rfl⟩ := hi y
    rwa [Subsingleton.elim z (IsLocalRing.closedPoint K)]
  have hu' : IsIso U.ι := by rw [ht, ← Scheme.topIso_hom]; infer_instance
  have hi' : IsIso (i ⁻¹ᵁ U).ι := by rw [ht, Scheme.Hom.preimage_top, ← Scheme.topIso_hom]; infer_instance
  let m := inv U.ι ≫ l ≫ W.ι
  have hm : i ≫ m = p.left := by
    apply (cancel_epi (i ⁻¹ᵁ U).ι).mp
    rw [← Scheme.Hom.resLE_comp_ι_assoc i (e := le_rfl)]
    unfold m
    rw [IsIso.hom_inv_id_assoc, ← Category.assoc, hl, Category.assoc, ha]
  have hn : m ≫ f.left = t.val := by simp [m,hl']
  refine ⟨⟨m,hm,?_⟩,Subtype.ext hn⟩
  rw [← Over.w f, ← Category.assoc,hn,t.property.2]

theorem tangentBijectiveOfEtaleAt (f : X ⟶ Y) (p : FieldPoint X K)
    (h : p.left (IsLocalRing.closedPoint K) ∈ etaleLocus f.left) :
    Function.Bijective (tangentMap f p) := by
  obtain ⟨W,hp,hW⟩ := (memEtaleLocus _ _).mp h
  refine ⟨?_, tangentSurjectiveOfSmoothAt f p ((memSmoothLocus _ _).mpr ⟨W,hp,inferInstance⟩)⟩
  intro s t he
  let a := IsOpenImmersion.lift W.ι s.val (tangentRangeLift p W hp s)
  let b := IsOpenImmersion.lift W.ι t.val (tangentRangeLift p W hp t)
  have ha : a ≫ W.ι = s.val := IsOpenImmersion.lift_fac ..
  have hb : b ≫ W.ι = t.val := IsOpenImmersion.lift_fac ..
  let i := Spec.map (reduction (K := CommRingCat.of K))
  let : IsClosedImmersion i := (dualThickening K).1
  have e : a = b := by
    apply FormallyUnramified.hom_ext i ⟨2,(dualThickening K).2⟩ (W.ι ≫ f.left)
    · apply (cancel_mono W.ι).mp
      rw [Category.assoc,Category.assoc,ha,hb,s.property.1,t.property.1]
    · rw [← Category.assoc,← Category.assoc,ha,hb]
      exact congrArg Subtype.val he
  exact Subtype.ext (by rw [← ha,← hb,e])

end GeoVolumeTwo.Local

open KaehlerDifferential TensorProduct
open Specs.LinearAlgebraicGroups.Albert.SmoothIdentityCriterion
open LinearAlgebraicGroups.Albert.SmoothIdentityCriterion
open private formallyEtale_of_fiber_bijective from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Albert.SmoothIdentityCriterion
namespace GeoVolumeTwo.Local
set_option backward.isDefEq.respectTransparency.types false

private theorem splitOverPoint {S K M N : Type u}
    [CommRing S] [IsLocalRing S] [Field K] [Algebra S K]
    [AddCommGroup M] [Module S M] [Module.Finite S M]
    [AddCommGroup N] [Module S N] [Module.Finite S N] [Module.Free S N]
    (h : IsLocalRing.maximalIdeal S ≤ RingHom.ker (algebraMap S K))
    (f : M →ₗ[S] N) (hf : Function.Injective (f.baseChange K)) :
    ∃ l, l ∘ₗ f = LinearMap.id := by
  let k := IsLocalRing.ResidueField S
  let g : k →ₐ[S] K := Ideal.Quotient.liftₐ _ (Algebra.ofId S K) h
  let := g.toAlgebra
  have : IsScalarTower S k K := .of_algebraMap_eq' g.comp_algebraMap.symm
  apply (IsLocalRing.split_injective_iff_lTensor_residueField_injective f).mpr
  change Function.Injective (f.baseChange k)
  apply (Module.FaithfullyFlat.lTensor_injective_iff_injective k K _).mp
  have e : (AlgebraTensorModule.cancelBaseChange S k K K N).toLinearMap ∘ₗ
      (f.baseChange k).baseChange K =
      f.baseChange K ∘ₗ (AlgebraTensorModule.cancelBaseChange S k K K M).toLinearMap := by
    apply AlgebraTensorModule.ext
    intro a v
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul b x => simp [LinearMap.baseChange_tmul]
  intro x y he
  apply (AlgebraTensorModule.cancelBaseChange S k K K M).injective
  apply hf
  change (f.baseChange K ∘ₗ _ ) x = (f.baseChange K ∘ₗ _) y
  rw [← e, LinearMap.comp_apply, LinearMap.comp_apply, show (f.baseChange k).baseChange K x =
    (f.baseChange k).baseChange K y from he]

private theorem smoothOfFiberInj {R B S K : Type u} [CommRing R] [CommRing B]
    [CommRing S] [Field K] [IsLocalRing S] [Algebra R B] [Algebra R S] [Algebra B S]
    [IsScalarTower R B S] [Algebra B K] [Algebra S K] [IsScalarTower B S K]
    [Algebra.FinitePresentation R B] [Algebra.EssFiniteType R S] [Algebra.FormallySmooth R S]
    (hker : IsLocalRing.maximalIdeal S ≤ RingHom.ker (algebraMap S K))
    (hf : Function.Injective (cotangentFiberMap R B S K)) :
    Algebra.FormallySmooth B S := by
  have : Module.Free S Ω[S⁄R] := Module.free_of_flat_of_isLocalRing
  have hi : Function.Injective ((mapBaseChange R B S).baseChange K) :=
    by
      intro x y he
      obtain ⟨x,rfl⟩ := (AlgebraTensorModule.cancelBaseChange B S K K Ω[B⁄R]).symm.surjective x
      obtain ⟨y,rfl⟩ := (AlgebraTensorModule.cancelBaseChange B S K K Ω[B⁄R]).symm.surjective y
      rw [show x = y from hf he]
  obtain ⟨l,hl⟩ := splitOverPoint hker _ hi
  have hinj : Function.Injective (mapBaseChange R B S) :=
    Function.HasLeftInverse.injective ⟨l, DFunLike.congr_fun hl⟩
  apply (Algebra.formallySmooth_iff B S).mpr
  constructor
  · have ex := exact_mapBaseChange_map R B S
    obtain ⟨s,hs⟩ := (ex.splitSurjectiveEquiv hinj).symm
      (ex.splitInjectiveEquiv (map_surjective R B S) ⟨l,hl⟩)
    exact Module.Projective.of_split s _ hs
  · have hz (x : Algebra.H1Cotangent B S) : x = 0 := by
      have hx := (Algebra.H1Cotangent.exact_δ_mapBaseChange R B S).apply_apply_eq_zero x
      obtain ⟨w,hw⟩ := (Algebra.H1Cotangent.exact_map_δ R B S x).mp
        (hinj (hx.trans (map_zero _).symm))
      rw [Subsingleton.elim w 0,map_zero] at hw
      exact hw.symm
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩

open Specs.SchemeFoundations.FibreTangentVectors
section Algebra
variable {R B C K : Type u} [CommRing R] [CommRing B] [CommRing C] [Field K]
  [Algebra R B] [Algebra R C] [Algebra B C] [IsScalarTower R B C]
  [Algebra B K] [Algebra C K] [IsScalarTower B C K] [Algebra R K]
  [IsScalarTower R B K] [IsScalarTower R C K]

set_option backward.isDefEq.respectTransparency false in
private theorem neighborhoods [Algebra.Smooth R C] [Algebra.Smooth R B]
    (hs : Function.Surjective (fun D : Derivation R C K => D.compAlgebraMap B)) :
    (∃ s : C, algebraMap C K s ≠ 0 ∧ Algebra.Smooth B (Localization.Away s)) ∧
    (Function.Injective (fun D : Derivation R C K => D.compAlgebraMap B) →
      ∃ s : C, algebraMap C K s ≠ 0 ∧ Algebra.Etale B (Localization.Away s)) := by
  have e : (tangentEquivDerivation R B K : _ → _) ∘ (cotangentFiberMap R B C K).dualMap =
      (fun D : Derivation R C K => D.compAlgebraMap B) ∘ tangentEquivDerivation R C K := by
    funext l
    ext b
    simp
  have hd : Function.Surjective (cotangentFiberMap R B C K).dualMap := by
    intro v
    obtain ⟨w,hw⟩ := hs (tangentEquivDerivation R B K v)
    obtain ⟨z,rfl⟩ := (tangentEquivDerivation R C K).surjective w
    exact ⟨z,(tangentEquivDerivation R B K).injective ((congrFun e z).trans hw)⟩
  let q := RingHom.ker (algebraMap C K)
  let : q.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime q
  let y : L →+* K := IsLocalization.lift (M := q.primeCompl)
    (fun a => isUnit_iff_ne_zero.mpr a.2)
  let := y.toAlgebra
  have : IsScalarTower C L K := .of_algebraMap_eq' (IsLocalization.lift_comp _).symm
  have : IsScalarTower B L K := .to₁₃₄ _ C _ _
  have hker : IsLocalRing.maximalIdeal L ≤ RingHom.ker (algebraMap L K) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q]
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change algebraMap L K (algebraMap C L a) = 0
    rw [← IsScalarTower.algebraMap_apply C L K]
    exact ha
  have : Algebra.FormallyEtale C L := Algebra.FormallyEtale.of_isLocalization q.primeCompl
  have : Algebra.FormallySmooth R L := Algebra.FormallySmooth.comp R C L
  have : Algebra.EssFiniteType R L := .comp _ C _
  have : Algebra.FinitePresentation B C := .of_restrict_scalars_finitePresentation R B C
  constructor
  · have hi : Function.Injective (cotangentFiberMap R B L K) := by
      rw [cotangentFiberMap_comp (B := C)]
      exact cotangentFiberMap_bijective_of_formallyEtale.1.comp (LinearMap.dualMap_surjective_iff.mp hd)
    have : Algebra.IsSmoothAt B q := smoothOfFiberInj hker hi
    exact Algebra.IsSmoothAt.exists_notMem_smooth B q
  · intro hinj
    have hb : Function.Bijective (cotangentFiberMap R B C K).dualMap :=
      ((tangentEquivDerivation R B K).comp_bijective _).mp
        (e.symm ▸ (show Function.Bijective (fun D : Derivation R C K => D.compAlgebraMap B)
          from ⟨hinj,hs⟩).comp (tangentEquivDerivation R C K).bijective)
    have hf : Function.Bijective (cotangentFiberMap R B L K) := by
      rw [cotangentFiberMap_comp (B := C)]
      exact cotangentFiberMap_bijective_of_formallyEtale.comp (LinearMap.dualMap_bijective_iff.mp hb)
    have : Algebra.IsEtaleAt B q := formallyEtale_of_fiber_bijective hker hf
    exact Algebra.exists_etale_of_isEtaleAt (R := B) q
end Algebra

section Chart
variable {k K A : Type u} [Field k] [Field K] [CommRing A] [Algebra k K] [Algebra k A]
  [Algebra A K] [IsScalarTower k A K] {X : SchemeOverRing k}

private def jet (d : Derivation k A K) : A →+* DualNumbers K where
  toFun a := ⟨algebraMap A K a,d a⟩
  map_zero' := TrivSqZeroExt.ext (map_zero _) (map_zero d)
  map_one' := TrivSqZeroExt.ext (map_one _) (by simp)
  map_add' x y := TrivSqZeroExt.ext (map_add _ _ _) (map_add d _ _)
  map_mul' x y := by
    refine TrivSqZeroExt.ext (map_mul _ _ _) ?_
    change d (x*y) = algebraMap A K x * d y + d x * algebraMap A K y
    rw [d.leibniz, Algebra.smul_def, Algebra.smul_def, mul_comm (d x)]

private lemma getJet (r : A →+* DualNumbers K)
    (h : ∀ a, (r a).fst = algebraMap A K a)
    (h' : ∀ b : k, (r (algebraMap k A b)).snd = 0) :
    ∃ d : Derivation k A K, jet d = r := by
  let l : A →ₗ[k] K :=
    { toFun := fun a => (r a).snd
      map_add' := fun a b => by simp
      map_smul' := fun c a => by
        change (r (c • a)).snd = c • (r a).snd
        rw [Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, h', smul_zero, add_zero, h,
          ← IsScalarTower.algebraMap_apply k A K, Algebra.smul_def c]
        rfl }
  have e (a b : A) : l (a*b) = a • l b + b • l a := by
    change (r (a*b)).snd = a • (r b).snd + b • (r a).snd
    rw [map_mul,TrivSqZeroExt.snd_mul,h,h,Algebra.smul_def a,Algebra.smul_def b,
      mul_comm (algebraMap A K b)]
    rfl
  exact ⟨Derivation.mk' l e, RingHom.ext fun a => TrivSqZeroExt.ext (h a).symm rfl⟩

private noncomputable abbrev smap {A B : Type u} [CommRing A] [CommRing B] (r : A →+* B) :=
  Spec.map (CommRingCat.ofHom r)

private lemma chartTangent (j : Spec (.of A) ⟶ X.left) [IsOpenImmersion j]
    (p : FieldPoint X K)
    (hj : j ≫ X.hom = smap (algebraMap k A))
    (hp : smap (algebraMap A K) ≫ j = p.left) :
    ∃ e : Derivation k A K ≃ Tangent p, ∀ d,
      (e d).val = smap (jet d) ≫ j := by
  have hjd (d : Derivation k A K) :
      CommRingCat.ofHom (algebraMap k A) ≫ CommRingCat.ofHom (jet d) =
        CommRingCat.ofHom (algebraMap k K) ≫ constant := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    apply TrivSqZeroExt.ext
    · exact (IsScalarTower.algebraMap_apply k A K b).symm
    · exact d.map_algebraMap b
  let e : Derivation k A K → Tangent p := fun d => ⟨smap (jet d) ≫ j, by
    rw [← Category.assoc, ← hp]
    unfold smap
    rw [← Spec.map_comp]
    rfl, by
    rw [Category.assoc,hj]
    unfold smap
    rw [← Spec.map_comp,hjd]⟩
  have einj : Function.Injective e := by
    intro d d' he
    have he' : smap (jet d) ≫ j = smap (jet d') ≫ j := congrArg Subtype.val he
    have hr := Spec.map_injective ((cancel_mono j).mp he')
    ext a
    exact congrArg TrivSqZeroExt.snd (congr($(hr) a))
  have esurj : Function.Surjective e := by
    intro t
    have hrange : Set.range t.val ⊆ Set.range j := by
      have hmem : p.left (IsLocalRing.closedPoint K) ∈ j.opensRange := by
        rw [← hp]
        exact ⟨_,rfl⟩
      intro y hy
      obtain ⟨z,rfl⟩ := tangentRangeLift p j.opensRange hmem t hy
      exact z.2
    obtain ⟨r,hr⟩ := Spec.map_surjective (IsOpenImmersion.lift j t.val hrange)
    have he : Spec.map r ≫ j = t.val := by rw [hr, IsOpenImmersion.lift_fac]
    have hred : r ≫ reduction = CommRingCat.ofHom (algebraMap A K) := by
      apply Spec.map_injective
      apply (cancel_mono j).mp
      rw [Spec.map_comp, Category.assoc, he,t.property.1]
      exact hp.symm
    have hbase : CommRingCat.ofHom (algebraMap k A) ≫ r =
        CommRingCat.ofHom (algebraMap k K) ≫ constant := by
      apply Spec.map_injective
      rw [Spec.map_comp, ← show j ≫ X.hom = Spec.map _ from hj,
        ← Category.assoc, he,t.property.2]
    obtain ⟨d,hd⟩ := getJet (k := k) (K := K) (A := A) r.hom
      (fun a => congr($(hred) a)) (fun b => congrArg TrivSqZeroExt.snd (congr($(hbase) b)))
    refine ⟨d,Subtype.ext ?_⟩
    change smap (jet d) ≫ j = _
    rw [hd]
    exact he
  exact ⟨Equiv.ofBijective e ⟨einj,esurj⟩,fun _ => rfl⟩
end Chart

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X Y : SchemeOverRing k}

private lemma affineConverse {B C : Type u} [CommRing B] [CommRing C]
    [Algebra k B] [Algebra k C] [Algebra B C] [IsScalarTower k B C]
    [Algebra B K] [Algebra C K] [IsScalarTower B C K] [IsScalarTower k B K]
    [IsScalarTower k C K] [Algebra.Smooth k C] [Algebra.Smooth k B]
    (f : X ⟶ Y) (p : FieldPoint X K)
    (j : Spec (.of C) ⟶ X.left) [IsOpenImmersion j]
    (i : Spec (.of B) ⟶ Y.left) [IsOpenImmersion i]
    (hj : j ≫ X.hom = smap (algebraMap k C))
    (hi : i ≫ Y.hom = smap (algebraMap k B))
    (hp : smap (algebraMap C K) ≫ j = p.left)
    (hf : smap (algebraMap B C) ≫ i = j ≫ f.left)
    (hs : Function.Surjective (tangentMap f p)) :
    p.left (IsLocalRing.closedPoint K) ∈ smoothLocus f.left ∧
    (Function.Injective (tangentMap f p) →
      p.left (IsLocalRing.closedPoint K) ∈ etaleLocus f.left) := by
  obtain ⟨e,he⟩ := chartTangent j p hj hp
  have hq : smap (algebraMap B K) ≫ i = (p ≫ f).left := by
    rw [IsScalarTower.algebraMap_eq B C K, smap, CommRingCat.ofHom_comp, Spec.map_comp,
      Category.assoc, hf, ← Category.assoc, hp]
    rfl
  obtain ⟨e',he'⟩ := chartTangent i (p ≫ f) hi hq
  have nat (d : Derivation k C K) : tangentMap f p (e d) = e' (d.compAlgebraMap B) := by
    apply Subtype.ext
    change (e d).val ≫ f.left = _
    rw [he,he',Category.assoc,← hf,← Category.assoc]
    have hjet : jet (d.compAlgebraMap B) = (jet d).comp (algebraMap B C) := by
      ext b
      · exact IsScalarTower.algebraMap_apply B C K b
      · rfl
    simp only [hjet,smap,CommRingCat.ofHom_comp,Spec.map_comp]
  have hd : Function.Surjective (fun d : Derivation k C K => d.compAlgebraMap B) := by
    intro v
    obtain ⟨t,ht⟩ := hs (e' v)
    obtain ⟨d,rfl⟩ := e.surjective t
    exact ⟨d,e'.injective ((nat d).symm.trans ht)⟩
  obtain ⟨hsm,het⟩ := neighborhoods hd
  let a (s : C) := smap (algebraMap C (Localization.Away s))
  have mem (s : C) (h : algebraMap C K s ≠ 0) :
      p.left (IsLocalRing.closedPoint K) ∈ (a s ≫ j).opensRange := by
    rw [← hp]
    have hmem : smap (algebraMap C K) (IsLocalRing.closedPoint K) ∈ (a s).opensRange := by
      rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of C)]
      change algebraMap C K s ∉ IsLocalRing.maximalIdeal K
      simpa using h
    obtain ⟨z,hz⟩ := Scheme.Hom.mem_opensRange.mp hmem
    exact ⟨z,congrArg j hz⟩
  have eq (s : C) : (a s ≫ j) ≫ f.left =
      smap (algebraMap B (Localization.Away s)) ≫ i := by
    rw [Category.assoc,← hf,IsScalarTower.algebraMap_eq B C (Localization.Away s)]
    simp only [a,smap,CommRingCat.ofHom_comp,Spec.map_comp,Category.assoc]
  constructor
  · obtain ⟨s,h,hs'⟩ := hsm
    apply (memSmoothLocus _ _).mpr
    refine ⟨_,mem s h,?_⟩
    rw [← Scheme.Hom.isoOpensRange_inv_comp_assoc,eq]
    have : Smooth (smap (algebraMap B (Localization.Away s))) :=
      (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr (RingHom.smooth_algebraMap.mpr hs')
    infer_instance
  · intro hinj
    obtain ⟨s,h,hs'⟩ := het (fun x y hxy =>
      e.injective (hinj ((nat x).trans ((congrArg e' hxy).trans (nat y).symm))))
    apply (memEtaleLocus _ _).mpr
    refine ⟨_,mem s h,?_⟩
    rw [← Scheme.Hom.isoOpensRange_inv_comp_assoc,eq]
    have : Etale (smap (algebraMap B (Localization.Away s))) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr hs')
    infer_instance

private lemma affineAround (Z : Scheme.{u}) (W : Z.Opens) (x : Z) (hx : x ∈ W) :
    ∃ (A : CommRingCat.{u}) (i : Spec A ⟶ Z) (_ : IsOpenImmersion i),
      x ∈ Set.range i ∧ Set.range i ⊆ W := by
  obtain ⟨U,hU,hxU,hu⟩ := exists_isAffineOpen_mem_and_subset hx
  let : IsAffine U.toScheme := hU
  let e := U.toScheme.isoSpec
  let y : U.toScheme := ⟨x,hxU⟩
  refine ⟨_,e.inv ≫ U.ι,inferInstance,⟨e.hom y,?_⟩,?_⟩
  · rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc]
    rfl
  · rintro _ ⟨z,rfl⟩
    exact hu (e.inv z).2

private theorem tangentConverse [Smooth X.hom] [Smooth Y.hom]
    (f : X ⟶ Y) (p : FieldPoint X K) (hs : Function.Surjective (tangentMap f p)) :
    p.left (IsLocalRing.closedPoint K) ∈ smoothLocus f.left ∧
    (Function.Injective (tangentMap f p) →
      p.left (IsLocalRing.closedPoint K) ∈ etaleLocus f.left) := by
  let x := p.left (IsLocalRing.closedPoint K)
  obtain ⟨B,i,hi,hx,-⟩ := affineAround Y.left ⊤ (f.left x) trivial
  obtain ⟨C,j,hj,hx',hu⟩ := affineAround X.left (f.left ⁻¹ᵁ i.opensRange) x hx
  have hfi : Set.range (j ≫ f.left) ⊆ Set.range i := by
    rintro _ ⟨y,rfl⟩
    exact hu ⟨y,rfl⟩
  have hpj : Set.range p.left ⊆ Set.range j := by
    rintro _ ⟨y,rfl⟩
    rw [Subsingleton.elim (α := ↥(Spec (CommRingCat.of K))) y (IsLocalRing.closedPoint K)]
    exact hx'
  obtain ⟨g,hg⟩ := Spec.map_surjective (IsOpenImmersion.lift i (j ≫ f.left) hfi)
  obtain ⟨r,hr⟩ := Spec.map_surjective (IsOpenImmersion.lift j p.left hpj)
  obtain ⟨b,hb⟩ := Spec.map_surjective (i ≫ Y.hom)
  have hg' : Spec.map g ≫ i = j ≫ f.left := by rw [hg,IsOpenImmersion.lift_fac]
  have hr' : Spec.map r ≫ j = p.left := by rw [hr,IsOpenImmersion.lift_fac]
  have hc : Spec.map (b ≫ g) = j ≫ X.hom := by
    rw [Spec.map_comp,hb,← Category.assoc,hg',Category.assoc,Over.w]
  have hk : CommRingCat.ofHom (algebraMap k K) = (b ≫ g) ≫ r := by
    apply Spec.map_injective
    rw [Spec.map_comp,hc,← Category.assoc,hr']
    exact (Over.w p).symm
  let := b.hom.toAlgebra
  let := g.hom.toAlgebra
  let := r.hom.toAlgebra
  let := (b ≫ g).hom.toAlgebra
  let := (g ≫ r).hom.toAlgebra
  have : IsScalarTower k B C := .of_algebraMap_eq' rfl
  have : IsScalarTower B C K := .of_algebraMap_eq' rfl
  have : IsScalarTower k C K := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hk)
  have : IsScalarTower k B K := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom hk)
  have : Algebra.Smooth k B := by
    have h : Smooth (Spec.map b) := by rw [hb]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mp h
  have : Algebra.Smooth k C := by
    have h : Smooth (Spec.map (b ≫ g)) := by rw [hc]; infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Smooth)).mp h
  exact affineConverse (B := B) (C := C) f p j i hc.symm hb.symm hr' hg' hs

theorem tangentCriteria_conditional : Specs.GeoVolumeTwo.Local.tangentCriteria.{u} := by
  intro k _ X Y _ _ f K _ _ _ p
  exact ⟨⟨tangentSurjectiveOfSmoothAt f p, fun h => (tangentConverse f p h).1⟩,
    ⟨tangentBijectiveOfEtaleAt f p, fun h => (tangentConverse f p h.2).2 h.1⟩⟩

end GeoVolumeTwo.Local

theorem _root_.«GeoVolumeTwo».«Local».«differentialComparison» : _root_.«Specs».«GeoVolumeTwo».«Local».«differentialComparison» :=
  @_root_.«GeoVolumeTwo».«Local».«differentialComparison_conditional»
theorem _root_.«GeoVolumeTwo».«Local».«etaleCharts» : _root_.«Specs».«GeoVolumeTwo».«Local».«etaleCharts» :=
  @_root_.«GeoVolumeTwo».«Local».«etaleCharts_conditional»
theorem _root_.«GeoVolumeTwo».«Local».«etaleCoordinates» : _root_.«Specs».«GeoVolumeTwo».«Local».«etaleCoordinates» :=
  @_root_.«GeoVolumeTwo».«Local».«etaleCoordinates_conditional»
theorem _root_.«GeoVolumeTwo».«Local».«etaleLifting» : _root_.«Specs».«GeoVolumeTwo».«Local».«etaleLifting» :=
  @_root_.«GeoVolumeTwo».«Local».«etaleLifting_conditional»
theorem _root_.«GeoVolumeTwo».«Local».«regular» : _root_.«Specs».«GeoVolumeTwo».«Local».«regular» :=
  @_root_.«GeoVolumeTwo».«Local».«regular_conditional»
theorem _root_.«GeoVolumeTwo».«Local».«regularAt» : _root_.«Specs».«GeoVolumeTwo».«Local».«regularAt» :=
  @_root_.«GeoVolumeTwo».«Local».«regularAt_conditional»
theorem _root_.«GeoVolumeTwo».«Local».«smoothCharts» : _root_.«Specs».«GeoVolumeTwo».«Local».«smoothCharts» :=
  @_root_.«GeoVolumeTwo».«Local».«smoothCharts_conditional»
theorem _root_.«GeoVolumeTwo».«Local».«smoothLifting» : _root_.«Specs».«GeoVolumeTwo».«Local».«smoothLifting» :=
  @_root_.«GeoVolumeTwo».«Local».«smoothLifting_conditional»
theorem _root_.«GeoVolumeTwo».«Local».«tangentCriteria» : _root_.«Specs».«GeoVolumeTwo».«Local».«tangentCriteria» :=
  @_root_.«GeoVolumeTwo».«Local».«tangentCriteria_conditional»
