import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCech
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLocSys
import Mathlib.CategoryTheory.Sites.EpiMono
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLocSys
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Injective.Extend
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaAbsoluteClosed
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA05
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLiftEtale

open AlgebraicGeometry CategoryTheory Limits
universe u
noncomputable section
namespace GeoVolumeTwo.EtaAbsoluteClosed
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X Y Z S : Scheme.{u}}

def Sheets (p : Y ⟶ X) : Prop :=
  ∃ (J : Type u) (_ : Finite J) (U : J → Y.Opens),
    (⨆ j, U j) = ⊤ ∧ Pairwise (fun j k => Disjoint (U j) (U k)) ∧
    ∀ j, IsOpenImmersion ((U j).ι ≫ p)

lemma sheets_pullback {a : Y ⟶ Z} {p : Y ⟶ X} {g : Z ⟶ S} {b : X ⟶ S}
    (sq : IsPullback a p g b) (h : Sheets g) : Sheets p := by
  obtain ⟨J, fin, U, cov, dis, opn⟩ := h
  refine ⟨J, fin, fun j => a ⁻¹ᵁ U j, ?_, ?_, ?_⟩
  · apply top_unique
    intro y _
    have hy : a y ∈ ⨆ j, U j := cov.symm ▸ (show a y ∈ (⊤ : Z.Opens) from trivial)
    obtain ⟨j,hj⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j,hj⟩
  · intro j k ne
    rw [disjoint_iff_inf_le]
    intro y hy
    exact (disjoint_iff_inf_le.mp (dis ne)) (show a y ∈ U j ⊓ U k from hy)
  · intro j
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      ((isPullback_morphismRestrict a (U j)).paste_vert sq) (opn j)

variable (R K : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [Field K] [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]

include K in
lemma quotientSheets (I : Ideal R) (p : Y ⟶ Spec (.of (R ⧸ I))) [Etale p] [IsAffine Y] :
    Sheets p := by
  let B := Γ(Y,⊤)
  let f := Spec.preimage (Y.isoSpec.inv ≫ p)
  let := f.hom.toAlgebra
  have : Algebra.Etale (R ⧸ I) B := by
    apply RingHom.etale_algebraMap.mp
    apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := f)).mp
    rw [show Spec.map f = Y.isoSpec.inv ≫ p from Spec.map_preimage _]
    infer_instance
  obtain ⟨C,_,_,hc,⟨d⟩⟩ := EtaLiftEtale.affineLift R I B
  let q := CommRingCat.ofHom (algebraMap R (R ⧸ I))
  let g := CommRingCat.ofHom (algebraMap R C)
  have : Etale (Spec.map g) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr hc)
  have hg : Sheets (Spec.map g) := by
    let T := Over.mk (Spec.map g)
    have : IsAffine T.left := inferInstanceAs (IsAffine (Spec (.of C)))
    have : Etale T.hom := inferInstanceAs (Etale (Spec.map g))
    exact ETAA05.decomposition R K T
  let t : Y ≅ pullback (Spec.map q) (Spec.map g) :=
    Y.isoSpec ≪≫ Scheme.Spec.mapIso d.toRingEquiv.toCommRingCatIso.op ≪≫
      (pullbackSpecIso R (R ⧸ I) C).symm
  have ht : t.hom ≫ pullback.fst _ _ = p := by
    dsimp only [t,Iso.trans_hom,Iso.symm_hom]
    rw [Category.assoc,Category.assoc,pullbackSpecIso_inv_fst']
    apply (cancel_epi Y.isoSpec.inv).mp
    rw [Iso.inv_hom_id_assoc, ← show Spec.map f = Y.isoSpec.inv ≫ p from Spec.map_preimage _]
    change Spec.map d.toRingEquiv.toCommRingCatIso.hom ≫ _ = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext d.commutes))
  apply sheets_pullback (a := t.hom ≫ pullback.snd _ _) (b := Spec.map q) _ hg
  apply (IsPullback.of_hasPullback (Spec.map q) (Spec.map g)).flip.of_iso t.symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp
  · simpa using (congrArg (t.inv ≫ ·) ht)
  · simp
  · simp

include K in
lemma affineSheets (i : Z ⟶ Spec (.of R)) [IsClosedImmersion i]
    (j : X ⟶ Z) [IsOpenImmersion j] (p : Y ⟶ X) [Etale p] [IsAffine Y] : Sheets p := by
  obtain ⟨I,e,_⟩ := IsClosedImmersion.Spec_iff.mp (inferInstance : IsClosedImmersion i)
  obtain ⟨J, fin, U, cov, dis, opn⟩ := quotientSheets R K I (p ≫ j ≫ e.hom)
  refine ⟨J,fin,U,cov,dis,fun k => ?_⟩
  have : IsOpenImmersion (((U k).ι ≫ p) ≫ (j ≫ e.hom)) := by
    rw [Category.assoc]
    exact opn k
  exact IsOpenImmersion.of_comp _ (j ≫ e.hom)
 
lemma glueSections (p : Y ⟶ X) {J : Type u} (V : J → X.Opens)
    (cov : TopologicalSpace.IsOpenCover V)
    (dis : ∀ i j (x : X), x ∈ V i → x ∈ V j → i = j)
    (s : ∀ i, (V i).toScheme ⟶ Y) (fac : ∀ i, s i ≫ p = (V i).ι) :
    ∃ t : X ⟶ Y, t ≫ p = 𝟙 X := by
  let C := X.openCoverOfIsOpenCover V cov
  have compat (i j : J) : pullback.fst (V i).ι (V j).ι ≫ s i =
      pullback.snd (V i).ι (V j).ι ≫ s j := by
    by_cases e : i = j
    · subst j
      rw [show pullback.fst (V i).ι (V i).ι = pullback.snd _ _ from
        (cancel_mono (V i).ι).mp pullback.condition]
    apply Scheme.hom_ext_of_forall
    intro x
    have h := congrArg (fun f : pullback (V i).ι (V j).ι ⟶ X => f x)
      (pullback.condition (f := (V i).ι) (g := (V j).ι))
    apply False.elim
    apply e
    apply dis i j ((pullback.fst (V i).ι (V j).ι ≫ (V i).ι) x)
    · exact (pullback.fst (V i).ι (V j).ι x).property
    · dsimp only at h
      rw [h]
      exact (pullback.snd (V i).ι (V j).ι x).property
  refine ⟨C.glueMorphisms s compat, ?_⟩
  apply C.hom_ext
  intro i
  rw [← Category.assoc, C.ι_glueMorphisms, fac, Category.comp_id]
  rfl

lemma splitSheets (p : Y ⟶ X) [IsFinite p] [Surjective p] (h : Sheets p) :
    ∃ t : X ⟶ Y, t ≫ p = 𝟙 X := by
  classical
  obtain ⟨J, fin, U, cov, dis, opn⟩ := h
  let D (j : J) := Set.range ((U j).ι ≫ p)
  have closed (j : J) : IsClosed (D j) := by
    have hc : IsClosed (U j : Set Y) := by
      rw [← isOpen_compl_iff]
      have eq : (U j : Set Y)ᶜ = ⋃ k : {k // k ≠ j}, (U k : Set Y) := by
        ext y
        rw [Set.mem_compl_iff, Set.mem_iUnion]
        constructor
        · intro hy
          have ht : y ∈ ⨆ k, U k := by rw [cov]; trivial
          obtain ⟨k,hk⟩ := TopologicalSpace.Opens.mem_iSup.mp ht
          exact ⟨⟨k,fun e => hy (e ▸ hk)⟩,hk⟩
        · rintro ⟨k,hk⟩ hj
          exact (disjoint_iff_inf_le.mp (dis k.property)) (show y ∈ U k ⊓ U j from ⟨hk,hj⟩)
      rw [eq]
      exact isOpen_iUnion fun k => (U k).isOpen
    have eq : D j = p '' (U j : Set Y) := by
      rw [← (U j).range_ι, ← Set.range_comp]
      rfl
    rw [eq]
    exact p.isClosedMap _ hc
  let pattern (x : X) : Set J := {j | x ∈ D j}
  let A := Set.range pattern
  have present (a : A) : ∃ j, j ∈ a.val := by
    obtain ⟨_,x,rfl⟩ := a
    obtain ⟨y,rfl⟩ := p.surjective x
    have ht : y ∈ ⨆ k, U k := by rw [cov]; trivial
    obtain ⟨k,hk⟩ := TopologicalSpace.Opens.mem_iSup.mp ht
    exact ⟨k,⟨⟨y,hk⟩,rfl⟩⟩
  choose k hk using present
  have opened (a : A) : IsOpen {x | pattern x = a.val} := by
    have eq : {x | pattern x = a.val} = ⋂ j : J, if j ∈ a.val then D j else (D j)ᶜ := by
      ext x
      rw [Set.mem_ofPred_eq, Set.ext_iff, Set.mem_iInter]
      apply forall_congr'
      intro j
      by_cases hj : j ∈ a.val <;> simp [hj,pattern]
    rw [eq]
    apply isOpen_iInter_of_finite
    intro j
    split
    · exact ((U j).ι ≫ p).isOpenEmbedding.isOpen_range
    · exact (closed j).isOpen_compl
  let V (a : A) : X.Opens := ⟨_,opened a⟩
  have sub (a : A) : Set.range (V a).ι ⊆ D (k a) := by
    rw [(V a).range_ι]
    intro x hx
    change pattern x = a.val at hx
    change k a ∈ pattern x
    rw [hx]
    exact hk a
  apply glueSections p V _ _ (fun a => IsOpenImmersion.lift _ _ (sub a) ≫ (U (k a)).ι)
  · intro a
    rw [Category.assoc,IsOpenImmersion.lift_fac]
  · apply TopologicalSpace.IsOpenCover.mk
    apply top_unique
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨pattern x,x,rfl⟩,rfl⟩
  · intro a b x ha hb
    exact Subtype.ext (Eq.trans (Eq.symm (show pattern x = a.val from ha)) hb)

open Opposite GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.Etale.Derived
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard

lemma pointOfCover {U : X.Etale} (S : Sieve U) (h : S ∈ X.smallEtaleTopology U)
    (x : U.left) : ∃ (V : X.Etale) (a : V ⟶ U) (y : V.left), S a ∧ a.left y = x := by
  obtain ⟨J,V,f,rfl⟩ := S.exists_eq_ofArrows
  have hc := (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mp h
  obtain ⟨j,y,hy⟩ := Set.mem_iUnion.mp (hc.ge (Set.mem_univ x))
  exact ⟨V j,f j,y,Sieve.ofArrows_mk _ _ j,hy⟩

variable {Λ : Type u} [CommRing Λ]
abbrev Sec (F : ModSheaf X Λ) (V : X.Etale) := F.obj.obj (op V)
abbrev ev (Λ : Type u) [CommRing Λ] (V : X.Etale) :=
  inclusion (ModuleCat.{u} Λ) X ⋙ atObject (ModuleCat.{u} Λ) V

/- For a cocycle z, the solutions of d t = z form a torsor under the constant kernel. -/
section Fiber
variable {A B : ModSheaf X Λ} (d : A ⟶ B) (z : Sec B (identityObject X))

abbrev toId (V : X.Etale) : V ⟶ identityObject X :=
  MorphismProperty.Over.homMk V.hom (Category.comp_id _) trivial

abbrev value (V : X.Etale) := B.obj.map (toId V).op z

lemma value_res {U V : X.Etale} (a : U ⟶ V) :
    B.obj.map a.op (value z V) = value z U := by
  have e : a ≫ toId V = toId U := by
    apply MorphismProperty.Over.Hom.ext
    exact MorphismProperty.Over.w a
  unfold value
  rw [← ConcreteCategory.comp_apply,← B.obj.map_comp,← op_comp,e]

def fiber : Subfunctor (A.obj ⋙ forget (ModuleCat.{u} Λ)) where
  obj U := {x | d.hom.app U x = value z U.unop}
  map {U V} f := by
    intro x hx
    change d.hom.app U x = _ at hx
    change d.hom.app V (A.obj.map f x) = _
    rw [← ConcreteCategory.comp_apply,d.hom.naturality,ConcreteCategory.comp_apply,hx]
    exact value_res z f.unop

def fiberSheaf : SetSheaf X := by
  refine ⟨(fiber d z).toFunctor,(isSheaf_iff_isSheaf_of_type _ _).mpr ?_⟩
  have hs := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((sheafCompose X.smallEtaleTopology (forget (ModuleCat.{u} Λ))).obj A).property
  apply ((fiber d z).isSheaf_iff hs).mpr
  intro U s h
  change d.hom.app U s = value z U.unop
  apply B.isSeparated _ _ h
  intro Y f hf
  rw [value_res,← ConcreteCategory.comp_apply,← d.hom.naturality,ConcreteCategory.comp_apply]
  exact hf

abbrev Sol (U : X.Etale) := (fiberSheaf d z).obj.obj (op U)

lemma localSol {D : ModSheaf X Λ} (g : B ⟶ D) {w : d ≫ g = 0}
    (ex : (ShortComplex.mk d g w).Exact) (hz : g.hom.app _ z = 0) (x : X) :
    ∃ (U : X.Etale) (y : U.left), U.hom y = x ∧ Nonempty (Sol d z U) := by
  let T := identityObject X
  let p := kernel.lift g d w
  have ep : Epi p := ex.epi_kernelLift
  have ls : Sheaf.IsLocallySurjective p := (Sheaf.isLocallySurjective_iff_epi' _ p).mpr ep
  have e := (ShortComplex.exact_kernel g).map_of_mono_of_preservesKernel (ev Λ T)
    (inferInstanceAs (Mono (kernel.ι g))) (by dsimp [ev, inclusion, atObject]; infer_instance)
  obtain ⟨b,hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp e z hz
  change (kernel.ι g).hom.app (op T) b = z at hb
  obtain ⟨U,a,y,⟨t,ht⟩,hy⟩ := pointOfCover _ (Presheaf.imageSieve_mem
    X.smallEtaleTopology p.hom (U := op T) b) x
  have ha : a = toId U := by
    apply MorphismProperty.Over.Hom.ext
    simpa [T,identityObject] using MorphismProperty.Over.w a
  subst a
  refine ⟨U,y,hy,⟨⟨t,?_⟩⟩⟩
  change d.hom.app (op U) t = B.obj.map (toId U).op z
  have eq := ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun q : A ⟶ B => q.hom) (show p ≫ kernel.ι g = d from kernel.lift_ι _ _ _)) (op U)) t
  change (kernel.ι g).hom.app (op U) (p.hom.app (op U) t) = d.hom.app (op U) t at eq
  rw [← eq,ht,← ConcreteCategory.comp_apply,(kernel.ι g).hom.naturality,
    ConcreteCategory.comp_apply,hb]

variable {M : ModuleCat.{u} Λ} (i : (constantMod X Λ).obj M ⟶ A)
    (w : i ≫ d = 0) (ex : (ShortComplex.mk i d w).Exact) [Mono i]

def translate {V : X.Etale} (t : Sol d z V) (a : Sec ((constantMod X Λ).obj M) V) :
    Sol d z V :=
  ⟨i.hom.app _ a + (show Sec A V from t.val), by
    have eq := ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun q : (constantMod X Λ).obj M ⟶ B => q.hom) w) (op V)) a
    change d.hom.app _ (i.hom.app _ a) = 0 at eq
    change d.hom.app (op V) _ = _
    rw [map_add,eq,zero_add]
    exact t.property⟩

include ex in
lemma simplyTransitive {V : X.Etale} (t : Sol d z V) :
    Function.Bijective (translate d z i w t) := by
  have e := ex.map_of_mono_of_preservesKernel (ev Λ V) (inferInstanceAs (Mono i))
    (by dsimp [ev,inclusion,atObject]; infer_instance)
  constructor
  · intro a b h
    apply (ModuleCat.mono_iff_injective _).mp ((ev Λ V).map_mono i)
    exact add_right_cancel (congrArg (fun x : Sol d z V => (show Sec A V from x.val)) h)
  · intro s
    have h : d.hom.app (op V) ((show Sec A V from s.val) - (show Sec A V from t.val)) = 0 := by
      rw [map_sub, show d.hom.app _ s.val = value z V from s.property,
        show d.hom.app _ t.val = value z V from t.property, sub_self]
    obtain ⟨a,ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp e _ h
    exact ⟨a,Subtype.ext (eq_sub_iff_add_eq.mp ha)⟩

include ex in
lemma fiberConstant [Finite M]
    (loc : ∀ x : X, ∃ (U : X.Etale) (y : U.left), U.hom y = x ∧ Nonempty (Sol d z U)) :
    finiteLocallyConstantSet (fiberSheaf d z) := by
  intro x
  obtain ⟨U,y,hy,⟨s⟩⟩ := loc x
  let F := (constantMod X Λ).obj M
  have : X.smallEtaleTopology.PreservesSheafification (forget (ModuleCat.{u} Λ)) := by
    constructor
    intro P Q f hf
    have := hf.isLocallyInjective
    have := hf.isLocallySurjective
    exact X.smallEtaleTopology.W_of_isLocallyBijective (Functor.whiskerRight f (forget (ModuleCat.{u} Λ)))
  let E := (constantCommuteCompose X.smallEtaleTopology (forget (ModuleCat.{u} Λ))).app M
  let e : (Over.forget U).op ⋙ (F.obj ⋙ forget (ModuleCat.{u} Λ)) ≅
      (Over.forget U).op ⋙ (fiberSheaf d z).obj :=
    NatIso.ofComponents (fun V => (Equiv.ofBijective _
      (simplyTransitive d z i w ex ((fiberSheaf d z).obj.map V.unop.hom.op s))).toIso)
      (by
        intro V W f
        ext a
        apply Subtype.ext
        change i.hom.app (op W.unop.left) (F.obj.map f.unop.left.op a) +
          A.obj.map W.unop.hom.op s.val =
          A.obj.map f.unop.left.op (i.hom.app (op V.unop.left) a + A.obj.map V.unop.hom.op s.val)
        rw [map_add,← ConcreteCategory.comp_apply,i.hom.naturality,
          ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply (f := A.obj.map V.unop.hom.op),
          ← A.obj.map_comp,← op_comp,Over.w])
  exact ⟨U,y,hy,M,inferInstance,⟨e.symm ≪≫ Functor.isoWhiskerLeft (Over.forget U).op
    ((sheafToPresheaf _ _).mapIso E)⟩⟩
end Fiber

include K in
lemma globalSol [IsAffine X] (i : Z ⟶ Spec (.of R)) [IsClosedImmersion i]
    (j : X ⟶ Z) [IsOpenImmersion j] (F : SetSheaf X)
    (h : finiteLocallyConstantSet F)
    (loc : ∀ x : X, ∃ (U : X.Etale) (y : U.left), U.hom y = x ∧
      Nonempty (F.obj.obj (op U))) :
    Nonempty (F.obj.obj (op (identityObject X))) := by
  have := EtaLocSys.subcanonical X
  obtain ⟨⟨V,hV⟩,⟨e⟩⟩ := (EtaLocSys.classification X F).mp h
  have : IsFinite V.hom := hV
  have : Surjective V.hom := by
    constructor
    intro x
    obtain ⟨U,y,hy,⟨t⟩⟩ := loc x
    let a : U ⟶ V := e.inv.hom.app (op U) t
    refine ⟨a.left y, ?_⟩
    change (a.left ≫ V.hom) y = x
    rwa [MorphismProperty.Over.w]
  have : IsAffine ((𝟭 Scheme).obj V.left) := isAffine_of_isAffineHom (Y := X) V.hom
  obtain ⟨s,hs⟩ := splitSheets V.hom (affineSheets R K i j V.hom)
  let a : identityObject X ⟶ V := MorphismProperty.Over.homMk s hs trivial
  exact ⟨e.hom.hom.app _ a⟩

include K in
lemma one [IsAffine X] (i : Z ⟶ Spec (.of R)) [IsClosedImmersion i]
    (j : X ⟶ Z) [IsOpenImmersion j] (M : ModuleCat.{u} Λ) [Finite M] :
    IsZero ((H (ModuleCat.{u} Λ) X 1).obj ((constantMod X Λ).obj M)) := by
  let I := InjectiveResolution.of ((constantMod X Λ).obj M)
  let G := sections (ModuleCat.{u} Λ) X
  apply IsZero.of_iso _ (EtaCech.resolutionIso G I 1)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro z hz
  let d := I.cocomplex.d 0 1
  have loc := localSol d z (I.cocomplex.d 1 2) (I.exact_succ 0) hz
  have hc := fiberConstant d z (I.ι.f 0) _ I.exact₀ loc
  obtain ⟨t⟩ := globalSol R K i j _ hc loc
  refine ⟨t.val, ?_⟩
  have ht : d.hom.app (op (identityObject X)) t.val = value z _ := t.property
  have e : toId (identityObject X) = 𝟙 _ := by apply MorphismProperty.Over.Hom.ext; rfl
  unfold value at ht
  rw [e,op_id,CategoryTheory.Functor.map_id] at ht
  exact ht

def terminalId (X : Scheme.{u}) : IsTerminal (identityObject X) :=
  IsTerminal.ofUniqueHom toId (by
    intro V a
    apply MorphismProperty.Over.Hom.ext
    simpa [identityObject] using MorphismProperty.Over.w a)

def constPull {c : continuousChange.{u}} (s : Derived.System (ModuleCat.{u} Λ) c)
    (f : Y ⟶ X) :
    constantMod X Λ ⋙ inverseImage (ModuleCat.{u} Λ) f ≅ constantMod Y Λ :=
  ((constantSheafAdj _ _ (terminalId X)).comp (s.adj f)).leftAdjointUniq
    ((constantSheafAdj _ _ (terminalId Y)).ofNatIsoRight
      (sectionsIso (ModuleCat.{u} Λ) c f).symm)

abbrev Coh (F : ModSheaf X Λ) (q : ℕ) := (classes (ModuleCat.{u} Λ) X q).obj F

lemma atOpen (M : ModuleCat.{u} Λ) (q : ℕ) (U : X.Etale)
    (h : IsZero ((H (ModuleCat.{u} Λ) U.left q).obj ((constantMod U.left Λ).obj M))) :
    IsZero ((Coh ((constantMod X Λ).obj M) q).obj (op U)) := by
  let c : continuousChange.{u} := EtaImages.continuity.{u}.1
  obtain ⟨s⟩ := (EtaDerived.systems.2.2.2 c).2 Λ
  let e := EtaSlice.evalIso _ c s (EtaImages.modules Λ).2 U q
  exact h.of_iso (e.app _ ≪≫ (H _ U.left q).mapIso ((constPull s U.hom).app M))

lemma emptyCoh (F : ModSheaf X Λ) (q : ℕ) (U : X.Etale) (h : IsEmpty U.left) :
    IsZero ((Coh F (q+1)).obj (op U)) := by
  let I := InjectiveResolution.of F
  apply IsZero.of_iso _ (EtaCech.atIso I U (q+1))
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff' _ q _ (q+2) (by simp) (by simp)]
  apply (ShortComplex.moduleCat_exact_iff _).mpr
  intro z _
  refine ⟨0, ?_⟩
  let k : ∀ _ : Empty, U ⟶ U := fun _ => 𝟙 _
  have hk := (Scheme.ofArrows_mem_smallEtaleTopology_iff k).2 (by ext x; exact isEmptyElim x)
  apply (I.cocomplex.X (q+1)).isSeparated _ _ hk
  rintro W g ⟨Z,l,r,⟨a⟩,e⟩
  exact a.elim

abbrev obj (U : X.Opens) : X.Etale := Scheme.Etale.mk U.ι

def inc {U V : X.Opens} (h : U ≤ V) : obj U ⟶ obj V :=
  MorphismProperty.Over.homMk (X.homOfLE h) (X.homOfLE_ι h) trivial

lemma compId {U V : X.Etale} (a : U ⟶ V) : a ≫ toId V = toId U := by
  apply MorphismProperty.Over.Hom.ext
  exact MorphismProperty.Over.w a

lemma down {S : Sieve (identityObject X)} {U V : X.Opens} (h : U ≤ V)
    (hv : S (toId (obj V))) : S (toId (obj U)) := by
  rw [← compId (inc h)]
  exact S.downward_closed hv _

include K in
lemma localBasic [IsAffine X] (i : Z ⟶ Spec (.of R)) [IsClosedImmersion i]
    (j : X ⟶ Z) [IsOpenImmersion j] (S : Sieve (identityObject X))
    (hs : S ∈ X.smallEtaleTopology _) (x : X) :
    ∃ f : Γ(X,⊤), S (toId (obj (X.basicOpen f))) ∧ x ∈ X.basicOpen f := by
  obtain ⟨U,a,y,ha,hx⟩ := pointOfCover S hs x
  let C := U.left.affineCover
  obtain ⟨k,t,ht⟩ := C.exists_eq y
  obtain ⟨J,_,W,cov,_,opn⟩ := affineSheets R K i j (C.f k ≫ U.hom)
  have hw : t ∈ ⨆ l, W l := by rw [cov]; trivial
  obtain ⟨l,hl⟩ := TopologicalSpace.Opens.mem_iSup.mp hw
  let p := (W l).ι ≫ C.f k ≫ U.hom
  have hp : x ∈ p.opensRange := by
    refine ⟨⟨t,hl⟩, ?_⟩
    change U.hom (C.f k t) = x
    rw [ht]
    have e' : a = toId U := (terminalId X).hom_ext _ _
    subst a
    exact hx
  obtain ⟨f,hf,hfx⟩ := (isAffineOpen_top X).exists_basicOpen_le ⟨x,hp⟩ trivial
  refine ⟨f,?_,hfx⟩
  let b := IsOpenImmersion.lift p (X.basicOpen f).ι (by rw [Scheme.Opens.range_ι]; exact hf)
  let c : obj (X.basicOpen f) ⟶ U := MorphismProperty.Over.homMk
    (b ≫ (W l).ι ≫ C.f k) (by
      rw [Category.assoc,Category.assoc]
      exact IsOpenImmersion.lift_fac _ _ _) trivial
  rw [show toId (obj (X.basicOpen f)) = c ≫ a from (terminalId X).hom_ext _ _]
  exact S.downward_closed ha _

lemma pullbackOpen {U V W : X.Etale} (a : V ⟶ U) (b : W ⟶ U)
    [IsOpenImmersion U.hom] [IsAffine U.left] [IsAffine V.left] [IsAffine W.left]
    [IsOpenImmersion V.hom] [IsOpenImmersion W.hom] :
    IsAffine (pullback a b).left ∧ IsOpenImmersion (pullback a b).hom := by
  have sq : IsPullback (pullback.fst a b).left (pullback.snd a b).left a.left b.left :=
    ((IsPullback.of_hasPullback a b).map (Scheme.Etale.forget X)).map (Over.forget X)
  have : IsOpenImmersion (b.left ≫ U.hom) := by rw [MorphismProperty.Over.w]; infer_instance
  have : IsOpenImmersion b.left := IsOpenImmersion.of_comp _ U.hom
  have : IsOpenImmersion (pullback.fst a b).left :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) sq.flip inferInstance
  refine ⟨IsAffine.of_isIso sq.isoPullback.hom,?_⟩
  rw [← MorphismProperty.Over.w (pullback.fst a b)]
  infer_instance

lemma joint {A B C : ModuleCat.{u} Λ} (a : A ⟶ B) (b : A ⟶ C)
    (m : Mono (biprod.lift a b)) (x y : A) (ha : a x = a y) (hb : b x = b y) : x = y := by
  apply (ModuleCat.mono_iff_injective _).mp m
  have eq : biprod.lift a b = a ≫ biprod.inl + b ≫ biprod.inr := by
    apply biprod.hom_ext <;> simp
  rw [eq]
  simp [ModuleCat.hom_add,ha,hb]

instance monoInc {U V : X.Opens} (h : U ≤ V) : Mono (inc h) where
  right_cancellation := by
    intro W f g he
    apply MorphismProperty.Over.Hom.ext
    apply (cancel_mono U.ι).mp
    exact (MorphismProperty.Over.w f).trans (MorphismProperty.Over.w g).symm

instance openObj (U : X.Opens) : IsOpenImmersion (obj U).hom := inferInstanceAs (IsOpenImmersion U.ι)

lemma mvStep (F : ModSheaf X Λ) (mv : Etale.Cech.mv F) (n : ℕ)
    (ih : ∀ T : X.Etale, IsAffine T.left → IsOpenImmersion T.hom →
      IsZero ((Coh F n).obj (op T)))
    (x y : (Coh F (n+1)).obj (op (identityObject X)))
    {U V W : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (a : V ≤ U) (b : W ≤ U) (cov : U ≤ V ⊔ W)
    (hv : Presheaf.equalizerSieve x y (toId (obj V)))
    (hw : Presheaf.equalizerSieve x y (toId (obj W))) :
    Presheaf.equalizerSieve x y (toId (obj U)) := by
  have hc : Set.range (inc a).left ∪ Set.range (inc b).left = Set.univ := by
    apply Set.eq_univ_of_forall
    intro t
    change U at t
    rcases cov t.property with h|h
    · exact Or.inl ⟨⟨t.val,h⟩,Subtype.ext (X.homOfLE_apply a _)⟩
    · exact Or.inr ⟨⟨t.val,h⟩,Subtype.ext (X.homOfLE_apply b _)⟩
  have : IsAffine (obj U).left := hU
  have : IsAffine (obj V).left := hV
  have : IsAffine (obj W).left := hW
  obtain ⟨haf,hop⟩ := pullbackOpen (inc a) (inc b)
  obtain ⟨δ,_,_,_,he⟩ := (mv (inc a) (inc b) hc).2 n
  have m := he.mono_g ((ih _ haf hop).eq_zero_of_src δ)
  let P := Coh F (n+1)
  apply joint (P.map (inc a).op) (P.map (inc b).op) m
  · rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← P.map_comp,← op_comp,compId]
    exact hv
  · rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← P.map_comp,← op_comp,compId]
    exact hw

include K in
/- The ideal of principal opens killing a class is closed under addition by Mayer–Vietoris. -/
lemma higherStep [IsAffine X] (i : Z ⟶ Spec (.of R)) [IsClosedImmersion i]
    (j : X ⟶ Z) [IsOpenImmersion j] (F : ModSheaf X Λ) (n : ℕ)
    (mv : Etale.Cech.mv F)
    (ih : ∀ T : X.Etale, IsAffine T.left → IsOpenImmersion T.hom →
      IsZero ((Coh F n).obj (op T)))
    (empty : ∀ T : X.Etale, IsEmpty T.left → IsZero ((Coh F (n+1)).obj (op T)))
    (loc : ∀ x : (Coh F (n+1)).obj (op (identityObject X)),
      Presheaf.equalizerSieve x 0 ∈ X.smallEtaleTopology _) :
    IsZero ((Coh F (n+1)).obj (op (identityObject X))) := by
  apply ModuleCat.isZero_iff_subsingleton.mpr
  suffices h : ∀ x : (Coh F (n+1)).obj (op (identityObject X)), x = 0 from
    ⟨fun x y => (h x).trans (h y).symm⟩
  intro x
  let S := Presheaf.equalizerSieve x 0
  let D := fun f : Γ(X,⊤) => X.basicOpen f
  let I : Ideal Γ(X,⊤) := {
    carrier := {f | S (toId (obj (D f)))}
    zero_mem' := by
      have e : IsEmpty (obj (D 0)).left := by
        change IsEmpty (X.basicOpen (0 : Γ(X,⊤))).toScheme
        rw [Scheme.basicOpen_zero]
        exact ⟨fun t => t.property⟩
      have := ModuleCat.isZero_iff_subsingleton.mp (empty _ e)
      exact Subsingleton.elim ((Coh F (n+1)).map (toId (obj (D 0))).op x) _
    smul_mem' := by
      intro r f hf
      apply down (S := S) (V := D f) _ hf
      change X.basicOpen (r*f) ≤ _
      rw [Scheme.basicOpen_mul]
      exact inf_le_right
    add_mem' := by
      intro f g hf hg
      have e (r s : Γ(X,⊤)) : D (r*s) = D r ⊓ D s := X.basicOpen_mul _ _
      have a : D (f*(f+g)) ≤ D (f+g) := (e _ _).le.trans inf_le_right
      have b : D (g*(f+g)) ≤ D (f+g) := (e _ _).le.trans inf_le_right
      apply mvStep F mv n ih x 0 ((isAffineOpen_top X).basicOpen (f+g))
        ((isAffineOpen_top X).basicOpen (f*(f+g))) ((isAffineOpen_top X).basicOpen (g*(f+g))) a b
      · change D (f+g) ≤ D (f*(f+g)) ⊔ D (g*(f+g))
        rw [e,e,← inf_sup_right]
        exact le_inf (X.basicOpen_add_le f g) le_rfl
      · exact down ((e f (f+g)).le.trans inf_le_left) hf
      · exact down ((e g (f+g)).le.trans inf_le_left) hg }
  have ht : Ideal.span (I : Set Γ(X,⊤)) = ⊤ := by
    apply (isAffineOpen_top X).iSup_basicOpen_eq_self_iff.mp
    apply top_unique
    intro t _
    obtain ⟨f,hf,h⟩ := localBasic R K i j S (loc x) t
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f,hf⟩,h⟩
  rw [Ideal.span_eq] at ht
  have h : S (toId (obj (X.basicOpen (1 : Γ(X,⊤))))) :=
    (show (1 : Γ(X,⊤)) ∈ I by rw [ht]; trivial)
  rw [Scheme.basicOpen_one] at h
  let a : identityObject X ⟶ obj ⊤ := MorphismProperty.Over.homMk
    (IsOpenImmersion.lift (⊤ : X.Opens).ι (𝟙 X) (by simp)) (IsOpenImmersion.lift_fac _ _ _) trivial
  have hh := S.downward_closed h a
  rw [(terminalId X).hom_ext (a ≫ _) (𝟙 _)] at hh
  change (Coh F (n+1)).map (𝟙 _).op x = (Coh F (n+1)).map (𝟙 _).op 0 at hh
  simpa using hh

include K in
lemma vanish (i : Z ⟶ Spec (.of R)) [IsClosedImmersion i]
    (M : ModuleCat.{u} Λ) [Finite M] (n : ℕ)
    (j : X ⟶ Z) [IsOpenImmersion j] [IsAffine X] :
    IsZero ((H (ModuleCat.{u} Λ) X (n+1)).obj ((constantMod X Λ).obj M)) := by
  induction n generalizing X with
  | zero => exact one R K i j M
  | succ n ih =>
    let F := (constantMod X Λ).obj M
    let E := EtaSlice.higherPost (inclusion (ModuleCat.{u} Λ) X)
      (atObject _ (identityObject X)) (n+2)
    apply IsZero.of_iso _ (E.app F)
    apply higherStep R K i j F (n+1) (EtaCech.mayerVietorisMod Λ X F)
    · intro T haf hop
      exact atOpen M _ T (ih (T.hom ≫ j))
    · exact emptyCoh F _
    · exact EtaSlice.vanishingMod Λ X _ (by omega) F _

theorem absoluteClosed : Specs.GeoVolumeTwo.EtaAbsoluteClosed.absoluteClosed.{u} := by
  intro R K _ _ _ _ _ _ _ Z X i _ j _ _ Λ _ M _ q hq
  cases q with
  | zero => exact (Nat.lt_irrefl 0 hq).elim
  | succ n => exact vanish R K i M n j

end GeoVolumeTwo.EtaAbsoluteClosed
