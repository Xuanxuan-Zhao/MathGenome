import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesModules
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DES01
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DesModulesLocal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DesModulesOpen
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules
universe u t
noncomputable section
namespace GeoVolumeTwo.DesModules
open Descent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 2500

variable {X Y Z S : Scheme.{u}}

/-- None allows the finite rank to vary from one neighbourhood to the next. -/
def Frames (d : Option ℕ) (M : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ n : ℕ, (∀ r ∈ d, n = r) ∧
    Nonempty (M.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf)
      (ULift.{u} (Fin n)))

variable {d : Option ℕ} {M N : X.Modules}

lemma frames_none : Frames none M ↔ IsFiniteLocallyFree M := by
  constructor
  · intro h x
    obtain ⟨U,hx,n,_,e⟩ := h x
    exact ⟨U,hx,n,e⟩
  · intro h x
    obtain ⟨U,hx,n,e⟩ := h x
    exact ⟨U,hx,n,by simp,e⟩

lemma frames_some (r : ℕ) : Frames (some r) M ↔ IsLocallyFreeOfRank M r := by
  constructor
  · intro h x
    obtain ⟨U,hx,n,hn,e⟩ := h x
    obtain rfl := hn r rfl
    exact ⟨U,hx,e⟩
  · intro h x
    obtain ⟨U,hx,e⟩ := h x
    exact ⟨U,hx,r,by simp,e⟩

lemma Frames.iso (h : Frames d M) (e : N ≅ M) : Frames d N := by
  intro x
  obtain ⟨U,hx,n,hn,⟨a⟩⟩ := h x
  exact ⟨U,hx,n,hn,⟨(restrictFunctor U.ι).mapIso e ≪≫ a⟩⟩

lemma Frames.pull (h : Frames d M) (f : Y ⟶ X) : Frames d ((modulePullback f).obj M) := by
  intro y
  obtain ⟨U,hy,n,hn,⟨e⟩⟩ := h (f y)
  refine ⟨f ⁻¹ᵁ U,hy,n,hn,⟨?_⟩⟩
  exact (restrictFunctorIsoPullback (f ⁻¹ᵁ U).ι).app _ ≪≫
    (pullbackComp (f ⁻¹ᵁ U).ι f).app M ≪≫
    (pullbackCongr (morphismRestrict_ι f U).symm).app M ≪≫
    (pullbackComp (f ∣_ U) U.ι).symm.app M ≪≫
    (modulePullback (f ∣_ U)).mapIso ((restrictFunctorIsoPullback U.ι).symm.app M ≪≫ e) ≪≫
    SheafOfModules.pullbackObjFreeIso (f ∣_ U).toRingCatSheafHom _

lemma Frames.qc (h : Frames d M) : IsQuasicoherent M := by
  classical
  choose V hx n _ he using h
  have hc : TopologicalSpace.IsOpenCover V :=
    top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x,hx x⟩
  have localQC (x : X) :
      ((SheafOfModules.overFunctor X.ringCatSheaf (V x)).obj M).IsQuasicoherent := by
    let U := V x
    let G := (overEquiv U).inverse
    let a := (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm
    let b := (overEquiv U).unitIso.app ((SheafOfModules.overFunctor X.ringCatSheaf U).obj M) ≪≫
      G.mapIso ((overFunctorEquiv U).app M ≪≫ (he x).some) ≪≫
      (SheafOfModules.mapFreeIso G (ULift.{u} (Fin (n x))) a).symm
    exact (SheafOfModules.isQuasicoherent (X.ringCatSheaf.over U)).prop_of_iso b.symm inferInstance
  exact SheafOfModules.IsQuasicoherent.of_coversTop M V ((Opens.coversTop_iff X V).mpr hc)

lemma frames_local (h : ∀ x : X, ∃ (Y : Scheme.{u}) (j : Y ⟶ X) (_ : IsOpenImmersion j)
    (y : Y), j y = x ∧ Frames d ((modulePullback j).obj M)) : Frames d M := by
  intro x
  obtain ⟨Y,j,hj,y,rfl,hF⟩ := h x
  obtain ⟨V,hy,n,hn,⟨a⟩⟩ := hF y
  let g := V.ι ≫ j
  let U := g.opensRange
  have eq : Set.range g = Set.range U.ι := U.range_ι.symm
  let k := (IsOpenImmersion.isoOfRangeEq g U.ι eq).inv
  have hk : k ≫ g = U.ι := IsOpenImmersion.isoOfRangeEq_inv_fac g U.ι eq
  refine ⟨U,⟨⟨y,hy⟩,rfl⟩,n,hn,⟨?_⟩⟩
  exact (restrictFunctorIsoPullback U.ι).app M ≪≫
    (pullbackCongr hk.symm).app M ≪≫ (pullbackComp k g).symm.app M ≪≫
    (modulePullback k).mapIso ((pullbackComp V.ι j).symm.app M ≪≫
      (restrictFunctorIsoPullback V.ι).symm.app _ ≪≫ a) ≪≫
    SheafOfModules.pullbackObjFreeIso k.toRingCatSheafHom _

open private baseChangeTensor from MathGenome.Internal.HomologicalAlgebraDeepening.DerivedFormalization.Descent.DescentCounit

lemma frames_affine {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hf : Flat (Spec.map φ)) (hs : Surjective (Spec.map φ))
    (L : ModuleCat.{u} A)
    (h : Frames d (tilde ((ModuleCat.extendScalars φ.hom).obj L))) :
    Frames d (tilde L) := by
  let := φ.hom.toAlgebra
  have hff : Module.FaithfullyFlat A B :=
    (flat_and_surjective_SpecMap_iff φ).mp ⟨hf,hs⟩
  let E := (ModuleCat.extendScalars φ.hom).obj L
  have hE : IsFiniteLocallyFree (tilde E) := by
    intro x
    obtain ⟨U,hx,n,_,a⟩ := h x
    exact ⟨U,hx,n,a⟩
  obtain ⟨hfin,hpr⟩ := (QCoh.finiteFree B E).mp hE
  let e : E ≃ₗ[B] TensorProduct A B L := baseChangeTensor.{u,u,u} (B := B) L
  have := Module.Finite.equiv e
  have := Module.Projective.of_equiv' e
  obtain ⟨fin,pr⟩ := DerivedFormalization.Descent.finiteProjectiveDescent A B L
  cases d with
  | none => exact frames_none.mpr ((QCoh.finiteFree A L).mpr ⟨fin,pr⟩)
  | some r =>
    refine (frames_some r).mpr ((QCoh.rank A L r).mpr ⟨fin,pr,fun p => ?_⟩)
    obtain ⟨q,hq⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
      ((flat_and_surjective_SpecMap_iff φ).mp ⟨hf,hs⟩)).2 p
    change PrimeSpectrum.comap (algebraMap A B) q = p at hq
    rw [← Module.rankAtStalk_eq, ← hq, ← Module.rankAtStalk_baseChange,
      ← Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_eq]
    exact ((QCoh.rank B E r).mp ((frames_some r).mp h)).2.2 q

lemma frames_spec {A : CommRingCat.{u}} (L : (Spec A).Modules) (hl : IsQuasicoherent L)
    {T : Scheme.{u}} [IsAffine T] (g : T ⟶ Spec A) [Flat g] [Surjective g]
    (h : Frames d ((modulePullback g).obj L)) : Frames d L := by
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (T.isoSpec.inv ≫ g)
  have hf : Flat (Spec.map φ) := by rw [hφ]; infer_instance
  have hs : Surjective (Spec.map φ) := by rw [hφ]; infer_instance
  obtain ⟨bc,_⟩ := QCoh.comparisons.{u}.2.2.2
  have : IsIso L.fromTildeΓ := (QCoh.reconstruction A L).mp hl
  let e := asIso L.fromTildeΓ
  apply Frames.iso _ e.symm
  apply frames_affine φ hf hs
  apply (h.pull T.isoSpec.inv).iso
  exact (bc _ _ φ).symm.app _ ≪≫ (modulePullback (Spec.map φ)).mapIso e ≪≫
    (pullbackCongr hφ).app L ≪≫ (pullbackComp T.isoSpec.inv g).symm.app L

lemma frames_square (j : Y ⟶ X) (f : Z ⟶ X) {W : Scheme.{u}} (p : W ⟶ Y) (q : W ⟶ Z)
    (eq : p ≫ j = q ≫ f) (h : Frames d ((modulePullback f).obj M)) :
    Frames d ((modulePullback p).obj ((modulePullback j).obj M)) :=
  (h.pull q).iso ((pullbackComp p j).app M ≪≫ (pullbackCongr eq).app M ≪≫
    (pullbackComp q f).symm.app M)

/-- A finite affine refinement, retaining its factorization through
the original family even when the latter has a large indexing type. -/
lemma affine_refinement [CompactSpace X]
    (C : Scheme.Cover.{t} (Scheme.propQCPrecoverage @Flat) X) :
    ∃ V : Scheme.AffineCover.{u} (@Flat) X, Finite V.I₀ ∧
      ∀ i : V.cover.I₀, ∃ (j : C.I₀) (q : V.cover.X i ⟶ C.X j),
        IsOpenImmersion q ∧ q ≫ C.f j = V.cover.f i := by
  let E := C.forgetQc.qculift
  have hE : ∀ i, ∃ (j : C.I₀) (q : E.X i ⟶ C.X j),
      IsOpenImmersion q ∧ q ≫ C.f j = E.f i := by
    rintro (i|i)
    · exact ⟨C.forgetQc.idx i,𝟙 _,inferInstance,Category.id_comp _⟩
    · exact ⟨(QuasiCompactCover.uliftHom C.forgetQc.1).s₀ i,𝟙 _,inferInstance,Category.id_comp _⟩
  obtain ⟨V,a,fin,ho⟩ := QuasiCompactCover.exists_hom.{u} E
  refine ⟨V,fin,fun i => ?_⟩
  obtain ⟨j,q,hq,eq⟩ := hE (a.s₀ i)
  have := ho i
  exact ⟨j,a.h₀ i ≫ q,inferInstance,by rw [Category.assoc,eq,a.w₀]⟩

lemma frames_cover {A : CommRingCat.{u}} (L : (Spec A).Modules) (hl : IsQuasicoherent L)
    (C : Scheme.Cover.{t} (Scheme.propQCPrecoverage @Flat) (Spec A))
    (h : ∀ i, Frames d ((modulePullback (C.f i)).obj L)) : Frames d L := by
  obtain ⟨V,fin,fac⟩ := affine_refinement C
  have hV : ∀ i, Frames d ((modulePullback (V.cover.f i)).obj L) := by
    intro i
    obtain ⟨j,q,_,eq⟩ := fac i
    apply ((h j).pull q).iso
    exact (pullbackCongr eq.symm).app L ≪≫ (pullbackComp _ _).symm.app L
  let g := Sigma.desc V.cover.f
  have : Finite V.cover.I₀ := fin
  have (i : V.cover.I₀) : IsAffine (V.cover.X i) := inferInstanceAs (IsAffine (Spec (V.X i)))
  have : IsAffine (∐ V.cover.X) := by infer_instance
  have : Flat g := V.cover.sigma.map_prop default
  have : Surjective g := inferInstanceAs (Surjective (Sigma.desc V.cover.f))
  apply frames_spec L hl g
  apply frames_local
  intro x
  obtain ⟨i,y,rfl⟩ := (sigmaOpenCover V.cover.X).exists_eq x
  refine ⟨_,Sigma.ι V.cover.X i,inferInstance,y,rfl,?_⟩
  apply (hV i).iso
  exact (pullbackComp _ g).app L ≪≫ (pullbackCongr (Sigma.ι_comp_desc V.cover.f i)).app L

lemma frames_fpqc {ι : Type t} {T : ι → Scheme.{u}} (f : ∀ i, T i ⟶ X)
    (hf : Presieve.ofArrows T f ∈ fpqcPrecoverage X) (hm : IsQuasicoherent M)
    (h : ∀ i, Frames d ((modulePullback (f i)).obj M)) : Frames d M := by
  let C : Scheme.Cover.{t} (Scheme.propQCPrecoverage @Flat) X :=
    { I₀ := ι, X := T, f := f, mem₀ := hf }
  apply frames_local
  intro x
  obtain ⟨U,hU,hx,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨y,rfl⟩ : x ∈ Set.range hU.fromSpec := hU.range_fromSpec.symm ▸ hx
  refine ⟨_,hU.fromSpec,inferInstance,y,rfl,?_⟩
  have : M.IsQuasicoherent := hm
  have hr : (M.restrict hU.fromSpec).IsQuasicoherent :=
    inferInstanceAs ((restrictFunctor hU.fromSpec).obj M).IsQuasicoherent
  have hq : IsQuasicoherent ((modulePullback hU.fromSpec).obj M) :=
    (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
      ((restrictFunctorIsoPullback hU.fromSpec).app M)
      hr
  apply frames_cover _ hq (C.pullback₂ hU.fromSpec)
  intro i
  exact frames_square _ (f i) _ (pullback.fst _ _) pullback.condition.symm (h i)

/-- Restrict descent to local frames, using reflection only for the
quasi-coherent sheaf constructed by essential surjectivity. -/
theorem effective_frames (qc : Specs.GeoVolumeTwo.DesModules.quasiCoherent.{u,t})
    (d : Option ℕ) (P : ∀ X : Scheme.{u}, X.Modules → Prop)
    (hp : ∀ {X : Scheme.{u}} (L : X.Modules), Frames d L ↔ P X L) :
    EffectiveModules.{u,t} P := by
  intro ι S T f hf sq tr
  obtain ⟨_,full,ess⟩ := qc f hf sq tr
  refine ⟨fun L h i => (hp _).mp (((hp L).mpr h).pull (f i)),
    fun L K hl hk => full L K ((hp L).mpr hl).qc ((hp K).mpr hk).qc, ?_⟩
  intro D hd
  obtain ⟨L,hL,⟨e⟩⟩ := ess D (fun i => ((hp _).mpr (hd i)).qc)
  refine ⟨L,(hp L).mp (frames_fpqc f hf hL ?_),⟨e⟩⟩
  intro i
  apply ((hp _).mpr (hd i)).iso
  exact { hom := e.hom.hom i
          inv := e.inv.hom i
          hom_inv_id := congrArg (fun a => a.hom i) e.hom_inv_id
          inv_hom_id := congrArg (fun a => a.hom i) e.inv_hom_id }

theorem finite_of_qc (qc : Specs.GeoVolumeTwo.DesModules.quasiCoherent.{u,t}) :
    Specs.GeoVolumeTwo.DesModules.finiteLocallyFree.{u,t} :=
  effective_frames qc none (fun _ => IsFiniteLocallyFree) (fun _ => frames_none)

theorem fixed_of_qc (qc : Specs.GeoVolumeTwo.DesModules.quasiCoherent.{u,t}) :
    Specs.GeoVolumeTwo.DesModules.fixedRank.{u,t} :=
  fun r => effective_frames qc (some r) (fun _ M => IsLocallyFreeOfRank M r)
    (fun _ => frames_some r)

lemma pull_qc (f : Y ⟶ X) (hm : IsQuasicoherent M) :
    IsQuasicoherent ((modulePullback f).obj M) := by
  have aux (y : Y) : ∃ (U : X.Opens) (V : Y.Opens), IsAffineOpen U ∧
      IsAffineOpen V ∧ y ∈ V ∧ V ≤ f ⁻¹ᵁ U := by
    obtain ⟨U,hU,hx,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
      (show f y ∈ (⊤ : X.Opens) from trivial)
    obtain ⟨V,hV,hy,le⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
      (show y ∈ f ⁻¹ᵁ U from hx)
    exact ⟨U,V,hU,hV,hy,le⟩
  choose U V hU hV hv le using aux
  have test := QCoh.coordinates.{u}.2.2
  apply (test Y _).1.mpr
  refine ⟨Y,V,top_unique fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y,hv y⟩,hV,?_⟩
  intro y
  let φ := f.appLE (U y) (V y) (le y)
  let L := M.restrict (hU y).fromSpec
  let A := moduleSpecΓFunctor.obj L
  have : IsIso L.fromTildeΓ := (test X M).2.mp hm _ (hU y)
  obtain ⟨bc,_⟩ := QCoh.comparisons.{u}.2.2.2
  refine ⟨(ModuleCat.extendScalars φ.hom).obj A,⟨?_⟩⟩
  exact (bc _ _ φ).symm.app A ≪≫ (modulePullback (Spec.map φ)).mapIso
    (asIso L.fromTildeΓ ≪≫ (restrictFunctorIsoPullback (hU y).fromSpec).app M) ≪≫
    (pullbackComp (Spec.map φ) (hU y).fromSpec).app M ≪≫
    (pullbackCongr (IsAffineOpen.SpecMap_appLE_fromSpec f (hU y) (hV y) (le y))).app M ≪≫
    (pullbackComp (hV y).fromSpec f).symm.app M ≪≫
    (restrictFunctorIsoPullback (hV y).fromSpec).symm.app _

section Faithfulness
open scoped TensorProduct ChangeOfRings

lemma map_eq_of_iso {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    {L K : C} {a b : L ⟶ K} (e : F ≅ G) (h : G.map a = G.map b) : F.map a = F.map b := by
  apply (cancel_mono (e.hom.app K)).mp
  rw [e.hom.naturality,e.hom.naturality,h]

lemma map_ext_open {a b : M ⟶ N}
    (h : ∀ x : X, ∃ (Y : Scheme.{u}) (j : Y ⟶ X) (_ : IsOpenImmersion j)
      (y : Y), j y = x ∧ (modulePullback j).map a = (modulePullback j).map b) : a = b := by
  have hs (x : X) : (TopCat.Presheaf.stalkFunctor Ab x).map a.mapPresheaf =
      (TopCat.Presheaf.stalkFunctor Ab x).map b.mapPresheaf := by
    obtain ⟨Y,j,hj,y,rfl,he⟩ := h x
    apply map_eq_of_iso (restrictStalkNatIso j y).symm
    simp only [Functor.comp_map, map_eq_of_iso (restrictFunctorIsoPullback j) he]
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  let F : TopCat.Sheaf Ab X := (SheafOfModules.toSheaf X.ringCatSheaf).obj N
  apply TopCat.Presheaf.section_ext F U
  intro x hx
  exact ((TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx a.mapPresheaf s).symm.trans
    (congrArg (fun z => z (M.presheaf.germ U x hx s)) (hs x))).trans
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx b.mapPresheaf s)

lemma extend_inj {A B : CommRingCat.{u}} (φ : A ⟶ B) (hf : φ.hom.FaithfullyFlat)
    {L K : ModuleCat.{u} A} {a b : L ⟶ K}
    (h : (ModuleCat.extendScalars φ.hom).map a = (ModuleCat.extendScalars φ.hom).map b) :
    a = b := by
  let := φ.hom.toAlgebra
  have : Module.FaithfullyFlat A B := hf
  ext x
  apply sub_eq_zero.mp
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff (A := B) A K (a x - b x)).mp
  rw [TensorProduct.tmul_sub, sub_eq_zero]
  let e := baseChangeTensor.{u,u,u} (B := B) K
  exact congrArg (fun z => e (z ((1 : B) ⊗ₜ[A,φ.hom] x))) h

lemma map_ext_spec {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hf : Flat (Spec.map φ)) (hs : Surjective (Spec.map φ))
    {L K : (Spec A).Modules} (hl : IsQuasicoherent L) (hk : IsQuasicoherent K)
    {a b : L ⟶ K} (h : (modulePullback (Spec.map φ)).map a =
      (modulePullback (Spec.map φ)).map b) : a = b := by
  have : IsIso L.fromTildeΓ := (QCoh.reconstruction A L).mp hl
  have : IsIso K.fromTildeΓ := (QCoh.reconstruction A K).mp hk
  let F := tilde.functor A
  let G := modulePullback (Spec.map φ)
  let e := asIso L.fromTildeΓ
  let i := asIso K.fromTildeΓ
  let l := tilde.fullyFaithfulFunctor (R := A)
  let a' := l.preimage (X := moduleSpecΓFunctor.obj L) (Y := moduleSpecΓFunctor.obj K)
    (e.hom ≫ a ≫ i.inv)
  let b' := l.preimage (X := moduleSpecΓFunctor.obj L) (Y := moduleSpecΓFunctor.obj K)
    (e.hom ≫ b ≫ i.inv)
  have ea : F.map a' = e.hom ≫ a ≫ i.inv := l.map_preimage _
  have eb : F.map b' = e.hom ≫ b ≫ i.inv := l.map_preimage _
  have hh : (F ⋙ G).map a' = (F ⋙ G).map b' := by
    simp only [Functor.comp_map, ea, eb, Functor.map_comp, show G.map a = G.map b from h]
  obtain ⟨bc,_⟩ := QCoh.comparisons.{u}.2.2.2
  have hh' := map_eq_of_iso (bc _ _ φ).symm hh
  have he : a' = b' := extend_inj φ ((flat_and_surjective_SpecMap_iff φ).mp ⟨hf,hs⟩)
    ((tilde.fullyFaithfulFunctor (R := B)).map_injective hh')
  apply (cancel_epi e.hom).mp
  apply (cancel_mono i.inv).mp
  rw [Category.assoc,Category.assoc,← ea,← eb,he]

lemma map_eq_factor {a b : M ⟶ N} {f : Y ⟶ X} {g : Z ⟶ X} (q : Z ⟶ Y)
    (eq : q ≫ f = g) (h : (modulePullback f).map a = (modulePullback f).map b) :
    (modulePullback g).map a = (modulePullback g).map b := by
  subst g
  apply map_eq_of_iso (pullbackComp q f).symm
  exact congrArg (modulePullback q).map h

lemma map_ext_cover {A : CommRingCat.{u}} {L K : (Spec A).Modules}
    (hl : IsQuasicoherent L) (hk : IsQuasicoherent K) {a b : L ⟶ K}
    (C : Scheme.Cover.{t} (Scheme.propQCPrecoverage @Flat) (Spec A))
    (h : ∀ i, (modulePullback (C.f i)).map a = (modulePullback (C.f i)).map b) :
    a = b := by
  obtain ⟨V,fin,fac⟩ := affine_refinement C
  let g := Sigma.desc V.cover.f
  have : Finite V.cover.I₀ := fin
  have (i : V.cover.I₀) : IsAffine (V.cover.X i) := inferInstanceAs (IsAffine (Spec (V.X i)))
  have : IsAffine (∐ V.cover.X) := by infer_instance
  have : Flat g := V.cover.sigma.map_prop default
  have : Surjective g := inferInstanceAs (Surjective (Sigma.desc V.cover.f))
  have hg : (modulePullback g).map a = (modulePullback g).map b := by
    apply map_ext_open
    intro x
    obtain ⟨i,y,rfl⟩ := (sigmaOpenCover V.cover.X).exists_eq x
    refine ⟨_,Sigma.ι V.cover.X i,inferInstance,y,rfl,?_⟩
    obtain ⟨j,q,_,eq⟩ := fac i
    have e := pullbackComp (Sigma.ι V.cover.X i) g ≪≫
      pullbackCongr (Sigma.ι_comp_desc V.cover.f i)
    have hh := map_eq_of_iso (a := a) (b := b) e (map_eq_factor q eq (h j))
    exact hh
  obtain ⟨φ,hφ⟩ := Spec.map_surjective ((∐ V.cover.X).isoSpec.inv ≫ g)
  have hf : Flat (Spec.map φ) := by rw [hφ]; infer_instance
  have hs : Surjective (Spec.map φ) := by rw [hφ]; infer_instance
  exact map_ext_spec φ hf hs hl hk (map_eq_factor _ hφ.symm hg)

lemma map_ext_fpqc {ι : Type t} {T : ι → Scheme.{u}} (f : ∀ i, T i ⟶ X)
    (hf : Presieve.ofArrows T f ∈ fpqcPrecoverage X)
    (hm : IsQuasicoherent M) (hn : IsQuasicoherent N) {a b : M ⟶ N}
    (h : ∀ i, (modulePullback (f i)).map a = (modulePullback (f i)).map b) : a = b := by
  let C : Scheme.Cover.{t} (Scheme.propQCPrecoverage @Flat) X :=
    { I₀ := ι, X := T, f := f, mem₀ := hf }
  apply map_ext_open
  intro x
  obtain ⟨U,hU,hx,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨y,rfl⟩ : x ∈ Set.range hU.fromSpec := hU.range_fromSpec.symm ▸ hx
  refine ⟨_,hU.fromSpec,inferInstance,y,rfl,?_⟩
  apply map_ext_cover (pull_qc _ hm) (pull_qc _ hn) (C.pullback₂ hU.fromSpec)
  intro i
  have e := pullbackComp (pullback.snd (f i) hU.fromSpec) hU.fromSpec
  have hh := map_eq_of_iso (a := a) (b := b) e (map_eq_factor (pullback.fst _ _) pullback.condition (h i))
  exact hh

end Faithfulness

variable {ι : Type t} {T : ι → Scheme.{u}} {f : ∀ i, T i ⟶ X}
  (sq : ∀ i j, ChosenPullback (f i) (f j))
  (tr : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))

lemma restriction_injective (hf : Presieve.ofArrows T f ∈ fpqcPrecoverage X)
    (hm : IsQuasicoherent M) (hn : IsQuasicoherent N) :
    Function.Injective (fun a : M ⟶ N => (restriction modules sq tr).map a) := by
  intro a b h
  exact map_ext_fpqc f hf hm hn fun i => congrArg (fun u => u.hom i) h

universe v
open Pseudofunctor.DescentData'

/-- Equality of compatible maps may be checked on any fpqc refinement.
The original family need not itself be a cover. -/
lemma refinement_ext {κ : Type v} {Z : κ → Scheme.{u}} (g : ∀ j, Z j ⟶ X)
    (hg : Presieve.ofArrows Z g ∈ fpqcPrecoverage X) (α : κ → ι)
    (q : ∀ j, Z j ⟶ T (α j)) (w : ∀ j, q j ≫ f (α j) = g j)
    {D E : Data modules sq tr} (hd : ∀ i, IsQuasicoherent (X := T i) (D.obj i))
    (he : ∀ i, IsQuasicoherent (X := T i) (E.obj i)) {a b : D ⟶ E}
    (h : ∀ j, (modulePullback (q j)).map (a.hom (α j)) =
      (modulePullback (q j)).map (b.hom (α j))) : a = b := by
  let C : Scheme.Cover.{v} (Scheme.propQCPrecoverage @Flat) X :=
    { I₀ := κ, X := Z, f := g, mem₀ := hg }
  apply Pseudofunctor.DescentData'.hom_ext
  intro i
  let V := C.pullback₂ (f i)
  apply map_ext_fpqc V.f V.mem₀ (hd i) (he i)
  intro j
  let p := pullback.snd (g j) (f i)
  let r := pullback.fst (g j) (f i) ≫ q j
  have eq : r ≫ f (α j) = p ≫ f i := by
    unfold r p
    rw [Category.assoc,w,pullback.condition]
  have hr := map_eq_factor (pullback.fst (g j) (f i)) (g := r) rfl (h j)
  let e := E.descentData.iso (p ≫ f i) p r rfl eq
  apply (cancel_mono e.hom).mp
  exact ((comm a (p ≫ f i) p r rfl eq).trans
    (congrArg (fun z => pullHom' D.hom (p ≫ f i) p r rfl eq ≫ z) hr)).trans
    (comm b (p ≫ f i) p r rfl eq).symm

/-- In particular a global lift constructed on a refinement already has
the prescribed values on the entire initial family. -/
lemma lift_on_refinement {κ : Type v} {Z : κ → Scheme.{u}} (g : ∀ j, Z j ⟶ X)
    (hg : Presieve.ofArrows Z g ∈ fpqcPrecoverage X) (α : κ → ι)
    (q : ∀ j, Z j ⟶ T (α j)) (w : ∀ j, q j ≫ f (α j) = g j)
    (hm : IsQuasicoherent M) (hn : IsQuasicoherent N)
    (a : (restriction modules sq tr).obj M ⟶ (restriction modules sq tr).obj N)
    (b : M ⟶ N)
    (h : ∀ j, (modulePullback (q j)).map ((modulePullback (f (α j))).map b) =
      (modulePullback (q j)).map (a.hom (α j))) :
    (restriction modules sq tr).map b = a :=
  refinement_ext sq tr g hg α q w (fun i => pull_qc (f i) hm)
    (fun i => pull_qc (f i) hn) h

end GeoVolumeTwo.DesModules
end

/-! ## Descent over one faithfully flat map of affine schemes

Work with all test schemes in the descent category. The two and three
factor spectra compute the double and triple comparisons, respectively.
The arbitrary-test-scheme formulation is recovered using scheme_pair. -/
noncomputable section
namespace GeoVolumeTwo.DesModules.Affine
open GeoVolumeTwo.Descent StrictModuleDataSpec
open scoped TensorProduct ChangeOfRings
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 400000

section
variable {X Y Z : Scheme.{u}} {A B C : CommRingCat.{u}}

abbrev unitSection (f : Y ⟶ X) (M : X.Modules) (x : Γ(M, ⊤)) :
    Γ((modulePullback f).obj M, ⊤) :=
  ((pullbackPushforwardAdjunction f).unit.app M).app ⊤ x

lemma unit_natural (f : Y ⟶ X) {M N : X.Modules} (a : M ⟶ N) (x : Γ(M, ⊤)) :
    ((modulePullback f).map a).app ⊤ (unitSection f M x) =
      unitSection f N (a.app ⊤ x) := by
  exact congrArg (fun z => z.app ⊤ x)
    ((pullbackPushforwardAdjunction f).unit.naturality a).symm

def iter (f : Y ⟶ X) (g : Z ⟶ Y) (k : Z ⟶ X) (h : g ≫ f = k)
    (M : X.Modules) : (modulePullback k).obj M ≅
      (modulePullback g).obj ((modulePullback f).obj M) :=
  DesModulesOpen.iter f g k h M

lemma iter_unit (f : Y ⟶ X) (g : Z ⟶ Y) (k : Z ⟶ X) (h : g ≫ f = k)
    (M : X.Modules) (x : Γ(M, ⊤)) :
    (iter f g k h M).hom.app ⊤ (unitSection k M x) =
      unitSection g _ (unitSection f M x) := by
  subst k
  have e := congrArg (fun z => z.app ⊤) (DesModulesOpen.unit_iter f g _ rfl M)
  simp only [Hom.comp_app, DesModulesOpen.step_app, pushforward_map_app] at e
  exact congrArg (fun z => z x) e.symm

abbrev bc (f : A ⟶ B) : tilde.functor A ⋙ modulePullback (Spec.map f) ≅
    ModuleCat.extendScalars f.hom ⋙ tilde.functor B :=
  SchemeFoundations.AssociatedAffineSheaves.modulePullbackComparison A B f

lemma bc_unit (f : A ⟶ B) (M : ModuleCat.{u} A) (x : M) :
    ((bc f).hom.app M).app ⊤ (unitSection (Spec.map f) (tilde M) (tilde.toOpen M ⊤ x)) =
    tilde.toOpen ((ModuleCat.extendScalars f.hom).obj M) ⊤ ((1 : B) ⊗ₜ[A,f.hom] x) := by
  let a := pullbackPushforwardAdjunction (Spec.map f)
  let b := ModuleCat.extendRestrictScalarsAdj f.hom
  let c := tilde.adjunction (R := A)
  let d := tilde.adjunction (R := B)
  have e := unit_conjugateEquiv (b.comp d) (c.comp a) (bc f).hom M
  unfold bc SchemeFoundations.AssociatedAffineSheaves.modulePullbackComparison at e
  rw [conjugateIsoEquiv_symm_apply_hom, Equiv.apply_symm_apply] at e
  exact congrArg (fun z => z x) e.symm

lemma gen_ext (f : A ⟶ B) (M : ModuleCat.{u} A) {N : (Spec B).Modules}
    {a b : (modulePullback (Spec.map f)).obj (tilde M) ⟶ N}
    (h : ∀ x : M, a.app ⊤ (unitSection (Spec.map f) (tilde M) (tilde.toOpen M ⊤ x)) =
      b.app ⊤ (unitSection (Spec.map f) (tilde M) (tilde.toOpen M ⊤ x))) : a = b := by
  apply (((tilde.adjunction (R := A)).comp
    (pullbackPushforwardAdjunction (Spec.map f))).homEquiv M N).injective
  ext x
  exact h x

lemma tilde_top {M N : ModuleCat.{u} A} (a : M ⟶ N) (x : M) :
    ((tilde.functor A).map a).app ⊤ (tilde.toOpen M ⊤ x) = tilde.toOpen N ⊤ (a x) :=
  congrArg (fun z => z x) (tilde.toOpen_map_app a ⊤)

def scalarIter (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C) (h : k.hom = g.hom.comp f.hom) :
    ModuleCat.extendScalars.{u,u,u} k.hom ≅
      ModuleCat.extendScalars f.hom ⋙ ModuleCat.extendScalars g.hom :=
  extendCongr h ≪≫ extendComp _ _

lemma scalarIter_unit (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C) (h : k.hom = g.hom.comp f.hom)
    (M : ModuleCat.{u} A) (x : M) :
    (scalarIter f g k h).hom.app M ((1 : C) ⊗ₜ[A,k.hom] x) =
      (1 : C) ⊗ₜ[B,g.hom] (show (ModuleCat.extendScalars f.hom).obj M from
        (1 : B) ⊗ₜ[A,f.hom] x) := by
  have e : k = f ≫ g := CommRingCat.hom_ext h
  subst k
  exact DerivedFormalization.Descent.StrictModuleData.extendComp_hom_one_tmul.{u,u,u,u}
    f.hom g.hom M x

/-- The geometric and tensor associators commute with affine comparison. -/
lemma bc_comp (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C) (h : k.hom = g.hom.comp f.hom)
    (w : Spec.map g ≫ Spec.map f = Spec.map k) (M : ModuleCat.{u} A) :
    (iter (Spec.map f) (Spec.map g) (Spec.map k) w (tilde M)).hom ≫
      (modulePullback (Spec.map g)).map ((bc f).hom.app M) ≫
        (bc g).hom.app ((ModuleCat.extendScalars f.hom).obj M) =
      (bc k).hom.app M ≫ (tilde.functor C).map ((scalarIter f g k h).hom.app M) := by
  apply gen_ext k M
  intro x
  let P := (ModuleCat.extendScalars f.hom).obj M
  let y : P := (1 : B) ⊗ₜ[A,f.hom] x
  let z := (scalarIter f g k h).hom.app M
  have t := iter_unit (Spec.map f) (Spec.map g) (Spec.map k) w (tilde M) (tilde.toOpen M ⊤ x)
  have s := unit_natural (Spec.map g) ((bc f).hom.app M)
    (unitSection (Spec.map f) (tilde M) (tilde.toOpen M ⊤ x))
  have a := (congrArg (fun r => ((modulePullback (Spec.map g)).map ((bc f).hom.app M)).app ⊤ r) t).trans s
  have b := congrArg (unitSection (Spec.map g) (tilde P)) (bc_unit f M x)
  have l := (congrArg (fun r => ((bc g).hom.app P).app ⊤ r) (a.trans b)).trans (bc_unit g P y)
  have r := (congrArg (fun r => ((tilde.functor C).map z).app ⊤ r) (bc_unit k M x)).trans
    (tilde_top z ((1 : C) ⊗ₜ[A,k.hom] x))
  exact l.trans ((congrArg (fun r => tilde.toOpen ((ModuleCat.extendScalars g.hom).obj P) ⊤ r)
    (scalarIter_unit f g k h M x).symm).trans r.symm)

lemma iter_natural (f : Y ⟶ X) (g : Z ⟶ Y) (k : Z ⟶ X) (h : g ≫ f = k)
    {M N : X.Modules} (a : M ⟶ N) :
    (modulePullback k).map a ≫ (iter f g k h N).hom =
      (iter f g k h M).hom ≫ (modulePullback g).map ((modulePullback f).map a) := by
  subst k
  exact (pullbackComp g f).inv.naturality a

variable {L : (Spec A).Modules} {M : ModuleCat.{u} A}

def chart (f : A ⟶ B) (e : L ≅ tilde M) :
    (modulePullback (Spec.map f)).obj L ≅ tilde ((ModuleCat.extendScalars f.hom).obj M) :=
  (modulePullback (Spec.map f)).mapIso e ≪≫ (bc f).app M

lemma chart_iter (f : A ⟶ B) (g : B ⟶ C) (k : A ⟶ C)
    (h : k.hom = g.hom.comp f.hom) (w : Spec.map g ≫ Spec.map f = Spec.map k)
    (e : L ≅ tilde M) :
    (iter (Spec.map f) (Spec.map g) (Spec.map k) w L).hom ≫ (chart g (chart f e)).hom =
      (chart k e).hom ≫ (tilde.functor C).map ((scalarIter f g k h).hom.app M) := by
  simp only [chart, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp,
    Category.assoc]
  rw [← Category.assoc, ← iter_natural, Category.assoc, bc_comp]

lemma chart_map {K : (Spec A).Modules} {N : ModuleCat.{u} A}
    (f : A ⟶ B) (e : L ≅ tilde M) (i : K ≅ tilde N) (a : L ⟶ K)
    (b : M ⟶ N) (h : a ≫ i.hom = e.hom ≫ (tilde.functor A).map b) :
    (modulePullback (Spec.map f)).map a ≫ (chart f i).hom =
    (chart f e).hom ≫ (tilde.functor B).map ((ModuleCat.extendScalars f.hom).map b) := by
  simp only [chart, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  rw [← Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Category.assoc, Category.assoc]
  exact congrArg ((modulePullback (Spec.map f)).map e.hom ≫ ·) ((bc f).hom.naturality b)

lemma transport_aux {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {x y x' y' : C} {s t s' t' : D} (u : s ≅ s') (v : t ≅ t')
    (i : x ≅ x') (j : y ≅ y') (p : s ≅ F.obj x) (q : t ≅ F.obj y)
    (p' : s' ≅ F.obj x') (q' : t' ≅ F.obj y') (a : s' ⟶ t') (b : x' ⟶ y')
    (hp : u.hom ≫ p'.hom = p.hom ≫ F.map i.hom)
    (hq : v.hom ≫ q'.hom = q.hom ≫ F.map j.hom)
    (h : a ≫ q'.hom = p'.hom ≫ F.map b) :
    u.hom ≫ a ≫ v.inv ≫ q.hom = p.hom ≫ F.map (i.hom ≫ b ≫ j.inv) := by
  apply (cancel_mono (F.map j.hom)).mp
  rw [Category.assoc, Category.assoc, Category.assoc, ← hq, Iso.inv_hom_id_assoc,
    h, ← Category.assoc, hp]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Category.comp_id]
lemma chart_transport (f₁ f₂ : A ⟶ B) (g : B ⟶ C) (k₁ k₂ : A ⟶ C)
    (h₁ : k₁.hom = g.hom.comp f₁.hom) (h₂ : k₂.hom = g.hom.comp f₂.hom)
    (w₁ : Spec.map g ≫ Spec.map f₁ = Spec.map k₁)
    (w₂ : Spec.map g ≫ Spec.map f₂ = Spec.map k₂) (e : L ≅ tilde M)
    (a : (modulePullback (Spec.map f₁)).obj L ⟶ (modulePullback (Spec.map f₂)).obj L)
    (b : (ModuleCat.extendScalars f₁.hom).obj M ⟶ (ModuleCat.extendScalars f₂.hom).obj M)
    (H : a ≫ (chart f₂ e).hom = (chart f₁ e).hom ≫ (tilde.functor B).map b) :
    (iter _ _ _ w₁ L).hom ≫ (modulePullback (Spec.map g)).map a ≫
      (iter _ _ _ w₂ L).inv ≫ (chart k₂ e).hom =
    (chart k₁ e).hom ≫ (tilde.functor C).map
      ((scalarIter f₁ g k₁ h₁).hom.app M ≫ (ModuleCat.extendScalars g.hom).map b ≫
        (scalarIter f₂ g k₂ h₂).inv.app M) := by
  exact transport_aux (tilde.functor C) (iter _ _ _ w₁ L) (iter _ _ _ w₂ L)
    ((scalarIter f₁ g k₁ h₁).app M) ((scalarIter f₂ g k₂ h₂).app M)
    (chart k₁ e) (chart k₂ e) (chart g (chart f₁ e)) (chart g (chart f₂ e))
    ((modulePullback (Spec.map g)).map a) ((ModuleCat.extendScalars g.hom).map b)
    (chart_iter f₁ g k₁ h₁ w₁ e) (chart_iter f₂ g k₂ h₂ w₂ e)
    (chart_map g (chart f₁ e) (chart f₂ e) a b H)

section Singleton
variable (A B : CommRingCat.{u}) [Algebra A B]
abbrev structMap : A ⟶ B := CommRingCat.ofHom (algebraMap A B)
abbrev powRing (n : ℕ) := CommRingCat.of (Power A B n)
abbrev face {n : ℕ} (i : Fin n) : B ⟶ powRing A B n :=
  CommRingCat.ofHom (factor A B i).toRingHom
abbrev base (n : ℕ) : A ⟶ powRing A B n :=
  CommRingCat.ofHom (algebraMap A (Power A B n))
abbrev insert {m n : ℕ} (s : Fin m → Fin n) : powRing A B m ⟶ powRing A B n :=
  CommRingCat.ofHom (AmitsurAlgebrasSpec.map (A := A) (B := B) s).toRingHom

lemma face_base {n : ℕ} (i : Fin n) :
    Spec.map (face A B i) ≫ Spec.map (structMap A B) = Spec.map (base A B n) := by
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun x => (factor A B i).commutes x)

lemma insert_face {m n : ℕ} (s : Fin m → Fin n) (i : Fin m) :
    (face A B (s i)).hom = (insert A B s).hom.comp (face A B i).hom :=
  RingHom.ext fun x => (DerivedFormalization.Descent.AmitsurAlgebras.map_factor
    (A := A) (B := B) s i x).symm

lemma spec_insert_face {m n : ℕ} (s : Fin m → Fin n) (i : Fin m) :
    Spec.map (insert A B s) ≫ Spec.map (face A B i) = Spec.map (face A B (s i)) := by
  rw [← Spec.map_comp, show face A B i ≫ insert A B s = face A B (s i) from
    CommRingCat.hom_ext (insert_face A B s i).symm]

abbrev DatumOn := modules.DescentData (X := fun _ : Unit => Spec B) (fun _ => Spec.map (structMap A B))

variable {A B} (D : DatumOn A B) {P : ModuleCat.{u} B} (e : D.obj () ≅ tilde P)
def transition {n : ℕ} (i j : Fin n) :
    (modulePullback (Spec.map (face A B i))).obj (D.obj ()) ≅
    (modulePullback (Spec.map (face A B j))).obj (D.obj ()) :=
  D.iso (Spec.map (base A B n)) (i₁ := ()) (i₂ := ()) (Spec.map (face A B i)) (Spec.map (face A B j))
    (face_base A B i) (face_base A B j)

def theta : Theta.{u,u,u} A B P :=
  (tilde.fullyFaithfulFunctor (R := powRing A B 2)).preimageIso
    (X := (atPosition A B (0 : Fin 2)).obj P) (Y := (atPosition A B (1 : Fin 2)).obj P)
    ((chart (face A B (0 : Fin 2)) e).symm ≪≫ transition D (0 : Fin 2) 1 ≪≫ chart (face A B (1 : Fin 2)) e)

lemma theta_comm :
    (transition D (0 : Fin 2) 1).hom ≫ (chart (face A B (1 : Fin 2)) e).hom =
    (chart (face A B (0 : Fin 2)) e).hom ≫ (tilde.functor (powRing A B 2)).map (theta D e).hom := by
  unfold theta
  rw [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]

lemma insert_base {m n : ℕ} (s : Fin m → Fin n) :
    Spec.map (insert A B s) ≫ Spec.map (base A B m) = Spec.map (base A B n) := by
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun x =>
    (AmitsurAlgebrasSpec.map (A := A) (B := B) s).commutes x)

end Singleton

end

section
variable {X Y Z : Scheme.{u}} {A B C : CommRingCat.{u}} [Algebra A B]

def compIso {f : Y ⟶ X}
    (D : modules.DescentData (X := fun _ : Unit => Y) (fun _ => f))
    (p : Z ⟶ X) (i j : Z ⟶ Y) (hi : i ≫ f = p) (hj : j ≫ f = p) :
    (modulePullback i).obj (D.obj ()) ≅ (modulePullback j).obj (D.obj ()) :=
  D.iso p (i₁ := ()) (i₂ := ()) i j hi hj

lemma pull_transition {W : Scheme.{u}} {f : Y ⟶ X}
    (D : modules.DescentData (X := fun _ : Unit => Y) (fun _ => f))
    (g : W ⟶ Z) (p : Z ⟶ X) (q : W ⟶ X) (h : g ≫ p = q)
    (i j : Z ⟶ Y) (hi : i ≫ f = p) (hj : j ≫ f = p)
    (k l : W ⟶ Y) (hk : g ≫ i = k) (hl : g ≫ j = l)
    (hk' : k ≫ f = q) (hl' : l ≫ f = q) :
    (compIso D q k l hk' hl').hom =
    (iter i g k hk (D.obj ())).hom ≫ (modulePullback g).map
      (compIso D p i j hi hj).hom ≫
      (iter j g l hl (D.obj ())).inv := by
  subst k l
  have eq := (D.pullHom_hom g p q h (i₁ := ()) (i₂ := ()) i j hi hj _ _ rfl rfl).symm
  exact eq

end

section
variable {X Y Z : Scheme.{u}} {A B C : CommRingCat.{u}} [Algebra A B]
lemma ring_pair {R : CommRingCat.{u}} (p q : B ⟶ R)
    (h : structMap A B ≫ p = structMap A B ≫ q) :
    ∃ r : powRing A B 2 ⟶ R, face A B (0 : Fin 2) ≫ r = p ∧ face A B (1 : Fin 2) ≫ r = q := by
  let := (structMap A B ≫ p).hom.toAlgebra
  let a : B →ₐ[A] R := { p.hom with commutes' := fun _ => rfl }
  let b : B →ₐ[A] R := { q.hom with commutes' := fun x => congrArg (fun f : A ⟶ R => f.hom x) h.symm }
  let m : Fin 2 → B →ₐ[A] R := ![a,b]
  refine ⟨CommRingCat.ofHom (AmitsurAlgebrasSpec.liftFactors m).toRingHom,?_,?_⟩
  · exact CommRingCat.hom_ext (RingHom.ext fun x =>
      DerivedFormalization.Descent.AmitsurAlgebras.liftFactors_factor m 0 x)
  · exact CommRingCat.hom_ext (RingHom.ext fun x =>
      DerivedFormalization.Descent.AmitsurAlgebras.liftFactors_factor m 1 x)

open Opposite
def coord (p : X ⟶ Spec A) : A ⟶ Γ(X, ⊤) :=
  ((ΓSpec.adjunction.homEquiv X (op A)).symm p).unop

omit [Algebra A B] in
lemma coord_comp (p : X ⟶ Spec B) (f : A ⟶ B) :
    coord (p ≫ Spec.map f) = f ≫ coord p :=
  congrArg Quiver.Hom.unop (ΓSpec.adjunction.homEquiv_naturality_right_symm p f.op)

lemma coord_inj {p q : X ⟶ Spec A} (h : coord p = coord q) : p = q :=
  (ΓSpec.adjunction.homEquiv X (op A)).symm.injective (Opposite.unop_injective h)

lemma scheme_pair (p q : X ⟶ Spec B)
    (h : p ≫ Spec.map (structMap A B) = q ≫ Spec.map (structMap A B)) :
    ∃ r : X ⟶ Spec (powRing A B 2), r ≫ Spec.map (face A B (0 : Fin 2)) = p ∧
      r ≫ Spec.map (face A B (1 : Fin 2)) = q := by
  have hh := congrArg coord h
  rw [coord_comp, coord_comp] at hh
  obtain ⟨r,hr,hr'⟩ := ring_pair (coord p) (coord q) hh
  let t := (ΓSpec.adjunction.homEquiv X (op (powRing A B 2))) r.op
  have ht : coord t = r := congrArg Quiver.Hom.unop
    ((ΓSpec.adjunction.homEquiv X (op (powRing A B 2))).symm_apply_apply r.op)
  exact ⟨t,coord_inj (by rw [coord_comp, ht, hr]),coord_inj (by rw [coord_comp, ht, hr'])⟩

end

section
variable {X Y Z : Scheme.{u}} {A B C : CommRingCat.{u}} [Algebra A B]

lemma commute_pull {W : Scheme.{u}} {f : Y ⟶ X}
    (D E : modules.DescentData (X := fun _ : Unit => Y) (fun _ => f))
    (g : W ⟶ Z) (p : Z ⟶ X) (q : W ⟶ X) (h : g ≫ p = q)
    (i j : Z ⟶ Y) (hi : i ≫ f = p) (hj : j ≫ f = p)
    (k l : W ⟶ Y) (hk : g ≫ i = k) (hl : g ≫ j = l)
    (hk' : k ≫ f = q) (hl' : l ≫ f = q) (a : D.obj () ⟶ E.obj ())
    (ha : (modulePullback i).map a ≫ (compIso E p i j hi hj).hom =
      (compIso D p i j hi hj).hom ≫ (modulePullback j).map a) :
    (modulePullback k).map a ≫ (compIso E q k l hk' hl').hom =
      (compIso D q k l hk' hl').hom ≫ (modulePullback l).map a := by
  subst k l
  rw [pull_transition E g p q h i j hi hj _ _ rfl rfl hk' hl',
    pull_transition D g p q h i j hi hj _ _ rfl rfl hk' hl']
  apply (cancel_mono (iter j g _ rfl (E.obj ())).hom).mp
  simp only [Category.assoc, iter_natural, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, iter_natural, Category.assoc, ← Functor.map_comp, ha, Functor.map_comp]

variable (D E : DatumOn A B)
abbrev Compatible (a : D.obj () ⟶ E.obj ()) : Prop :=
  (modulePullback (Spec.map (face A B (0 : Fin 2)))).map a ≫ (transition E (0 : Fin 2) 1).hom =
    (transition D (0 : Fin 2) 1).hom ≫ (modulePullback (Spec.map (face A B (1 : Fin 2)))).map a

def ofCompatible (a : D.obj () ⟶ E.obj ()) (ha : Compatible D E a) : D ⟶ E where
  hom _ := a
  comm W q _ _ k l hk hl := by
    obtain ⟨g,hg,hg'⟩ := scheme_pair (A := A) k l (hk.trans hl.symm)
    have h : g ≫ Spec.map (base A B 2) = q := by
      rw [← face_base A B (0 : Fin 2), ← Category.assoc, hg, hk]
    exact commute_pull D E g _ q h _ _ (face_base A B (0 : Fin 2)) (face_base A B (1 : Fin 2))
      k l hg hg' hk hl a ha

end

section
variable {X Y Z : Scheme.{u}} {A B C : CommRingCat.{u}} [Algebra A B]

variable (D : DatumOn A B) {P : ModuleCat.{u} B} (e : D.obj () ≅ tilde P)
lemma transition_pull {n : ℕ} (s : Fin 2 → Fin n) :
    (transition D (s 0) (s 1)).hom =
    (iter _ _ _ (spec_insert_face A B s 0) (D.obj ())).hom ≫
      (modulePullback (Spec.map (insert A B s))).map (transition D (0 : Fin 2) 1).hom ≫
      (iter _ _ _ (spec_insert_face A B s 1) (D.obj ())).inv := by
  have aux := pull_transition (f := Spec.map (structMap A B)) D (Spec.map (insert A B s)) _ _ (insert_base (A := A) (B := B) s)
    _ _ (face_base A B (0 : Fin 2)) (face_base A B (1 : Fin 2))
    _ _ (spec_insert_face A B s 0) (spec_insert_face A B s 1)
    (face_base A B (s 0)) (face_base A B (s 1))
  unfold compIso at aux
  unfold transition
  exact aux

lemma theta_along {n : ℕ} (s : Fin 2 → Fin n) :
    (transition D (s 0) (s 1)).hom ≫ (chart (face A B (s 1)) e).hom =
    (chart (face A B (s 0)) e).hom ≫
      (tilde.functor (powRing A B n)).map (alongTheta s (theta D e)).hom := by
  rw [transition_pull D s, Category.assoc, Category.assoc]
  exact chart_transport _ _ _ _ _ (insert_face A B s 0) (insert_face A B s 1)
    (spec_insert_face A B s 0) (spec_insert_face A B s 1) e
    (transition D (0 : Fin 2) 1).hom (theta D e).hom (theta_comm D e)

end

section
variable {X Y Z : Scheme.{u}} {A B C : CommRingCat.{u}} [Algebra A B]
variable (D : DatumOn A B) {P : ModuleCat.{u} B} (e : D.obj () ≅ tilde P)

lemma reflect_triangle {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.Faithful] {x y z : C} {a b c : D}
    (i : a ≅ F.obj x) (j : b ≅ F.obj y) (k : c ≅ F.obj z)
    (p : a ⟶ b) (q : b ⟶ c) (r : a ⟶ c) (u : x ⟶ y) (v : y ⟶ z) (w : x ⟶ z)
    (hp : p ≫ j.hom = i.hom ≫ F.map u)
    (hq : q ≫ k.hom = j.hom ≫ F.map v)
    (hr : r ≫ k.hom = i.hom ≫ F.map w)
    (h : p ≫ q = r) : u ≫ v = w := by
  apply F.map_injective
  apply (cancel_epi i.hom).mp
  rw [Functor.map_comp, ← Category.assoc, ← hp, Category.assoc, ← hq,
    ← Category.assoc, h, hr]

lemma compIso_comp {f : Y ⟶ X}
    (D : modules.DescentData (X := fun _ : Unit => Y) (fun _ => f))
    (p : Z ⟶ X) (i j k : Z ⟶ Y) (hi : i ≫ f = p) (hj : j ≫ f = p) (hk : k ≫ f = p) :
    (compIso D p i j hi hj).hom ≫ (compIso D p j k hj hk).hom =
      (compIso D p i k hi hk).hom :=
  D.hom_comp p (i₁ := ()) (i₂ := ()) (i₃ := ()) i j k hi hj hk

lemma transition_comp {n : ℕ} (i j k : Fin n) :
    (transition D i j).hom ≫ (transition D j k).hom = (transition D i k).hom := by
  have hh := compIso_comp (f := Spec.map (structMap A B)) D (Spec.map (base A B n))
    (Spec.map (face A B i)) (Spec.map (face A B j)) (Spec.map (face A B k))
    (face_base A B i) (face_base A B j) (face_base A B k)
  unfold compIso at hh
  unfold transition
  exact hh

lemma theta_cocycle :
    (alongTheta (pair 2) (theta D e)).hom ≫ (alongTheta (pair 0) (theta D e)).hom =
    (alongTheta (pair 1) (theta D e)).hom := by
  have : (tilde.functor (powRing A B 3)).Faithful := tilde.fullyFaithfulFunctor.faithful
  exact reflect_triangle (tilde.functor (powRing A B 3))
    (chart (face A B (0 : Fin 3)) e) (chart (face A B (1 : Fin 3)) e)
    (chart (face A B (2 : Fin 3)) e)
    (transition D (0 : Fin 3) 1).hom (transition D (1 : Fin 3) 2).hom
    (transition D (0 : Fin 3) 2).hom _ _ _
    (theta_along D e (pair 2)) (theta_along D e (pair 0)) (theta_along D e (pair 1))
    (transition_comp D (0 : Fin 3) 1 2)

def strict : Datum.{u,u,u} A B where
  module := P
  theta := theta D e
  normalized := DES01.normalization.{u,u,u} A B P _ (theta_cocycle D e)
  cocycle := theta_cocycle D e

end

section
variable {X Y Z : Scheme.{u}} {A B C : CommRingCat.{u}} [Algebra A B]
attribute [local instance] StrictModuleDataSpec.category

lemma square_iff {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (hf : F.FullyFaithful)
    {x y z w : C} {a b c d : D}
    (i : a ≅ F.obj x) (j : b ≅ F.obj y) (k : c ≅ F.obj z) (l : d ≅ F.obj w)
    (p : a ⟶ b) (q : b ⟶ d) (r : a ⟶ c) (s : c ⟶ d)
    (u : x ⟶ y) (v : y ⟶ w) (m : x ⟶ z) (n : z ⟶ w)
    (hp : p ≫ j.hom = i.hom ≫ F.map u)
    (hq : q ≫ l.hom = j.hom ≫ F.map v)
    (hr : r ≫ k.hom = i.hom ≫ F.map m)
    (hs : s ≫ l.hom = k.hom ≫ F.map n) :
    p ≫ q = r ≫ s ↔ u ≫ v = m ≫ n := by
  rw [← cancel_mono l.hom, Category.assoc, Category.assoc, hq, hs,
    ← Category.assoc, ← Category.assoc, hp, hr, Category.assoc, Category.assoc,
    cancel_epi, ← Functor.map_comp, ← Functor.map_comp]
  exact ⟨hf.map_injective,congrArg _⟩

lemma compatible_iff {D E : DatumOn A B} {P Q : ModuleCat.{u} B}
    (e : D.obj () ≅ tilde P) (i : E.obj () ≅ tilde Q)
    (a : D.obj () ⟶ E.obj ()) (b : P ⟶ Q)
    (h : a ≫ i.hom = e.hom ≫ (tilde.functor B).map b) :
    Compatible D E a ↔
    (ModuleCat.extendScalars (face A B (0 : Fin 2)).hom).map b ≫ (theta E i).hom =
      (theta D e).hom ≫ (ModuleCat.extendScalars (face A B (1 : Fin 2)).hom).map b := by
  let f := face A B (0 : Fin 2)
  let g := face A B (1 : Fin 2)
  exact square_iff (tilde.functor (powRing A B 2)) tilde.fullyFaithfulFunctor
    (chart f e) (chart f i) (chart g e) (chart g i)
    ((modulePullback (Spec.map f)).map a) (transition E (0 : Fin 2) 1).hom
    (transition D (0 : Fin 2) 1).hom ((modulePullback (Spec.map g)).map a)
    ((ModuleCat.extendScalars (face A B (0 : Fin 2)).hom).map b) (theta E i).hom (theta D e).hom
    ((ModuleCat.extendScalars (face A B (1 : Fin 2)).hom).map b)
    (chart_map f e i a b h) (theta_comm E i) (theta_comm D e) (chart_map g e i a b h)

lemma compare_two {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) (hf : F.FullyFaithful) {x y z : C} {a b c : D}
    (i : a ≅ F.obj x) (j : b ≅ F.obj y) (k : c ≅ F.obj z)
    (p : a ≅ b) (q : a ≅ c) (u : x ≅ y) (v : x ≅ z) (w : y ≅ z)
    (hp : p.hom ≫ j.hom = i.hom ≫ F.map u.hom)
    (hq : q.hom ≫ k.hom = i.hom ≫ F.map v.hom)
    (hw : (p.inv ≫ q.hom) ≫ k.hom = j.hom ≫ F.map w.hom) :
    w.hom = u.inv ≫ v.hom := by
  apply hf.map_injective
  apply (cancel_epi j.hom).mp
  apply (cancel_epi p.hom).mp
  rw [← hw, Category.assoc p.inv, Iso.hom_inv_id_assoc, hq, ← Category.assoc, hp, Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id_assoc]

abbrev canonical (B : CommRingCat.{u}) [Algebra A B] (L : (Spec A).Modules) : DatumOn A B :=
  (modules.toDescentData (X := fun _ : Unit => Spec B)
    (fun _ => Spec.map (structMap A B))).obj L

end

section
variable {X Y Z : Scheme.{u}} {A B C : CommRingCat.{u}} [Algebra A B]
open Opposite
def asModuleIso {x y : modules.obj (.mk (op Z))} (a : x ≅ y) :
    (show Z.Modules from x) ≅ (show Z.Modules from y) := a

lemma asModuleIso_comp {x y z : modules.obj (.mk (op Z))} (a : y ≅ z) (i : x ≅ y) (j : x ≅ z)
    (h : a.hom = i.inv ≫ j.hom) :
    (asModuleIso (Z := Z) a).hom =
      (asModuleIso (Z := Z) i).inv ≫ (asModuleIso (Z := Z) j).hom := h

lemma as_iter (L : X.Modules) (f : Y ⟶ X) (p : Z ⟶ X)
    (i : Z ⟶ Y) (hi : i ≫ f = p) :
    asModuleIso (Z := Z) (DesModulesLocal.iter (F := modules) L f i p hi) = iter f i p hi L := by
  subst p
  rfl

lemma as_comp (f : Y ⟶ X)
    (D : modules.DescentData (X := fun _ : Unit => Y) (fun _ => f))
    (p : Z ⟶ X) (i j : Z ⟶ Y) (hi : i ≫ f = p) (hj : j ≫ f = p) :
    asModuleIso (Z := Z) (D.iso p (i₁ := ()) (i₂ := ()) i j hi hj) = compIso D p i j hi hj := rfl

lemma canonical_compIso (L : X.Modules) (f : Y ⟶ X) (p : Z ⟶ X)
    (i j : Z ⟶ Y) (hi : i ≫ f = p) (hj : j ≫ f = p) :
    (compIso ((modules.toDescentData (X := fun _ : Unit => Y) (fun _ => f)).obj L)
        p i j hi hj).hom =
    (iter f i p hi L).inv ≫ (iter f j p hj L).hom := by
  have hh := DesModulesLocal.ofObj_hom (F := modules) (T := fun _ : Unit => Y)
    (fun _ => f) L p (i := ()) (j := ()) i j hi hj
  have h := asModuleIso_comp (Z := Z) (((modules.toDescentData (X := fun _ : Unit => Y) (fun _ => f)).obj L).iso p (i₁ := ()) (i₂ := ()) i j hi hj)
    (DesModulesLocal.iter (F := modules) L f i p hi) (DesModulesLocal.iter (F := modules) L f j p hj) hh
  rw [as_comp, as_iter, as_iter] at h
  exact h

end

section
variable {X Y Z : Scheme.{u}} {A B C : CommRingCat.{u}} [Algebra A B]
lemma canonical_transition (L : (Spec A).Modules) {n : ℕ} (i j : Fin n) :
    (transition (canonical B L) i j).hom =
      (iter _ _ _ (face_base A B i) L).inv ≫ (iter _ _ _ (face_base A B j) L).hom := by
  have h := canonical_compIso L (Spec.map (structMap A B)) (Spec.map (base A B n))
    (Spec.map (face A B i)) (Spec.map (face A B j)) (face_base A B i) (face_base A B j)
  unfold compIso at h
  unfold transition canonical
  exact h

open DescentCounitSpec
lemma canonical_iter {L : (Spec A).Modules} {M : ModuleCat.{u} A} (e : L ≅ tilde M)
    {n : ℕ} (i : Fin n) :
    (iter _ _ _ (face_base A B i) L).hom ≫
      (chart (face A B i) (chart (structMap A B) e)).hom =
    (chart (base A B n) e).hom ≫
      (tilde.functor (powRing A B n)).map ((baseChangePosition (B := B) i).hom.app M) :=
  chart_iter (structMap A B) (face A B i) (base A B n)
    (RingHom.ext fun x => ((factor A B i).commutes x).symm) (face_base A B i) e

lemma theta_canonical {L : (Spec A).Modules} {M : ModuleCat.{u} A} (e : L ≅ tilde M) :
    (theta (canonical B L) (chart (structMap A B) e)).hom =
    (baseChangeTheta (B := B) M).hom := by
  have ht := theta_comm (canonical B L) (chart (structMap A B) e)
  rw [canonical_transition] at ht
  have H := compare_two (tilde.functor (powRing A B 2)) tilde.fullyFaithfulFunctor
    (chart (base A B 2) e)
    (chart (face A B (0 : Fin 2)) (chart (structMap A B) e))
    (chart (face A B (1 : Fin 2)) (chart (structMap A B) e))
    (iter _ _ _ (face_base A B (0 : Fin 2)) L) (iter _ _ _ (face_base A B (1 : Fin 2)) L)
    ((baseChangePosition (B := B) (0 : Fin 2)).app M)
    ((baseChangePosition (B := B) (1 : Fin 2)).app M)
    (theta (canonical B L) (chart (structMap A B) e))
    (canonical_iter (B := B) e (0 : Fin 2)) (canonical_iter (B := B) e (1 : Fin 2)) ht
  exact H

end

section
variable {X Y Z : Scheme.{u}} {A B C : CommRingCat.{u}} [Algebra A B]
attribute [local instance] StrictModuleDataSpec.category

def isoCompatible {D E : DatumOn A B} (a : D.obj () ≅ E.obj ())
    (ha : Compatible D E a.hom) : D ≅ E :=
  Pseudofunctor.DescentData.isoMk (fun _ => a)
    (fun _ q _ _ i j hi hj => (ofCompatible D E a.hom ha).comm q i j hi hj)

open DescentCounitSpec
lemma from_strict {D : DatumOn A B} {P : ModuleCat.{u} B} (e : D.obj () ≅ tilde P)
    (M : ModuleCat.{u} A) (b : (ModuleCat.extendScalars (algebraMap A B)).obj M ≅ P)
    (hb : (atPosition A B (0 : Fin 2)).map b.hom ≫ (theta D e).hom =
      (baseChangeTheta (B := B) M).hom ≫ (atPosition A B (1 : Fin 2)).map b.hom) :
    Nonempty (canonical B (tilde M) ≅ D) := by
  let i := chart (structMap A B) (Iso.refl (tilde M))
  let a := i ≪≫ (tilde.functor B).mapIso b ≪≫ e.symm
  refine ⟨isoCompatible (D := canonical B (tilde M)) (E := D) a ?_⟩
  apply (compatible_iff (D := canonical B (tilde M)) (E := D) i e a.hom b.hom
    (by simp [a])).mpr
  unfold i
  rw [theta_canonical]
  exact hb

lemma affine_effective [Module.FaithfullyFlat A B] (D : DatumOn A B)
    (h : IsQuasicoherent (X := Spec B) (D.obj ())) :
    ∃ M : ModuleCat.{u} A, Nonempty (canonical B (tilde M) ≅ D) := by
  let L : (Spec B).Modules := D.obj ()
  have : IsIso L.fromTildeΓ := (QCoh.reconstruction B L).mp h
  let e := (asIso L.fromTildeΓ).symm
  let d := strict D e
  obtain ⟨E,_⟩ := DES01.descent.{u,u,u} A B
  let c := E.counitIso.app d
  exact ⟨(descend (A := A) (B := B)).obj d, from_strict (D := D) e _
    (StrictModuleDataSpec.forget.mapIso c) c.hom.comm⟩

end

section
variable {X Y Z : Scheme.{u}} {A B C : CommRingCat.{u}} [Algebra A B]
attribute [local instance] StrictModuleDataSpec.category

open DescentCounitSpec

lemma strict_full [Module.FaithfullyFlat A B] {M N : ModuleCat.{u} A}
    (b : (ModuleCat.extendScalars (algebraMap A B)).obj M ⟶
      (ModuleCat.extendScalars (algebraMap A B)).obj N)
    (h : (atPosition A B (0 : Fin 2)).map b ≫ (baseChangeTheta (B := B) N).hom =
      (baseChangeTheta (B := B) M).hom ≫ (atPosition A B (1 : Fin 2)).map b) :
    ∃ a : M ⟶ N, (ModuleCat.extendScalars (algebraMap A B)).map a = b := by
  obtain ⟨E,_⟩ := DES01.descent.{u,u,u} A B
  let F := (E.toEquivalence A B).functor
  let t : F.obj M ⟶ F.obj N := ⟨b,h⟩
  exact ⟨F.preimage t, congrArg (fun z => z.hom) (F.map_preimage t)⟩

lemma affine_full [Module.FaithfullyFlat A B] {L K : (Spec A).Modules}
    (hl : IsQuasicoherent L) (hk : IsQuasicoherent K) (a : (modulePullback (Spec.map (structMap A B))).obj L ⟶
      (modulePullback (Spec.map (structMap A B))).obj K)
    (hc : Compatible (canonical B L) (canonical B K) a) :
    ∃ b : L ⟶ K, (modulePullback (Spec.map (structMap A B))).map b = a := by
  have : IsIso L.fromTildeΓ := (QCoh.reconstruction A L).mp hl
  have : IsIso K.fromTildeΓ := (QCoh.reconstruction A K).mp hk
  let e := (asIso L.fromTildeΓ).symm
  let i := (asIso K.fromTildeΓ).symm
  let f := structMap A B
  let M := moduleSpecΓFunctor.obj L
  let N := moduleSpecΓFunctor.obj K
  let F := ModuleCat.extendScalars.{u,u,u} f.hom
  let b := (tilde.fullyFaithfulFunctor (R := B)).preimage (X := F.obj M) (Y := F.obj N)
    ((chart f e).inv ≫ a ≫ (chart f i).hom)
  have hb : a ≫ (chart f i).hom = (chart f e).hom ≫ (tilde.functor B).map b := by
    unfold b
    rw [Functor.FullyFaithful.map_preimage, Iso.hom_inv_id_assoc]
  have hd := (compatible_iff (D := canonical B L) (E := canonical B K)
    (chart f e) (chart f i) (a) b hb).mp hc
  unfold f at hd
  rw [theta_canonical,theta_canonical] at hd
  obtain ⟨c,hc⟩ := strict_full (A := A) (B := B) (M := M) (N := N) b hd
  let l := e.hom ≫ (tilde.functor A).map c ≫ i.inv
  refine ⟨l,(cancel_mono (chart f i).hom).mp ?_⟩
  have ht := chart_map f e i l c (by simp [l])
  have he : (ModuleCat.extendScalars f.hom).map c = b := hc
  rw [he] at ht
  exact ht.trans hb.symm

end

section
variable {X Y Z : Scheme.{u}} {A B C : CommRingCat.{u}} [Algebra A B]
lemma hom_compatible {D E : DatumOn A B} (a : D ⟶ E) :
    Compatible D E (a.hom ()) := by
  exact a.comm _ (i₁ := ()) (i₂ := ()) _ _
    (face_base A B (0 : Fin 2)) (face_base A B (1 : Fin 2))

lemma affine_map [Module.FaithfullyFlat A B] {L K : (Spec A).Modules}
    (hl : IsQuasicoherent L) (hk : IsQuasicoherent K) (a : canonical B L ⟶ canonical B K) :
    ∃ b : L ⟶ K, (modulePullback (Spec.map (structMap A B))).map b = a.hom () :=
  affine_full hl hk (a.hom ()) (hom_compatible a)

end

end GeoVolumeTwo.DesModules.Affine
end

/-! ## Gluing morphisms over open immersions and fpqc families

The unit on an open contained in the image of an open immersion identifies
sections before and after pullback. We use this to glue on the Zariski site.
For fpqc descent, a Good map over a test scheme agrees with the prescribed
family on every common test. This condition is local and determines the map
uniquely, so these maps glue first over a disjoint union, then along a
faithfully flat map of affines, and then over the affine charts of the base.
-/

noncomputable section
namespace GeoVolumeTwo.DesModules.Glue
open GeoVolumeTwo.Descent Affine
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 300000
section
variable {X Y Z : Scheme.{u}} {M N : X.Modules}

abbrev eta (f : Y ⟶ X) (M : X.Modules) := (pullbackPushforwardAdjunction f).unit.app M

abbrev sectionPull (f : Y ⟶ X) (V : X.Opens) (M : X.Modules) (s : Γ(M,V)) :
    Γ((modulePullback f).obj M, f ⁻¹ᵁ V) := (eta f M).app V s

lemma section_iter (f : Y ⟶ X) (g : Z ⟶ Y) (V : X.Opens) (M : X.Modules) (s : Γ(M,V)) :
    (iter f g (g ≫ f) rfl M).hom.app ((g ≫ f) ⁻¹ᵁ V) (sectionPull (g ≫ f) V M s) =
      sectionPull g _ _ (sectionPull f V M s) := by
  have e := congrArg (fun z => z.app V) (DesModulesOpen.unit_iter f g _ rfl M)
  simp only [Hom.comp_app, DesModulesOpen.step_app, pushforward_map_app] at e
  exact congrArg (fun z => z s) e.symm

abbrev LocalMap (f : Y ⟶ X) (M N : X.Modules) :=
  (modulePullback f).obj M ⟶ (modulePullback f).obj N

def along (f : Y ⟶ X) (a : LocalMap f M N) (g : Z ⟶ Y) (k : Z ⟶ X)
    (h : g ≫ f = k) : LocalMap k M N :=
  (iter f g k h M).hom ≫ (modulePullback g).map a ≫ (iter f g k h N).inv

lemma section_along (f : Y ⟶ X) (a : LocalMap f M N) (g : Z ⟶ Y) (k : Z ⟶ X)
    (h : g ≫ f = k) (V : X.Opens) (s : Γ(M,V)) (t : Γ(N,V))
    (e : a.app (f ⁻¹ᵁ V) (sectionPull f V M s) = sectionPull f V N t) :
    (along f a g k h).app (k ⁻¹ᵁ V) (sectionPull k V M s) = sectionPull k V N t := by
  subst k
  have en : ((modulePullback g).map a).app ((g ≫ f) ⁻¹ᵁ V)
      (sectionPull g _ _ (sectionPull f V M s)) =
      sectionPull g _ _ (a.app _ (sectionPull f V M s)) :=
    congrArg (fun z => z.app (f ⁻¹ᵁ V) (sectionPull f V M s))
      ((pullbackPushforwardAdjunction g).unit.naturality a).symm
  unfold along
  rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, section_iter,
    ConcreteCategory.comp_apply, en, e, ← section_iter, ← ConcreteCategory.comp_apply,
    ← Hom.comp_app, Iso.hom_inv_id, Hom.id_app]
  rfl
end

section
variable {X Y Z : Scheme.{u}} {M N : X.Modules}

abbrev res (M : X.Modules) {V W : X.Opens} (i : W ⟶ V) (x : Γ(M,V)) : Γ(M,W) :=
  M.presheaf.map i.op x

lemma nat {V W : X.Opens} (a : M ⟶ N) (i : W ⟶ V) (x : Γ(M,V)) :
    res N i (a.app V x) = a.app W (res M i x) :=
  congrArg (fun z => z x) (a.mapPresheaf.naturality i.op).symm

variable (f : Y ⟶ X) [IsOpenImmersion f] (a : LocalMap f M N)

abbrev adjMap (a : LocalMap f M N) := eta f M ≫ (pushforward f).map a

def localLinear (a : LocalMap f M N) (V : X.Opens) (h : V ≤ f.opensRange) :
    Γ(M,V) →ₗ[Γ(X,V)] Γ(N,V) := by
  have : IsIso ((eta f N).val.app (.op V)) :=
    by refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (forget₂ _ Ab) ?_ _
       exact DesModulesOpen.iso_unit f V h N
  exact ((adjMap f a).val.app (.op V) ≫ inv ((eta f N).val.app (.op V))).hom

lemma local_spec (V : X.Opens) (h : V ≤ f.opensRange) (x : Γ(M,V)) :
    (eta f N).app V (localLinear f a V h x) = (adjMap f a).app V x := by
  have : IsIso ((eta f N).val.app (.op V)) :=
    by refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (forget₂ _ Ab) ?_ _
       exact DesModulesOpen.iso_unit f V h N
  exact congrArg (fun z => z x) (show
    ((adjMap f a).val.app (.op V) ≫ inv ((eta f N).val.app (.op V))) ≫
    (eta f N).val.app (.op V) = (adjMap f a).val.app (.op V) by simp)

lemma eta_inj (V : X.Opens) (h : V ≤ f.opensRange) (N : X.Modules) :
    Function.Injective ((eta f N).app V) := by
  have := DesModulesOpen.iso_unit f V h N
  exact (ConcreteCategory.bijective_of_isIso _).injective

lemma local_nat {V W : X.Opens} (i : W ⟶ V) (h : V ≤ f.opensRange) (x : Γ(M,V)) :
    res N i (localLinear f a V h x) =
    localLinear f a W ((leOfHom i).trans h) (res M i x) := by
  apply eta_inj f W ((leOfHom i).trans h)
  exact (nat (eta f N) i _).symm.trans ((congrArg (res _ i) (local_spec f a V h x)).trans
    ((nat (adjMap f a) i x).trans (local_spec f a W _ _).symm))


end

section
variable {X Y Z : Scheme.{u}} {M N : X.Modules}

def Compatible {ι : Type t} {T : ι → Scheme.{u}} (f : ∀ i, T i ⟶ X)
    (a : ∀ i, LocalMap (f i) M N) : Prop :=
  ∀ (i j : ι) (Z : Scheme.{u}) (r : Z ⟶ T i) (s : Z ⟶ T j) (k : Z ⟶ X)
    (hr : r ≫ f i = k) (hs : s ≫ f j = k),
    along (f i) (a i) r k hr = along (f j) (a j) s k hs

variable {ι : Type t} {T : ι → Scheme.{u}} (f : ∀ i, T i ⟶ X)
  [∀ i, IsOpenImmersion (f i)] (a : ∀ i, LocalMap (f i) M N)

lemma agree (ha : Compatible f a) (i j : ι) (V : X.Opens)
    (hi : V ≤ (f i).opensRange) (hj : V ≤ (f j).opensRange) (x : Γ(M,V)) :
    localLinear (f i) (a i) V hi x = localLinear (f j) (a j) V hj x := by
  have ri : Set.range V.ι ⊆ Set.range (f i) := by rw [V.range_ι]; exact hi
  have rj : Set.range V.ι ⊆ Set.range (f j) := by rw [V.range_ι]; exact hj
  have ei := IsOpenImmersion.lift_fac (f i) V.ι ri
  have ej := IsOpenImmersion.lift_fac (f j) V.ι rj
  have hi' := section_along _ (a i) _ _ ei V x _ (local_spec _ (a i) V hi x).symm
  have hj' := section_along _ (a j) _ _ ej V x _ (local_spec _ (a j) V hj x).symm
  rw [ha i j _ _ _ _ ei ej] at hi'
  exact eta_inj V.ι V V.opensRange_ι.ge N (hi'.symm.trans hj')

lemma res_twice {V W U : X.Opens} (i : W ⟶ V) (j : U ⟶ W) (s : Γ(M,V)) :
    res M j (res M i s) = res M (j ≫ i) s :=
  (M.val.map_comp_apply i.op j.op s).symm

variable (c : X → ι) (hc : ∀ x : X, x ∈ (f (c x)).opensRange)

abbrev part (V : X.Opens) (x : X) := V ⊓ (f (c x)).opensRange
abbrev inc (V : X.Opens) (x : X) : part f c V x ⟶ V := homOfLE inf_le_left

include hc in
lemma covers (V : X.Opens) : V ≤ ⨆ x, part f c V x :=
  fun x hx => (le_iSup (part f c V) x) ⟨hx,hc x⟩

def value (V : X.Opens) (s : Γ(M,V)) (x : X) : Γ(N, part f c V x) :=
  localLinear _ (a (c x)) _ inf_le_right (res M (inc f c V x) s)

include hc in
lemma exists_value (ha : Compatible f a) (V : X.Opens) (s : Γ(M,V)) :
    ∃ t : Γ(N,V), ∀ i (W : X.Opens) (j : W ⟶ V) (h : W ≤ (f i).opensRange),
      res N j t = localLinear _ (a i) W h (res M j s) := by
  have hv : TopCat.Presheaf.IsCompatible N.presheaf (part f c V) (value f a c V s) := by
    intro x y
    let l : part f c V x ⊓ part f c V y ⟶ part f c V x := homOfLE inf_le_left
    let r : part f c V x ⊓ part f c V y ⟶ part f c V y := homOfLE inf_le_right
    refine (local_nat _ (a (c x)) l inf_le_right (res M (inc f c V x) s)).trans ?_
    refine Eq.trans ?_ (local_nat _ (a (c y)) r inf_le_right (res M (inc f c V y) s)).symm
    rw [res_twice, res_twice]
    exact agree f a ha _ _ _ _ _ _
  obtain ⟨t,ht⟩ := (TopCat.Sheaf.existsUnique_gluing'
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj N)
    (part f c V) V (inc f c V) (covers f c hc V) _ hv).exists
  refine ⟨t, fun i W j h => ?_⟩
  apply TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf X.ringCatSheaf).obj N)
    (part f c W) W (inc f c W) (covers f c hc W)
  intro x
  let k : part f c W x ⟶ part f c V x :=
    homOfLE (inf_le_inf_right _ (leOfHom j))
  have e : res N (inc f c V x) t = value f a c V s x := ht x
  refine (res_twice j (inc f c W x) t).trans ?_
  refine Eq.trans ?_ (local_nat _ (a i) (inc f c W x) h _).symm
  rw [show inc f c W x ≫ j = k ≫ inc f c V x from Subsingleton.elim _ _,
    ← res_twice, e, value, local_nat, res_twice, res_twice]
  exact agree f a ha _ _ _ _ _ _

end

section
variable {X Y Z : Scheme.{u}} {M N : X.Modules}
variable {ι : Type t} {T : ι → Scheme.{u}} (f : ∀ i, T i ⟶ X)
  [∀ i, IsOpenImmersion (f i)] (a : ∀ i, LocalMap (f i) M N)
variable (c : X → ι) (hc : ∀ x : X, x ∈ (f (c x)).opensRange) (ha : Compatible f a)

def glueFn (V : X.Opens) (s : Γ(M,V)) : Γ(N,V) :=
  (exists_value f a c hc ha V s).choose

lemma glueFn_res {V W : X.Opens} (i : ι) (j : W ⟶ V) (h : W ≤ (f i).opensRange)
    (s : Γ(M,V)) : res N j (glueFn f a c hc ha V s) =
      localLinear _ (a i) W h (res M j s) :=
  (exists_value f a c hc ha V s).choose_spec i W j h

include hc in
lemma ext_section (V : X.Opens) (s t : Γ(N,V))
    (e : ∀ x, res N (inc f c V x) s = res N (inc f c V x) t) : s = t :=
  TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf X.ringCatSheaf).obj N)
    (part f c V) V (inc f c V) (covers f c hc V) s t e

lemma res_smul {V W : X.Opens} (j : W ⟶ V) (r : Γ(X,V)) (s : Γ(M,V)) :
    res M j (r • s) = X.presheaf.map j.op r • res M j s := M.map_smul j r s

def glueLinear (V : X.Opens) : Γ(M,V) →ₗ[Γ(X,V)] Γ(N,V) where
  toFun := glueFn f a c hc ha V
  map_add' s t := by
    apply ext_section f c hc
    intro x
    simp only [glueFn_res f a c hc ha (c x) (inc f c V x) inf_le_right, map_add]
  map_smul' r s := by
    apply ext_section f c hc
    intro x
    change res N _ (glueFn f a c hc ha V (r • s)) =
      res N (inc f c V x) (r • glueFn f a c hc ha V s)
    rw [glueFn_res f a c hc ha (c x) _ inf_le_right, res_smul, res_smul,
      LinearMap.map_smul, glueFn_res f a c hc ha (c x) _ inf_le_right]

def glue : M ⟶ N where
  val := {
    app V := ModuleCat.ofHom (glueLinear f a c hc ha V.unop)
    naturality := by
      intro V W i
      apply ModuleCat.hom_ext
      ext s
      change glueFn f a c hc ha W.unop (res M i.unop s) =
        res N i.unop (glueFn f a c hc ha V.unop s)
      apply ext_section f c hc
      intro x
      rw [glueFn_res f a c hc ha (c x) _ inf_le_right, res_twice, res_twice,
        glueFn_res f a c hc ha (c x) _ inf_le_right] }

lemma glue_spec (i : ι) : (modulePullback (f i)).map (glue f a c hc ha) = a i := by
  apply Scheme.Modules.hom_ext
  intro W
  suffices ∀ (V : X.Opens), V ≤ (f i).opensRange →
      ((modulePullback (f i)).map (glue f a c hc ha)).app (f i ⁻¹ᵁ V) =
      (a i).app (f i ⁻¹ᵁ V) by
    rw [← (f i).preimage_image_eq W]
    exact this _ (by rw [← (f i).image_top_eq_opensRange]; exact Set.image_mono le_top)
  intro V h
  have := DesModulesOpen.iso_unit (f i) V h M
  apply (cancel_epi ((eta (f i) M).app V)).mp
  ext s
  have e := congrArg (fun z => z.app V s)
    ((pullbackPushforwardAdjunction (f i)).unit.naturality (glue f a c hc ha)).symm
  refine e.trans ?_
  have es : glueFn f a c hc ha V s = localLinear _ (a i) V h s := by
    have hs := glueFn_res f a c hc ha i (𝟙 V) h s
    simpa [res] using hs
  change (eta (f i) N).app V (glueFn f a c hc ha V s) = (adjMap _ (a i)).app V s
  rw [es, local_spec]

end

section
variable {X Y Z : Scheme.{u}} {M N : X.Modules}

open Pseudofunctor.LocallyDiscreteOpToCat
lemma along_comp {W : Scheme.{u}} (f : Y ⟶ X) (a : LocalMap f M N)
    (r : Z ⟶ Y) (k : Z ⟶ X) (e : r ≫ f = k)
    (s : W ⟶ Z) (l : W ⟶ X) (d : s ≫ k = l) :
    along k (along f a r k e) s l d =
    along f a (s ≫ r) l (by rw [Category.assoc,e,d]) := by
  subst k l
  exact pullHom_pullHom (F := modules) (M₁ := M) (M₂ := N) (f₁ := f) (f₂ := f)
    a r _ _ s _ _ rfl rfl rfl rfl

lemma along_id (f : Y ⟶ X) (a : LocalMap f M N) :
    along f a (𝟙 Y) f (Category.id_comp f) = a := by
  exact pullHom_id (F := modules) (M₁ := M) (M₂ := N) (f₁ := f) (f₂ := f) a

lemma along_map (f : Y ⟶ X) (a : M ⟶ N) (r : Z ⟶ Y) (k : Z ⟶ X) (e : r ≫ f = k) :
    along f ((modulePullback f).map a) r k e = (modulePullback k).map a := by
  unfold along
  rw [← Category.assoc, ← iter_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma along_iff (f : Y ⟶ X) (a b : LocalMap f M N)
    (r : Z ⟶ Y) (k : Z ⟶ X) (e : r ≫ f = k) :
    along f a r k e = along f b r k e ↔ (modulePullback r).map a = (modulePullback r).map b := by
  unfold along
  rw [cancel_epi, cancel_mono]

def splitMap (g : Y ⟶ X) (r : Z ⟶ Y) :
    LocalMap (r ≫ g) M N ≃ LocalMap r ((modulePullback g).obj M) ((modulePullback g).obj N) :=
  ((modules.overMapCompPresheafHomIso M N g).app (.op (Over.mk r))).toEquiv

lemma split_along {W : Scheme.{u}} (g : Y ⟶ X) (r : Z ⟶ Y) (s : W ⟶ Z)
    (k : W ⟶ Y) (h : s ≫ r = k) (a : LocalMap (r ≫ g) M N) :
    along r (splitMap g r a) s k h =
    splitMap g k (along _ a s (k ≫ g) (by rw [← Category.assoc,h])) := by
  subst k
  exact (congrArg (fun z => z a) ((modules.overMapCompPresheafHomIso M N g).hom.naturality
    (Over.homMk s rfl : Over.mk (s ≫ r) ⟶ Over.mk r).op)).symm

lemma split_apply (g : Y ⟶ X) (r : Z ⟶ Y) (a : LocalMap g M N) :
    splitMap g r (along g a r _ rfl) = (modulePullback r).map a := by
  change (iter g r _ rfl M).inv ≫ along g a r _ rfl ≫ (iter g r _ rfl N).hom = _
  simp [along]

end

section
variable {X Y Z : Scheme.{u}} {M N : X.Modules}
variable {ι : Type t} {T : ι → Scheme.{u}} {f : ∀ i, T i ⟶ X}
  {a : ∀ i, LocalMap (f i) M N}

def Good (f : ∀ i, T i ⟶ X) (a : ∀ i, LocalMap (f i) M N) (g : Y ⟶ X)
    (b : LocalMap g M N) : Prop :=
  ∀ (i : ι) (Z : Scheme.{u}) (r : Z ⟶ Y) (s : Z ⟶ T i) (k : Z ⟶ X)
    (hr : r ≫ g = k) (hs : s ≫ f i = k),
    along g b r k hr = along (f i) (a i) s k hs

lemma Good.pull {g : Y ⟶ X} {b : LocalMap g M N} (hb : Good f a g b)
    (r : Z ⟶ Y) (k : Z ⟶ X) (e : r ≫ g = k) :
    Good f a k (along g b r k e) := by
  intro i W p q l ep eq
  rw [along_comp]
  exact hb i W _ _ _ _ eq

lemma Good.unique (hf : Presieve.ofArrows T f ∈ fpqcPrecoverage X)
    (hm : IsQuasicoherent M) (hn : IsQuasicoherent N)
    {g : Y ⟶ X} {b d : LocalMap g M N} (hb : Good f a g b) (hd : Good f a g d) : b = d := by
  let C : Scheme.Cover.{t} (Scheme.propQCPrecoverage @Flat) X :=
    { I₀ := ι, X := T, f := f, mem₀ := hf }
  let V := C.pullback₂ g
  apply map_ext_fpqc V.f V.mem₀ (pull_qc g hm) (pull_qc g hn)
  intro i
  apply (along_iff _ _ _ _ _ rfl).mp
  exact (hb i _ _ (pullback.fst (f i) g) _ rfl pullback.condition).trans
    (hd i _ _ _ _ rfl pullback.condition).symm

variable {κ : Type v} {U : κ → Scheme.{u}} (p : ∀ j, U j ⟶ Y)
    (hp : Presieve.ofArrows U p ∈ fpqcPrecoverage Y)
    (hm : IsQuasicoherent M) (hn : IsQuasicoherent N)

include hp hm hn in
lemma good_local (g : Y ⟶ X) (b : LocalMap g M N)
    (h : ∀ j, Good f a (p j ≫ g) (along g b (p j) _ rfl)) : Good f a g b := by
  intro i W r s k hr hs
  let C : Scheme.Cover.{v} (Scheme.propQCPrecoverage @Flat) Y :=
    { I₀ := κ, X := U, f := p, mem₀ := hp }
  let V := C.pullback₂ r
  apply map_ext_fpqc V.f V.mem₀ (pull_qc k hm) (pull_qc k hn)
  intro j
  apply (along_iff _ _ _ _ _ rfl).mp
  let q := pullback.fst (p j) r
  have e : q ≫ p j = V.f j ≫ r := pullback.condition
  have e' : q ≫ p j ≫ g = V.f j ≫ k := by rw [← Category.assoc,e,Category.assoc,hr]
  have t := h j i _ q (V.f j ≫ s) (V.f j ≫ k) e' (by rw [Category.assoc,hs])
  rw [along_comp] at t
  rw [along_comp,along_comp]
  exact (by simpa only [e] using t)

include hp hm hn in
lemma good_glue (hf : Presieve.ofArrows T f ∈ fpqcPrecoverage X)
    (g : Y ⟶ X)
    (lift : ∀ b : ∀ j, LocalMap (p j) ((modulePullback g).obj M) ((modulePullback g).obj N),
      Compatible p b → ∃ d : LocalMap g M N, ∀ j, (modulePullback (p j)).map d = b j)
    (h : ∀ j, ∃ b, Good f a (p j ≫ g) b) : ∃ b, Good f a g b := by
  choose b hb using h
  have hc : Compatible p (fun j => splitMap g (p j) (b j)) := by
    intro i j W r s k hr hs
    rw [split_along,split_along]
    exact congrArg (splitMap g k) (Good.unique hf hm hn ((hb i).pull _ _ _) ((hb j).pull _ _ _))
  obtain ⟨d,hd⟩ := lift _ hc
  refine ⟨d,good_local p hp hm hn g d fun j => ?_⟩
  have e := (splitMap (M := M) (N := N) g (p j)).injective
    ((split_apply g (p j) d).trans (hd j))
  rw [e]
  exact hb j

end

section
variable {X Y Z : Scheme.{u}} {M N : X.Modules}

lemma along_comm (f : Y ⟶ X) (a : LocalMap f M N) (r s : Z ⟶ Y)
    (k : Z ⟶ X) (hr : r ≫ f = k) (hs : s ≫ f = k)
    (h : along f a r k hr = along f a s k hs) :
    (modulePullback r).map a ≫ (iter f r k hr N).inv ≫ (iter f s k hs N).hom =
    ((iter f r k hr M).inv ≫ (iter f s k hs M).hom) ≫ (modulePullback s).map a := by
  have e := congrArg (fun z => (iter f r k hr M).inv ≫ z ≫ (iter f s k hs N).hom) h
  simpa only [along,Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id] using e

lemma affine_lift {A B : CommRingCat.{u}} [Algebra A B] [Module.FaithfullyFlat A B]
    {L K : (Spec A).Modules} (hl : IsQuasicoherent L) (hk : IsQuasicoherent K)
    (b : ∀ _ : Unit, LocalMap (Spec.map (structMap A B)) L K)
    (h : Compatible (T := fun _ : Unit => Spec B) (fun _ => Spec.map (structMap A B)) b) :
    ∃ d : L ⟶ K, ∀ i, (modulePullback (Spec.map (structMap A B))).map d = b i := by
  have hc : Affine.Compatible (canonical B L) (canonical B K) (b ()) := by
    unfold Affine.Compatible
    rw [canonical_transition,canonical_transition]
    exact along_comm _ _ _ _ _ _ _ (h () () _ _ _ _ (face_base A B (0 : Fin 2))
      (face_base A B (1 : Fin 2)))
  obtain ⟨d,hd⟩ := affine_full hl hk (b ()) hc
  exact ⟨d,fun _ => hd⟩
variable {ι : Type t} {T : ι → Scheme.{u}} {f : ∀ i, T i ⟶ X}
  {a : ∀ i, LocalMap (f i) M N}
variable (hf : Presieve.ofArrows T f ∈ fpqcPrecoverage X)
    (hm : IsQuasicoherent M) (hn : IsQuasicoherent N)
include hf hm hn

lemma good_spec {A B : CommRingCat.{u}} (g : Spec A ⟶ X) (φ : A ⟶ B)
    (hφ : Flat (Spec.map φ)) (hs : Surjective (Spec.map φ))
    (h : ∃ b, Good f a (Spec.map φ ≫ g) b) : ∃ b, Good f a g b := by
  let := φ.hom.toAlgebra
  have : Module.FaithfullyFlat A B := (flat_and_surjective_SpecMap_iff φ).mp ⟨hφ,hs⟩
  apply good_glue (U := fun _ : Unit => Spec B) (fun _ => Spec.map φ) _ hm hn hf g
  · exact affine_lift (B := B) (pull_qc g hm) (pull_qc g hn)
  · exact fun _ => h
  · rw [Presieve.ofArrows_of_unique]
    exact Scheme.Hom.singleton_mem_propQCPrecoverage (P := @Flat) hφ

lemma good_open (g : Y ⟶ X) (V : Y.OpenCover)
    (h : ∀ j, ∃ b, Good f a (V.f j ≫ g) b) : ∃ b, Good f a g b := by
  have hp : Presieve.ofArrows V.X V.f ∈ fpqcPrecoverage Y :=
    Scheme.zariskiPrecoverage_le_propQCPrecoverage (P := @Flat) _ V.mem₀
  refine good_glue V.f hp hm hn hf g ?_ h
  intro b hb
  choose c y hy using V.exists_eq
  have hc : ∀ x : Y, x ∈ (V.f (c x)).opensRange := fun x => ⟨y x,hy x⟩
  exact ⟨_,glue_spec V.f b c hc hb⟩


end

/-- To prove a property over an affine chart, first lift along a single
faithfully flat affine map, then along an open cover of its source whose
composites factor through members of the original cover. -/
lemma affine_of_refinement {X : Scheme.{u}} {ι : Type t} {T : ι → Scheme.{u}}
    {f : ∀ i, T i ⟶ X} (hf : Presieve.ofArrows T f ∈ fpqcPrecoverage X)
    (P : ∀ {Y : Scheme.{u}}, (Y ⟶ X) → Prop)
    (hfac : ∀ {Y : Scheme.{u}} (g : Y ⟶ X) (i : ι) (s : Y ⟶ T i), s ≫ f i = g → P g)
    (hopen : ∀ {Y : Scheme.{u}} (g : Y ⟶ X) (V : Y.OpenCover.{u}),
      (∀ i, P (V.f i ≫ g)) → P g)
    (hspec : ∀ {A B : CommRingCat.{u}} (g : Spec A ⟶ X) (φ : A ⟶ B),
      Flat (Spec.map φ) → Surjective (Spec.map φ) → P (Spec.map φ ≫ g) → P g)
    {A : CommRingCat.{u}} (g : Spec A ⟶ X) : P g := by
  let C : Scheme.Cover.{t} (Scheme.propQCPrecoverage @Flat) X :=
    { I₀ := ι, X := T, f := f, mem₀ := hf }
  obtain ⟨V,fin,fac⟩ := affine_refinement (C.pullback₂ g)
  let v := Sigma.desc V.cover.f
  have : Finite V.cover.I₀ := fin
  have (i : V.cover.I₀) : IsAffine (V.cover.X i) := inferInstanceAs (IsAffine (Spec (V.X i)))
  have : IsAffine (∐ V.cover.X) := by infer_instance
  have : Flat v := V.cover.sigma.map_prop default
  have : Surjective v := inferInstanceAs (Surjective (Sigma.desc V.cover.f))
  let e := (∐ V.cover.X).isoSpec.inv
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (e ≫ v)
  have hv : Flat (Spec.map φ) := by rw [hφ]; infer_instance
  have hs : Surjective (Spec.map φ) := by rw [hφ]; infer_instance
  apply hspec g φ hv hs
  rw [hφ]
  let D := (sigmaOpenCover V.cover.X).pullback₂ e
  apply hopen _ D
  intro i
  obtain ⟨j,q,_,eq⟩ := fac i
  let l := Sigma.ι V.cover.X i
  let r := pullback.fst l e
  let s := r ≫ q ≫ pullback.fst (f j) g
  have hq : q ≫ pullback.snd (f j) g = V.cover.f i := eq
  have hr : r ≫ l = D.f i ≫ e := pullback.condition
  have hl : l ≫ v = V.cover.f i := Sigma.ι_comp_desc _ _
  have w : s ≫ f j = D.f i ≫ (e ≫ v) ≫ g := by
    unfold s
    rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc q,hq,
      ← hl,Category.assoc l,← Category.assoc r,hr]
    simp only [Category.assoc]
  exact hfac _ j s w

section
variable {X Y Z : Scheme.{u}} {M N : X.Modules}
variable {ι : Type t} {T : ι → Scheme.{u}} {f : ∀ i, T i ⟶ X}
  {a : ∀ i, LocalMap (f i) M N}
variable (hf : Presieve.ofArrows T f ∈ fpqcPrecoverage X)
    (hm : IsQuasicoherent M) (hn : IsQuasicoherent N) (ha : Compatible f a)
include hf hm hn ha

lemma good_affine {A : CommRingCat.{u}} (g : Spec A ⟶ X) : ∃ b, Good f a g b := by
  apply affine_of_refinement hf (fun {_} g => ∃ b, Good f a g b) ?_ ?_ ?_ g
  · intro Y k j s w
    have hj : Good f a (f j) (a j) := fun i => ha j i
    exact ⟨_,hj.pull s k w⟩
  · exact fun {_} => good_open hf hm hn
  · exact fun {_ _} => good_spec hf hm hn

lemma compatible_full : ∃ d : M ⟶ N, ∀ i, (modulePullback (f i)).map d = a i := by
  obtain ⟨b,hb⟩ := good_open hf hm hn (a := a) (𝟙 X) X.affineCover
    (fun i => good_affine hf hm hn ha (X.affineCover.f i ≫ 𝟙 X))
  let d := (pullbackId X).inv.app M ≫ b ≫ (pullbackId X).hom.app N
  have ed : (modulePullback (𝟙 X)).map d = b := by
    apply (cancel_mono ((pullbackId X).hom.app N)).mp
    exact ((pullbackId X).hom.naturality d).trans (by simp [d])
  refine ⟨d,fun i => ?_⟩
  have e := hb i _ (f i) (𝟙 _) (f i) (Category.comp_id _) (Category.id_comp _)
  rw [← ed,along_map,along_id] at e
  exact e

end

section
variable {X Y Z : Scheme.{u}} {M N : X.Modules}
variable {ι : Type t} {T : ι → Scheme.{u}} {f : ∀ i, T i ⟶ X}
  {a : ∀ i, LocalMap (f i) M N}
lemma along_over (g : Y ⟶ X) (b : LocalMap g M N) (r : Z ⟶ Y) (k : Z ⟶ X)
    (e : r ≫ g = k) : along g b r k e =
    (modules.presheafHom (S := X) M N).map (Over.homMk r e : Over.mk k ⟶ Over.mk g).op b := by
  subst k
  rfl

lemma data_compatible
    (b : (modules.toDescentData f).obj M ⟶ (modules.toDescentData f).obj N) :
    Compatible f (M := M) (N := N) b.hom := by
  intro i j W r s k hr hs
  have hc := ((Pseudofunctor.DescentData.subtypeCompatibleHomEquiv modules f
    (M := M) (N := N)).symm b).property
  rw [along_over,along_over]
  exact hc i j (Over.mk k) (Over.homMk r hr) (Over.homMk s hs)
    (by ext; exact hr.trans hs.symm)

lemma data_full (hf : Presieve.ofArrows T f ∈ fpqcPrecoverage X)
    (hm : IsQuasicoherent M) (hn : IsQuasicoherent N) :
    Function.Surjective (fun d : M ⟶ N => (modules.toDescentData f).map d) := by
  intro b
  obtain ⟨d,hd⟩ := compatible_full hf hm hn (data_compatible b)
  exact ⟨d,Pseudofunctor.DescentData.hom_ext hd⟩

lemma restriction_bijective (sq : ∀ i j, ChosenPullback (f i) (f j))
    (tr : ∀ i j k, ChosenPullback₃ (sq i j) (sq j k) (sq i k))
    (hf : Presieve.ofArrows T f ∈ fpqcPrecoverage X)
    (hm : IsQuasicoherent M) (hn : IsQuasicoherent N) :
    Function.Bijective (fun d : M ⟶ N => (restriction modules sq tr).map d) := by
  refine ⟨restriction_injective sq tr hf hm hn, fun b => ?_⟩
  let E := Pseudofunctor.DescentData'.descentDataEquivalence modules sq tr
  let F := E.fullyFaithfulInverse
  obtain ⟨d,hd⟩ := data_full hf hm hn
    (F.preimage (X := (modules.toDescentData f).obj M) (Y := (modules.toDescentData f).obj N) b)
  exact ⟨d,(congrArg E.inverse.map hd).trans (F.map_preimage b)⟩

end

end GeoVolumeTwo.DesModules.Glue
end

/-! ## Effectivity on the original family

A solution over a test scheme includes identifications on every further
test mapping to a member of the original cover. This lets us use the
same refinement argument as for morphisms without choosing a preferred
refinement on intersections of affine charts.
-/

noncomputable section
namespace GeoVolumeTwo.DesModules
open Descent
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2500
set_option maxHeartbeats 400000

lemma pullQC : DesModulesLocal.PullQC.{u} := by
  intro X Y f M h
  exact pull_qc f h

lemma homQC : DesModulesLocal.HomQC.{u,t} := by
  intro ι S T f hf M N hm hn
  refine ⟨?_,Glue.data_full hf hm hn⟩
  intro a b h
  exact map_ext_fpqc f hf hm hn fun i => congrArg (fun z => z.hom i) h

lemma effective_singleton {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hφ : Flat (Spec.map φ)) (hs : Surjective (Spec.map φ)) :
    DesModulesLocal.Effective (T := fun _ : Unit => Spec B) (fun _ => Spec.map φ) := by
  let := φ.hom.toAlgebra
  have : Module.FaithfullyFlat A B := (flat_and_surjective_SpecMap_iff φ).mp ⟨hφ,hs⟩
  intro E hE
  obtain ⟨M,e⟩ := Affine.affine_effective (A := A) (B := B) E (hE ())
  exact ⟨tilde M,inferInstanceAs (tilde M).IsQuasicoherent,e⟩

section
variable {ι : Type t} {X : Scheme.{u}} {T : ι → Scheme.{u}} {f : ∀ i, T i ⟶ X}
    (hf : Presieve.ofArrows T f ∈ fpqcPrecoverage X)
    (D : modules.DescentData f) (hd : ∀ i, IsQuasicoherent (X := T i) (D.obj i))
include hf hd

lemma solution_open {Y : Scheme.{u}} (g : Y ⟶ X) (V : Y.OpenCover.{u})
    (h : ∀ i, DesModulesLocal.Solution D (V.f i ≫ g)) : DesModulesLocal.Solution D g :=
  DesModulesLocal.glue pullQC homQC homQC hf D hd g V.f
    (Scheme.zariskiPrecoverage_le_fpqcPrecoverage _ V.mem₀)
    (DesModulesOpen.effective V) h

lemma solution_spec {A B : CommRingCat.{u}} (g : Spec A ⟶ X) (φ : A ⟶ B)
    (hφ : Flat (Spec.map φ)) (hs : Surjective (Spec.map φ))
    (h : DesModulesLocal.Solution D (Spec.map φ ≫ g)) : DesModulesLocal.Solution D g := by
  have hp : Presieve.ofArrows (fun _ : Unit => Spec B) (fun _ => Spec.map φ) ∈
      fpqcPrecoverage (Spec A) := by
    rw [Presieve.ofArrows_of_unique]
    exact Scheme.Hom.singleton_mem_propQCPrecoverage (P := @Flat) hφ
  exact DesModulesLocal.glue pullQC homQC homQC hf D hd g _ hp
    (effective_singleton φ hφ hs) (fun _ => h)

lemma solution_affine {A : CommRingCat.{u}} (g : Spec A ⟶ X) : DesModulesLocal.Solution D g :=
  Glue.affine_of_refinement hf (fun {_} k => DesModulesLocal.Solution D k)
    (fun {_} => DesModulesLocal.factor pullQC D hd)
    (fun {_} => solution_open hf D hd)
    (fun {_ _} => solution_spec hf D hd) g

lemma descend_object :
    ∃ M : X.Modules, IsQuasicoherent M ∧ Nonempty ((modules.toDescentData f).obj M ≅ D) :=
  DesModulesLocal.finish D (solution_open hf D hd (𝟙 X) X.affineCover
    (fun i => solution_affine hf D hd (X.affineCover.f i ≫ 𝟙 X)))

end

/-- Effective fpqc descent of quasi-coherent modules, with arbitrary morphisms. -/
theorem quasiCoherent : Specs.GeoVolumeTwo.DesModules.quasiCoherent.{u,t} := by
  intro ι S T f hf sq tr
  refine ⟨fun M hm i => pull_qc (f i) hm,
    fun M N hm hn => Glue.restriction_bijective sq tr hf hm hn, ?_⟩
  intro D hd
  let E := Pseudofunctor.DescentData'.descentDataEquivalence modules sq tr
  obtain ⟨M,hm,⟨e⟩⟩ := descend_object hf (E.functor.obj D) hd
  exact ⟨M,hm,⟨E.inverse.mapIso e ≪≫ (E.unitIso.app D).symm⟩⟩

theorem finiteLocallyFree : Specs.GeoVolumeTwo.DesModules.finiteLocallyFree.{u,t} :=
  finite_of_qc quasiCoherent

theorem fixedRank : Specs.GeoVolumeTwo.DesModules.fixedRank.{u,t} :=
  fixed_of_qc quasiCoherent

end GeoVolumeTwo.DesModules
end
