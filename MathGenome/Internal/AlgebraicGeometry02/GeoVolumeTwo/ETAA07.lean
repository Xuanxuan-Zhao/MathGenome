import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaEmbed
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaClopens
import Mathlib.Algebra.Module.ZMod
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA07
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaClopens
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPresSections
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPresLocalSystems
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA03
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaEmbed
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaImages
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

open AlgebraicGeometry CategoryTheory Limits Opposite IsLocalRing
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Slice GeoVolumeTwo.EtaHenselStages
open GeoVolumeTwo.HenselianSections
universe u
noncomputable section
namespace GeoVolumeTwo.ETAA07
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {A : Type u} [CommRing A] [HenselianLocalRing A]
    {X Y : Scheme.{u}}

lemma open_of_fiber (p : X ⟶ Spec (.of A)) [IsProper p] (U : X.Opens)
    (h : ∀ z, pullback.fst p (closed A) z ∈ U) : U = ⊤ := by
  apply top_unique
  intro x _
  by_contra hn
  have hc := p.isClosedMap _ U.isOpen.isClosed_compl
  obtain ⟨y,hy,ey⟩ := (specializes_closedPoint (p x)).mem_closed hc
    (show p x ∈ p '' (U : Set X)ᶜ from ⟨x,hn,rfl⟩)
  have hy' : y ∈ Set.range (pullback.fst p (closed A)) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨closedPoint (ResidueField A),(comap_closedPoint (residue A)).trans ey.symm⟩
  obtain ⟨z,rfl⟩ := hy'
  exact hy (h z)

variable {C : Type (u+1)} [Category.{u} C] [HasColimitsOfSize.{u,u} C]
  [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology C]
  {c : continuousChange.{u}} (a : Adjoints C c)

lemma restriction_natural (i : Y ⟶ X) {F G : Sh X C} (f : F ⟶ G) :
    f.hom.app (op (identityObject X)) ≫ restriction (c := c) a i G =
      restriction (c := c) a i F ≫
        ((inverseImage C i).map f).hom.app (op (identityObject Y)) := by
  have e := congrArg (fun k => k.hom.app (op (identityObject X))) ((a i).unit.naturality f)
  change f.hom.app _ ≫ ((a i).unit.app G).hom.app _ =
    ((a i).unit.app F).hom.app _ ≫ ((inverseImage C i).map f).hom.app
      (op ((change i).obj (identityObject X))) at e
  unfold restriction
  erw [← Category.assoc, e, Category.assoc, Category.assoc, NatTrans.naturality]
  rfl


abbrev Γ₀ (X : Scheme.{u}) (C : Type (u+1)) [Category.{u} C] :=
  sheafToPresheaf X.smallEtaleTopology C ⋙ (evaluation _ C).obj (op (identityObject X))

def compare (i : Y ⟶ X) : Γ₀ X C ⟶ inverseImage C i ⋙ Γ₀ Y C where
  app F := restriction (c := c) a i F
  naturality _ _ f := restriction_natural (c := c) a i f

/-- If restriction detects equality for every sheaf, the cokernel of a
subsheaf detects whether an extension takes values in that subsheaf. -/
lemma subobject {D E : Type*} [Category* D] [Category* E] [Abelian D]
    {L R : D ⥤ E} [PreservesFiniteLimits L] [PreservesFiniteLimits R]
    (b : L ⟶ R) (hb : ∀ M, Mono (b.app M)) {M N : D} (j : M ⟶ N) [Mono j]
    (h : IsIso (b.app N)) : IsIso (b.app M) := by
  let q := cokernel.π j
  let k := R.map j ≫ inv (b.app N)
  have hz : j ≫ q = j ≫ (0 : N ⟶ cokernel j) := by simp [q]
  have eq (u : N ⟶ cokernel j) : k ≫ L.map u ≫ b.app _ = R.map (j ≫ u) := by
    rw [b.naturality, Functor.map_comp]
    simp [k]
  have he : k ≫ L.map q = k ≫ L.map (0 : N ⟶ cokernel j) := by
    rw [← cancel_mono (b.app (cokernel j)), Category.assoc k, Category.assoc k (L.map 0), eq, eq, hz]
  have hk : IsLimit (Fork.ofι j hz) := Abelian.monoIsKernelOfCokernel _ (colimit.isColimit _)
  obtain ⟨l,hl⟩ := Fork.IsLimit.lift' (isLimitForkMapOfIsLimit L hz hk) k he
  change l ≫ L.map j = k at hl
  have w : l ≫ b.app M = 𝟙 _ := by
    rw [← cancel_mono (R.map j), Category.assoc, ← b.naturality, ← Category.assoc, hl]
    simp [k]
  have : IsSplitEpi (b.app M) := ⟨⟨l,w⟩⟩
  exact isIso_of_mono_of_isSplitEpi _

variable {FC : C → C → Type u} {CC : C → Type u}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{u} C FC]
  [PreservesFilteredColimits (forget C)] [HasLimitsOfSize.{u,u} C]

omit [PreservesFilteredColimits (forget C)] in
lemma germ_eq (i : Y ⟶ X) (F : Sh X C) {U : X.Etale}
    (x y : ToType (F.obj.obj (op U)))
    (e : ((a i).unit.app F).hom.app (op U) x = ((a i).unit.app F).hom.app (op U) y)
    {K : Type u} [Field K] [IsSepClosed K] (s : Point Y K)
    (v : (Scheme.pointSmallEtale (s ≫ i)).fiber.obj U) :
    (Scheme.pointSmallEtale (s ≫ i)).toPresheafFiber U v F.obj x =
    (Scheme.pointSmallEtale (s ≫ i)).toPresheafFiber U v F.obj y := by
  let t := Scheme.pointSmallEtale (s ≫ i)
  let M := t.presheafFiber.obj F.obj
  let g : F ⟶ t.skyscraperSheaf M := ⟨t.skyscraperPresheafHomEquiv (𝟙 M)⟩
  let B := (Scheme.pointSmallEtale s).skyscraperSheaf M
  let j : (direct C c i).obj B ≅ t.skyscraperSheaf M := (EtaImages.skyIso C i s).app M
  obtain ⟨l,hl⟩ := ((a i).homEquiv F B).surjective (g ≫ j.inv)
  have hg : g = (a i).unit.app F ≫ (direct C c i).map l ≫ j.hom := by
    rw [Adjunction.homEquiv_unit] at hl
    erw [← Category.assoc, hl, Category.assoc, j.inv_hom_id, Category.comp_id]
  have eg : g.hom.app (op U) x = g.hom.app (op U) y := by
    rw [hg]
    let h := ((direct C c i).map l ≫ j.hom).hom.app (op U)
    change (((a i).unit.app F).hom.app (op U) ≫ h) x = (((a i).unit.app F).hom.app (op U) ≫ h) y
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, e]
  have h : g.hom.app (op U) ≫ Pi.π (fun _ : t.fiber.obj U => M) v =
      t.toPresheafFiber U v F.obj :=
    (t.skyscraperPresheafHomEquiv_app_π (P := F.obj) (𝟙 M) U v).trans (Category.comp_id _)
  change t.toPresheafFiber U v F.obj x = t.toPresheafFiber U v F.obj y
  rw [← h, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, eg]

lemma injective (p : X ⟶ Spec (.of A)) [IsProper p]
    [X.smallEtaleTopology.HasSheafCompose (forget C)] (F : Sh X C) :
    Function.Injective (restriction (c := c) a (pullback.fst p (closed A)) F) := by
  let Z := pullback p (closed A)
  let i := pullback.fst p (closed A)
  let G := (inverseImage C i).obj F
  let b := (a i).unit.app F
  intro x y e
  have eb : b.hom.app (op (identityObject X)) x = b.hom.app (op (identityObject X)) y := by
    apply (ConcreteCategory.bijective_of_isIso (G.obj.map (overIdentity i).inv.op)).injective
    simpa only [restriction, ConcreteCategory.comp_apply] using! e
  have localEq (z : Z) : ∃ (V : X.Etale) (f : V ⟶ identityObject X),
      i z ∈ Set.range f.left ∧ F.obj.map f.op x = F.obj.map f.op y := by
    let K := AlgebraicClosure (Z.residueField z)
    let s : Point Z K := Spec.map (CommRingCat.ofHom (algebraMap (Z.residueField z) K)) ≫
      Z.fromSpecResidueField z
    let t := Scheme.pointSmallEtale (s ≫ i)
    let v : t.fiber.obj (identityObject X) := Over.homMk (s ≫ i) (by simp [identityObject])
    have hv := germ_eq (c := c) a i F (U := identityObject X) x y eb s v
    obtain ⟨V,f,w,hw,he⟩ := (t.toPresheafFiber_eq_iff' (P := F.obj) _ v x y).mp hv
    refine ⟨V,f,⟨w.left (default : Spec (.of K)),?_⟩,he⟩
    have eq : w.left ≫ f.left = s ≫ i := congrArg (fun k => k.left) hw
    change (w.left ≫ f.left) (default : Spec (.of K)) = i z
    rw [eq, Scheme.Hom.comp_apply]
    exact congrArg (fun r => i r) (Z.fromSpecResidueField_apply z _)
  choose V f hf he using localEq
  let U : X.Opens := ⟨⋃ z, Set.range (f z).left, isOpen_iUnion fun z =>
    (f z).left.isOpenMap.isOpen_range⟩
  have hu := open_of_fiber p U (fun z => Set.mem_iUnion.mpr ⟨z,hf z⟩)
  have hc := (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr
    (show (U : Set X) = Set.univ by rw [hu]; rfl)
  apply F.isSeparated (identityObject X) _ hc x y
  intro W g hg
  obtain ⟨z,k,rfl⟩ := (Sieve.mem_ofArrows_iff ..).mp hg
  simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply, he]

lemma mono_ab (a : Adjoints AddCommGrpCat.{u} c) (F : AbSheaf (line A).left) :
    Mono (restriction (c := c) a (HenselianSections.inclusion A) F) := by
  have : IsProper (line A).hom := SchemeFoundations.ProperProjectiveSpace.isProper _ 1
  exact (AddCommGrpCat.mono_iff_injective _).mpr (injective (c := c) a (line A).hom F)

lemma sub_mod (R : Type u) [CommRing R] (a : Adjoints (ModuleCat.{u} R) c)
    {F G : ModSheaf (line A).left R} (f : F ⟶ G) [Mono f]
    (h : IsIso (restriction (c := c) a (HenselianSections.inclusion A) G)) :
    IsIso (restriction (c := c) a (HenselianSections.inclusion A) F) := by
  have : IsProper (line A).hom := SchemeFoundations.ProperProjectiveSpace.isProper _ 1
  let i := HenselianSections.inclusion A
  have := ((EtaImages.modules R).1.2.1 i).1
  exact subobject (compare (c := c) a i)
    (fun M => (ModuleCat.mono_iff_injective _).mpr (injective (c := c) a (line A).hom M)) f h

section
variable {D E : Type*} [Category* D] [Category* E] {L R : D ⥤ E}

lemma compare_colimit {J : Type*} [Category* J] {K : J ⥤ D} {s : Cocone K}
    (hs : IsColimit s) [PreservesColimit K L] [PreservesColimit K R]
    (b : L ⟶ R) (h : ∀ j, IsIso (b.app (K.obj j))) {M : D} (e : s.pt ≅ M) :
    IsIso (b.app M) := by
  have : ∀ j, IsIso ((Functor.whiskerLeft K b).app j) := fun j => h j
  have : IsIso (Functor.whiskerLeft K b) :=
    NatIso.isIso_of_isIso_app _
  have := isIso_app_coconePt_of_preservesColimit K b s hs
  rw [← isIso_comp_left_iff (L.map e.hom), b.naturality]
  infer_instance

lemma compare_limit {J : Type*} [Category* J] {K : J ⥤ D} {s : Cone K}
    (hs : IsLimit s) [PreservesLimit K L] [PreservesLimit K R]
    (b : L ⟶ R) (h : ∀ j, IsIso (b.app (K.obj j))) : IsIso (b.app s.pt) := by
  have : ∀ j, IsIso ((Functor.whiskerLeft K b).app j) := fun j => h j
  have : IsIso (Functor.whiskerLeft K b) :=
    NatIso.isIso_of_isIso_app _
  let e := IsLimit.conePointsIsoOfNatIso
    (isLimitOfPreserves L hs) (isLimitOfPreserves R hs) (asIso (Functor.whiskerLeft K b))
  have eq : b.app s.pt = e.hom := by
    apply (isLimitOfPreserves R hs).hom_ext
    intro j
    unfold e
    rw [IsLimit.conePointsIsoOfNatIso_hom_comp]
    exact (b.naturality _).symm
  rw [eq]
  infer_instance
end

lemma product_sub_mod (R : Type u) [CommRing R] (a : Adjoints (ModuleCat.{u} R) c)
    {F : ModSheaf (line A).left R} {n : ℕ} {G : Fin n → ModSheaf (line A).left R}
    (P : Fan G) (hp : IsLimit P) (f : F ⟶ P.pt) [Mono f]
    (h : ∀ j, IsIso (restriction (c := c) a (HenselianSections.inclusion A) (G j))) :
    IsIso (restriction (c := c) a (HenselianSections.inclusion A) F) := by
  let i := HenselianSections.inclusion A
  have := ((EtaImages.modules R).1.2.1 i).1
  exact sub_mod (c := c) R a f (compare_limit hp (compare (c := c) a i) (fun j => h j.as))

open TopologicalSpace

/-- Lift the level sets of a finite-valued section. Injectivity on clopens
ensures that the lifted sets remain disjoint and exhaust the space. -/
lemma lift_labels {S T M : Type*} [TopologicalSpace S] [TopologicalSpace T] [Finite M]
    (i : T → S) (hi : Continuous i)
    (h : Function.Bijective (fun U : Clopens S =>
      (⟨_, U.isClopen.preimage hi⟩ : Clopens T)))
    (g : T → M) (hg : IsLocallyConstant g) :
    ∃ f : S → M, IsLocallyConstant f ∧ ∀ t, f (i t) = g t := by
  have reflect (s r : Set S) (hs : IsClopen s) (hr : IsClopen r)
      (he : i ⁻¹' s = i ⁻¹' r) : s = r :=
    congrArg Clopens.carrier (h.1 (a₁ := ⟨s,hs⟩) (a₂ := ⟨r,hr⟩) (Clopens.ext he))
  choose U hu using fun m => h.2 ⟨_,hg.isClopen_fiber m⟩
  have mem (m : M) (t : T) : i t ∈ U m ↔ g t = m := by
    have e := congrArg Clopens.carrier (hu m)
    exact Set.ext_iff.mp e t
  have cover : (⋃ m, (U m : Set S)) = Set.univ := by
    apply reflect _ _ (isClopen_iUnion_of_finite fun m => (U m).isClopen) isClopen_univ
    exact Set.eq_univ_of_forall fun t => Set.mem_iUnion.mpr ⟨g t,(mem _ _).mpr rfl⟩
  have unique (x : S) (m n : M) (hm : x ∈ U m) (hn : x ∈ U n) : m = n := by
    by_contra hne
    have empty : (U m : Set S) ∩ U n = ∅ := by
      apply reflect _ _ ((U m).isClopen.inter (U n).isClopen) isClopen_empty
      exact Set.eq_empty_of_forall_notMem fun t ht =>
        hne (((mem _ t).mp ht.1).symm.trans ((mem _ t).mp ht.2))
    exact Set.notMem_empty x (empty ▸ (show x ∈ (U m : Set S) ∩ U n from ⟨hm,hn⟩))
  choose f hf using fun x => Set.mem_iUnion.mp (show x ∈ ⋃ m, (U m : Set S) by rw [cover]; trivial)
  refine ⟨f,(IsLocallyConstant.iff_exists_open f).mpr ?_,fun t =>
    unique _ _ _ (hf _) ((mem _ _).mpr rfl)⟩
  exact fun x => ⟨_, (U (f x)).isClopen.2,hf x, fun y hy => unique y _ _ (hf y) hy⟩

open Specs.SchemeFoundations.RelativeProjectiveSpace GeoVolumeTwo.Presentation
abbrev absoluteLine := (projectiveSpace (⊤_ Scheme.{u}) 1).left

lemma lineIso (A : Type u) [CommRing A] :
    Nonempty ((line A).left ≅ absoluteLine ⨯ Spec (.of A)) := by
  let p := terminal.from (Spec (.of A))
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts (⊤_ Scheme.{u}) 1
  obtain ⟨E⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts (Spec (.of A)) 1
  obtain ⟨_,g,_,_,_,_,hg,_⟩ := SchemeFoundations.RelativeProjectiveSpace.baseChange p 1 C E
  exact ⟨hg.isoPullback ≪≫ pullback.congrHom (Subsingleton.elim _ _) rfl ≪≫
    (prodIsoPullback _ _).symm⟩

omit [HenselianLocalRing A] in
/-- Generate on the product model of projective space used by the embedding
theorem, and then pull the entire diagram back along the model isomorphism. -/
lemma generate_embeddable
    (gen : Specs.GeoVolumeTwo.EtaPresent.generation.{u})
    (emb : Specs.GeoVolumeTwo.EtaEmbed.embedding.{u})
    (transport : ∀ {S T : Scheme.{u}} (p : S ⟶ T) {R : Type u} [CommRing R]
      (F : ModSheaf T R), Embeddable F c → Embeddable ((pull R p).obj F) c)
    (R : Type u) [CommRing R] [Finite R] (a : Adjoints (ModuleCat.{u} R) c)
    (F : ModSheaf (line A).left R) :
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
      (D : J ⥤ ModSheaf (line A).left R) (s : Cocone D), (∀ j, Embeddable (D.obj j) c) ∧
        Nonempty (IsColimit s) ∧ Nonempty (s.pt ≅ F) := by
  obtain ⟨e⟩ := lineIso A
  have : IsProper (line A).hom := SchemeFoundations.ProperProjectiveSpace.isProper _ 1
  have := QuasiCompact.compactSpace_of_compactSpace (line A).hom
  have := quasiSeparatedSpace_of_quasiSeparated (line A).hom
  have := QuasiCompact.compactSpace_of_compactSpace e.inv
  have := quasiSeparatedSpace_of_quasiSeparated e.inv
  obtain ⟨J,hJ,hf,D,s,hp,⟨hs⟩,⟨u⟩⟩ := gen _ R ((pull R e.inv).obj F)
  have : (pull R e.hom).IsLeftAdjoint := (a e.hom).isLeftAdjoint
  refine ⟨J,hJ,hf, D ⋙ pull R e.hom, (pull R e.hom).mapCocone s, ?_,
    ⟨isColimitOfPreserves _ hs⟩, ?_⟩
  · intro j
    exact transport e.hom (D.obj j)
      (emb (prod.functor.obj absoluteLine) (.inr rfl) (.of A) R _ (hp j) c)
  · exact ⟨(pull R e.hom).mapIso u ≪≫
      ((inverseComp (c := c) a e.hom e.inv _ e.hom_inv_id.symm).app F).symm ≪≫
      ((EtaImages.inverseId _ (c := c) a _).app F).symm⟩

lemma module_reduction
    (gen : Specs.GeoVolumeTwo.EtaPresent.generation.{u})
    (emb : Specs.GeoVolumeTwo.EtaEmbed.embedding.{u})
    (transport : ∀ {S T : Scheme.{u}} (p : S ⟶ T) {R : Type u} [CommRing R]
      (F : ModSheaf T R), Embeddable F c → Embeddable ((pull R p).obj F) c)
    (R : Type u) [CommRing R] [Finite R] (a : Adjoints (ModuleCat.{u} R) c)
    (sec : ∀ (T : Scheme.{u}) [CompactSpace T] [QuasiSeparatedSpace T],
      PreservesFilteredColimitsOfSize.{u,u} (Γ₀ T (ModuleCat.{u} R)))
    (fin : ∀ B : FiniteImage (line A).left R,
      IsIso (restriction (c := c) a (HenselianSections.inclusion A) (B.sheaf c)))
    (F : ModSheaf (line A).left R) :
    IsIso (restriction (c := c) a (HenselianSections.inclusion A) F) := by
  have : IsProper (line A).hom := SchemeFoundations.ProperProjectiveSpace.isProper _ 1
  let i := HenselianSections.inclusion A
  let q := pullback.snd (line A).hom (closed A)
  have := QuasiCompact.compactSpace_of_compactSpace (line A).hom
  have := quasiSeparatedSpace_of_quasiSeparated (line A).hom
  have := QuasiCompact.compactSpace_of_compactSpace q
  have := quasiSeparatedSpace_of_quasiSeparated q
  have := sec (line A).left
  have := sec (pullback (line A).hom (closed A))
  have : (inverseImage (ModuleCat.{u} R) i).IsLeftAdjoint := (a i).isLeftAdjoint
  obtain ⟨J,hJ,hf,D,s,hp,⟨hs⟩,⟨u⟩⟩ := generate_embeddable (c := c) gen emb transport R a F
  refine compare_colimit hs (compare (c := c) a i) ?_ u
  intro j
  obtain ⟨n,B,P,f,⟨hP⟩,hm⟩ := hp j
  exact product_sub_mod (c := c) R a P hP f (fun k => fin (B k))


section
omit [PreservesFilteredColimits (forget C)] [HasLimitsOfSize.{u,u} C]
  [ConcreteCategory.{u} C FC] [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]

lemma restriction_iff (i : Y ⟶ X) (F : Sh X C) :
    IsIso (restriction (c := c) a i F) ↔
    IsIso (((a i).unit.app F).hom.app (op (identityObject X))) :=
  isIso_comp_right_iff _ _

omit [HasColimitsOfSize.{u,u} C] [∀ T : Scheme.{u}, HasSheafify T.smallEtaleTopology C] in
lemma direct_sections (i : Y ⟶ X) {F G : Sh Y C} (f : F ⟶ G)
    (h : IsIso (f.hom.app (op (identityObject Y)))) :
    IsIso (((direct C c i).map f).hom.app (op (identityObject X))) := by
  change IsIso (f.hom.app (op ((change i).obj (identityObject X))))
  rw [← isIso_comp_left_iff (F.obj.map (overIdentity i).hom.op), f.hom.naturality]
  infer_instance

lemma direct_comparison {W S : Scheme.{u}} {p : W ⟶ X} {q : W ⟶ Y}
    {f : X ⟶ S} {g : Y ⟶ S} (w : p ≫ f = q ≫ g) (F : Sh X C)
    (bc : IsIso ((Etale.baseChange (c := c) a w).app F))
    (h : IsIso (restriction (c := c) a p F)) :
    IsIso (restriction (c := c) a g ((direct C c f).obj F)) := by
  let d := directComp C c p f _ rfl ≪≫ (directComp C c q g _ w).symm
  let B := (Etale.baseChange (c := c) a w).app F
  let G := (inverseImage C p).obj F
  let ev := Γ₀ S C
  have m : (direct C c f).map ((a p).unit.app F) ≫ d.hom.app G =
      (a g).unit.app ((direct C c f).obj F) ≫ (direct C c g).map B :=
    unit_mateEquiv_symm (a p) (a g) d.hom F
  have he := congrArg ev.map m
  rw [Functor.map_comp, Functor.map_comp] at he
  have : IsIso (ev.map ((direct C c f).map ((a p).unit.app F))) :=
    direct_sections (c := c) f _ ((restriction_iff (c := c) a p F).mp h)
  have : IsIso B := bc
  apply (restriction_iff (c := c) a g _).mpr
  change IsIso (ev.map ((a g).unit.app ((direct C c f).obj F)))
  rw [← isIso_comp_right_iff _ (ev.map ((direct C c g).map B)), ← he]
  infer_instance
end

lemma finite_comparison (bc : Specs.GeoVolumeTwo.ETA03.modules.{u})
    (R : Type u) [CommRing R] (a : Adjoints (ModuleCat.{u} R) c)
    (B : FiniteImage (line A).left R)
    (h : IsIso (restriction (c := c) a (pullback.fst (B.f ≫ (line A).hom) (closed A))
      ((constantMod B.Y R).obj B.M))) :
    IsIso (restriction (c := c) a (HenselianSections.inclusion A) (B.sheaf c)) := by
  have := B.finite
  have s := IsPullback.of_bot' (IsPullback.of_hasPullback (B.f ≫ (line A).hom) (closed A))
    (IsPullback.of_hasPullback (line A).hom (closed A))
  have := (bc R c B.f).2.2.2 a s
  exact direct_comparison (c := c) a s.w _ (by infer_instance) h


open EtaPresLocalSystems
section Labels
variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R}
abbrev globalSec (X : Scheme.{u}) (M : ModuleCat.{u} R) :=
  (con X M).obj.obj (op (unitObj X))

def HasValue (s : globalSec X M) (x : X) (m : M) : Prop :=
  ∃ V : X.Etale, x ∈ Set.range V.hom ∧
    (con X M).obj.map ((term X).from V).op s = (inc X M).app (op V) m

lemma value_exists (s : globalSec X M) (x : X) : ∃ m : M, HasValue s x m := by
  obtain ⟨V,p,v,hv,m,hm⟩ := hit _
    (Presheaf.imageSieve_mem X.smallEtaleTopology (inc X M) (U := op (unitObj X)) s) x
  have e : p.left = V.hom := (Category.comp_id p.left).symm.trans (MorphismProperty.Over.w p)
  refine ⟨m,V,⟨v,?_⟩,?_⟩
  · rw [← e]; exact hv
  · rw [(term X).hom_ext ((term X).from V) p]
    exact hm.symm

lemma value_unique {s : globalSec X M} {x : X} {m n : M}
    (hm : HasValue s x m) (hn : HasValue s x n) : m = n := by
  obtain ⟨U,⟨y,hy⟩,hu⟩ := hm
  obtain ⟨V,⟨z,hz⟩,hv⟩ := hn
  obtain ⟨W,w,_,⟨p⟩,⟨q⟩⟩ := common hy hz
  apply inc_inj M W w
  rw [← inc_res p, ← inc_res q, ← hu, ← hv, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    ← op_comp, ← op_comp, (term X).hom_ext (p ≫ _) (q ≫ _)]

lemma labels (s : globalSec X M) : ∃ g : X → M, IsLocallyConstant g ∧
    ∀ x, HasValue s x (g x) := by
  choose g h using value_exists s
  refine ⟨g,(IsLocallyConstant.iff_exists_open g).mpr ?_,h⟩
  intro x
  obtain ⟨V,hx,e⟩ := h x
  exact ⟨_,V.hom.isOpenMap.isOpen_range,hx,fun y hy => value_unique (h y) ⟨V,hy,e⟩⟩

lemma label_ext {s t : globalSec X M} (g : X → M)
    (hs : ∀ x, HasValue s x (g x)) (ht : ∀ x, HasValue t x (g x)) : s = t := by
  have aux (x : X) : ∃ W : X.Etale, x ∈ Set.range W.hom ∧
      (con X M).obj.map ((term X).from W).op s = (con X M).obj.map ((term X).from W).op t := by
    obtain ⟨U,⟨y,hy⟩,hu⟩ := hs x
    obtain ⟨V,⟨z,hz⟩,hv⟩ := ht x
    obtain ⟨W,w,hw,⟨p⟩,⟨q⟩⟩ := common hy hz
    refine ⟨W,⟨w,hw⟩,?_⟩
    have e (a : globalSec X M) (B : X.Etale) (k : W ⟶ B)
        (h : (con X M).obj.map ((term X).from B).op a = (inc X M).app (op B) (g x)) :
        (con X M).obj.map ((term X).from W).op a = (inc X M).app (op W) (g x) := by
      rw [(term X).hom_ext ((term X).from W) (k ≫ (term X).from B),op_comp,
        Functor.map_comp,ConcreteCategory.comp_apply,h,inc_res]
    exact (e s U p hu).trans (e t V q hv).symm
  choose V hv he using aux
  let f := fun x => (term X).from (V x)
  have hc := (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,hv x⟩)
  apply (con X M).property.isSeparated _ _ hc
  intro W k hk
  obtain ⟨z,l,rfl⟩ := (Sieve.mem_ofArrows_iff ..).mp hk
  simp only [op_comp,Functor.map_comp,ConcreteCategory.comp_apply,f,he]

lemma realize (g : X → M) (hg : IsLocallyConstant g) :
    ∃ s : globalSec X M, ∀ x, HasValue s x (g x) := by
  let U : M → X.Opens := fun m => ⟨_,hg.isOpen_fiber m⟩
  let V : M → X.Etale := fun m => MorphismProperty.Over.mk ⊤ (U m).ι (by infer_instance)
  let f := fun m => (term X).from (V m)
  have mem (m : M) (x : X) : x ∈ Set.range (V m).hom ↔ g x = m := by
    change x ∈ Set.range (U m).ι ↔ _
    rw [Scheme.Opens.range_ι]
    rfl
  have hc := (Scheme.ofArrows_mem_smallEtaleTopology_iff f).mpr
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨g x, (mem _ _).mpr rfl⟩)
  have h := (isSheaf_iff_isSheaf_of_type _ _).mp
    ((sheafCompose X.smallEtaleTopology (forget (ModuleCat.{u} R))).obj (con X M)).property _ hc
  rw [Sieve.ofArrows,← Presieve.isSheafFor_iff_generate,Presieve.isSheafFor_arrows_iff] at h
  let t := fun m => (inc X M).app (op (V m)) m
  have compat (m n : M) (W : X.Etale) (p : W ⟶ V m) (q : W ⟶ V n) (_ : p ≫ f m = q ≫ f n) :
      (con X M).obj.map p.op (t m) = (con X M).obj.map q.op (t n) := by
    dsimp only [t]
    rw [inc_res,inc_res]
    by_cases hw : Nonempty W.left
    · obtain ⟨w⟩ := hw
      have val (k : M) (l : W ⟶ V k) : g (W.hom w) = k :=
        (mem k _).mp ⟨l.left w,congrArg (fun b : W.left ⟶ X => b w) (MorphismProperty.Over.w l)⟩
      rw [(val m p).symm, val n q]
    · have : IsEmpty W.left := not_nonempty_iff.mp hw
      let B : Empty → X.Etale := fun _ => W
      let j : ∀ b, B b ⟶ W := fun _ => 𝟙 W
      have hh := (Scheme.ofArrows_mem_smallEtaleTopology_iff j).mpr
        (Set.eq_univ_of_forall fun x => isEmptyElim x)
      apply (con X M).property.isSeparated _ _ hh
      intro Z k hk
      obtain ⟨b,_⟩ := (Sieve.mem_ofArrows_iff ..).mp hk
      exact isEmptyElim b
  obtain ⟨s,hs,_⟩ := h t compat
  exact ⟨s,fun x => ⟨V (g x),(mem _ _).mpr rfl,hs _⟩⟩

def globalMap {F : Sh X (ModuleCat.{u} R)} {G : Sh Y (ModuleCat.{u} R)}
    {i : Y ⟶ X} (b : F ⟶ (direct (ModuleCat.{u} R) c i).obj G) :
    F.obj.obj (op (unitObj X)) ⟶ G.obj.obj (op (unitObj Y)) :=
  b.hom.app (op (unitObj X)) ≫ G.obj.map (overIdentity i).inv.op

lemma map_value {i : Y ⟶ X}
    (b : con X M ⟶ (direct (ModuleCat.{u} R) c i).obj (con Y M))
    (hb : (inc X M).app (op (unitObj X)) ≫ b.hom.app (op (unitObj X)) =
      (inc Y M).app (op ((change i).obj (unitObj X))))
    {s : globalSec X M} {y : Y} {m : M} (h : HasValue s (i y) m) :
    HasValue (globalMap (c := c) b s) y m := by
  obtain ⟨U,⟨x,hx⟩,e⟩ := h
  let V := (change i).obj U
  let k := (term X).from U
  let l := (change i).map k
  have eq : (term Y).from V ≫ (overIdentity i).inv = l := by
    apply (cancel_mono (overIdentity i).hom).mp
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
    apply (term Y).hom_ext
  refine ⟨V,?_,?_⟩
  · obtain ⟨w,_,hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.hom) (g := i) x y hx
    exact ⟨w,hw⟩
  · have he : (con X M).obj.map k.op s = (con X M).obj.map k.op
        ((inc X M).app (op (unitObj X)) m) := e.trans (inc_res k M m).symm
    have ef : (con Y M).obj.map l.op (b.hom.app (op (unitObj X)) s) =
        (con Y M).obj.map l.op (b.hom.app (op (unitObj X)) ((inc X M).app (op (unitObj X)) m)) := by
      exact (b.hom.naturality_apply k.op s).symm.trans
        ((congrArg (fun z => b.hom.app (op U) z) he).trans (b.hom.naturality_apply k.op _))
    unfold globalMap
    erw [ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,← Functor.map_comp,
      ← op_comp,eq,ef,← ConcreteCategory.comp_apply ((inc X M).app (op (unitObj X))),hb,inc_res]

lemma constant_surj [Finite M] (i : Y ⟶ X)
    (cl : Function.Bijective (fun U : Clopens X =>
      (⟨_, U.isClopen.preimage i.continuous⟩ : Clopens Y)))
    (a : Adjoints (ModuleCat.{u} R) c) :
    Function.Surjective (restriction (c := c) a i (con X M)) := by
  let T := (change i).obj (unitObj X)
  let ht : IsTerminal T := (term Y).ofIso (overIdentity i).symm
  let L := (constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) (term X)).comp (a i)
  let D := constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u} R) ht
  let e : (inverseImage (ModuleCat.{u} R) i).obj (con X M) ≅ con Y M :=
    (L.leftAdjointUniq D).app M
  let b := (a i).homEquiv _ _ e.hom
  have hb : (inc X M).app (op (unitObj X)) ≫ b.hom.app (op (unitObj X)) =
      (inc Y M).app (op T) := by
    have step := Adjunction.homEquiv_leftAdjointUniq_hom_app L D M
    unfold L at step
    rw [Adjunction.comp_homEquiv] at step
    change (constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) (term X)).homEquiv _ _ b = D.unit.app M at step
    rw [Adjunction.homEquiv_unit] at step
    change (𝟙 _ ≫ (inc X M).app (op (unitObj X))) ≫ b.hom.app _ =
      𝟙 _ ≫ (inc Y M).app (op T) at step
    simpa only [Category.id_comp] using step
  have sur : Function.Surjective (globalMap (c := c) b) := by
    intro t
    obtain ⟨g,hg,ht⟩ := labels t
    obtain ⟨f,hf,ef⟩ := lift_labels i i.continuous cl g hg
    obtain ⟨s,hs⟩ := realize f hf
    exact ⟨s,label_ext g (fun y => map_value (c := c) b hb (ef y ▸ hs (i y))) ht⟩
  let u := ((a i).unit.app (con X M)).hom.app (op (unitObj X))
  let k := e.hom.hom.app (op T)
  have sk : Function.Surjective (u ≫ k ≫ (con Y M).obj.map (overIdentity i).inv.op) := by
    rw [← Category.assoc]
    exact sur
  have sk' := (ConcreteCategory.bijective_of_isIso
    (k ≫ (con Y M).obj.map (overIdentity i).inv.op)).injective
  have su : Function.Surjective u := by
    intro z
    obtain ⟨w,hw⟩ := sk ((k ≫ (con Y M).obj.map (overIdentity i).inv.op) z)
    exact ⟨w,sk' hw⟩
  exact (ConcreteCategory.bijective_of_isIso
    (((inverseImage (ModuleCat.{u} R) i).obj (con X M)).obj.map
      (overIdentity i).inv.op)).surjective.comp su
end Labels

lemma modules (gen : Specs.GeoVolumeTwo.EtaPresent.generation.{u})
    (emb : Specs.GeoVolumeTwo.EtaEmbed.embedding.{u})
    (transport : ∀ {S T : Scheme.{u}} (p : S ⟶ T) {R : Type u} [CommRing R]
      (F : ModSheaf T R), Embeddable F c → Embeddable ((pull R p).obj F) c)
    (sec : Specs.GeoVolumeTwo.EtaPresSections.sections.{u})
    (bc : Specs.GeoVolumeTwo.ETA03.modules.{u})
    (cl : Specs.GeoVolumeTwo.EtaClopens.restriction.{u})
    (R : Type u) [CommRing R] [Finite R] (a : Adjoints (ModuleCat.{u} R) c)
    (F : ModSheaf (line A).left R) :
    IsIso (restriction (c := c) a (HenselianSections.inclusion A) F) := by
  refine module_reduction (c := c) gen emb transport R a ?_ ?_ F
  · intro T _ _
    exact sec T R (identityObject T) ⟨inferInstanceAs (CompactSpace T),
      inferInstanceAs (QuasiSeparatedSpace T)⟩
  intro B
  have := B.finite
  have := B.fp
  have := B.small
  have : IsProper (line A).hom := SchemeFoundations.ProperProjectiveSpace.isProper _ 1
  apply finite_comparison (c := c) bc R a B
  rw [ConcreteCategory.isIso_iff_bijective]
  exact ⟨injective (c := c) a (B.f ≫ (line A).hom) _,constant_surj (c := c) _ (cl A B.f) a⟩

end GeoVolumeTwo.ETAA07
namespace GeoVolumeTwo.ETAA07
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

variable {A : Type u} [CommRing A] [HenselianLocalRing A]
    {X Y : Scheme.{u}}
section Cyclic
variable {n : ℕ}
abbrev Cyc (n : ℕ) := ULift.{u} (ZMod n)
abbrev U (n : ℕ) := forget₂ (ModuleCat.{u} (Cyc.{u} n)) AddCommGrpCat.{u}

local instance abCompose (X : Scheme.{u}) (n : ℕ) :
    X.smallEtaleTopology.HasSheafCompose (U.{u} n) := by
  constructor
  intro P hP
  have := (ModuleCat.adj (Cyc.{u} n)).isRightAdjoint
  rw [Presheaf.isSheaf_iff_multifork] at hP ⊢
  intro V D
  obtain ⟨l⟩ := hP V D
  have : HasLimit (D.index P).multicospan := ⟨_,l⟩
  have : Small.{u} ((D.index P).multicospan ⋙ forget (ModuleCat.{u} (Cyc.{u} n))).sections :=
    by rw [← Types.hasLimit_iff_small_sections]; infer_instance
  exact ⟨IsLimit.postcomposeHomEquiv (D.multicospanComp (U n) P) _
    (IsLimit.ofIsoLimit (isLimitOfPreserves (U n) l) (D.mapMultifork (U n) P))⟩

abbrev forgetC (X : Scheme.{u}) (n : ℕ) := sheafCompose X.smallEtaleTopology (U.{u} n)

lemma linear {B D : ModuleCat.{u} (Cyc.{u} n)}
    (f : (U n).obj B ⟶ (U n).obj D) :
    ∃ g : B ⟶ D, (U n).map g = f := by
  let φ : B →+ D := f.hom
  have smul (r : Cyc.{u} n) (x : B) : φ (r • x) = r • φ x := by
    obtain ⟨z,rfl⟩ : ∃ z : ℤ, (z : Cyc.{u} n) = r :=
      ⟨r.down.cast, ULift.ext (ZMod.intCast_zmod_cast _)⟩
    rw [Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul]
    exact map_zsmul φ z x
  exact ⟨ModuleCat.ofHom (show B →ₗ[Cyc.{u} n] D from {φ with map_smul' := smul}),rfl⟩

lemma fullC {F G : ModSheaf X (Cyc.{u} n)}
    (f : (forgetC X n).obj F ⟶ (forgetC X n).obj G) :
    ∃ g : F ⟶ G, (forgetC X n).map g = f := by
  choose g hg using fun V => linear (B := F.obj.obj V) (D := G.obj.obj V) (f.hom.app V)
  have nat {V W : X.Etaleᵒᵖ} (i : V ⟶ W) : F.obj.map i ≫ g W = g V ≫ G.obj.map i := by
    apply (U n).map_injective
    rw [Functor.map_comp,Functor.map_comp,hg,hg]
    exact f.hom.naturality i
  exact ⟨⟨⟨g,fun _ _ i => nat i⟩⟩,Sheaf.hom_ext (NatTrans.ext (funext hg))⟩

lemma cyclicLift (F : AbSheaf X) (h : n • 𝟙 F = 0) :
    ∃ G : ModSheaf X (Cyc.{u} n), (forgetC X n).obj G = F := by
  have killed (V : X.Etaleᵒᵖ) (x : F.obj.obj V) : n • x = 0 := by
    let L := sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
      (evaluation _ AddCommGrpCat.{u}).obj V
    have he := congrArg L.map h
    rw [Functor.map_nsmul,CategoryTheory.Functor.map_id,Functor.map_zero] at he
    exact ConcreteCategory.congr_hom he x
  let zm (V : X.Etaleᵒᵖ) := AddCommGroup.zmodModule (killed V)
  let cm (V : X.Etaleᵒᵖ) : Module (Cyc.{u} n) (F.obj.obj V) :=
    Module.compHom _ ULift.ringEquiv.toRingHom
  let B := fun V => ModuleCat.of (Cyc.{u} n) (F.obj.obj V)
  choose g hg using fun {V W : X.Etaleᵒᵖ} (i : V ⟶ W) =>
    linear (B := B V) (D := B W) (F.obj.map i)
  let P : X.Etaleᵒᵖ ⥤ ModuleCat.{u} (Cyc.{u} n) :=
    { obj := B
      map := fun i => g i
      map_id := fun V => (U n).map_injective (by rw [hg,CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id];rfl)
      map_comp := fun i j => (U n).map_injective (by rw [hg,Functor.map_comp,Functor.map_comp,hg,hg]) }
  have he : P ⋙ U n = F.obj := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
    intro V W i
    simpa using hg i
  have hp := Presheaf.isSheaf_of_isSheaf_comp X.smallEtaleTopology P (U n)
    (by rw [he]; exact F.property)
  have ext (G H : AbSheaf X) (e : G.obj = H.obj) : G = H := by
    cases G; cases H; congr
  exact ⟨⟨P,hp⟩,ext _ _ he⟩

variable {c : continuousChange.{u}}
abbrev Ab := AddCommGrpCat.{u}
abbrev ModC (n : ℕ) := ModuleCat.{u} (Cyc.{u} n)

lemma unit_surj (i : Y ⟶ X) (a : Adjoints Ab.{u} c)
    (b : Adjoints (ModC.{u} n) c)
    (comp : ∀ G : ModSheaf X (Cyc.{u} n),
      IsIso (((b i).unit.app G).hom.app (op (identityObject X))))
    (G : ModSheaf X (Cyc.{u} n)) (H : ModSheaf Y (Cyc.{u} n))
    (d : G ⟶ (direct (ModC n) c i).obj H)
    (e : (inverseImage Ab i).obj ((forgetC X n).obj G) ≅ (forgetC Y n).obj H)
    (hd : (forgetC X n).map d =
      (a i).unit.app ((forgetC X n).obj G) ≫ (direct Ab c i).map e.hom) :
    Function.Surjective (((a i).unit.app ((forgetC X n).obj G)).hom.app
      (op (identityObject X))) := by
  let F := (forgetC X n).obj G
  let P := (inverseImage (ModC n) i).obj G
  let j := (b i).unit.app G
  let v := (forgetC X n).map j
  let k := ((a i).homEquiv F ((forgetC Y n).obj P)).symm v
  let l := ((b i).homEquiv G H).symm d
  have hl : j ≫ (direct (ModC n) c i).map l = d :=
    (Adjunction.homEquiv_unit _ _ _ _).symm.trans
      (((b i).homEquiv G H).apply_symm_apply d)
  have hk : (a i).unit.app F ≫ (direct Ab c i).map k = v :=
    (Adjunction.homEquiv_unit _ _ _ _).symm.trans
      (((a i).homEquiv F ((forgetC Y n).obj P)).apply_symm_apply v)
  have eq : k ≫ (forgetC Y n).map l = e.hom := by
    apply ((a i).homEquiv F ((forgetC Y n).obj H)).injective
    rw [Adjunction.homEquiv_unit,Adjunction.homEquiv_unit,Functor.map_comp,
      ← Category.assoc,hk,← hd,← hl,Functor.map_comp]
    rfl
  let L := sheafToPresheaf X.smallEtaleTopology Ab.{u} ⋙
    (evaluation _ Ab.{u}).obj (op (identityObject X))
  have hv : IsIso (L.map v) :=
    (U n).map_isIso (((b i).unit.app G).hom.app (op (identityObject X)))
  have hr : (a i).unit.app F = v ≫ (direct Ab c i).map ((forgetC Y n).map l ≫ e.inv) := by
    erw [← hk,Category.assoc,← Functor.map_comp,← Category.assoc,eq,Iso.hom_inv_id,
      CategoryTheory.Functor.map_id,Category.comp_id]
  have split : k ≫ ((forgetC Y n).map l ≫ e.inv) = 𝟙 _ := by
    rw [← Category.assoc,eq,Iso.hom_inv_id]
  let r := (forgetC Y n).map l ≫ e.inv
  have : IsSplitEpi r := ⟨⟨k,split⟩⟩
  change Function.Surjective (L.map ((a i).unit.app F))
  rw [hr,Functor.map_comp]
  apply (AddCommGrpCat.epi_iff_surjective _).mp
  infer_instance

lemma bounded (i : Y ⟶ X) (a : Adjoints Ab.{u} c)
    (b : Adjoints (ModC.{u} n) c)
    (comp : ∀ G : ModSheaf X (Cyc.{u} n),
      IsIso (((b i).unit.app G).hom.app (op (identityObject X))))
    (F : AbSheaf X) (h : n • 𝟙 F = 0) :
    Function.Surjective (((a i).unit.app F).hom.app (op (identityObject X))) := by
  obtain ⟨G,rfl⟩ := cyclicLift F h
  let F := (forgetC X n).obj G
  let L := inverseImage Ab.{u} i
  have : PreservesFiniteLimits L := (EtaImages.groups.1.2.1 i).1
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  have h' : n • 𝟙 (L.obj F) = 0 := by
    rw [← L.map_id,← L.map_nsmul,h,L.map_zero]
  obtain ⟨H,e⟩ := cyclicLift (L.obj F) h'
  let u := eqToIso e.symm
  obtain ⟨d,hd⟩ := fullC (F := G) (G := (direct (ModC n) c i).obj H)
    ((a i).unit.app F ≫ (direct Ab c i).map u.hom)
  exact unit_surj (c := c) i a b comp G H d u hd

lemma pull_torsion (i : Y ⟶ X) (F : AbSheaf X) (h : torsionAb F) :
    torsionAb ((inverseImage Ab i).obj F) := by
  intro K _ _ s x
  obtain ⟨e⟩ := (EtaImages.groups.1.2.1 i).2.2 K s
  obtain ⟨m,hm,hx⟩ := h K (s ≫ i) (e.hom.app F x)
  refine ⟨m,hm,(ConcreteCategory.bijective_of_isIso (e.hom.app F)).injective ?_⟩
  erw [map_nsmul,map_zero]
  exact hx

lemma section_bound [CompactSpace X] (F : AbSheaf X) (h : torsionAb F)
    (s : F.obj.obj (op (identityObject X))) : ∃ n : ℕ, 0 < n ∧ n • s = 0 := by
  classical
  let T := identityObject X
  have aux (x : X) : ∃ (V : X.Etale) (f : V ⟶ T) (m : ℕ),
      0 < m ∧ x ∈ Set.range f.left ∧ m • F.obj.map f.op s = 0 := by
    let K := AlgebraicClosure (X.residueField x)
    let t : Point X K := Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) K)) ≫
      X.fromSpecResidueField x
    let P := Scheme.pointSmallEtale t
    let v : P.fiber.obj T := Over.homMk t (by simp [T,identityObject])
    obtain ⟨m,hm,he⟩ := h K t (P.toPresheafFiber T v F.obj s)
    have eq : P.toPresheafFiber T v F.obj (m • s) = P.toPresheafFiber T v F.obj 0 := by
      rw [map_nsmul,map_zero]; exact he
    obtain ⟨V,f,w,hw,hf⟩ := (P.toPresheafFiber_eq_iff' (P := F.obj) T v _ _).mp eq
    refine ⟨V,f,m,hm,⟨w.left (default : Spec (.of K)),?_⟩,?_⟩
    · have e : w.left ≫ f.left = t := congrArg (fun k => k.left) hw
      change (w.left ≫ f.left) (default : Spec (.of K)) = x
      rw [e]
      exact X.fromSpecResidueField_apply x _
    · rwa [map_nsmul,map_zero] at hf
  choose V f m hm hv he using aux
  obtain ⟨I,hI⟩ := (isCompact_univ (X := X)).elim_finite_subcover
    (fun x => Set.range (f x).left) (fun x => (f x).left.isOpenMap.isOpen_range)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hv x⟩)
  refine ⟨∏ x ∈ I, m x, Finset.prod_pos (fun x _ => hm x),?_⟩
  let k := fun x : I => f x.val
  have hc : Sieve.ofArrows _ k ∈ X.smallEtaleTopology T := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp (hI (Set.mem_univ y))
    exact Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hy⟩
  apply F.property.isSeparated _ _ hc
  intro W p hp
  obtain ⟨x,l,rfl⟩ := (Sieve.mem_ofArrows_iff ..).mp hp
  obtain ⟨d,hd⟩ := Finset.dvd_prod_of_mem m x.property
  rw [op_comp,Functor.map_comp,ConcreteCategory.comp_apply,map_nsmul,hd,
    mul_nsmul,he x.val,smul_zero,map_zero,map_zero]

lemma lift_killed {D : Type*} [Category* D] [Abelian D]
    (L : D ⥤ AddCommGrpCat.{u}) [PreservesFiniteLimits L] [L.Additive]
    (F : D) (x : L.obj F) (h : n • x = 0) :
    ∃ y, L.map (kernel.ι (n • 𝟙 F)) y = x := by
  let f := n • 𝟙 F
  let g := L.map f
  have hx : g x = 0 := by
    dsimp only [g,f]
    rw [L.map_nsmul,L.map_id]
    exact h
  let k := AddCommGrpCat.ofHom (AddSubgroup.subtype g.hom.ker)
  have hk : k ≫ L.map f = 0 := by ext x; exact x.2
  obtain ⟨l,hl⟩ := KernelFork.IsLimit.lift'
    (isLimitOfHasKernelOfPreservesLimit L f) k hk
  exact ⟨l ⟨x,hx⟩,ConcreteCategory.congr_hom hl ⟨x,hx⟩⟩

lemma kernel_bound (F : AbSheaf X) (n : ℕ) :
    n • 𝟙 (kernel (n • 𝟙 F)) = 0 := by
  let j := kernel.ι (n • 𝟙 F)
  rw [← cancel_mono j,Preadditive.nsmul_comp,Category.id_comp,zero_comp]
  have he := kernel.condition (n • 𝟙 F)
  rwa [Preadditive.comp_nsmul,Category.comp_id] at he

lemma from_modules (i : Y ⟶ X) [CompactSpace Y] (a : Adjoints Ab.{u} c)
    (comp : ∀ (m : ℕ) [NeZero m] (b : Adjoints (ModC.{u} m) c)
      (G : ModSheaf X (Cyc.{u} m)), IsIso (restriction (c := c) b i G))
    (F : AbSheaf X) (hf : torsionAb F) :
    Function.Surjective (restriction (c := c) a i F) := by
  let L := inverseImage Ab.{u} i
  have : PreservesFiniteLimits L := (EtaImages.groups.1.2.1 i).1
  have : L.Additive := Functor.additive_of_preserves_binary_products L
  let D := L ⋙ Γ₀ Y Ab.{u}
  intro x
  obtain ⟨n,hn,hx⟩ := section_bound _ (pull_torsion i F hf) x
  have : NeZero n := ⟨hn.ne'⟩
  let b : Adjoints (ModC.{u} n) c := EtaImages.adjoints (ModC.{u} n) c
  let j := kernel.ι (n • 𝟙 F)
  obtain ⟨y,hy⟩ := lift_killed (n := n) D F x hx
  have hu := bounded (c := c) i a b
    (fun G => (restriction_iff (c := c) b i G).mp (comp n b G)) _ (kernel_bound F n)
  have hs : Function.Surjective (restriction (c := c) a i (kernel (n • 𝟙 F))) :=
    (ConcreteCategory.bijective_of_isIso
      ((L.obj (kernel (n • 𝟙 F))).obj.map (overIdentity i).inv.op)).surjective.comp hu
  obtain ⟨z,hz⟩ := hs y
  refine ⟨j.hom.app (op (identityObject X)) z,?_⟩
  erw [← ConcreteCategory.comp_apply,restriction_natural (c := c) a i j,
    ConcreteCategory.comp_apply,hz]
  exact hy

end Cyclic
end GeoVolumeTwo.ETAA07

namespace GeoVolumeTwo.ETAA07
open GeoVolumeTwo.Presentation
lemma conclusion (gen : Specs.GeoVolumeTwo.EtaPresent.generation.{u})
    (emb : Specs.GeoVolumeTwo.EtaEmbed.embedding.{u})
    (transport : ∀ {S T : Scheme.{u}} (p : S ⟶ T) {R : Type u} [CommRing R]
      (F : ModSheaf T R) (c : continuousChange.{u}), Embeddable F c → Embeddable ((pull R p).obj F) c)
    (sec : Specs.GeoVolumeTwo.EtaPresSections.sections.{u})
    (bc : Specs.GeoVolumeTwo.ETA03.modules.{u})
    (cl : Specs.GeoVolumeTwo.EtaClopens.restriction.{u}) :
    Specs.GeoVolumeTwo.ETAA07.sections.{u} := by
  intro A _ _ F hf c a
  let i := HenselianSections.inclusion A
  have : IsProper (line A).hom := SchemeFoundations.ProperProjectiveSpace.isProper _ 1
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd (line A).hom (closed A))
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨(AddCommGrpCat.mono_iff_injective _).mp (mono_ab (c := c) a F),
    from_modules (c := c) i a ?_ F hf⟩
  intro n _ b G
  exact modules (c := c) gen emb (fun {_ _} p {_} [_] H => transport p H c) sec bc cl _ b G
end GeoVolumeTwo.ETAA07

namespace GeoVolumeTwo.ETAA07
theorem sections : Specs.GeoVolumeTwo.ETAA07.sections.{u} := by
  refine conclusion EtaPresent.generation EtaEmbed.embedding ?_
    EtaPresSections.sections ETA03.modules EtaClopens.restriction
  intro S T p R _ F c h
  exact EtaEmbed.transport p (Iso.refl _) c h

end GeoVolumeTwo.ETAA07
