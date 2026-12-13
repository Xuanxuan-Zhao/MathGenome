import Mathlib.CategoryTheory.Sites.LocallyBijective
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaImages
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETAA11
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETAA12

open AlgebraicGeometry CategoryTheory Limits Opposite GeoVolumeTwo.Etale
universe u
noncomputable section
namespace GeoVolumeTwo.ETAA12
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (c : ∀ {S T : Scheme.{u}} (f : S ⟶ T), (change f).IsContinuous T.smallEtaleTopology S.smallEtaleTopology) {X Y Z W : Scheme.{u}}

variable (a : ∀ {S T : Scheme.{u}} (f : S ⟶ T), inverseImage (Type u) f ⊣ direct (Type u) c f)
abbrev topObj (X : Scheme.{u}) : X.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) (by infer_instance)

def liftObj (f : X ⟶ Y) (U : X.Etale) (V : Y.Etale)
    (k : U.left ⟶ V.left) (w : k ≫ V.hom = U.hom ≫ f) :
    U ⟶ (change f).obj V :=
  MorphismProperty.Over.homMk (pullback.lift k U.hom w) (by simp) trivial

/-- Transport a section along a commutative square of étale objects using the unit. -/
def pull (f : X ⟶ Y) (F : SetSheaf Y) (U : X.Etale) (V : Y.Etale)
    (k : U.left ⟶ V.left) (w : k ≫ V.hom = U.hom ≫ f) :
    F.obj.obj (op V) ⟶ ((inverseImage (Type u) f).obj F).obj.obj (op U) :=
  ((a f).unit.app F).hom.app (op V) ≫
    ((inverseImage (Type u) f).obj F).obj.map (liftObj f U V k w).op

/-- Composition of transports agrees with the isomorphism obtained by taking mates. -/
lemma pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) (t : X ⟶ Z) (e : t = f ≫ g)
    (F : SetSheaf Z) (U : X.Etale) (V : Y.Etale) (T : Z.Etale)
    (k : U.left ⟶ V.left) (l : V.left ⟶ T.left)
    (w : k ≫ V.hom = U.hom ≫ f) (v : l ≫ T.hom = V.hom ≫ g) :
    pull c a g F V T l v ≫ pull c a f ((inverseImage (Type u) g).obj F) U V k w =
    pull c a t F U T (k ≫ l) (by rw [Category.assoc, v, ← Category.assoc, w, Category.assoc, e]) ≫
      ((inverseComp (c := c) a f g t e).hom.app F).hom.app (op U) := by
  let G := (inverseImage (Type u) g).obj F
  let H := (inverseImage (Type u) f).obj G
  let i := (inverseComp (c := c) a f g t e).hom.app F
  let b := (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f g t e).hom.app T
  have eq := congrArg (fun m : F ⟶ (direct (Type u) c t).obj H => m.hom.app (op T))
    (unit_conjugateEquiv_symm ((a g).comp (a f)) (a t) (directComp (Type u) c f g t e).hom F)
  change (((a g).unit.app F).hom.app (op T) ≫
    ((a f).unit.app G).hom.app (op ((change g).obj T))) ≫ H.obj.map b.op =
    ((a t).unit.app F).hom.app (op T) ≫ i.hom.app (op ((change t).obj T)) at eq
  unfold pull
  erw [Category.assoc, ← Category.assoc (G.obj.map _), NatTrans.naturality, Category.assoc,
    Category.assoc]
  conv_rhs => erw [Category.assoc _ _ (i.hom.app (op U)), NatTrans.naturality i.hom, ← Category.assoc, ← eq]
  simp only [Category.assoc]
  change _ ≫ _ ≫ H.obj.map ((change f).map (liftObj g V T l v)).op ≫ H.obj.map _ =
    _ ≫ _ ≫ H.obj.map _ ≫ H.obj.map _
  rw [← H.obj.map_comp, ← H.obj.map_comp, ← op_comp, ← op_comp]
  refine congrArg (fun m : U ⟶ (change f).obj ((change g).obj T) =>
    ((a g).unit.app F).hom.app (op T) ≫ ((a f).unit.app G).hom.app (op ((change g).obj T)) ≫ H.obj.map m.op) ?_
  apply (Scheme.Etale.forget X).map_injective
  apply Over.OverMorphism.ext
  change (liftObj f U V k w).left ≫ ((change f).map (liftObj g V T l v)).left =
    (liftObj t U T (k ≫ l) (by rw [Category.assoc, v, ← Category.assoc, w, Category.assoc, e])).left ≫ b.left
  apply pullback.hom_ext
  · apply pullback.hom_ext <;> simp [liftObj, b, change, w]
  · simp [liftObj, b, change]

lemma app_iso {F G : SetSheaf X} (i : F ≅ G) (U : X.Etale) :
    IsIso (i.hom.hom.app (op U)) :=
  (((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U))).mapIso i).isIso_hom

lemma pull_etale (f : X ⟶ Y) [hf : Etale f] (F : SetSheaf Y) (U : X.Etale)
    (V : Y.Etale) (k : U.left ⟶ V.left) [IsIso k] (w : k ≫ V.hom = U.hom ≫ f) :
    IsIso (pull c a f F U V k w) := by
  let := c f
  let := EtaImages.continuity.2 f
  let d : restrict (Type u) EtaImages.continuity.2 f ⊣ direct (Type u) c f :=
    (MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ f hf trivial).sheafPushforwardContinuous
      X.smallEtaleTopology Y.smallEtaleTopology
  let i := ((a f).leftAdjointUniq d).app F
  let j : (post f).obj U ≅ V := MorphismProperty.Over.isoMk (asIso k) w
  have hi := app_iso i U
  have eq := congrArg (fun m : F ⟶ (direct (Type u) c f).obj
      ((restrict (Type u) EtaImages.continuity.2 f).obj F) => m.hom.app (op V))
    ((a f).unit_leftAdjointUniq_hom_app d F)
  change ((a f).unit.app F).hom.app (op V) ≫ i.hom.hom.app (op ((change f).obj V)) =
    F.obj.map ((MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ f hf trivial).counit.app V).op at eq
  suffices pull c a f F U V k w ≫ i.hom.hom.app (op U) = F.obj.map j.hom.op from
    IsIso.of_isIso_fac_right this
  unfold pull
  erw [Category.assoc, i.hom.hom.naturality, ← Category.assoc, eq]
  change F.obj.map _ ≫ F.obj.map ((post f).map (liftObj f U V k w)).op = _
  rw [← F.obj.map_comp, ← op_comp]
  congr 2
  ext
  exact pullback.lift_fst _ _ _

abbrev globalPull (f : X ⟶ Y) (F : SetSheaf Y) :=
  pull c a f F (topObj X) (topObj Y) f (by change f ≫ 𝟙 Y = 𝟙 X ≫ f; simp)

def GlobalLaw : Prop := ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) [GeometricallyConnected f]
  (s : Y ⟶ X), s ≫ f = 𝟙 Y → ∀ F : SetSheaf Y, IsIso (globalPull c a f F)

/-- Compute transport on a chart by factoring its structure map in two ways. -/
lemma chart (law : GlobalLaw c a) (f : X ⟶ Y) (F : SetSheaf Y) (U : X.Etale)
    (V : Y.Etale) (k : U.left ⟶ V.left) (w : k ≫ V.hom = U.hom ≫ f)
    [GeometricallyConnected k] (s : V.left ⟶ U.left) (hs : s ≫ k = 𝟙 _) :
    IsIso (pull c a f F U V k w) := by
  let I := topObj U.left
  let J := topObj V.left
  have : Etale U.hom := U.prop
  have : Etale V.hom := V.prop
  have u : (𝟙 U.left) ≫ U.hom = I.hom ≫ U.hom := rfl
  have v : (𝟙 V.left) ≫ V.hom = J.hom ≫ V.hom := rfl
  have z : k ≫ J.hom = I.hom ≫ k := by change k ≫ 𝟙 _ = 𝟙 _ ≫ k; simp
  have h := pull_comp c a k V.hom (k ≫ V.hom) rfl F I J V k (𝟙 _) z v
  have := pull_etale c a V.hom F J V (𝟙 _) v
  have : IsIso (pull c a k ((inverseImage (Type u) V.hom).obj F) I J k z) :=
    law k s hs _
  have := app_iso ((inverseComp (c := c) a k V.hom _ rfl).app F) I
  have ht := IsIso.of_isIso_fac_right h.symm
  have e := pull_comp c a U.hom f (k ≫ V.hom) w F I U V (𝟙 _) k u w
  have e1 : (𝟙 U.left) ≫ k = k ≫ 𝟙 V.left := by simp
  have hh : ∀ (m : I.left ⟶ V.left) (hm : m ≫ V.hom = I.hom ≫ k ≫ V.hom), m = k ≫ 𝟙 V.left →
      IsIso (pull c a (k ≫ V.hom) F I V m hm) := by
    intro m hm he
    subst m
    exact ht
  have he := hh _ (by rw [e1]; simp [I, topObj]) e1
  have hi := app_iso ((inverseComp (c := c) a U.hom f _ w).app F) I
  have := pull_etale c a U.hom ((inverseImage (Type u) f).obj F) I U (𝟙 _) u
  exact IsIso.of_isIso_fac_right (hh := IsIso.comp_isIso' he hi) e

variable {p : W ⟶ X} {q : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- On a chart the mate defining base change carries one transport to the other. -/
lemma comparison_chart (law : GlobalLaw c a) (h : IsPullback p q f g) (F : SetSheaf X)
    (U : Y.Etale) (V : Z.Etale) (k : U.left ⟶ V.left)
    (w : k ≫ V.hom = U.hom ≫ g) [GeometricallyConnected k]
    (s : V.left ⟶ U.left) (hs : s ≫ k = 𝟙 _) :
    IsIso (((GeoVolumeTwo.Etale.baseChange (c := c) a h.w).app F).hom.app (op U)) := by
  let r := pullback.fst U.hom q
  let t := pullback.snd U.hom q
  let l := pullback.lift (r ≫ k) (t ≫ p) (f := V.hom) (g := f) (by
    simp only [r, t, Category.assoc, w, h.w, pullback.condition_assoc])
  have hl : l ≫ pullback.snd V.hom f = t ≫ p := pullback.lift_snd ..
  have hl' : l ≫ pullback.fst V.hom f = r ≫ k := pullback.lift_fst ..
  have sq : IsPullback l r (pullback.fst V.hom f) k := by
    refine IsPullback.of_right ?_ hl' (IsPullback.of_hasPullback V.hom f).flip
    rw [hl, w]
    exact (IsPullback.of_hasPullback U.hom q).flip.paste_horiz h
  have : GeometricallyConnected l := MorphismProperty.of_isPullback (P := @GeometricallyConnected) sq.flip inferInstance
  let z := sq.lift (𝟙 _) (pullback.fst V.hom f ≫ s) (by simp [hs])
  have hz : z ≫ l = 𝟙 _ := sq.lift_fst ..
  let D := (direct (Type u) c f).obj F
  let G := (inverseImage (Type u) p).obj F
  let B := (GeoVolumeTwo.Etale.baseChange (c := c) a h.w).app F
  have hi := chart c a law g D U V k w s hs
  have hj := chart c a law p F ((change q).obj U) ((change f).obj V) l hl z hz
  suffices pull c a g D U V k w ≫ B.hom.app (op U) =
      pull c a p F ((change q).obj U) ((change f).obj V) l hl from
    IsIso.of_isIso_fac_left this
  let b := (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) p f _ rfl).hom.app V
  let d := (MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) q g _ h.w).inv.app V
  have eq := congrArg (fun m : D ⟶ (direct (Type u) c g).obj ((direct (Type u) c q).obj G) =>
    m.hom.app (op V)) (unit_mateEquiv_symm (a p) (a g)
      ((directComp (Type u) c p f _ rfl).hom ≫ (directComp (Type u) c q g _ h.w).inv) F)
  change ((a p).unit.app F).hom.app (op ((change f).obj V)) ≫ G.obj.map b.op ≫ G.obj.map d.op =
    ((a g).unit.app D).hom.app (op V) ≫ B.hom.app (op ((change g).obj V)) at eq
  unfold pull
  erw [Category.assoc, B.hom.naturality, ← Category.assoc, ← eq]
  simp only [Category.assoc]
  change _ ≫ G.obj.map b.op ≫ G.obj.map d.op ≫ G.obj.map ((change q).map (liftObj g U V k w)).op = _
  rw [← G.obj.map_comp, ← G.obj.map_comp, ← op_comp, ← op_comp]
  refine congrArg (fun m : (change q).obj U ⟶ (change p).obj ((change f).obj V) =>
    ((a p).unit.app F).hom.app (op ((change f).obj V)) ≫ G.obj.map m.op) ?_
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · apply pullback.hom_ext <;> simp [change, liftObj, b, d, hl, hl', r, t]
  · simp [change, liftObj, b, d]

lemma local_iso {F G : SetSheaf X} (m : F ⟶ G)
    (h : ∀ (U : X.Etale) (x : U.left), ∃ (V : X.Etale) (i : V ⟶ U),
      x ∈ Set.range i.left ∧ IsIso (m.hom.app (op V))) : IsIso m := by
  have cover (U : X.Etale) (S : Sieve U)
      (hs : ∀ (V : X.Etale) (i : V ⟶ U), IsIso (m.hom.app (op V)) → S i) :
      S ∈ X.smallEtaleTopology U := by
    choose V i hi hm using h U
    refine X.smallEtaleTopology.superset_covering ?_ ?_
      (S := Sieve.ofArrows V i)
    · rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
      intro x
      exact hs _ _ (hm x)
    · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, hi x⟩
  apply (Sheaf.isLocallyBijective_iff_isIso m).mp
  constructor
  · constructor
    intro U x y e
    apply cover
    intro V i hi
    apply (ConcreteCategory.bijective_of_isIso (m.hom.app (op V))).1
    exact (NatTrans.naturality_apply m.hom i.op x).trans ((congrArg (G.obj.map i.op) e).trans
      (NatTrans.naturality_apply m.hom i.op y).symm)
  · constructor
    intro U x
    apply cover
    intro V i hi
    exact (ConcreteCategory.bijective_of_isIso (m.hom.app (op V))).2 _

lemma comparison_of_global (law : GlobalLaw c a) (charts : Specs.GeoVolumeTwo.ETAA11.charts.{u})
    [Smooth g] (h : IsPullback p q f g) (F : SetSheaf X) :
    IsIso ((GeoVolumeTwo.Etale.baseChange (c := c) a h.w).app F) := by
  apply local_iso
  intro T x
  have : Etale T.hom := T.prop
  obtain ⟨U, V, _, _, i, k, j, s, hi, hj, w, _, hs, hk, hx⟩ := charts (T.hom ≫ g) x
  let A : Y.Etale := MorphismProperty.Over.mk ⊤ (i ≫ T.hom) (by infer_instance)
  let B : Z.Etale := MorphismProperty.Over.mk ⊤ j hj
  refine ⟨A, MorphismProperty.Over.homMk i rfl trivial, hx, ?_⟩
  exact comparison_chart c a law h F A B k (w.symm.trans (Category.assoc ..).symm) s hs

lemma unit_of_global (law : GlobalLaw c a) (f : X ⟶ Y) [GeometricallyConnected f]
    (s : Y ⟶ X) (hs : s ≫ f = 𝟙 _) (F : SetSheaf Y) : IsIso ((a f).unit.app F) := by
  rw [← isIso_iff_of_reflects_iso _ (sheafToPresheaf _ _)]
  apply (NatTrans.isIso_iff_isIso_app _).mpr
  intro V
  let U := V.unop
  let t := pullback.lift (𝟙 _) (U.hom ≫ s) (f := U.hom) (g := f) (by simp [hs])
  have e := chart c a law f F ((change f).obj U) U (pullback.fst U.hom f)
    pullback.condition t (pullback.lift_fst ..)
  have idlift : liftObj f ((change f).obj U) U (pullback.fst U.hom f) pullback.condition = 𝟙 _ := by
    apply MorphismProperty.Over.Hom.ext
    change pullback.lift (pullback.fst U.hom f) (pullback.snd U.hom f) _ = 𝟙 _
    apply pullback.hom_ext <;> simp
  unfold pull at e
  erw [idlift, op_id, CategoryTheory.Functor.map_id, Category.comp_id] at e
  exact e

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

abbrev Sections (F : SetSheaf X) := F.obj.obj (op (topObj X))

def topPoint (x : Point X Ω) : (Scheme.pointSmallEtale x).fiber.obj (topObj X) :=
  Over.homMk x (Category.comp_id x)

abbrev germ (x : Point X Ω) (F : SetSheaf X) :=
  (Scheme.pointSmallEtale x).toPresheafFiber (topObj X) (topPoint x) F.obj

lemma sky_unit (x : Point X Ω) (F : SetSheaf X) (U : X.Etale)
    (u : (Scheme.pointSmallEtale x).fiber.obj U) :
    (((Scheme.pointSmallEtale x).skyscraperSheafAdjunction (A := Type _) ).unit.app F).hom.app (op U) ≫
      Pi.π _ u = (Scheme.pointSmallEtale x).toPresheafFiber U u F.obj := by
  let P := Scheme.pointSmallEtale x
  change (P.skyscraperPresheafHomEquiv (𝟙 (P.presheafFiber.obj F.obj))).app (op U) ≫
    Pi.π _ u = _
  erw [P.skyscraperPresheafHomEquiv_app_π, Category.comp_id]

/-- Project the unit identity for the skyscraper adjunctions onto the chosen lift. -/
lemma germ_pull (f : X ⟶ Y) (F : SetSheaf Y) (x : Point X Ω) :
    ∃ i : (stalkSet (x ≫ f)).obj F ≅
      (stalkSet x).obj ((inverseImage (Type u) f).obj F),
      globalPull c a f F ≫ germ x ((inverseImage (Type u) f).obj F) =
        germ (x ≫ f) F ≫ i.hom := by
  let P := Scheme.pointSmallEtale x
  let Q := Scheme.pointSmallEtale (x ≫ f)
  let A := (a f).comp (P.skyscraperSheafAdjunction (A := Type u))
  let B := Q.skyscraperSheafAdjunction (A := Type u)
  let E := EtaImages.skyIso (Type u) f x
  let i := ((conjugateIsoEquiv A B).symm E).app F
  refine ⟨i, ?_⟩
  let G := (inverseImage (Type u) f).obj F
  let M := P.presheafFiber.obj G.obj
  let U := topObj Y
  let j := liftObj f (topObj X) U f (by change f ≫ 𝟙 _ = 𝟙 _ ≫ f; simp)
  let y := P.fiber.map j (topPoint x)
  have eq := congrArg (fun m : F ⟶ Q.skyscraperSheaf M =>
    m.hom.app (op U) ≫ Pi.π _ (topPoint (x ≫ f)))
    (unit_conjugateEquiv_symm A B E.hom F)
  let z := topPoint (x ≫ f)
  let l := (EtaImages.fiberIso f x).inv.app U
  change ((((a f).unit.app F).hom.app (op U) ≫
    (P.skyscraperSheafAdjunction.unit.app G).hom.app (op ((change f).obj U))) ≫
    Pi.map' (f := fun _ => M) (g := fun _ => M) l (fun _ => 𝟙 M)) ≫ Pi.π _ z =
    ((B.unit.app F).hom.app (op U) ≫ Limits.Pi.map (fun _ : Q.fiber.obj U => i.hom)) ≫ Pi.π _ z at eq
  have yz : l z = y := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change pullback.lift _ _ _ ≫ pullback.fst _ _ =
        (x ≫ (liftObj f (topObj X) U f _).left) ≫ pullback.fst _ _
      simp [liftObj, z, topPoint]
    · exact (Over.w (l z)).trans (Over.w y).symm
  erw [Category.assoc, Pi.map'_comp_π, Category.comp_id, yz,
    Category.assoc, sky_unit, Category.assoc, Pi.map_π, ← Category.assoc, sky_unit] at eq
  unfold globalPull pull germ
  erw [Category.assoc, P.toPresheafFiber_w]
  exact eq

lemma section_open (f : X ⟶ Y) [Etale f] (s : Y ⟶ X) (hs : s ≫ f = 𝟙 Y) :
    IsOpenImmersion s := by
  let d := pullback.lift (𝟙 X) (f ≫ s) (f := f) (g := f) (by simp [hs])
  have H : IsPullback s s (pullback.diagonal f) d := by
    apply IsPullback.mk'
    · apply pullback.hom_ext <;> simp [d, reassoc_of% hs]
    · intro T a b e _
      simpa [hs] using congrArg (fun m => m ≫ f) e
    · intro T a b e
      have h1 := congrArg (fun m => m ≫ pullback.fst f f) e
      have h2 := congrArg (fun m => m ≫ pullback.snd f f) e
      simp [d] at h1 h2
      exact ⟨b ≫ f, by rw [Category.assoc, ← h2], by rw [Category.assoc, ← h2, h1]⟩
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) H inferInstance

abbrev ptScheme (K : Type u) [Field K] := Spec (CommRingCat.of K)

lemma field_germ {K : Type u} [Field K] [IsSepClosed K]
    (x : Point (ptScheme K) Ω) (F : SetSheaf (ptScheme K)) :
    Function.Bijective (germ x F) := by
  let T := ptScheme K
  let P := Scheme.pointSmallEtale x
  have sec (U : T.Etale) (u : P.fiber.obj U) :
      ∃ i : topObj T ⟶ U, P.fiber.map i (topPoint x) = u := by
    have : Etale U.hom := U.prop
    change Over.mk x ⟶ Over.mk U.hom at u
    obtain ⟨j, hj, hj'⟩ := Scheme.exists_fac_of_etale_of_isSepClosed U.hom
      (𝟙 (ptScheme K)) (u.left (default : Spec (CommRingCat.of Ω))) (Subsingleton.elim (α := Spec (CommRingCat.of K)) _ _)
    have := section_open U.hom j hj
    have sub : Set.range u.left ⊆ Set.range j := by
      rintro _ ⟨a, rfl⟩
      exact ⟨default, hj'.trans (congrArg u.left (Subsingleton.elim (α := Spec (CommRingCat.of Ω)) _ _))⟩
    have he := IsOpenImmersion.lift_fac j u.left sub
    have hx : IsOpenImmersion.lift j u.left sub = x := by
      refine Eq.trans ?_ (Over.w u)
      simpa only [Category.assoc, hj, Category.comp_id, Over.w, Over.mk_hom] using congrArg (fun m => m ≫ U.hom) he
    refine ⟨MorphismProperty.Over.homMk j hj trivial, ?_⟩
    apply Over.OverMorphism.ext
    rw [hx] at he
    exact he
  constructor
  · intro b d h
    obtain ⟨U, i, u, _, e⟩ := (P.toPresheafFiber_eq_iff' (P := F.obj) _ (topPoint x) b d).mp h
    obtain ⟨j, _⟩ := sec U u
    have he : j ≫ i = 𝟙 _ := by
      apply MorphismProperty.Over.Hom.ext
      have ee := MorphismProperty.Over.w (j ≫ i)
      change (j ≫ i).left ≫ 𝟙 T = 𝟙 T at ee
      erw [Category.comp_id] at ee
      exact ee
    have eq := congrArg (F.obj.map j.op) e
    have hid : F.obj.map i.op ≫ F.obj.map j.op = 𝟙 _ := by
      erw [← F.obj.map_comp, ← op_comp, he, op_id, F.obj.map_id]
    exact (ConcreteCategory.congr_hom hid b).symm.trans (eq.trans (ConcreteCategory.congr_hom hid d))
  · intro b
    obtain ⟨U, u, z, rfl⟩ := P.toPresheafFiber_jointly_surjective (P := F.obj) b
    obtain ⟨i, hi⟩ := sec U u
    refine ⟨F.obj.map i.op z, ?_⟩
    exact ConcreteCategory.congr_hom ((P.toPresheafFiber_w i (topPoint x) F.obj).trans
      (by rw [hi])) z


def geo (x : X) : Point X (SeparableClosure (X.residueField x)) :=
  (Scheme.SpecToEquivOfField _ _).symm
    ⟨x, CommRingCat.ofHom (algebraMap (X.residueField x) _)⟩

lemma geo_at (x : X) : geo x default = x := by
  simp [geo, Scheme.SpecToEquivOfField]

def agree (F : SetSheaf X) (b d : Sections F) : Set X :=
  {x | germ (geo x) F b = germ (geo x) F d}

lemma agree_local (F : SetSheaf X) (b d : Sections F) (x : X) (hx : x ∈ agree F b d) :
    ∃ (U : X.Etale) (i : U ⟶ topObj X), x ∈ Set.range U.hom ∧ F.obj.map i.op b = F.obj.map i.op d := by
  change germ (geo x) F b = germ (geo x) F d at hx
  obtain ⟨U, i, u, _, e⟩ := ((Scheme.pointSmallEtale (geo x)).toPresheafFiber_eq_iff'
    (P := F.obj) _ (topPoint (geo x)) b d).mp hx
  refine ⟨U, i, ⟨u.left (default : Spec (CommRingCat.of (SeparableClosure (X.residueField x)))), ?_⟩, e⟩
  have w : u.left ≫ U.hom = geo x := Over.w u
  exact (congrArg (fun m : Point X (SeparableClosure (X.residueField x)) => m default) w).trans (geo_at x)

lemma open_agree (F : SetSheaf X) (b d : Sections F) : IsOpen (agree F b d) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨U, i, h, e⟩ := agree_local F b d x hx
  have : Etale U.hom := U.prop
  refine ⟨Set.range U.hom, ?_, U.hom.isOpenMap.isOpen_range, h⟩
  rintro y ⟨z, hz⟩
  obtain ⟨t, ht, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed U.hom (geo y) z
    (hz.trans (geo_at y).symm)
  let P := Scheme.pointSmallEtale (geo y)
  let u : P.fiber.obj U := Over.homMk t ht
  have hu : P.fiber.map i u = topPoint (geo y) := by
    apply Over.OverMorphism.ext
    have w := MorphismProperty.Over.w i
    change i.left ≫ 𝟙 X = U.hom at w
    erw [Category.comp_id] at w
    change t ≫ i.left = geo y
    rw [w, ht]
  have eq := P.toPresheafFiber_w i u F.obj
  rw [hu] at eq
  exact (ConcreteCategory.congr_hom eq b).symm.trans
    ((congrArg (P.toPresheafFiber U u F.obj) e).trans (ConcreteCategory.congr_hom eq d))

lemma agree_ext (F : SetSheaf X) (b d : Sections F) (h : ∀ x, x ∈ agree F b d) : b = d := by
  choose U i hi he using fun x => agree_local F b d x (h x)
  have hc : Sieve.ofArrows U i ∈ X.smallEtaleTopology (topObj X) := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    apply Set.eq_univ_of_forall
    intro x
    have w := MorphismProperty.Over.w (i x)
    change (i x).left ≫ 𝟙 X = (U x).hom at w
    erw [Category.comp_id] at w
    exact Set.mem_iUnion.mpr ⟨x, w.symm ▸ hi x⟩
  apply (((isSheaf_iff_isSheaf_of_type _ _).mp F.property _ hc).isSeparatedFor).ext
  rintro V j ⟨T, k, l, ⟨x⟩, rfl⟩
  erw [op_comp, F.obj.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, he]

/-- Each germ determines a unique section downstairs. The corresponding equality
loci are disjoint opens covering the connected source. -/
lemma connected_pull {K : Type u} [Field K] [IsSepClosed K] [ConnectedSpace X]
    (f : X ⟶ ptScheme K) (F : SetSheaf (ptScheme K)) :
    Function.Surjective (globalPull c a f F) := by
  let G := (inverseImage (Type u) f).obj F
  let p := globalPull c a f F
  have bij (x : X) : Function.Bijective (fun b => germ (geo x) G (p b)) := by
    obtain ⟨i, hi⟩ := germ_pull c a f F (geo x)
    change Function.Bijective (ConcreteCategory.hom (globalPull c a f F ≫ germ (geo x) G))
    rw [hi]
    exact (ConcreteCategory.bijective_of_isIso i.hom).comp (field_germ _ F)
  intro d
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨b, hb⟩ := (bij x).2 (germ (geo x) G d)
  have hc : IsClosed (agree G (p b) d) := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_forall_mem_open.mpr
    intro y hy
    obtain ⟨b', hb'⟩ := (bij y).2 (germ (geo y) G d)
    refine ⟨agree G (p b') d, ?_, open_agree .., hb'⟩
    intro z hz he
    change germ (geo z) G (p b') = germ (geo z) G d at hz
    change germ (geo z) G (p b) = germ (geo z) G d at he
    have eq : b = b' := (bij z).1 (he.trans hz.symm)
    subst b'
    exact hy hb'
  have hu := IsClopen.eq_univ (s := agree G (p b) d) ⟨hc, open_agree ..⟩ ⟨x, hb⟩
  exact ⟨b, agree_ext G (p b) d (fun z => hu.symm ▸ Set.mem_univ z)⟩

lemma global_comp (f : X ⟶ Y) (g : Y ⟶ Z) (t : X ⟶ Z) (e : t = f ≫ g)
    (F : SetSheaf Z) :
    globalPull c a g F ≫ globalPull c a f ((inverseImage (Type u) g).obj F) =
    globalPull c a t F ≫ ((inverseComp (c := c) a f g t e).hom.app F).hom.app (op (topObj X)) := by
  subst t
  exact pull_comp c a f g _ rfl F (topObj X) (topObj Y) (topObj Z) f g
    (by change f ≫ 𝟙 Y = 𝟙 X ≫ f; simp) (by change g ≫ 𝟙 Z = 𝟙 Y ≫ g; simp)

lemma split_bij (f : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ f = 𝟙 _) (F : SetSheaf Y) :
    Function.Bijective (ConcreteCategory.hom
      (globalPull c a f F ≫ globalPull c a s ((inverseImage (Type u) f).obj F))) := by
  rw [global_comp c a s f (𝟙 _) hs.symm, ← isIso_iff_bijective]
  exact IsIso.comp_isIso'
    (pull_etale c a (𝟙 Y) F (topObj Y) (topObj Y) (𝟙 (topObj Y).left) rfl)
    (app_iso ((inverseComp (c := c) a s f _ hs.symm).app F) _)

lemma global_naturality (f : X ⟶ Y) {F G : SetSheaf Y} (m : F ⟶ G) :
    globalPull c a f F ≫ ((inverseImage (Type u) f).map m).hom.app (op (topObj X)) =
      m.hom.app (op (topObj Y)) ≫ globalPull c a f G := by
  let T := topObj Y
  have eq := congrArg (fun n : F ⟶ (direct (Type u) c f).obj ((inverseImage (Type u) f).obj G) =>
    n.hom.app (op T)) ((a f).unit.naturality m)
  change m.hom.app (op T) ≫ ((a f).unit.app G).hom.app (op T) =
    ((a f).unit.app F).hom.app (op T) ≫
    ((inverseImage (Type u) f).map m).hom.app (op ((change f).obj T)) at eq
  unfold globalPull pull
  erw [Category.assoc, NatTrans.naturality, ← Category.assoc, ← eq, Category.assoc]

lemma fiber_injective {K : Type u} [Field K] [IsSepClosed K] [ConnectedSpace X]
    (v : X ⟶ ptScheme K) (z : ptScheme K ⟶ X) (hz : z ≫ v = 𝟙 _)
    (F : SetSheaf (ptScheme K)) (G : SetSheaf X)
    (i : G ≅ (inverseImage (Type u) v).obj F) :
    Function.Injective (globalPull c a z G) := by
  let H := (inverseImage (Type u) v).obj F
  have h : Function.Injective (globalPull c a z H) := by
    intro x y e
    obtain ⟨b, rfl⟩ := connected_pull c a v F x
    obtain ⟨d, rfl⟩ := connected_pull c a v F y
    exact congrArg (globalPull c a v F) ((split_bij c a v z hz F).1 e)
  intro b d e
  apply ((isIso_iff_bijective _).mp (app_iso i (topObj X))).1
  apply h
  have he := global_naturality c a z i.hom
  exact (ConcreteCategory.congr_hom he b).symm.trans
    ((congrArg (((inverseImage (Type u) z).map i.hom).hom.app (op (topObj (ptScheme K)))) e).trans
      (ConcreteCategory.congr_hom he d))

lemma comp_eq (f : X ⟶ Y) (g : Y ⟶ Z) (t : X ⟶ Z) (e : t = f ≫ g)
    (F : SetSheaf Z) (b d : Sections F) :
    globalPull c a f ((inverseImage (Type u) g).obj F) (globalPull c a g F b) =
      globalPull c a f ((inverseImage (Type u) g).obj F) (globalPull c a g F d) ↔
      globalPull c a t F b = globalPull c a t F d := by
  let i := (inverseComp (c := c) a f g t e).app F
  have hi := ((isIso_iff_bijective _).mp (app_iso i (topObj X))).1
  have h := global_comp c a f g t e F
  exact (congrArg₂ Eq (ConcreteCategory.congr_hom h b) (ConcreteCategory.congr_hom h d)).to_iff.trans
    hi.eq_iff

/-- Test injectivity of restriction to the section on geometric fibres. On each
fibre the preceding connectedness calculation applies, and composition transports
the equality back to each germ on the original scheme. -/
lemma global_law : GlobalLaw c a := by
  intro X Y f hf s hs F
  let G := (inverseImage (Type u) f).obj F
  have inj : Function.Injective (globalPull c a s G) := by
    intro b d e
    apply agree_ext G b d
    intro x
    let y := geo x ≫ f
    let r := pullback.fst f y
    let v := pullback.snd f y
    let z := pullback.lift (y ≫ s) (𝟙 _) (f := f) (g := y) (by simp [hs])
    have hz : z ≫ v = 𝟙 _ := pullback.lift_snd ..
    have hr : z ≫ r = y ≫ s := pullback.lift_fst ..
    let H := (inverseImage (Type u) r).obj G
    let i : H ≅ (inverseImage (Type u) v).obj ((inverseImage (Type u) y).obj F) :=
      ((inverseComp (c := c) a r f _ rfl).app F).symm ≪≫
        (inverseComp (c := c) a v y _ pullback.condition).app F
    have : ConnectedSpace ↥(pullback f y) :=
      GeometricallyConnected.connectedSpace_of_subsingleton v
    have he : globalPull c a r G b = globalPull c a r G d := by
      apply fiber_injective c a v z hz _ H i
      apply (comp_eq c a z r _ hr.symm G b d).mpr
      apply (comp_eq c a y s _ rfl G b d).mp
      exact congrArg (globalPull c a y _) e
    let t := pullback.lift (geo x) (𝟙 _) (f := f) (g := y) (by simp [y])
    have ht : t ≫ r = geo x := pullback.lift_fst ..
    obtain ⟨j, hj⟩ := germ_pull c a r G t
    have eq : germ (t ≫ r) G b = germ (t ≫ r) G d := by
      apply (ConcreteCategory.bijective_of_isIso j.hom).1
      exact (ConcreteCategory.congr_hom hj b).symm.trans
        ((congrArg (germ t H) he).trans (ConcreteCategory.congr_hom hj d))
    rw [ht] at eq
    exact eq
  apply (isIso_iff_bijective _).mpr
  have h := split_bij c a f s hs F
  constructor
  · intro b d e
    exact h.1 (congrArg (globalPull c a s G) e)
  · intro d
    obtain ⟨b, hb⟩ := h.2 (globalPull c a s G d)
    exact ⟨b, inj hb⟩

theorem splitUnit : Specs.GeoVolumeTwo.ETAA12.splitUnit.{u} := by
  intro c a U V p hp s hs F
  exact unit_of_global c a (global_law c a) p s hs F

theorem comparison : Specs.GeoVolumeTwo.ETAA12.comparison.{u} := by
  intro c a W X Y Z p q f g hg h F
  exact comparison_of_global c a (global_law c a) ETAA11.charts h F

end GeoVolumeTwo.ETAA12
