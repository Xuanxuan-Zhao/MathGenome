import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPullHom
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory Opposite Scheme.Modules
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.LineBundles (pullbackSection pullbackUnitIso)
open SchemeFoundations.FiniteLocallyFreeDualTensor
open private globalHomEquiv from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel
open private restrictHomOn_bijective restrictPullbackSection_hom restrictPullbackSection
  pullbackSection_map pullbackSection_comp pullbackSection_comp_hom homPresheafIso isIso_of_locally_app
  isIso_app_of_restrictIso pullbackUnitIso_section
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
universe u
noncomputable section
namespace GeoVolumeTwo.EtaPullHom
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {X Y Z T : Scheme.{u}} {P Q : X.Modules}
abbrev area (f : Y ⟶ X) [IsOpenImmersion f] := f ''ᵁ ⊤

def readOpen (f : Y ⟶ X) [IsOpenImmersion f] (P Q : X.Modules) :
    HomOn P Q (area f) ≃ ((modulePullback f).obj P ⟶ (modulePullback f).obj Q) :=
  (Equiv.ofBijective _ (restrictHomOn_bijective f P Q ⊤)).trans
    ((globalHomEquiv _ _).symm.trans
      (Iso.homCongr ((restrictFunctorIsoPullback f).app P) ((restrictFunctorIsoPullback f).app Q)))
lemma open_bij (f : Y ⟶ X) [IsOpenImmersion f] (P : X.Modules)
    (U : X.Opens) (h : U ≤ area f) :
    Function.Bijective (pullbackSection f (M := P) (U := U)) := by
  have eq : f ''ᵁ f ⁻¹ᵁ U = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr]
    exact h.trans (f.image_le_opensRange _)
  have : IsIso (homOfLE (f.image_preimage_le U)) :=
    (show IsIso (eqToHom eq) from inferInstance)
  have he := ConcreteCategory.bijective_of_isIso
    (((restrictFunctorIsoPullback f).inv.app P).app (f ⁻¹ᵁ U))
  apply (he.of_comp_iff' _).mp
  have ee : ((restrictFunctorIsoPullback f).inv.app P).app (f ⁻¹ᵁ U) ∘
      (pullbackSection f (M := P) (U := U)) = P.presheaf.map (homOfLE (f.image_preimage_le U)).op :=
    funext (restrictPullbackSection f P U)
  rw [ee]
  exact ConcreteCategory.bijective_of_isIso _

abbrev C {p : Z ⟶ X} {q : Y ⟶ X} (g : Z ⟶ Y) (h : g ≫ q = p) :=
  pullbackComp g q ≪≫ pullbackCongr h

lemma readOpen_apply (f : Y ⟶ X) [IsOpenImmersion f] (s : HomOn P Q (area f))
    (U : X.Opens) (h : U ≤ area f) (x : Γ(P,U)) :
    (readOpen f P Q s).app (f ⁻¹ᵁ U) (pullbackSection f x) =
      pullbackSection f (s.val.apply (Over.mk (homOfLE h)) x) := by
  let i := homOfLE (f.image_preimage_le U)
  let j := homOfLE h
  let k := f.opensFunctor.map (homOfLE (show f ⁻¹ᵁ U ≤ ⊤ from le_top))
  let l : Over.mk k ⟶ Over.mk j := Over.homMk i
  have hn := ConcreteCategory.congr_hom (s.val.naturality l.op) x
  change ((restrictFunctorIsoPullback f).hom.app Q).app (f ⁻¹ᵁ U)
    (s.val.apply (Over.mk k) (((restrictFunctorIsoPullback f).inv.app P).app (f ⁻¹ᵁ U)
      (pullbackSection f x))) = _
  rw [restrictPullbackSection]
  exact (congrArg (fun t => ((restrictFunctorIsoPullback f).hom.app Q).app (f ⁻¹ᵁ U) t)
    hn).trans (restrictPullbackSection_hom f Q U _)

abbrev Maps (q : Y ⟶ X) (P Q : X.Modules) :=
  (pullback q).obj P ⟶ (pullback q).obj Q

def Rep (q : Y ⟶ X) {U : X.Opens} (a : HomOn P Q U) (b : Maps q P Q) :=
  ∀ (V : X.Opens) (h : V ≤ U) (v : Γ(P,V)),
    b.app (q ⁻¹ᵁ V) (pullbackSection q v) =
      pullbackSection q (a.val.apply (Over.mk (homOfLE h)) v)

def move {p : Z ⟶ X} {q : Y ⟶ X} (g : Z ⟶ Y) (h : g ≫ q = p) (a : Maps q P Q) :
    Maps p P Q := Iso.homCongr ((C g h).app P) ((C g h).app Q) ((pullback g).map a)

lemma move_sq {p : Z ⟶ X} {q : Y ⟶ X} (g : Z ⟶ Y) (h : g ≫ q = p) (a : Maps q P Q) :
    (C g h).hom.app P ≫ move g h a = (pullback g).map a ≫ (C g h).hom.app Q := by
  change _ ≫ (C g h).inv.app P ≫ _ = _
  rw [Iso.hom_inv_id_app_assoc]
  rfl

lemma rep_move {p : Z ⟶ X} {q : Y ⟶ X} (g : Z ⟶ Y) (h : g ≫ q = p)
    {U : X.Opens} {a : HomOn P Q U} {b : Maps q P Q} (hb : Rep q a b) :
    Rep p a (move g h b) := by
  subst p
  intro V hv v
  have hs : (pullbackComp g q).hom.app P ≫ move g rfl b =
      (pullback g).map b ≫ (pullbackComp g q).hom.app Q := by
    simpa only [C, pullbackCongr, eqToIso_refl, Iso.trans_refl] using move_sq g rfl b
  erw [← pullbackSection_comp_hom, ← ConcreteCategory.comp_apply, ← Hom.comp_app, hs,
    Hom.comp_app, ConcreteCategory.comp_apply, pullbackSection_map g b (q ⁻¹ᵁ V) (pullbackSection q v), hb V hv, pullbackSection_comp_hom]

lemma rep_unique (i : Y ⟶ X) [IsOpenImmersion i] (g : Z ⟶ Y)
    {p : Z ⟶ X} (e : g ≫ i = p) {U : X.Opens} (hu : area i = U)
    (a : HomOn P Q U) : ∃! b, Rep p a b := by
  subst U p
  refine ⟨move g rfl (readOpen i P Q a), rep_move g rfl (readOpen_apply i a), ?_⟩
  intro b hb
  have hc := rep_move g rfl (show Rep i a (readOpen i P Q a) from readOpen_apply i a)
  apply (cancel_epi ((pullbackComp g i).hom.app P)).mp
  apply ((pullbackPushforwardAdjunction g).homEquiv _ _).injective
  ext W w
  obtain ⟨V, hv, rfl⟩ : ∃ V : X.Opens, V ≤ area i ∧ i ⁻¹ᵁ V = W :=
    ⟨i ''ᵁ W, i.image_mono le_top, i.preimage_image_eq W⟩
  obtain ⟨v,rfl⟩ := (open_bij i P V hv).2 w
  have hh := (hb V hv v).trans (hc V hv v).symm
  rw [← pullbackSection_comp_hom g i V v] at hh
  exact hh

def Acts (q : Y ⟶ X) {U : X.Opens} (a : HomOn P Q U)
    (b : HomOn ((pullback q).obj P) ((pullback q).obj Q) (q ⁻¹ᵁ U)) :=
  ∀ (V : X.Opens) (h : V ≤ U) (v : Γ(P,V)),
    b.val.apply (Over.mk (homOfLE (q.preimage_mono h))) (pullbackSection q v) =
      pullbackSection q (a.val.apply (Over.mk (homOfLE h)) v)

lemma cast_apply {U W V : X.Opens} (e : W = U) (a : HomOn P Q U) (h : V ≤ U) (v : Γ(P,V)) :
    ((Equiv.cast (congrArg (HomOn P Q) e.symm)) a).val.apply (Over.mk (homOfLE (h.trans e.ge))) v =
      a.val.apply (Over.mk (homOfLE h)) v := by subst W; rfl

lemma acts_unique (q : Y ⟶ X) {U : X.Opens} (a : HomOn P Q U) :
    ∃! b, Acts q a b := by
  suffices aux : ∀ (Z : Scheme.{u}) (i : Z ⟶ Y) [IsOpenImmersion i]
      (g : Z ⟶ U.toScheme), g ≫ U.ι = i ≫ q → area i = q ⁻¹ᵁ U →
      ∃! b, Acts q a b from
    aux _ _ (q ∣_ U) (morphismRestrict_ι q U) (by simp [area])
  intro Z i _ g hg hi
  let d : HomOn ((pullback q).obj P) ((pullback q).obj Q) (q ⁻¹ᵁ U) ≃ Maps (i ≫ q) P Q :=
    (Equiv.cast (congrArg (HomOn _ _) hi.symm)).trans
      ((readOpen i _ _).trans (Iso.homCongr ((pullbackComp i q).app P) ((pullbackComp i q).app Q)))
  have iff (b) : Acts q a b ↔ Rep (i ≫ q) a (d b) := by
    have aux (V : X.Opens) (h : V ≤ U) (v : Γ(P,V)) :
        (d b).app ((i ≫ q) ⁻¹ᵁ V) (pullbackSection (i ≫ q) v) =
        ((pullbackComp i q).hom.app Q).app _ (pullbackSection i (b.val.apply (Over.mk (homOfLE (q.preimage_mono h))) (pullbackSection q v))) := by
      let c := (Equiv.cast (congrArg (HomOn ((pullback q).obj P) ((pullback q).obj Q)) hi.symm)) b
      have he : (pullbackComp i q).hom.app P ≫ d b =
          readOpen i _ _ c ≫ (pullbackComp i q).hom.app Q := by
        change _ ≫ (pullbackComp i q).inv.app P ≫ _ = _
        rw [Iso.hom_inv_id_app_assoc]
        rfl
      erw [← pullbackSection_comp_hom, ← ConcreteCategory.comp_apply, ← Hom.comp_app, he,
        Hom.comp_app, ConcreteCategory.comp_apply, readOpen_apply i c (q ⁻¹ᵁ V) ((q.preimage_mono h).trans hi.ge) (pullbackSection q v)]
      exact congrArg (fun x : Γ((pullback q).obj Q,q ⁻¹ᵁ V) => ((pullbackComp i q).hom.app Q).app _ (pullbackSection i x)) (cast_apply hi b (q.preimage_mono h) (pullbackSection q v))
    constructor
    · intro hb V h v
      refine (aux V h v).trans ?_
      rw [hb V h v]
      exact pullbackSection_comp_hom i q V _
    · intro hb V h v
      apply (open_bij i ((pullback q).obj Q) (q ⁻¹ᵁ V) ((q.preimage_mono h).trans hi.ge)).1
      apply (ConcreteCategory.bijective_of_isIso (((pullbackComp i q).hom.app Q).app ((i ≫ q) ⁻¹ᵁ V))).1
      exact (aux V h v).symm.trans ((hb V h v).trans (pullbackSection_comp_hom i q V _).symm)
  obtain ⟨b,hb,hu⟩ := rep_unique U.ι g hg (by simp [area]) a
  refine ⟨d.symm b, (iff _).mpr (by rwa [Equiv.apply_symm_apply]), fun c hc => ?_⟩
  exact d.eq_symm_apply.mpr (hu _ ((iff _).mp hc))

variable {U V : X.Opens}

def onHom (q : Y ⟶ X) (a : HomOn P Q U) := (acts_unique q a).exists.choose
lemma acts (q : Y ⟶ X) (a : HomOn P Q U) : Acts q a (onHom q a) :=
  (acts_unique q a).exists.choose_spec

lemma onHom_add (q : Y ⟶ X) (a b : HomOn P Q U) :
    onHom q (a+b) = onHom q a + onHom q b := by
  apply (acts_unique q _).unique (acts q _)
  intro V h v
  exact (congrArg₂ (· + ·) (acts q a V h v) (acts q b V h v)).trans
    (map_add (((pullbackPushforwardAdjunction q).unit.app Q).app V).hom _ _).symm

lemma onHom_smul (q : Y ⟶ X) (r : Γ(X,U)) (a : HomOn P Q U) :
    onHom q (r • a) = q.app U r • onHom q a := by
  apply (acts_unique q _).unique (acts q _)
  intro V h v
  let j := homOfLE h
  change Y.presheaf.map (homOfLE (q.preimage_mono h)).op (q.app U r) •
    (show Γ((pullback q).obj Q,q ⁻¹ᵁ V) from (onHom q a).val.apply (Over.mk (homOfLE (q.preimage_mono h))) (pullbackSection q v)) =
    pullbackSection q (X.presheaf.map j.op r • (show Γ(Q,V) from a.val.apply (Over.mk j) v))
  rw [acts q a V h v]
  refine Eq.trans ?_ ((((pullbackPushforwardAdjunction q).unit.app Q).app_smul
    (X.presheaf.map j.op r) (a.val.apply (Over.mk j) v))).symm
  exact congrArg (fun c : Γ(Y,q ⁻¹ᵁ V) => c • (show Γ((pullback q).obj Q,q ⁻¹ᵁ V) from pullbackSection q (a.val.apply (Over.mk j) v)))
    (ConcreteCategory.congr_hom (q.naturality j.op) r).symm

lemma onHom_res (q : Y ⟶ X) (i : V ⟶ U) (a : HomOn P Q U) :
    onHom q (HomOn.restrict i a) =
      HomOn.restrict (homOfLE (q.preimage_mono i.le)) (onHom q a) := by
  apply (acts_unique q _).unique (acts q _)
  intro W h v
  exact acts q a W (h.trans i.le) v

abbrev enc (a : HomOn P Q U) : Γ(internalHom P Q,U) :=
  (homToSheaf P Q).app (op U) a
abbrev dec (a : Γ(internalHom P Q,U)) : HomOn P Q U :=
  (homPresheafIso P Q).inv.app (op U) a
lemma de (a : HomOn P Q U) : dec (enc a) = a :=
  congr($((homPresheafIso P Q).hom_inv_id).app (op U) a)
lemma ed (a : Γ(internalHom P Q,U)) : enc (dec a) = a :=
  congr($((homPresheafIso P Q).inv_hom_id).app (op U) a)

def direct (q : Y ⟶ X) (P Q : X.Modules) :
    internalHom P Q ⟶ (pushforward q).obj
      (internalHom ((pullback q).obj P) ((pullback q).obj Q)) :=
  ⟨(homPresheafIso P Q).inv ≫ PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun a : HomOn P Q U.unop => enc (onHom q a)) (by
          intro a b
          rw [onHom_add]
          exact map_add ((homToSheaf _ _).app _).hom _ _))
      naturality := by
        intro U V i
        apply AddCommGrpCat.ext
        intro a
        change enc (onHom q (HomOn.restrict i.unop a)) = _
        rw [onHom_res]
        exact PresheafOfModules.naturality_apply (homToSheaf _ _)
          (homOfLE (q.preimage_mono i.unop.le)).op (onHom q a) }
    (by
      intro U r a
      change enc (onHom q ((show Γ(X,U.unop) from r) • (show HomOn P Q U.unop from a))) = _
      rw [onHom_smul]
      exact ((homToSheaf _ _).app _).hom.map_smul (q.app U.unop r) _)⟩

def D (q : Y ⟶ X) (P Q : X.Modules) :
    (pullback q).obj (internalHom P Q) ⟶ internalHom ((pullback q).obj P) ((pullback q).obj Q) :=
  ((pullbackPushforwardAdjunction q).homEquiv _ _).symm (direct q P Q)

lemma D_sec (q : Y ⟶ X) (a : HomOn P Q U) :
    (D q P Q).app (q ⁻¹ᵁ U) (pullbackSection q (enc a)) = enc (onHom q a) := by
  have h : (pullbackPushforwardAdjunction q).homEquiv _ _ (D q P Q) = direct q P Q :=
    Equiv.apply_symm_apply _ _
  refine (congr($(h).app U (enc a))).trans ?_
  change enc (onHom q (dec (enc a))) = _
  rw [de]

open private homPresheafCongr restrictHomOn from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
variable {P' Q' : X.Modules}

def conj (e : P ≅ P') (d : Q ≅ Q') : HomOn P Q U ≃ HomOn P' Q' U :=
  (((PresheafOfModules.evaluation X.ringCatSheaf.obj (op U)).mapIso
    (homPresheafCongr e d)).toLinearEquiv).toEquiv

def changeHom (e : P ≅ P') (d : Q ≅ Q') : internalHom P Q ≅ internalHom P' Q' :=
  (fullyFaithfulToPresheafOfModules (X := X)).preimageIso
    ((homPresheafIso P Q).symm ≪≫ homPresheafCongr e d ≪≫ homPresheafIso P' Q')

lemma enc_bij (P Q : X.Modules) (U : X.Opens) : Function.Bijective (enc (P:=P) (Q:=Q) (U:=U)) :=
  ⟨Function.LeftInverse.injective de, Function.RightInverse.surjective ed⟩

lemma onHom_open (q : Y ⟶ X) [IsOpenImmersion q] (P Q : X.Modules) (U : X.Opens)
    (h : U ≤ area q) : Function.Bijective (onHom q (P:=P) (Q:=Q) (U:=U)) := by
  have he : q ''ᵁ q ⁻¹ᵁ U = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr]
    exact h.trans (q.image_le_opensRange _)
  let W := q ⁻¹ᵁ U
  let c := Equiv.cast (congrArg (HomOn P Q) he.symm)
  let d := conj (U:=W) ((restrictFunctorIsoPullback q).app P) ((restrictFunctorIsoPullback q).app Q)
  suffices eq : onHom q (P:=P) (Q:=Q) (U:=U) =
      d ∘ restrictHomOn q W ∘ c by
    rw [eq]
    exact d.bijective.comp ((restrictHomOn_bijective q P Q W).comp c.bijective)
  funext a
  apply (acts_unique q a).unique (acts q a)
  intro V hv v
  let i := homOfLE (q.image_preimage_le V)
  let j := homOfLE (hv.trans he.ge)
  let k := q.opensFunctor.map (homOfLE (q.preimage_mono hv))
  let l : Over.mk k ⟶ Over.mk j := Over.homMk i
  have hn := ConcreteCategory.congr_hom ((c a).val.naturality l.op) v
  change ((restrictFunctorIsoPullback q).hom.app Q).app (q ⁻¹ᵁ V)
    ((c a).val.apply (Over.mk k) (((restrictFunctorIsoPullback q).inv.app P).app (q ⁻¹ᵁ V)
      (pullbackSection q v))) = _
  rw [restrictPullbackSection]
  refine (congrArg (fun t => ((restrictFunctorIsoPullback q).hom.app Q).app (q ⁻¹ᵁ V) t)
    hn).trans ((restrictPullbackSection_hom q Q V _).trans ?_)
  exact congrArg (pullbackSection q (M:=Q) (U:=V)) (cast_apply he a hv v)

lemma D_open (q : Y ⟶ X) [IsOpenImmersion q] (P Q : X.Modules) : IsIso (D q P Q) := by
  rw [Hom.isIso_iff_isIso_app]
  intro W
  obtain ⟨U,hu,rfl⟩ : ∃ U : X.Opens, U ≤ area q ∧ q ⁻¹ᵁ U = W :=
    ⟨q ''ᵁ W,q.image_mono le_top,q.preimage_image_eq W⟩
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have e : (D q P Q).app (q ⁻¹ᵁ U) ∘ (pullbackSection q ∘ (enc (P:=P) (Q:=Q) (U:=U))) =
      enc ∘ onHom q := funext (D_sec q)
  apply (((open_bij q _ U hu).comp (enc_bij P Q U)).of_comp_iff _).mp
  rw [e]
  exact (enc_bij _ _ _).comp (onHom_open q P Q U hu)

lemma change_sec (e : P ≅ P') (d : Q ≅ Q') (a : HomOn P Q U) :
    (changeHom e d).hom.app U (enc a) = enc (conj e d a) := by
  let k := (homPresheafIso P Q).symm ≪≫ homPresheafCongr e d ≪≫ homPresheafIso P' Q'
  have h := (fullyFaithfulToPresheafOfModules (X := X)).map_preimage
    (X := internalHom P Q) (Y := internalHom P' Q') k.hom
  refine (congr($(h).app (op U) (enc a))).trans ?_
  change enc (conj e d (dec (enc a))) = _
  rw [de]

lemma onHom_comp (g : Z ⟶ Y) (q : Y ⟶ X) (a : HomOn P Q U) :
    conj ((pullbackComp g q).app P) ((pullbackComp g q).app Q) (onHom g (onHom q a)) =
      onHom (g ≫ q) a := by
  apply (acts_unique _ _).unique _ (acts _ _)
  intro V hv v
  let k := homOfLE (g.preimage_mono (q.preimage_mono hv))
  change ((pullbackComp g q).hom.app Q).app ((g ≫ q) ⁻¹ᵁ V)
    ((onHom g (onHom q a)).val.apply (Over.mk k)
      (((pullbackComp g q).inv.app P).app ((g ≫ q) ⁻¹ᵁ V) (pullbackSection (g ≫ q) v))) = _
  rw [pullbackSection_comp g q V v, acts g (onHom q a) _ (q.preimage_mono hv) (pullbackSection q v),
    acts q a V hv v]
  exact pullbackSection_comp_hom g q V _

lemma pull_ext (q : Y ⟶ X) {N : Y.Modules} {a b : (pullback q).obj (internalHom P Q) ⟶ N}
    (h : ∀ (U : X.Opens) (s : HomOn P Q U), a.app (q ⁻¹ᵁ U) (pullbackSection q (enc s)) =
      b.app (q ⁻¹ᵁ U) (pullbackSection q (enc s))) : a = b := by
  apply ((pullbackPushforwardAdjunction q).homEquiv _ _).injective
  ext U x
  obtain ⟨s,rfl⟩ := (enc_bij P Q U).2 x
  exact h U s

lemma D_comp (g : Z ⟶ Y) (q : Y ⟶ X) (P Q : X.Modules) :
    (pullback g).map (D q P Q) ≫ D g _ _ ≫
      (changeHom ((pullbackComp g q).app P) ((pullbackComp g q).app Q)).hom =
    (pullbackComp g q).hom.app (internalHom P Q) ≫ D (g ≫ q) P Q := by
  apply (cancel_epi ((pullbackComp g q).inv.app (internalHom P Q))).mp
  rw [Iso.inv_hom_id_app_assoc]
  apply pull_ext
  intro U s
  simp only [Hom.comp_app, ConcreteCategory.comp_apply]
  erw [pullbackSection_comp g q U (enc s), pullbackSection_map g (D q P Q) (q ⁻¹ᵁ U)
    (pullbackSection q (enc s)), D_sec q s, D_sec g (onHom q s), change_sec,
    onHom_comp, D_sec]

open private Frame freeFrame Frame.ofIso frameEvaluation frameEvaluation_app
  frameProductIso frameProductIso_hom_π from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
open CategoryTheory.Limits hiding pullback

variable {I : Type u} [Fintype I]

private def pulledFrame (q : Y ⟶ X) (p : Frame I P) : Frame I ((pullback q).obj P) :=
  Frame.mk
  (fun i => (pullbackUnitIso q).inv ≫ (pullback q).map (Frame.gen p i))
  (fun i => (pullback q).map (Frame.coord p i) ≫ (pullbackUnitIso q).hom)
  (by
    intro i j
    classical
    rw [Category.assoc, ← Functor.map_comp_assoc, Frame.gen_coord p]
    split <;> simp)
  (by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp,
      ← Functor.map_sum, Frame.total p]
    exact (pullback q).map_id P)

lemma D_eval (q : Y ⟶ X) (v : unit X ⟶ P) (Q : X.Modules) :
    D q P Q ≫ frameEvaluation ((pullbackUnitIso q).inv ≫ (pullback q).map v) ((pullback q).obj Q) =
      (pullback q).map (frameEvaluation v Q) := by
  apply pull_ext
  intro U a
  have h : (pullbackUnitIso q).inv.app (q ⁻¹ᵁ U) (1 : Γ(Y,q ⁻¹ᵁ U)) =
      pullbackSection (M:=unit X) q (1 : Γ(X,U)) := by
    have he := (pullbackUnitIso_section q U 1).trans (map_one (q.app U).hom)
    exact (congrArg ((pullbackUnitIso q).inv.app (q ⁻¹ᵁ U)) he.symm).trans
      (congr($((pullbackUnitIso q).hom_inv_id).app (q ⁻¹ᵁ U) (pullbackSection (M:=unit X) q (1 : Γ(X,U)))))
  rw [Hom.comp_app, ConcreteCategory.comp_apply, D_sec q a, pullbackSection_map]
  unfold enc
  rw [frameEvaluation_app, frameEvaluation_app, Hom.comp_app, ConcreteCategory.comp_apply,
    h, pullbackSection_map]
  exact acts q a U le_rfl _

private lemma D_frame (q : Y ⟶ X) (p : Frame I P) (Q : X.Modules) : IsIso (D q P Q) := by
  have : PreservesBiproductsOfShape I (pullback q) :=
    preservesBiproductsOfShape_of_preservesCoproductsOfShape _
  have : PreservesLimitsOfShape (Discrete I) (pullback q) :=
    preservesProductsOfShape_of_preservesBiproductsOfShape _
  have he : D q P Q ≫ (frameProductIso (pulledFrame q p) ((pullback q).obj Q)).hom =
      (pullback q).map (frameProductIso p Q).hom ≫ piComparison (pullback q) (fun _ : I => Q) := by
    apply Pi.hom_ext (f:=fun _ : I => (pullback q).obj Q)
    intro i
    rw [Category.assoc, frameProductIso_hom_π, Category.assoc, piComparison_comp_π,
      ← Functor.map_comp, frameProductIso_hom_π]
    exact D_eval q (Frame.gen p i) Q
  rw [← isIso_comp_right_iff _ (frameProductIso (pulledFrame q p) ((pullback q).obj Q)).hom, he]
  infer_instance

lemma D_iso (q : Y ⟶ X) (hP : GeoVolumeTwo.IsFiniteLocallyFree P) (Q : X.Modules) :
    IsIso (D q P Q) := by
  apply isIso_of_locally_app
  intro y
  obtain ⟨U,hy,n,⟨e⟩⟩ := hP (q y)
  let W := q ⁻¹ᵁ U
  let i := W.ι
  let j := U.ι
  let g := q ∣_ U
  have hi := D_open i ((pullback q).obj P) ((pullback q).obj Q)
  have hj := D_open j P Q
  let p := Frame.ofIso (freeFrame U.toScheme (ULift.{u} (Fin n)))
    ((restrictFunctorIsoPullback j).symm.app P ≪≫ e)
  have hg := D_frame g p ((pullback j).obj Q)
  have h₀ : IsIso (D (g ≫ j) P Q) := by
    rw [← isIso_comp_left_iff ((pullbackComp g j).hom.app (internalHom P Q)), ← D_comp]
    infer_instance
  have h₁ : IsIso (D (i ≫ q) P Q) := (morphismRestrict_ι q U) ▸ h₀
  have h₂ : IsIso ((pullback i).map (D q P Q)) := by
    rw [← isIso_comp_left_iff ((pullbackComp i q).hom.app (internalHom P Q)),
      ← D_comp, ← Category.assoc, isIso_comp_right_iff, isIso_comp_right_iff] at h₁
    exact h₁
  have h₃ : IsIso ((restrictFunctor i).map (D q P Q)) := by
    let α := (restrictFunctorIsoPullback i).hom
    rw [← isIso_comp_right_iff _ (α.app _), α.naturality]
    infer_instance
  exact ⟨W, hy, fun V hV => isIso_app_of_restrictIso _ hV h₃⟩

lemma finite_pull (q : Y ⟶ X) (hP : GeoVolumeTwo.IsFiniteLocallyFree P) :
    GeoVolumeTwo.IsFiniteLocallyFree ((pullback q).obj P) := by
  intro y
  obtain ⟨U,hy,n,⟨e⟩⟩ := hP (q y)
  exact ⟨q ⁻¹ᵁ U,hy,n,⟨SchemeFoundations.LineBundles.restrictPullbackIso q U P ≪≫
    (pullback (q ∣_ U)).mapIso e ≪≫
    SheafOfModules.pullbackObjFreeIso (q ∣_ U).toRingCatSheafHom (ULift.{u} (Fin n))⟩⟩

def global (P Q : X.Modules) : Γ(internalHom P Q,⊤) ≃ (P ⟶ Q) :=
  (Equiv.ofBijective _ (enc_bij P Q ⊤)).symm.trans (globalHomEquiv P Q).symm

lemma global_enc (a : HomOn P Q ⊤) :
    global P Q (enc a) = (globalHomEquiv P Q).symm a := by
  exact congrArg (globalHomEquiv P Q).symm
    ((Equiv.ofBijective _ (enc_bij P Q ⊤)).symm_apply_apply a)

lemma global_change (e : P ≅ P') (d : Q ≅ Q') (s : Γ(internalHom P Q,⊤)) :
    global P' Q' ((changeHom e d).hom.app ⊤ s) =
      e.inv ≫ global P Q s ≫ d.hom := by
  obtain ⟨a,rfl⟩ := (enc_bij P Q ⊤).2 s
  rw [change_sec, global_enc, global_enc]
  ext V v
  rfl

lemma global_pull (q : Y ⟶ X) (s : Γ(internalHom P Q,⊤)) :
    global _ _ ((D q P Q).app ⊤ (pullbackSection q s)) = (pullback q).map (global P Q s) := by
  obtain ⟨a,rfl⟩ := (enc_bij P Q ⊤).2 s
  erw [D_sec q a, global_enc, global_enc]
  apply ((pullbackPushforwardAdjunction q).homEquiv _ _).injective
  ext U v
  exact (acts q a U le_top v).trans
    (pullbackSection_map q ((globalHomEquiv P Q).symm a) U v).symm

def basic (q : Y ⟶ X) (P Q : X.Modules) (s : Γ((pullback q).obj (internalHom P Q),⊤)) :
    Maps q P Q := global _ _ ((D q P Q).app ⊤ s)

lemma basic_nat (q : Y ⟶ X) (g : Z ⟶ Y) (p : Z ⟶ X) (h : g ≫ q = p)
    (s : Γ((pullback q).obj (internalHom P Q),⊤)) :
    basic p P Q (((C g h).hom.app (internalHom P Q)).app ⊤ (pullbackSection g s)) =
      move g h (basic q P Q s) := by
  subst p
  have h₀ := congr($(D_comp g q P Q).app ⊤ (pullbackSection g s))
  simp only [Hom.comp_app, ConcreteCategory.comp_apply] at h₀
  change global _ _ ((D (g ≫ q) P Q).app ⊤
    (((pullbackComp g q).hom.app (internalHom P Q)).app ⊤ (pullbackSection g s))) =
    (pullbackComp g q).inv.app P ≫ (pullback g).map (basic q P Q s) ≫ (pullbackComp g q).hom.app Q
  erw [← h₀, global_change]
  erw [pullbackSection_map g (D q P Q) ⊤ s, global_pull]
  rfl

variable {W : Scheme.{u}}
lemma compComparison (f : W ⟶ Y) (g : Y ⟶ Z) (q : Z ⟶ X) (P : X.Modules) :
    (modulePullback f).map ((pullbackComp g q).hom.app P) ≫
      (pullbackComp f (g ≫ q)).hom.app P =
    (pullbackComp f g).hom.app ((modulePullback q).obj P) ≫
      (pullbackComp (f ≫ g) q).hom.app P ≫
      (pullbackCongr (Category.assoc f g q)).hom.app P := by
  have h := congrArg (fun e => NatTrans.app e P) (pseudofunctor_associativity f g q)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.whiskerLeft_app, Category.id_comp] at h
  apply (cancel_mono ((pullbackCongr (Category.assoc f g q)).inv.app P)).mp
  simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  change _ ≫ (pullbackComp f (g ≫ q)).hom.app P ≫
    (pullbackCongr (Category.assoc f g q)).inv.app P = _
  rw [show (pullbackCongr (Category.assoc f g q)).inv.app P = _ from h.symm]
  simp only [Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  rw [(modulePullback f).map_id, Category.id_comp]

lemma C_comp {p : W ⟶ X} {q : Y ⟶ X} {r : Z ⟶ X}
    (f : W ⟶ Y) (g : Y ⟶ Z) (h : f ≫ q = p) (k : g ≫ r = q) (P : X.Modules) :
    (modulePullback f).map ((C g k).hom.app P) ≫ (C f h).hom.app P =
      (pullbackComp f g).hom.app ((modulePullback r).obj P) ≫
        (C (f ≫ g) (show (f ≫ g) ≫ r = p by rw [Category.assoc, k, h])).hom.app P := by
  subst p q
  simpa only [C, pullbackCongr, eqToIso_refl, Iso.trans_refl, Iso.trans_hom,
    NatTrans.comp_app, Iso.refl_hom, NatTrans.id_app, Category.comp_id] using compComparison f g r P

lemma global_add (s t : Γ(internalHom P Q,⊤)) :
    global P Q (s + t) = global P Q s + global P Q t := by
  obtain ⟨a,rfl⟩ := (enc_bij P Q ⊤).2 s
  obtain ⟨b,rfl⟩ := (enc_bij P Q ⊤).2 t
  have e : enc (a+b) = enc a + enc b := map_add ((homToSheaf P Q).app (op ⊤)).hom a b
  rw [← e, global_enc, global_enc, global_enc]
  ext V v
  rfl

lemma global_scale (c : Γ(X,⊤)) (s : Γ(internalHom P Q,⊤)) (V : X.Opens) (v : Γ(P,V)) :
    (global P Q (c • s)).app V v =
      X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op c • (global P Q s).app V v := by
  obtain ⟨a,rfl⟩ := (enc_bij P Q ⊤).2 s
  have e : enc (c • a) = c • enc a := ((homToSheaf P Q).app (op ⊤)).hom.map_smul c a
  rw [← e, global_enc, global_enc]
  rfl

open Specs.GeoVolumeTwo.EtaPullHom (H Family)
variable {j : X ⟶ Z} {E F : Z.Modules} {r : Y ⟶ Z} {q : Y ⟶ X}

def transport (q : Y ⟶ X) (e : q ≫ j = r) (E F : Z.Modules) :
    Maps q ((pullback j).obj E) ((pullback j).obj F) ≃ Maps r E F :=
  Iso.homCongr ((C q e).app E) ((C q e).app F)

lemma transport_sq (e : q ≫ j = r) (a : Maps q ((pullback j).obj E) ((pullback j).obj F)) :
    (C q e).hom.app E ≫ transport q e E F a = a ≫ (C q e).hom.app F := by
  change _ ≫ (C q e).inv.app E ≫ a ≫ (C q e).hom.app F = _
  rw [Iso.hom_inv_id_app_assoc]

lemma transport_nat (e : q ≫ j = r) (g : T ⟶ Y) {r' : T ⟶ Z} {q' : T ⟶ X}
    (e' : q' ≫ j = r') (hg : g ≫ q = q') (hr : g ≫ r = r')
    (a : Maps q ((pullback j).obj E) ((pullback j).obj F)) :
    transport q' e' E F (move g hg a) = move g hr (transport q e E F a) := by
  subst q'
  have hs : (pullbackComp g q).hom.app ((pullback j).obj E) ≫ move g rfl a =
      (pullback g).map a ≫ (pullbackComp g q).hom.app ((pullback j).obj F) := by
    simpa only [C, pullbackCongr, eqToIso_refl, Iso.trans_refl] using move_sq g rfl a
  symm
  apply (cancel_epi ((C g hr).hom.app E)).mp
  rw [move_sq]
  apply (cancel_epi ((modulePullback g).map ((C q e).hom.app E))).mp
  rw [← Functor.map_comp_assoc, transport_sq, Functor.map_comp, Category.assoc,
    C_comp g q hr e, ← Category.assoc _ ((C g hr).hom.app E), C_comp g q hr e,
    Category.assoc ((pullbackComp g q).hom.app _), transport_sq,
    ← Category.assoc _ (move g rfl a), hs, Category.assoc ((pullback g).map a)]

def classify (hE : GeoVolumeTwo.IsFiniteLocallyFree E) (F : Z.Modules)
    (q : Y ⟶ X) (e : q ≫ j = r) :
    Γ((pullback q).obj (H j E F), ⊤) ≃ Maps r E F :=
  have := D_iso q (finite_pull j hE) ((pullback j).obj F)
  let d := D q ((pullback j).obj E) ((pullback j).obj F)
  (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso (d.app ⊤))).trans
    ((global _ _).trans (transport q e E F))

theorem comparison : Specs.GeoVolumeTwo.EtaPullHom.statement.{u} := by
  intro X Z j E F hE _
  refine ⟨⟨fun q _ e => classify hE F q e, ?_, ?_, ?_⟩⟩
  · intro Y q r e s t
    let d := D q ((pullback j).obj E) ((pullback j).obj F)
    change (C q e).inv.app E ≫ global _ _ (d.app ⊤ (s + t)) ≫ (C q e).hom.app F = _
    have ha : d.app ⊤ (s + t) = d.app ⊤ s + d.app ⊤ t := map_add (d.app ⊤).hom s t
    rw [ha, global_add, Preadditive.add_comp, Preadditive.comp_add]
    rfl
  · intro Y q r e c s V v
    let d := D q ((pullback j).obj E) ((pullback j).obj F)
    change ((C q e).inv.app E ≫ global _ _ (d.app ⊤ (c • s)) ≫ (C q e).hom.app F).app V v = _
    rw [Hom.app_smul, Hom.comp_app, ConcreteCategory.comp_apply, Hom.comp_app,
      ConcreteCategory.comp_apply, global_scale, Hom.app_smul]
    rfl
  · intro Y T q r e g q' r' e' hg hr s
    let P := (pullback j).obj E
    let Q := (pullback j).obj F
    change transport q' e' E F (basic q' P Q
      (((C g hg).hom.app (internalHom P Q)).app ⊤ (pullbackSection g s))) =
      move g hr (transport q e E F (basic q P Q s))
    rw [basic_nat, transport_nat e g e' hg hr]

end GeoVolumeTwo.EtaPullHom
