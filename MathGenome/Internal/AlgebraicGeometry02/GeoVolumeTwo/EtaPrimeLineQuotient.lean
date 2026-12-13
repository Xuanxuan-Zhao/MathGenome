import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPrimeLineQuotient
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaImages
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLocSys

open AlgebraicGeometry CategoryTheory Limits Opposite GeoVolumeTwo.Etale
universe u
noncomputable section
namespace GeoVolumeTwo.EtaPrimeLineQuotient
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The section with the same value on every component of the chart. -/
abbrev label (A : AddCommGrpCat.{u}) (U : X.Etale) :
    A ⟶ ((constantAb X).obj A).obj.obj (op U) :=
  (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj A)).app (op U)

lemma label_res (A : AddCommGrpCat.{u}) {U V : X.Etale} (f : V ⟶ U) :
    label A U ≫ ((constantAb X).obj A).obj.map f.op = label A V :=
  ((toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj A)).naturality f.op).symm.trans
    (Category.id_comp _)

lemma label_map {A B : AddCommGrpCat.{u}} (b : A ⟶ B) (U : X.Etale) :
    label A U ≫ ((constantAb X).map b).hom.app (op U) = b ≫ label B U :=
  (NatTrans.congr_app (toSheafify_naturality X.smallEtaleTopology
    ((Functor.const X.Etaleᵒᵖ).map b)) (op U)).symm

abbrev germ (s : Point X Ω) (A : AddCommGrpCat.{u}) (U : X.Etale)
    (x : (Scheme.pointSmallEtale s).fiber.obj U) :
    A ⟶ (stalkAb s).obj ((constantAb X).obj A) :=
  label A U ≫ (Scheme.pointSmallEtale s).toPresheafFiber U x ((constantAb X).obj A).obj

/-- On a pointed chart, taking the germ of a constant section recovers the coefficient group. -/
instance germIso (s : Point X Ω) (A : AddCommGrpCat.{u}) (U : X.Etale)
    (x : (Scheme.pointSmallEtale s).fiber.obj U) : IsIso (germ s A U x) := by
  let P := Scheme.pointSmallEtale s
  let C := (Functor.const X.Etaleᵒᵖ).obj A
  have : IsIso (P.toPresheafFiber U x C) := by
    rw [← isIso_iff_of_reflects_iso _ (forget AddCommGrpCat.{u}), isIso_iff_bijective]
    constructor
    · intro a b h
      obtain ⟨V,f,y,_,e⟩ := (P.toPresheafFiber_eq_iff' (P := C) U x a b).mp h
      exact e
    · intro z
      obtain ⟨W,w,b,rfl⟩ := P.toPresheafFiber_jointly_surjective (P := C) z
      obtain ⟨R,⟨i,hi⟩,⟨j,hj⟩,_⟩ := IsCofilteredOrEmpty.cone_objs
        (P.fiber.elementsMk U x) (P.fiber.elementsMk W w)
      change P.fiber.map i R.val = x at hi
      change P.fiber.map j R.val = w at hj
      refine ⟨b, ?_⟩
      change P.toPresheafFiber U x C b = P.toPresheafFiber W w C b
      rw [← hi, ← hj, ← P.toPresheafFiber_w_apply, ← P.toPresheafFiber_w_apply]
      rfl
  have e : germ s A U x =
      P.toPresheafFiber U x C ≫ P.presheafFiber.map (toSheafify X.smallEtaleTopology C) :=
    (P.toPresheafFiber_naturality _ U x).symm
  rw [e]
  infer_instance

lemma geom (X : Scheme.{u}) (x : X) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsSepClosed Ω) (s : Point X Ω), s default = x := by
  let Ω := AlgebraicClosure (X.residueField x)
  refine ⟨Ω, inferInstance, inferInstance,
    Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) Ω)) ≫ X.fromSpecResidueField x, ?_⟩
  rw [Scheme.Hom.comp_apply]
  exact X.fromSpecResidueField_apply x _

lemma section_ext (F : AbSheaf X) (U : X.Etale) (a b : F.obj.obj (op U))
    (h : ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω] (s : Point X Ω)
      (x : (Scheme.pointSmallEtale s).fiber.obj U),
      (Scheme.pointSmallEtale s).toPresheafFiber U x F.obj a =
      (Scheme.pointSmallEtale s).toPresheafFiber U x F.obj b) : a = b := by
  have aux (z : U.left) : ∃ (V : X.Etale) (f : V ⟶ U), z ∈ Set.range f.left ∧
      F.obj.map f.op a = F.obj.map f.op b := by
    obtain ⟨K,_,_,t,ht⟩ := geom U.left z
    let s := t ≫ U.hom
    let P := Scheme.pointSmallEtale s
    let x : P.fiber.obj U := Over.homMk t rfl
    obtain ⟨V,f,y,hy,e⟩ := (P.toPresheafFiber_eq_iff' (P := F.obj) U x a b).mp (h K s x)
    have eq : y.left ≫ f.left = t := congrArg (fun g => g.left) hy
    exact ⟨V,f,⟨y.left (default : Spec (.of K)), (congrArg (fun l : Spec (.of K) ⟶ U.left => l default) eq).trans ht⟩,e⟩
  choose V f hf e using aux
  have cov : Sieve.ofArrows V f ∈ X.smallEtaleTopology U := by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    exact Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr ⟨z,hf z⟩
  let G := (sheafCompose X.smallEtaleTopology (forget AddCommGrpCat.{u})).obj F
  have H := (isSheaf_iff_isSheaf_of_type _ _).mp G.property
  apply (H _ cov).isSeparatedFor.ext
  rintro W _ ⟨T,g,_,⟨z⟩,rfl⟩
  change F.obj.map (g ≫ f z).op a = F.obj.map (g ≫ f z).op b
  rw [op_comp, F.obj.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, e]

/-- Test equality on constant sections by passing to each pointed neighbourhood of the chart. -/
lemma app_eq {A : AddCommGrpCat.{u}} {F : AbSheaf X}
    (f g : (constantAb X).obj A ⟶ F) (U : X.Etale)
    (h : label A U ≫ f.hom.app (op U) = label A U ≫ g.hom.app (op U)) :
    f.hom.app (op U) = g.hom.app (op U) := by
  ext a
  apply section_ext F U
  intro K _ _ s x
  let P := Scheme.pointSmallEtale s
  have eq : P.presheafFiber.map f.hom = P.presheafFiber.map g.hom := by
    rw [← cancel_epi (germ s A U x)]
    unfold germ
    rw [Category.assoc, Category.assoc, P.toPresheafFiber_naturality,
      P.toPresheafFiber_naturality, ← Category.assoc, h, Category.assoc]
  rw [← P.toPresheafFiber_naturality_apply, ← P.toPresheafFiber_naturality_apply, eq]

/-- A finite family of equalities of germs holds on a common pointed refinement. -/
lemma refine_all {I : Type u} [Finite I] (F : AbSheaf X) (U : X.Etale)
    (s : Point X Ω) (x : (Scheme.pointSmallEtale s).fiber.obj U)
    (a b : I → F.obj.obj (op U))
    (h : ∀ i, (Scheme.pointSmallEtale s).toPresheafFiber U x F.obj (a i) =
      (Scheme.pointSmallEtale s).toPresheafFiber U x F.obj (b i)) :
    ∃ (V : X.Etale) (f : V ⟶ U) (y : (Scheme.pointSmallEtale s).fiber.obj V),
      (Scheme.pointSmallEtale s).fiber.map f y = x ∧
      ∀ i, F.obj.map f.op (a i) = F.obj.map f.op (b i) := by
  classical
  let P := Scheme.pointSmallEtale s
  have aux (S : Finset I) : ∃ (V : X.Etale) (f : V ⟶ U) (y : P.fiber.obj V),
      P.fiber.map f y = x ∧ ∀ i ∈ S, F.obj.map f.op (a i) = F.obj.map f.op (b i) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨U,𝟙 _,x,by simp,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨V,f,y,hy,hS⟩ := ih
      have eq := h i
      rw [← hy, ← P.toPresheafFiber_w_apply, ← P.toPresheafFiber_w_apply] at eq
      obtain ⟨W,g,z,hz,e⟩ := (P.toPresheafFiber_eq_iff' (P := F.obj) V y _ _).mp eq
      refine ⟨W,g ≫ f,z,by rw [P.fiber.map_comp,ConcreteCategory.comp_apply,hz,hy],?_⟩
      intro j hj
      rw [op_comp,F.obj.map_comp,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply]
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact e
      · rw [hS j hj]
  let := Fintype.ofFinite I
  simpa only [Finset.mem_univ, forall_const] using aux Finset.univ

abbrev res (r : X ⟶ Y) [Etale r] :=
  restrict AddCommGrpCat.{u} EtaImages.continuity.2 r

/-- Use the map on one stalk to define a coefficient homomorphism, then refine the
chart so that the two maps agree on every label of the finite source. -/
lemma local_map {A B : AddCommGrpCat.{u}} [Finite A]
    (f : (constantAb X).obj A ⟶ (constantAb X).obj B) (z : X) :
    ∃ (V : X.Etale) (v : V.left), V.hom v = z ∧
      ∃ b : A ⟶ B, (res V.hom).map f = (res V.hom).map ((constantAb X).map b) := by
  obtain ⟨K,_,_,s,hs⟩ := geom X z
  let U := MorphismProperty.Over.mk ⊤ (𝟙 X) (show Etale (𝟙 X) by infer_instance)
  let P := Scheme.pointSmallEtale s
  let x : P.fiber.obj U := Over.homMk s (Category.comp_id s)
  let b := germ s A U x ≫ (stalkAb s).map f ≫ inv (germ s B U x)
  let g := (constantAb X).map b
  let F := (constantAb X).obj B
  let a := label A U ≫ f.hom.app (op U)
  let c := label A U ≫ g.hom.app (op U)
  have e : a ≫ P.toPresheafFiber U x F.obj = c ≫ P.toPresheafFiber U x F.obj := by
    dsimp only [c,g,a]
    rw [label_map, Category.assoc, Category.assoc, ← P.toPresheafFiber_naturality]
    change germ s A U x ≫ (stalkAb s).map f = b ≫ germ s B U x
    simp [b]
  obtain ⟨V,i,y,hy,H⟩ := refine_all F U s x (fun t => a t) (fun t => c t)
    (fun t => ConcreteCategory.congr_hom e t)
  refine ⟨V,y.left (default : Spec (.of K)),?_,b,?_⟩
  · have w : y.left ≫ V.hom = s := Over.w y
    exact (congrArg (fun l : Spec (.of K) ⟶ X => l default) w).trans hs
  apply Sheaf.hom_ext
  ext W : 2
  let D := (post V.hom).obj W.unop
  let j : D ⟶ V := MorphismProperty.Over.homMk W.unop.hom rfl
  apply app_eq f g D
  have eq : a ≫ F.obj.map i.op = c ≫ F.obj.map i.op := ConcreteCategory.hom_ext _ _ H
  have nat (m : (constantAb X).obj A ⟶ F) :
      (label A U ≫ m.hom.app (op U)) ≫ F.obj.map i.op ≫ F.obj.map j.op =
      label A D ≫ m.hom.app (op D) := by
    erw [← Category.assoc, Category.assoc (label A U), ← m.hom.naturality, ← Category.assoc,
      label_res, Category.assoc, ← m.hom.naturality, ← Category.assoc, label_res]
    rfl
  refine (nat f).symm.trans (Eq.trans ?_ (nat g))
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (fun t => t ≫ F.obj.map j.op) eq

abbrev pull (r : X ⟶ Y) := inverseImage AddCommGrpCat.{u} r
abbrev adj : Adjoints AddCommGrpCat.{u} EtaImages.continuity.1 := EtaImages.adjoints AddCommGrpCat.{u} EtaImages.continuity.1

def pullConst (r : X ⟶ Y) : constantAb Y ⋙ pull r ≅ constantAb X := by
  let t := MorphismProperty.Over.mkIdTerminal (@Etale.{u}) Y
  have : PreservesFiniteLimits (change r) :=
    inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.pullback (@Etale.{u}) ⊤ r))
  exact ((constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u} t).comp (adj r)).leftAdjointUniq
    (constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u} (IsTerminal.isTerminalObj (change r) _ t))

def slicing (r : X ⟶ Y) [Etale r] : pull r ≅ res r :=
  EtaImages.sliceIso _ EtaImages.continuity.2 r

lemma pull_eq (r : X ⟶ Y) [Etale r] {A B : AbSheaf Y} {a b : A ⟶ B}
    (e : (res r).map a = (res r).map b) : (pull r).map a = (pull r).map b := by
  rw [← cancel_mono ((slicing r).hom.app B), (slicing r).hom.naturality,
    (slicing r).hom.naturality, e]

local instance pullLex (r : X ⟶ Y) : PreservesFiniteLimits (pull r) :=
  (EtaImages.groups.1.2.1 r).1
local instance pullRex (r : X ⟶ Y) : PreservesFiniteColimits (pull r) :=
  (EtaImages.groups.1.2.1 r).2.1

lemma constCoker {A B : AddCommGrpCat.{u}} (b : A ⟶ B) (X : Scheme.{u}) :
    Nonempty (cokernel ((constantAb X).map b) ≅ (constantAb X).obj (cokernel b)) := by
  have := (constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u}
    (MorphismProperty.Over.mkIdTerminal (@Etale.{u}) X)).isLeftAdjoint
  exact ⟨(PreservesCokernel.iso (constantAb X) b).symm⟩

lemma finiteCoker {A B : AddCommGrpCat.{u}} [Finite B] (b : A ⟶ B) : Finite ↥(cokernel b : AddCommGrpCat.{u}) :=
  Finite.of_surjective _ ((AddCommGrpCat.epi_iff_surjective (cokernel.π b)).mp inferInstance)

/-- A trivialization on an étale neighbourhood, expressed using inverse image. -/
def TrivAt (F : AbSheaf X) (x : X) : Prop :=
  ∃ (Z : Scheme.{u}) (r : Z ⟶ X) (_ : Etale r) (z : Z), r z = x ∧
    ∃ A : AddCommGrpCat.{u}, Finite A ∧ Nonempty ((pull r).obj F ≅ (constantAb Z).obj A)

lemma TrivAt.pullback {F : AbSheaf Y} (r : X ⟶ Y) (x : X) (h : TrivAt F (r x)) :
    TrivAt ((pull r).obj F) x := by
  obtain ⟨Z,t,_,z,hz,A,hA,⟨e⟩⟩ := h
  obtain ⟨K,_,_,s,hs⟩ := geom X x
  obtain ⟨p,hp,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed t (s ≫ r) z
    (by rw [Scheme.Hom.comp_apply,hs,hz])
  let i := pullback.fst t r
  let j := pullback.snd t r
  let q := pullback.lift p s hp
  refine ⟨_,j,inferInstance,q default,?_,A,hA,⟨?_⟩⟩
  · exact (congrArg (fun l : Spec (.of K) ⟶ X => l default)
      (show q ≫ j = s from pullback.lift_snd ..)).trans hs
  exact (inverseComp (c := EtaImages.continuity.1) adj j r (i ≫ t) pullback.condition).symm.app F ≪≫
    (inverseComp (c := EtaImages.continuity.1) adj i t _ rfl).app F ≪≫ (pull i).mapIso e ≪≫ (pullConst i).app A

lemma trivial_coker {A B : AddCommGrpCat.{u}} [Finite A] [Finite B]
    (f : (constantAb X).obj A ⟶ (constantAb X).obj B) (x : X) :
    TrivAt (cokernel f) x := by
  obtain ⟨V,v,hv,b,e⟩ := local_map f x
  let r := V.hom
  let H := pull r
  have := H.additive_of_preserves_binary_products
  obtain ⟨k⟩ := constCoker b X
  refine ⟨_,r,V.prop,v,hv,cokernel b,finiteCoker b,⟨?_⟩⟩
  exact PreservesCokernel.iso H f ≪≫ cokernelIsoOfEq (pull_eq r e) ≪≫
    (PreservesCokernel.iso H _).symm ≪≫ H.mapIso k ≪≫ (pullConst r).app _

/-- Trivialize the target first, then the arrow. Inverse image preserves the two cokernels. -/
lemma local_coker {A : AddCommGrpCat.{u}} [Finite A] {M : AbSheaf X}
    (a : (constantAb X).obj A ⟶ M) (x : X) (h : TrivAt M x) :
    TrivAt (cokernel a) x := by
  obtain ⟨Z,t,_,z,hz,B,hB,⟨e⟩⟩ := h
  let H := pull t
  have := H.additive_of_preserves_binary_products
  let i := (pullConst t).app A
  let f := i.inv ≫ H.map a ≫ e.hom
  let k : H.obj (cokernel a) ≅ cokernel f :=
    PreservesCokernel.iso H a ≪≫ cokernel.mapIso _ _ i e (by simp [f])
  obtain ⟨W,r,_,w,hw,C,hC,⟨j⟩⟩ := trivial_coker f z
  refine ⟨W,r ≫ t,inferInstance,w,by rw [Scheme.Hom.comp_apply,hw,hz],C,hC,⟨?_⟩⟩
  exact (inverseComp (c := EtaImages.continuity.1) adj r t _ rfl).app _ ≪≫ (pull r).mapIso k ≪≫ j

/-- The stalk of the quotient map is surjective and identifies distinct elements of the line. -/
lemma card_drop {A : AddCommGrpCat.{u}} [Nontrivial A] {M : AbSheaf X}
    (a : (constantAb X).obj A ⟶ M) [Mono a] (y : Point X Ω)
    [Finite ((stalkAb y).obj M)] :
    Nat.card ((stalkAb y).obj (cokernel a)) < Nat.card ((stalkAb y).obj M) := by
  let S := stalkAb y
  have := S.additive_of_preserves_binary_products
  let U := MorphismProperty.Over.mk ⊤ (𝟙 X) (show Etale (𝟙 X) by infer_instance)
  let x : (Scheme.pointSmallEtale y).fiber.obj U := Over.homMk y (Category.comp_id y)
  let i := germ y A U x ≫ S.map a
  let p := S.map (cokernel.π a)
  have hi := (AddCommGrpCat.mono_iff_injective i).mp inferInstance
  have hp := (AddCommGrpCat.epi_iff_surjective p).mp inferInstance
  have e : i ≫ p = 0 := by
    dsimp only [i,p]
    rw [Category.assoc, ← S.map_comp, cokernel.condition, S.map_zero, comp_zero]
  by_contra! h
  have inj := (hp.bijective_of_nat_card_le h).1
  obtain ⟨v,w,hvw⟩ := exists_pair_ne A
  apply hvw
  apply hi
  apply inj
  change (i ≫ p) v = (i ≫ p) w
  rw [e]
  rfl

lemma killed {A M : AbSheaf X} (a : A ⟶ M) (l : ℕ) (h : l • 𝟙 M = 0) :
    l • 𝟙 (cokernel a) = 0 := by
  rw [← cancel_epi (cokernel.π a), Preadditive.comp_nsmul, Category.comp_id, comp_zero]
  simpa using congrArg (fun k => k ≫ cokernel.π a) h

lemma trivial_of_local {F : AbSheaf X} (h : finiteLocallyConstantAb F) (x : X) :
    TrivAt F x := by
  obtain ⟨U,z,hz,A,hA,⟨e⟩⟩ := h x
  let j : (res U.hom).obj F ≅ (res U.hom).obj ((constantAb X).obj A) :=
    (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (Functor.isoWhiskerLeft (EtaLocSys.toSlice U).op e)
  refine ⟨_,U.hom,U.prop,z,hz,A,hA,⟨?_⟩⟩
  exact (slicing U.hom).app F ≪≫ j ≪≫ (slicing U.hom).symm.app _ ≪≫ (pullConst U.hom).app A

lemma local_of_trivial {F : AbSheaf X} (h : ∀ x, TrivAt F x) :
    finiteLocallyConstantAb F := by
  intro x
  obtain ⟨Z,r,hr,z,hz,A,hA,⟨e⟩⟩ := h x
  let U : X.Etale := MorphismProperty.Over.mk ⊤ r hr
  let j : (res r).obj F ≅ (res r).obj ((constantAb X).obj A) :=
    (slicing r).symm.app F ≪≫ e ≪≫ (pullConst r).symm.app A ≪≫ (slicing r).app _
  let k := NatIso.op (EtaLocSys.sliceComparison U)
  refine ⟨U,z,hz,A,hA,⟨?_⟩⟩
  exact Functor.isoWhiskerRight k F.obj ≪≫
    Functor.isoWhiskerLeft (EtaLocSys.fromSlice U).op
      ((sheafToPresheaf _ _).mapIso j) ≪≫
    Functor.isoWhiskerRight k.symm ((constantAb X).obj A).obj

/-- The induction step for successive quotients in the proof of ETA-A02. -/
theorem quotient : Specs.GeoVolumeTwo.EtaPrimeLineQuotient.quotient.{u} := by
  intro k _ _ U _ p _ _ l hl L hL hkill K _ _ x V _ r _ _ y hy a ha hfin
  let : Fact l.Prime := ⟨hl⟩
  have := (pull r).additive_of_preserves_binary_products
  refine ⟨?_,killed a l ?_,?_⟩
  · apply local_of_trivial
    intro v
    apply local_coker a
    exact TrivAt.pullback r v (trivial_of_local hL (r v))
  · have eq := congrArg (pull r).map hkill
    rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at eq
    exact eq
  · subst x
    let e : (stalkAb y).obj ((pull r).obj L) ≅ (stalkAb (y ≫ r)).obj L :=
      (EtaImages.inverseFiber AddCommGrpCat.{u} r y).app L
    have : Finite ((stalkAb y).obj ((pull r).obj L)) := Finite.of_equiv _ ((forget AddCommGrpCat.{u}).mapIso e).toEquiv.symm
    exact (card_drop a y).trans_eq (Nat.card_congr ((forget AddCommGrpCat.{u}).mapIso e).toEquiv)

end GeoVolumeTwo.EtaPrimeLineQuotient
