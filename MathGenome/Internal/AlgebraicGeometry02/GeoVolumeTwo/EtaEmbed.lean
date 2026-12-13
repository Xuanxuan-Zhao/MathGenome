import Mathlib.CategoryTheory.Preadditive.Biproducts
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaIntegralAlgebras
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaIntegralLimits
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Normalization
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPresStrata
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ReducedClosedSubschemes
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.WithTerminal.Cone
import Mathlib.CategoryTheory.WithTerminal.Lemmas
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSmoothNormal
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalSchemes
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaEmbed
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPresent
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA03
import Mathlib.CategoryTheory.Sites.LocallyBijective

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo.Etale GeoVolumeTwo.Presentation
open Specs.SchemeFoundations.RelativeProjectiveSpace
universe u
noncomputable section
namespace GeoVolumeTwo.EtaEmbed
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X S : Scheme.{u}} {R : Type u} [CommRing R]

open EtaPresLocalSystems in
private def terminalChange (g : X ⟶ S) : IsTerminal ((change g).obj (unitObj S)) := by
  let U := (change g).obj (unitObj S)
  haveI : IsIso U.hom := by
    change IsIso (pullback.snd (𝟙 S) g)
    infer_instance
  change IsTerminal U
  exact IsTerminal.ofUniqueHom
    (fun V => MorphismProperty.Over.homMk (V.hom ≫ inv U.hom) (by simp))
    (fun V f => by
      apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
      apply (cancel_mono U.hom).mp
      exact (MorphismProperty.Over.w f).trans (by
        change V.hom = (V.hom ≫ inv U.hom) ≫ U.hom
        simp))

open EtaPresLocalSystems in
def pullConstant (g : X ⟶ S) (R : Type u) [CommRing R] :
    constantMod S R ⋙ pull R g ≅ constantMod X R := by
  let h := terminalChange g
  exact ((constantSheafAdj _ _ (term S)).comp
    (EtaImages.adjoints (ModuleCat.{u} R) EtaImages.continuity.1 g)).leftAdjointUniq
      (constantSheafAdj _ _ h)

def changeImage (g : X ⟶ S) (B : FiniteImage S R) : FiniteImage X R where
  Y := pullback B.f g
  f := pullback.snd B.f g
  finite := by have := B.finite; infer_instance
  fp := by have := B.fp; infer_instance
  M := B.M
  small := B.small

def changeImageIso (g : X ⟶ S) (B : FiniteImage S R) (c : continuousChange.{u}) :
    (pull R g).obj (B.sheaf c) ≅ (changeImage g B).sheaf c := by
  have := B.finite
  let a : Adjoints (ModuleCat.{u} R) c := EtaImages.adjoints (ModuleCat.{u} R) c
  haveI := (ETA03.modules R c B.f).2.2.2 a (IsPullback.of_hasPullback B.f g)
  exact (asIso (Etale.baseChange (c := c) a (pullback.condition (f := B.f) (g := g)))).app
      ((constantMod B.Y R).obj B.M) ≪≫
    (direct (ModuleCat.{u} R) c (pullback.snd B.f g)).mapIso
      ((pullConstant (pullback.fst B.f g) R).app B.M)

lemma transport (g : X ⟶ S) {F : ModSheaf S R} {G : ModSheaf X R}
    (e : (pull R g).obj F ≅ G) (c : continuousChange.{u}) (h : Embeddable F c) :
    Embeddable G c := by
  obtain ⟨n, B, P, m, ⟨hP⟩, hm⟩ := h
  have : PreservesFiniteLimits (pull R g) := ((EtaImages.modules R).1.2.1 g).1
  let d : Discrete.functor (fun i => (B i).sheaf c) ⋙ pull R g ≅
      Discrete.functor (fun i => (changeImage g (B i)).sheaf c) :=
    Discrete.natIso fun i => changeImageIso g (B i.as) c
  refine ⟨n, fun i => changeImage g (B i), (Cone.postcompose d.hom).obj
    ((pull R g).mapCone P), e.inv ≫ (pull R g).map m, ?_, by infer_instance⟩
  exact ⟨(IsLimit.postcomposeHomEquiv d _).symm (isLimitOfPreserves (pull R g) hP)⟩

lemma ofModelEmbedding
    (H : ∀ (T : Scheme.{u} ⥤ Scheme.{u}),
      (T = 𝟭 _ ∨ T = prod.functor.obj (projectiveSpace (⊤_ Scheme.{u}) 1).left) →
      ∀ (A : CommRingCat.{u}), Algebra.FiniteType ℤ A →
      ∀ (R : Type u) [CommRing R] [Finite R] (F : ModSheaf (T.obj (Spec A)) R),
      Presented F → constructibleMod F → ∀ c : continuousChange.{u}, Embeddable F c) :
    Specs.GeoVolumeTwo.EtaEmbed.embedding.{u} := by
  intro T hT A R _ _ F hF c
  obtain ⟨A₀, f, G, hA, _, hG, hc, ⟨e⟩⟩ := EtaPresent.constructibleModel T hT A F hF
  exact transport (T.map (Spec.map f)) e c (H T hT A₀ hA R G hG hc c)


lemma factorStages [CompactSpace X] [QuasiSeparatedSpace X]
    {F G : ModSheaf X R} (hf : Presented F) (c : continuousChange.{u})
    {J : Type u} [SmallCategory J] [IsFiltered J] (D : J ⥤ ModSheaf X R)
    (t : Cocone D) (ht : IsColimit t) (e : t.pt ≅ G)
    (hD : ∀ j, ∃ B : FiniteImage X R, Nonempty (D.obj j ≅ B.sheaf c))
    (m : F ⟶ G) :
    ∃ (B : FiniteImage X R) (a : F ⟶ B.sheaf c) (b : B.sheaf c ⟶ G), a ≫ b = m := by
  have : IsFinitelyPresentable.{u} F := EtaPresent.compact X R F hf
  obtain ⟨j, a, ha⟩ := IsFinitelyPresentable.exists_hom_of_isColimit ht (m ≫ e.inv)
  obtain ⟨B, ⟨i⟩⟩ := hD j
  exact ⟨B, a ≫ i.hom, i.inv ≫ t.ι.app j ≫ e.hom, by rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, ha]; simp⟩

private lemma finiteFan {C : Type (u+1)} [Category* C] [HasFiniteLimits C]
    {n : ℕ} (D : Fin n → C) : ∃ P : Fan D, Nonempty (IsLimit P) :=
  ⟨limit.cone _, ⟨limit.isLimit _⟩⟩

lemma assemble {F : ModSheaf X R} (c : continuousChange.{u})
    (K : X → Type u) [∀ x, Field (K x)] [∀ x, IsSepClosed (K x)]
    (t : ∀ x, Point X (K x)) (cov : (⋃ x, Set.range (t x)) = Set.univ)
    {n : ℕ} (G : Fin n → ModSheaf X R) (m : ∀ i, F ⟶ G i)
    (h : ∀ i, ∃ (B : FiniteImage X R) (a : F ⟶ B.sheaf c)
      (b : B.sheaf c ⟶ G i), a ≫ b = m i)
    (hm : ∀ x : X, ∃ i, Mono ((stalkMod (t x) R).map (m i))) :
    Embeddable F c := by
  choose B a b w using h
  obtain ⟨P, ⟨hP⟩⟩ := finiteFan (fun i => (B i).sheaf c)
  let l := hP.lift (Fan.mk F a)
  refine ⟨n, B, P, l, ⟨hP⟩, ?_⟩
  have lex : ∀ x : X, PreservesFiniteLimits (stalkMod (t x) R) :=
    fun x => (EtaStalk.fiberMod.{u,u} X R _ (t x)).2.1
  have mon : ∀ x : X, Mono ((stalkMod (t x) R).map l) := by
    intro x
    obtain ⟨i, hi⟩ := hm x
    let T := stalkMod (t x) R
    have fac : l ≫ P.proj i = a i := hP.fac (Fan.mk F a) ⟨i⟩
    exact mono_of_mono_fac (show T.map l ≫ T.map (P.proj i ≫ b i) = T.map (m i) by
      rw [← T.map_comp, ← Category.assoc, fac, w])
  have det : JointlyReflectIsomorphisms (fun x => stalkMod (t x) R) := by
    constructor
    intro A B f h
    exact (EtaStalk.isoModFamily X R K t cov f).mpr h
  exact det.mono l

/-- A single lift to a stalk where the transpose is injective suffices. -/
lemma adjointMonoAt (f : X ⟶ S) (c : continuousChange.{u})
    {F : ModSheaf S R} {G : ModSheaf X R} (a : (pull R f).obj F ⟶ G)
    {K : Type u} [Field K] [IsSepClosed K] (t : Point X K)
    (ha : Mono ((stalkMod t R).map a)) :
    Mono ((stalkMod (t ≫ f) R).map
      ((EtaImages.adjoints (ModuleCat.{u} R) c f).homEquiv F G a)) := by
  let d := EtaImages.adjoints (ModuleCat.{u} R) c f
  let m := d.homEquiv F G a
  let T := stalkMod t R
  let e := EtaImages.inverseFiber (ModuleCat.{u} R) f t
  have w : (pull R f).map m ≫ d.counit.app G = a := by
    exact (d.homEquiv F G).symm_apply_apply a
  have h : Mono (T.map ((pull R f).map m)) :=
    mono_of_mono_fac (show T.map ((pull R f).map m) ≫ T.map (d.counit.app G) = T.map a by
      rw [← T.map_comp, w])
  have hm : Mono ((pull R f ⋙ T).map m) := h
  exact mono_of_mono_fac (e.inv.naturality m)

lemma extendGeneric {Y : Scheme.{u}} (g : Y ⟶ X) (c : continuousChange.{u})
    (F : ModSheaf X R) (M : ModuleCat.{u} R)
    (split : (pull R g).obj F ≅ (constantMod Y R).obj M)
    (h : IsIso (((EtaImages.adjoints (ModuleCat.{u} R) c g).unit.app
      ((constantMod X R).obj M)) ≫
      (direct (ModuleCat.{u} R) c g).map ((pullConstant g R).app M).hom)) :
    ∃ a : F ⟶ (constantMod X R).obj M,
      (pull R g).map a ≫ ((pullConstant g R).app M).hom = split.hom := by
  let d := EtaImages.adjoints (ModuleCat.{u} R) c g
  let i := ((pullConstant g R).app M).hom
  have hi : IsIso (d.homEquiv _ _ i) := h
  refine ⟨d.homEquiv _ _ split.hom ≫ inv (d.homEquiv _ _ i), ?_⟩
  apply (d.homEquiv _ _).injective
  rw [d.homEquiv_naturality_left]
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

open EtaPresLocalSystems in
lemma splitAtPoint {F : ModSheaf X R} (hf : finiteLocallyConstantMod F) (x : X) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra (X.residueField x) L),
      Module.Finite (X.residueField x) L ∧ Algebra.IsSeparable (X.residueField x) L ∧
      ∃ M : ModuleCat.{u} R, Finite M ∧
        Nonempty ((pull R (Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) L)) ≫
          X.fromSpecResidueField x)).obj F ≅ (constantMod (Spec (.of L)) R).obj M) := by
  obtain ⟨U,y,rfl,M,hM,⟨i⟩⟩ := hf x
  let L := U.left.residueField y
  let : Algebra (X.residueField (U.hom y)) L := (U.hom.residueFieldMap y).hom.toAlgebra
  have hs : Algebra.IsSeparable (X.residueField (U.hom y)) L := by
    change @Algebra.IsSeparable _ _ _ _ (U.hom.residueFieldMap y).hom.toAlgebra
    infer_instance
  have ht : Algebra.EssFiniteType (X.residueField (U.hom y)) L := by
    rw [← RingHom.essFiniteType_algebraMap]
    exact (LocallyOfFiniteType.stalkMap U.hom y).residueFieldMap
  refine ⟨L, inferInstance, inferInstance, Algebra.finite_of_essFiniteType_of_isAlgebraic,
    hs, M, hM, ?_⟩
  let p := U.left.fromSpecResidueField y
  let q := Spec.map (U.hom.residueFieldMap y) ≫ X.fromSpecResidueField (U.hom y)
  let d : Adjoints (ModuleCat.{u} R) EtaImages.continuity.1 :=
    EtaImages.adjoints _ EtaImages.continuity.1
  let e := inverseComp (c := EtaImages.continuity.1) d p U.hom q
    (U.hom.SpecMap_residueFieldMap_fromSpecResidueField y)
  let j := EtaImages.sliceIso (ModuleCat.{u} R) EtaImages.continuity.2 U.hom
  exact ⟨e.app F ≪≫ (pull R p).mapIso
    (j.app F ≪≫ forward (F := F) (G := (constantMod X R).obj M) (U := U) i ≪≫
      (j.app _).symm) ≪≫ (e.app _).symm ≪≫ (pullConstant q R).app M⟩

open EtaPresLocalSystems

lemma constantFaithful (x : X) : (constantMod X R).Faithful where
  map_injective {A B} f g e := by
    ext a
    apply inc_inj B (unitObj X) x
    rw [← inc_map f, ← inc_map g, e]

lemma constantMono {A B : ModuleCat.{u} R} (f : A ⟶ B) [Mono f] :
    Mono ((constantMod X R).map f) := by
  change Mono ((presheafToSheaf X.smallEtaleTopology (ModuleCat.{u} R)).map
    ((Functor.const X.Etaleᵒᵖ).map f))
  infer_instance

lemma monoViaIso {C D : Type*} [Category* C] [Category* D] {P Q : C ⥤ D}
    (i : P ≅ Q) {A B : C} (f : A ⟶ B) (h : Mono (P.map f)) : Mono (Q.map f) :=
  mono_of_mono_fac (i.inv.naturality f)

lemma pullMono (p : S ⟶ X) {F G : ModSheaf X R} (m : F ⟶ G) (h : Mono m) :
    Mono ((pull R p).map m) := by
  have : PreservesFiniteLimits (pull R p) := ((EtaImages.modules R).1.2.1 p).1
  infer_instance

lemma compMono {Y : Scheme.{u}} (p : Y ⟶ S) (q : S ⟶ X)
    (r : Y ⟶ X) (w : r = p ≫ q) {F G : ModSheaf X R} (m : F ⟶ G) :
    Mono ((pull R r).map m) ↔ Mono ((pull R p).map ((pull R q).map m)) := by
  let i := inverseComp (c := EtaImages.continuity.1)
    (EtaImages.adjoints (ModuleCat.{u} R) EtaImages.continuity.1) p q r w
  exact ⟨monoViaIso i m, monoViaIso i.symm m⟩

private lemma mappedSquare {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D)
    {U V W Z : C} {a : U ⟶ V} {b : W ⟶ Z} {i : U ⟶ W} {j : V ⟶ Z}
    [IsIso i] [IsIso j] (eq : a ≫ j = i ≫ b) (h : Mono (P.map a)) : Mono (P.map b) := by
  have e : b = inv i ≫ a ≫ j := by rw [eq,IsIso.inv_hom_id_assoc]
  rw [e,Functor.map_comp,Functor.map_comp]
  infer_instance

lemma localMonoOfDense (p : S ⟶ X) (hp : DenseRange p)
    {F G : ModSheaf X R} (f : F ⟶ G)
    (hF : finiteLocallyConstantMod F) (hG : finiteLocallyConstantMod G)
    (h : Mono ((pull R p).map f)) (x : X) :
    ∃ (V : X.Etale) (z : V.left), V.hom z = x ∧ Mono ((pull R V.hom).map f) := by
  obtain ⟨U,y,hy,A,hA,⟨i⟩⟩ := hF x
  obtain ⟨W,w,hw,B,_,⟨j⟩⟩ := hG x
  obtain ⟨T,t,ht,⟨u⟩,⟨v⟩⟩ := common hy hw
  obtain ⟨V,b,z,hz,g,eq⟩ := local_square t f (refineIso u i) (refineIso v j)
  refine ⟨V,z,?_,?_⟩
  · rw [← MorphismProperty.Over.w b, Scheme.Hom.comp_apply]
    exact (congrArg T.hom.base hz).trans ht
  let r := pullback.fst p V.hom
  let q := pullback.snd p V.hom
  obtain ⟨a,ha,l,hl⟩ := (show Dense (Set.range p) from hp).inter_open_nonempty _ V.hom.isOpenMap.isOpen_range
    ⟨_,z,rfl⟩
  obtain ⟨k,_,_⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := p) (g := V.hom) l (Classical.choose ha) (hl.trans (Classical.choose_spec ha).symm)
  let e := EtaImages.sliceIso (ModuleCat.{u} R) EtaImages.continuity.2 V.hom
  have hq : Mono ((pull R q).map ((pull R V.hom).map f)) :=
    (compMono q V.hom _ pullback.condition f).mp
      ((compMono r p _ rfl f).mpr (pullMono r _ h))
  have hr : Mono ((pull R q).map ((res R V).map f)) :=
    monoViaIso (Functor.isoWhiskerRight e (pull R q)) f hq
  have hm : Mono ((pull R q).map ((res R V).map ((constantMod X R).map g))) := by
    exact mappedSquare (pull R q) eq hr
  have hcomp : Mono ((pull R (q ≫ V.hom)).map ((constantMod X R).map g)) :=
    (compMono q V.hom _ rfl _).mpr
      (monoViaIso (Functor.isoWhiskerRight e.symm (pull R q)) _ hm)
  have : (constantMod (pullback p V.hom) R).Faithful := constantFaithful k
  have hg : Mono g := (constantMod (pullback p V.hom) R).mono_of_mono_map
    (monoViaIso (pullConstant (q ≫ V.hom) R) g hcomp)
  have : Mono ((res R V).map ((constantMod X R).map g)) :=
    monoViaIso e _ (pullMono _ _ (constantMono g))
  exact monoViaIso e.symm f (mono_of_mono_fac eq)

/-- Injectivity on a dense pullback detects injectivity between finite local systems. -/
lemma monoOfDense (p : S ⟶ X) (hp : DenseRange p)
    {F G : ModSheaf X R} (f : F ⟶ G)
    (hF : finiteLocallyConstantMod F) (hG : finiteLocallyConstantMod G)
    (h : Mono ((pull R p).map f)) : Mono f := by
  choose V z hz hm using localMonoOfDense p hp f hF hG h
  let K := fun x : X => AlgebraicClosure ((V x).left.residueField (z x))
  let s : ∀ x : X, Point (V x).left (K x) := fun x =>
    Spec.map (CommRingCat.ofHom (algebraMap ((V x).left.residueField (z x)) (K x))) ≫
      (V x).left.fromSpecResidueField (z x)
  let t : ∀ x : X, Point X (K x) := fun x => s x ≫ (V x).hom
  have cov : (⋃ x, Set.range (t x)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    refine Set.mem_iUnion.mpr ⟨x,default,?_⟩
    change (V x).hom ((V x).left.fromSpecResidueField (z x) _) = x
    rw [Scheme.fromSpecResidueField_apply,hz]
  have det : JointlyReflectIsomorphisms (fun x => stalkMod (t x) R) := by
    constructor
    intro A B a ha
    exact (EtaStalk.isoModFamily X R K t cov a).mpr ha
  have lex : ∀ x, PreservesFiniteLimits (stalkMod (t x) R) :=
    fun x => (EtaStalk.fiberMod.{u,u} X R _ (t x)).2.1
  have mon : ∀ x, Mono ((stalkMod (t x) R).map f) := by
    intro x
    have : PreservesFiniteLimits (stalkMod (s x) R) :=
      (EtaStalk.fiberMod.{u,u} _ R _ (s x)).2.1
    apply monoViaIso (EtaImages.inverseFiber (ModuleCat.{u} R) (V x).hom (s x)) f
    change Mono ((stalkMod (s x) R).map ((pull R (V x).hom).map f))
    infer_instance
  exact det.mono f

lemma pullLocalSystem (p : S ⟶ X) {F : ModSheaf X R} (hf : finiteLocallyConstantMod F) :
    finiteLocallyConstantMod ((pull R p).obj F) := by
  intro s
  obtain ⟨U,y,hy,M,hM,⟨i⟩⟩ := hf (p s)
  obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.hom) (g := p) y s hy
  let V := (change p).obj U
  refine ⟨V,z,hz,M,hM,⟨backward (U := V) (F := (pull R p).obj F) (G := (constantMod S R).obj M) ?_⟩⟩
  let q := pullback.fst U.hom p
  let d : Adjoints (ModuleCat.{u} R) EtaImages.continuity.1 :=
    EtaImages.adjoints _ EtaImages.continuity.1
  let e := inverseComp (c := EtaImages.continuity.1) d q U.hom _ rfl
  let k := inverseComp (c := EtaImages.continuity.1) d V.hom p (q ≫ U.hom) pullback.condition
  let j := EtaImages.sliceIso (ModuleCat.{u} R) EtaImages.continuity.2 U.hom
  let l := EtaImages.sliceIso (ModuleCat.{u} R) EtaImages.continuity.2 V.hom
  exact (l.app _).symm ≪≫ (k.app F).symm ≪≫ e.app F ≪≫
    (pull R q).mapIso (j.app F ≪≫
      forward (F := F) (G := (constantMod X R).obj M) (U := U) i ≪≫ (j.app _).symm) ≪≫
    (e.app _).symm ≪≫ k.app _ ≪≫ (pull R V.hom).mapIso ((pullConstant p R).app M) ≪≫
    l.app _

lemma extendOnStratum {Y : Scheme.{u}} (j : S ⟶ X) (p : Y ⟶ S) (hp : DenseRange p)
    (c : continuousChange.{u}) (F : ModSheaf X R) (M : ModuleCat.{u} R) [Finite M]
    (hf : finiteLocallyConstantMod ((pull R j).obj F))
    (split : (pull R (p ≫ j)).obj F ≅ (constantMod Y R).obj M)
    (h : IsIso (((EtaImages.adjoints (ModuleCat.{u} R) c (p ≫ j)).unit.app
      ((constantMod X R).obj M)) ≫
      (direct (ModuleCat.{u} R) c (p ≫ j)).map ((pullConstant (p ≫ j) R).app M).hom)) :
    ∃ a : F ⟶ (constantMod X R).obj M, Mono ((pull R j).map a) := by
  obtain ⟨a,ha⟩ := extendGeneric _ c F M split h
  refine ⟨a, monoOfDense p hp _ hf ?_ ((compMono p j _ rfl a).mp (mono_of_mono_fac ha))⟩
  apply pullLocalSystem
  intro x
  exact ⟨unitObj X,x,rfl,M,inferInstance,⟨Iso.refl _⟩⟩

/-- The maps from the strata may be integral. Only the approximating
objects in the filtered colimits must be finite and finitely presented. -/
lemma embeddingFromStrata [CompactSpace X] [QuasiSeparatedSpace X]
    {F : ModSheaf X R} (hf : Presented F) (c : continuousChange.{u})
    {n : ℕ} (Y U : Fin n → Scheme.{u}) (f : ∀ i, Y i ⟶ X)
    (j : ∀ i, U i ⟶ Y i) (M : Fin n → ModuleCat.{u} R)
    (a : ∀ i, (pull R (f i)).obj F ⟶ (constantMod (Y i) R).obj (M i))
    (ha : ∀ i, Mono ((pull R (j i)).map (a i)))
    (cover : ∀ x : X, ∃ i, x ∈ Set.range (j i ≫ f i))
    (approx : ∀ i, ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
      (D : J ⥤ ModSheaf X R) (t : Cocone D), Nonempty (IsColimit t) ∧
      Nonempty (t.pt ≅ (direct (ModuleCat.{u} R) c (f i)).obj
        ((constantMod (Y i) R).obj (M i))) ∧
      ∀ k, ∃ B : FiniteImage X R, Nonempty (D.obj k ≅ B.sheaf c)) :
    Embeddable F c := by
  choose i y hy using cover
  let K := fun x => AlgebraicClosure ((U (i x)).residueField (y x))
  let s : ∀ x, Point (U (i x)) (K x) := fun x => ETA03.geom _ (y x)
  let t : ∀ x, Point X (K x) := fun x => (s x ≫ j (i x)) ≫ f (i x)
  have cov : (⋃ x, Set.range (t x)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    refine Set.mem_iUnion.mpr ⟨x,default,?_⟩
    change (j (i x) ≫ f (i x)) ((U (i x)).fromSpecResidueField (y x) _) = x
    rw [Scheme.fromSpecResidueField_apply]
    exact hy x
  let G := fun k => (direct (ModuleCat.{u} R) c (f k)).obj ((constantMod (Y k) R).obj (M k))
  let m : ∀ k, F ⟶ G k := fun k =>
    (EtaImages.adjoints (ModuleCat.{u} R) c (f k)).homEquiv _ _ (a k)
  refine assemble c K t cov G m ?_ ?_
  · intro k
    obtain ⟨J,_,_,D,v,⟨hv⟩,⟨e⟩,hD⟩ := approx k
    exact factorStages hf c D v hv e hD (m k)
  · intro x
    have : PreservesFiniteLimits (stalkMod (s x) R) :=
      (EtaStalk.fiberMod.{u,u} _ R _ (s x)).2.1
    refine ⟨i x, adjointMonoAt _ c (a (i x)) (s x ≫ j (i x)) ?_⟩
    apply monoViaIso (EtaImages.inverseFiber (ModuleCat.{u} R) (j (i x)) (s x)) _
    change Mono ((stalkMod (s x) R).map ((pull R (j (i x))).map (a (i x))))
    infer_instance

open Opposite EtaPresGenerators in
def colimitFromSections [CompactSpace X] [QuasiSeparatedSpace X]
    {J : Type u} [SmallCategory J] [IsFiltered J] {D : J ⥤ ModSheaf X R}
    (t : Cocone D)
    (h : ∀ U : X.AffineEtale, IsColimit
      (((sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).obj
        (op (affineObj U))).mapCocone t)) : IsColimit t := by
  let P := fun U : X.AffineEtale =>
    (sheafSections X.smallEtaleTopology (ModuleCat.{u} R)).obj (op (affineObj U))
  have det : JointlyReflectIsomorphisms P := by
    constructor
    intro F G f hf
    let E := Scheme.AffineEtale.sheafEquiv X (ModuleCat.{u} R)
    suffices IsIso (E.inverse.map f) from isIso_of_reflects_iso f E.inverse
    let Q := sheafToPresheaf (Scheme.AffineEtale.topology X) (ModuleCat.{u} R)
    have : ∀ U, IsIso ((Q.map (E.inverse.map f)).app U) := fun U => hf U.unop
    have : IsIso (Q.map (E.inverse.map f)) := NatIso.isIso_of_isIso_app _
    exact isIso_of_reflects_iso (E.inverse.map f) Q
  have pres : ∀ U, PreservesColimit D (P U) := by
    intro U
    have : PreservesFilteredColimitsOfSize.{u,u} (P U) :=
      EtaPresSections.sections X R _ (good U)
    infer_instance
  exact det.jointlyReflectsColimit h

open Opposite EtaPresLocalSystems TopologicalSpace

lemma constantsOnIrreducible (U : X.Etale) [IrreducibleSpace U.left] (M : ModuleCat.{u} R) :
    Function.Bijective ((inc X M).app (op U)) := by
  let x := genericPoint U.left
  refine ⟨inc_inj M U x, ?_⟩
  intro s
  have aux (u : U.left) : ∃ (V : X.Etale) (p : V ⟶ U) (v : V.left), p.left v = u ∧
      ∃ m : M, (inc X M).app (op V) m = (con X M).obj.map p.op s := by
    obtain ⟨V,p,v,hv,m,hm⟩ := hit _
      (Presheaf.imageSieve_mem X.smallEtaleTopology (inc X M) (U := op U) s) u
    exact ⟨V,p,v,hv,m,hm⟩
  choose V p v hv m hm using aux
  have eq (u : U.left) : m u = m x := by
    have : AlgebraicGeometry.Etale (p u).left := by infer_instance
    obtain ⟨z,hz⟩ : x ∈ Set.range (p u).left :=
      (genericPoint_specializes u).mem_open (p u).left.isOpenMap.isOpen_range ⟨_,hv u⟩
    obtain ⟨w,_,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := (p u).left)
      (g := (p x).left) z (v x) (hz.trans (hv x).symm)
    let W : X.Etale := MorphismProperty.Over.mk ⊤
      (pullback.fst (p u).left (p x).left ≫ (V u).hom) (by infer_instance)
    let a : W ⟶ V u := MorphismProperty.Over.homMk (pullback.fst _ _) rfl
    let b : W ⟶ V x := MorphismProperty.Over.homMk (pullback.snd _ _) (by
      change pullback.snd _ _ ≫ (V x).hom = pullback.fst _ _ ≫ (V u).hom
      rw [← MorphismProperty.Over.w (p x), ← MorphismProperty.Over.w (p u),
        ← Category.assoc, ← Category.assoc, pullback.condition])
    have e : a ≫ p u = b ≫ p x := by
      apply (Scheme.Etale.forget X ⋙ Over.forget X).map_injective
      exact pullback.condition
    apply inc_inj M W w
    rw [← inc_res a, ← inc_res b, hm, hm, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
      ← op_comp, ← op_comp, e]
  refine ⟨m x, ?_⟩
  apply (con X M).property.isSeparated _ _ (show Sieve.ofArrows V p ∈ X.smallEtaleTopology U by
    rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
    exact Set.eq_univ_of_forall fun u => Set.mem_iUnion.mpr ⟨u,v u,hv u⟩)
  intro W g hg
  obtain ⟨u,b,rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg
  rw [op_comp,Functor.map_comp,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,
    inc_res, ← eq u, hm]

abbrev constantComparison (p : S ⟶ X) (c : continuousChange.{u}) (M : ModuleCat.{u} R) :=
  (EtaImages.adjoints (ModuleCat.{u} R) c p).homEquiv _ _ ((pullConstant p R).app M).hom

lemma constUnit (U : X.Etale) (h : IsTerminal U) (M : ModuleCat.{u} R) :
    (constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) h).unit.app M =
      (inc X M).app (op U) := by
  change 𝟙 M ≫ (inc X M).app (op U) = _
  exact Category.id_comp _

lemma comparisonAtUnit (p : S ⟶ X) (c : continuousChange.{u}) (M : ModuleCat.{u} R) :
    (inc X M).app (op (unitObj X)) ≫ (constantComparison p c M).hom.app (op (unitObj X)) =
      (inc S M).app (op ((change p).obj (unitObj X))) := by
  let h := terminalChange p
  have e := Adjunction.homEquiv_leftAdjointUniq_hom_app
    ((constantSheafAdj _ _ (term X)).comp (EtaImages.adjoints (ModuleCat.{u} R) c p))
    (constantSheafAdj _ _ h) M
  rw [Adjunction.comp_homEquiv] at e
  change ((constantSheafAdj X.smallEtaleTopology (ModuleCat.{u} R) (term X)).homEquiv _ _
    (constantComparison p c M)) = (constantSheafAdj _ _ h).unit.app M at e
  rw [Adjunction.homEquiv_unit,constUnit,constUnit] at e
  exact e

lemma comparisonInc (p : S ⟶ X) (c : continuousChange.{u}) (M : ModuleCat.{u} R)
    (U : X.Etale) (m : M) :
    (constantComparison p c M).hom.app (op U) ((inc X M).app (op U) m) =
      (inc S M).app (op ((change p).obj U)) m := by
  let a := (term X).from U
  rw [← inc_res a, (constantComparison p c M).hom.naturality_apply,
    show (constantComparison p c M).hom.app (op (unitObj X)) ((inc X M).app (op (unitObj X)) m) = _ from ConcreteCategory.congr_hom (comparisonAtUnit p c M) m]
  exact inc_res ((change p).map a) M m

lemma comparisonBijective (p : S ⟶ X) (c : continuousChange.{u}) (M : ModuleCat.{u} R)
    (U : X.Etale) [IrreducibleSpace U.left] [IrreducibleSpace ((change p).obj U).left] :
    Function.Bijective ((constantComparison p c M).hom.app (op U)) := by
  have e : ((constantComparison p c M).hom.app (op U)) ∘
      (⇑((inc X M).app (op U))) = ⇑((inc S M).app (op ((change p).obj U))) :=
    funext (comparisonInc p c M U)
  exact (Function.Bijective.of_comp_iff _ (constantsOnIrreducible U M)).mp
    (e.symm ▸ constantsOnIrreducible ((change p).obj U) M)

lemma comparisonIsoOfCover (p : S ⟶ X) (c : continuousChange.{u}) (M : ModuleCat.{u} R)
    (h : ∀ (U : X.Etale) (x : U.left), ∃ (V : X.Etale) (a : V ⟶ U) (y : V.left),
      a.left y = x ∧ IrreducibleSpace V.left ∧ IrreducibleSpace ((change p).obj V).left) :
    IsIso (constantComparison p c M) := by
  let f := constantComparison p c M
  have := (ModuleCat.adj R).isRightAdjoint
  let Q := forget (ModuleCat.{u} R)
  have : X.smallEtaleTopology.HasSheafCompose (forget (ModuleCat.{u} R)) := by
    constructor
    intro P hP
    rw [Presheaf.isSheaf_iff_multifork] at hP ⊢
    intro V D
    obtain ⟨l⟩ := hP V D
    exact ⟨IsLimit.postcomposeHomEquiv (D.multicospanComp Q P) _
      (IsLimit.ofIsoLimit (isLimitOfPreserves Q l) (D.mapMultifork Q P))⟩
  apply (Sheaf.isLocallyBijective_iff_isIso f).mp
  constructor
  · rw [Sheaf.isLocallyInjective_iff_injective]
    rintro ⟨U⟩ s t e
    choose V a y hy hi hj using h U
    apply (con X M).property.isSeparated _ _
      (show Sieve.ofArrows V a ∈ X.smallEtaleTopology U by
        rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
        exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,y x,hy x⟩)
    intro W g hg
    obtain ⟨x,b,rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg
    rw [op_comp,Functor.map_comp,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply]
    apply congrArg
    apply (comparisonBijective p c M (V x)).1
    exact (f.hom.naturality_apply (a x).op s).trans
      ((congrArg _ e).trans (f.hom.naturality_apply (a x).op t).symm)
  · constructor
    intro U s
    apply cover_of_hit
    intro x
    obtain ⟨V,a,y,hy,hV,hV'⟩ := h U x
    exact ⟨V,a,y,hy,(comparisonBijective p c M V).2 _⟩


lemma irreducibleChange (p : S ⟶ X) [IsPreimmersion p] (hp : DenseRange p)
    (U : X.Etale) [IrreducibleSpace U.left] : IrreducibleSpace ((change p).obj U).left := by
  let q := pullback.fst U.hom p
  have meet (s : Set U.left) (hs : IsOpen s) (hne : s.Nonempty) :
      (q ⁻¹' s).Nonempty := by
    obtain ⟨_,⟨y,hy,e⟩,z,hz⟩ := (show Dense (Set.range p) from hp).inter_open_nonempty _
      (U.hom.isOpenMap s hs) (hne.image _)
    obtain ⟨w,hw,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.hom) (g := p)
      y z (e.trans hz.symm)
    exact ⟨w,show pullback.fst U.hom p w ∈ s by rw [hw]; exact hy⟩
  change IrreducibleSpace ↥(pullback U.hom p)
  obtain ⟨w,_⟩ := meet _ isOpen_univ Set.univ_nonempty
  have : PreirreducibleSpace ↥(pullback U.hom p) := by
    apply PreirreducibleSpace.of_forall_nonempty_inter
    intro A B hA hB ha hb
    obtain ⟨a,oa,rfl⟩ := q.isEmbedding.isInducing.isOpen_iff.mp hA
    obtain ⟨b,ob,rfl⟩ := q.isEmbedding.isInducing.isOpen_iff.mp hB
    exact meet _ (oa.inter ob) (nonempty_preirreducible_inter oa ob
      ⟨_,ha.choose_spec⟩ ⟨_,hb.choose_spec⟩)
  exact ⟨⟨w⟩⟩

lemma comparisonIsoOfIrreducibleBasis (p : S ⟶ X) [IsPreimmersion p] (hp : DenseRange p)
    (c : continuousChange.{u}) (M : ModuleCat.{u} R)
    (h : ∀ (U : X.Etale) (x : U.left), ∃ (V : X.Etale) (a : V ⟶ U) (y : V.left),
      a.left y = x ∧ IrreducibleSpace V.left) :
    IsIso (constantComparison p c M) := by
  apply comparisonIsoOfCover
  intro U x
  obtain ⟨V,a,y,e,i⟩ := h U x
  exact ⟨V,a,y,e,i,irreducibleChange p hp V⟩

open scoped AlgebraicGeometry
open Specs.SchemeFoundations.NormalSchemes

lemma irreducibleEtaleBasis [IsIntegral X] (hn : isNormal X)
    (U : X.Etale) (x : U.left) :
    ∃ (V : X.Etale) (a : V ⟶ U) (y : V.left), a.left y = x ∧ IrreducibleSpace V.left := by
  obtain ⟨A,hA,hx,_⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := U.hom x) (U := ⊤) (by simp)
  obtain ⟨B,hB,hb,le⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := U.hom ⁻¹ᵁ A) hx
  have : Nonempty A := ⟨_,hx⟩
  have : IsIntegrallyClosed Γ(X,A) := by
    apply IsIntegrallyClosed.of_localization_maximal
    intro P _ hp
    let q : PrimeSpectrum Γ(X,A) := ⟨P, hp.isPrime⟩
    have hv : hA.fromSpec q ∈ A := by
      change hA.fromSpec q ∈ (A : Set X)
      rw [← hA.range_fromSpec]
      exact Set.mem_range_self q
    let := X.presheaf.algebra_section_stalk (⟨_,hv⟩ : A)
    have : IsLocalization.AtPrime (X.presheaf.stalk (hA.fromSpec q)) P :=
      hA.isLocalization_stalk' q hv
    have : IsIntegrallyClosed (X.presheaf.stalk (hA.fromSpec q)) := (hn _).2
    exact IsIntegrallyClosed.of_equiv
      (IsLocalization.algEquiv P.primeCompl (X.presheaf.stalk (hA.fromSpec q))
        (Localization.AtPrime P)).toRingEquiv
  let : Algebra Γ(X,A) Γ(U.left,B) := (U.hom.appLE A B le).hom.toAlgebra
  have : Algebra.Etale Γ(X,A) Γ(U.left,B) := by
    rw [← RingHom.etale_algebraMap]
    exact U.hom.etale_appLE hA hB le
  obtain ⟨z,hz⟩ : x ∈ Set.range hB.fromSpec := by rw [hB.range_fromSpec]; exact hb
  let C : (Spec Γ(U.left,B)).Opens :=
    ⟨irreducibleComponent z, ((EtaSmoothNormal.smoothNormal Γ(X,A) Γ(U.left,B)).2.2.1 _
      (irreducibleComponent_mem_irreducibleComponents z)).isOpen⟩
  let f := C.ι ≫ hB.fromSpec
  let V : X.Etale := MorphismProperty.Over.mk ⊤ (f ≫ U.hom) (by infer_instance)
  exact ⟨V,MorphismProperty.Over.homMk f rfl,⟨z,mem_irreducibleComponent⟩,hz,
    Subtype.irreducibleSpace (isIrreducible_irreducibleComponent (x := z))⟩

open TopologicalSpace

/-- The generic inclusion pushes a constant module to the same constant
module on the normal integral scheme, without a Noetherian assumption. -/
lemma genericComparison [IsIntegral X] (hn : isNormal X)
    (c : continuousChange.{u}) (M : ModuleCat.{u} R) :
    IsIso (constantComparison (X.fromSpecStalk (genericPoint X)) c M) := by
  apply comparisonIsoOfIrreducibleBasis _ _ c M (irreducibleEtaleBasis hn)
  apply (dense_iff_closure_eq.mpr (genericPoint_spec X)).mono
  exact Set.singleton_subset_iff.mpr
    ⟨IsLocalRing.closedPoint X.functionField, X.fromSpecStalk_closedPoint⟩

lemma extendOnNormal [IsIntegral X] (hn : isNormal X)
    (j : S ⟶ X) (p : Spec X.functionField ⟶ S) (hp : DenseRange p)
    (w : p ≫ j = X.fromSpecStalk (genericPoint X))
    (F : ModSheaf X R) (M : ModuleCat.{u} R) [Finite M]
    (hf : finiteLocallyConstantMod ((pull R j).obj F))
    (split : (pull R (X.fromSpecStalk (genericPoint X))).obj F ≅
      (constantMod (Spec X.functionField) R).obj M) :
    ∃ a : F ⟶ (constantMod X R).obj M, Mono ((pull R j).map a) := by
  apply extendOnStratum j p hp EtaImages.continuity.1 F M hf
  · rw [w]; exact split
  · change IsIso (constantComparison (p ≫ j) EtaImages.continuity.1 M)
    rw [w]
    exact genericComparison hn _ M


open TopologicalSpace Specs.SchemeFoundations.NormalSchemes
open private qf noeth from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaPresStrata

/-- A normal integral source with a nonempty open on which the sheaf splits. -/
structure NormalChart (F : ModSheaf X R) where
  Y : Scheme.{u}
  integral : IsIntegral Y
  normal : isNormal Y
  f : Y ⟶ X
  intHom : IsIntegralHom f
  U : Y.Opens
  ne : Nonempty U
  M : ModuleCat.{u} R
  small : Finite M
  split : (pull R (U.ι ≫ f)).obj F ≅ (constantMod U R).obj M

variable {F : ModSheaf X R}

def NormalChart.image (P : NormalChart F) : Set X := Set.range (P.U.ι ≫ P.f)

def Covered (F : ModSheaf X R) (D : Set X) : Prop :=
  ∃ s : Finset (NormalChart F), ∀ x ∈ D, ∃ P ∈ s, x ∈ P.image

lemma coveredUnion {D : Set X} {ι : Type*} [Finite ι] (E : ι → Set X)
    (hE : ∀ i, Covered F (E i)) (h : ∀ x ∈ D, ∃ i, x ∈ E i) : Covered F D := by
  classical
  let := Fintype.ofFinite ι
  choose s hs using hE
  refine ⟨Finset.univ.biUnion s, fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := h x hx
  obtain ⟨P,hP,hx⟩ := hs i x hi
  exact ⟨P,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hP⟩,hx⟩

lemma normalSource (D : Set X) (hc : IsClosed D) (hi : IsIrreducible D) :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ X), IsIntegral Y ∧ isNormal Y ∧
      IsIntegralHom g ∧ Set.range g = D := by
  let I := Scheme.IdealSheafData.vanishingIdeal (⟨D,hc⟩ : Closeds X)
  let Z := I.subscheme
  let i : Z ⟶ X := I.subschemeι
  obtain ⟨hr,_,he,_⟩ := SchemeFoundations.ReducedClosedSubschemes.reduced_closed_structure X ⟨D,hc⟩
  have : IsReduced Z := hr
  have eq : Set.range i = D := he
  have : IrreducibleSpace Z := by
    apply i.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr
    exact Subtype.irreducibleSpace (eq.symm ▸ hi)
  have : IsIntegral Z := isIntegral_of_irreducibleSpace_of_isReduced Z
  let p := extensionPoint Z (↥Z.functionField)
  obtain ⟨hY,hn,hg,hs,_⟩ := Normalization.extension Z (↥Z.functionField)
  refine ⟨p.normalization,p.fromNormalization ≫ i,hY,hn,?_,?_⟩
  · have : IsIntegralHom p.fromNormalization := hg
    infer_instance
  · change Set.range (i ∘ p.fromNormalization) = D
    rw [Set.range_comp,show Set.range p.fromNormalization = Set.univ from Set.range_eq_univ.mpr hs,
      Set.image_univ,eq]

def pullCompose {Y : Scheme.{u}} (g : Y ⟶ S) (f : S ⟶ X) (l : Y ⟶ X)
    (w : l = g ≫ f) (F : ModSheaf X R) :
    (pull R l).obj F ≅ (pull R g).obj ((pull R f).obj F) :=
  (inverseComp (c := EtaImages.continuity.1)
    (EtaImages.adjoints (ModuleCat.{u} R) EtaImages.continuity.1) g f l w).app F

def splitFurther {Y : Scheme.{u}} (g : Y ⟶ S) (f : S ⟶ X) (l : Y ⟶ X)
    (w : l = g ≫ f) {M : ModuleCat.{u} R}
    (e : (pull R f).obj F ≅ (constantMod S R).obj M) :
    (pull R l).obj F ≅ (constantMod Y R).obj M :=
  pullCompose g f l w F ≪≫ (pull R g).mapIso e ≪≫ (pullConstant g R).app M

lemma coverComponent {W : Scheme.{u}} (j : S ⟶ W) [IsOpenImmersion j]
    (p : W ⟶ X) [IsFinite p] {M : ModuleCat.{u} R} [Finite M]
    (e : (pull R (j ≫ p)).obj F ≅ (constantMod S R).obj M)
    (D : Set W) (hc : IsClosed D) (hi : IsIrreducible D) :
    Covered F (p '' (D ∩ Set.range j)) := by
  by_cases h : (D ∩ Set.range j).Nonempty
  · obtain ⟨Y,g,hY,hn,hg,he⟩ := normalSource D hc hi
    let U := g ⁻¹ᵁ j.opensRange
    let f := g ≫ p
    have lift : Set.range (U.ι ≫ g) ⊆ Set.range j := by
      rintro _ ⟨y,rfl⟩
      exact y.property
    let b := IsOpenImmersion.lift j (U.ι ≫ g) lift
    have w : U.ι ≫ f = b ≫ j ≫ p := by
      rw [← Category.assoc, ← Category.assoc, IsOpenImmersion.lift_fac]
    have ne : Nonempty U := by
      obtain ⟨z,hz,hz'⟩ := h
      obtain ⟨y,rfl⟩ := he.ge hz
      exact ⟨y,hz'⟩
    let P : NormalChart F := ⟨Y,hY,hn,f,by unfold f; infer_instance,U,ne,M,
      inferInstance,splitFurther b (j ≫ p) _ w e⟩
    refine ⟨{P},?_⟩
    rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
    obtain ⟨y,rfl⟩ := he.ge hz
    exact ⟨P,Finset.mem_singleton_self _,⟨⟨y,hz'⟩,rfl⟩⟩
  · exact ⟨∅,fun _ hx => (h ⟨hx.choose,hx.choose_spec.1⟩).elim⟩

lemma coverSplit [IsNoetherian X] (f : S ⟶ X) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] [LocallyQuasiFinite f] {M : ModuleCat.{u} R} [Finite M]
    (e : (pull R f).obj F ≅ (constantMod S R).obj M) : Covered F (Set.range f) := by
  obtain ⟨W,j,p,rfl,hj,_,hp⟩ := ZMT.finiteFactorization f
  have : IsNoetherian W := noeth p
  have : Finite (irreducibleComponents W) :=
    NoetherianSpace.finite_irreducibleComponents
  refine coveredUnion (fun D : irreducibleComponents W => p '' (D.val ∩ Set.range j))
    (fun D => coverComponent j p e D.val
      (isClosed_of_mem_irreducibleComponents _ D.property) D.property.1) ?_
  rintro _ ⟨s,rfl⟩
  exact ⟨⟨irreducibleComponent (j s),irreducibleComponent_mem_irreducibleComponents _⟩,
    j s,⟨mem_irreducibleComponent,Set.mem_range_self _⟩,rfl⟩

open EtaPresLocalSystems in
lemma splitAround (i : S ⟶ X) (h : finiteLocallyConstantMod ((pull R i).obj F))
    (x : S) :
    ∃ (V : Scheme.{u}) (p : V ⟶ S), IsAffine V ∧ AlgebraicGeometry.Etale p ∧
      x ∈ Set.range p ∧ ∃ M : ModuleCat.{u} R, Finite M ∧
      Nonempty ((pull R (p ≫ i)).obj F ≅ (constantMod V R).obj M) := by
  obtain ⟨U,y,hy,M,hM,⟨e⟩⟩ := h x
  obtain ⟨V,hV,hyV,_⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := ⊤) (by simp)
  have : IsAffine V := hV
  let p := V.ι ≫ U.hom
  refine ⟨V,p,inferInstance,by unfold p; infer_instance,⟨⟨y,hyV⟩,hy⟩,M,hM,⟨?_⟩⟩
  let l := EtaImages.sliceIso (ModuleCat.{u} R) EtaImages.continuity.2 U.hom
  let r := (l.app ((pull R i).obj F)) ≪≫
    forward (U := U) (F := (pull R i).obj F) (G := (constantMod S R).obj M) e ≪≫
    (l.app _).symm ≪≫ (pullConstant U.hom R).app M
  exact pullCompose p i _ rfl F ≪≫ splitFurther V.ι U.hom p rfl r

lemma coverStratum [IsNoetherian X] [X.IsSeparated] (i : S ⟶ X) [IsImmersion i]
    (h : finiteLocallyConstantMod ((pull R i).obj F)) : Covered F (Set.range i) := by
  have : NoetherianSpace S := i.isEmbedding.isInducing.noetherianSpace
  choose V p ha het hx M hM hsplit using splitAround i h
  obtain ⟨s,hs⟩ := (NoetherianSpace.isCompact (Set.univ : Set S)).elim_finite_subcover
    (fun x => Set.range (p x)) (fun x => (p x).isOpenMap.isOpen_range)
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hx x⟩)
  refine coveredUnion (fun a : s => Set.range (p a ≫ i)) ?_ ?_
  · intro a
    have := qf (p a)
    exact coverSplit (p a ≫ i) (hsplit a).some
  · rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy,z,rfl⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact ⟨⟨y,hy⟩,z,rfl⟩

lemma coverConstructible [IsNoetherian X] [X.IsSeparated] (h : constructibleMod F) :
    Covered F Set.univ := by
  obtain ⟨n,T,i,hi,_,w,hF⟩ := h
  exact coveredUnion (fun k => Set.range (i k)) (fun k => coverStratum (i k) (hF k))
    (fun x hx => Set.mem_iUnion.mp (w.ge hx))

section ConstantSystems
open FiniteSite EtaPresLocalSystems Opposite
variable (c : continuousChange.{u}) (M : ModuleCat.{u} R)

lemma fromConstExt {G : ModSheaf X R} (a b : (constantMod X R).obj M ⟶ G)
    (h : ∀ (U : X.Etale) (m : M), a.hom.app (op U) ((inc X M).app (op U) m) =
      b.hom.app (op U) ((inc X M).app (op U) m)) : a = b := by
  apply ((constantSheafAdj _ _ (term X)).homEquiv M G).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, constUnit]
  ext m
  exact h _ m

lemma compareIdentity (f : X ⟶ X) (w : f = 𝟙 X) (U : X.Etale) :
    (constantComparison f c M).hom.app (op U) =
      (con X M).obj.map (idProjection _ w U).op := by
  subst f
  let i := (EtaImages.directId (ModuleCat.{u} R) c X).inv.app (con X M)
  have hi (V : X.Etale) : i.hom.app (op V) =
      (con X M).obj.map (idProjection _ rfl V).op := by
    simp only [i, EtaImages.directId, Functor.sheafPushforwardContinuousId',
      Functor.sheafPushforwardContinuousId, Iso.trans_inv, Iso.refl_inv,
      NatTrans.id_app, NatTrans.comp_app]
    rfl
  have e : constantComparison (𝟙 X) c M = i := by
    apply fromConstExt
    intro V m
    rw [comparisonInc,hi]
    exact (inc_res (idProjection _ rfl V) M m).symm
  rw [e, hi]

lemma compareComposite {Y : Scheme.{u}} (p : Y ⟶ S) (q : S ⟶ X)
    (r : Y ⟶ X) (w : r = p ≫ q) :
    constantComparison r c M = constantComparison q c M ≫
      (direct (ModuleCat.{u} R) c q).map (constantComparison p c M) ≫
        (directComp (ModuleCat.{u} R) c p q r w).hom.app (con Y M) := by
  apply fromConstExt
  intro U m
  let a := (MorphismProperty.Over.pullbackComp (P := @AlgebraicGeometry.Etale)
    (Q := ⊤) p q r w).hom.app U
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply,comparisonInc]
  change _ = (con Y M).obj.map a.op
    ((constantComparison p c M).hom.app (op ((change q).obj U))
      ((inc S M).app (op ((change q).obj U)) m))
  rw [comparisonInc]
  exact (inc_res a M m).symm

def comparisonEquiv (p : S ⟶ X) (H : ModSheaf S R) :
    (con S M ⟶ H) ≃ (con X M ⟶ (direct (ModuleCat.{u} R) c p).obj H) :=
  (Iso.homCongr ((pullConstant p R).app M).symm (Iso.refl H)).trans
    ((EtaImages.adjoints (ModuleCat.{u} R) c p).homEquiv _ _)

lemma comparisonEquiv_apply (p : S ⟶ X) {H : ModSheaf S R} (a : con S M ⟶ H) :
    comparisonEquiv c M p H a =
      constantComparison p c M ≫ (direct (ModuleCat.{u} R) c p).map a := by
  change (EtaImages.adjoints (ModuleCat.{u} R) c p).homEquiv _ _
    (((pullConstant p R).app M).hom ≫ a ≫ 𝟙 _) = _
  rw [Category.comp_id,Adjunction.homEquiv_naturality_right]

variable {I : Type u} [Category.{u} I] (D : I ⥤ Scheme.{u})

def constantDiagram : FiniteSite.System D (ModuleCat.{u} R) c where
  F i := con (D.obj i) M
  tr a := constantComparison (D.map a) c M
  unit i U := compareIdentity c M _ (D.map_id i) U
  comp a b := compareComposite c M _ _ _ (D.map_comp b a)

variable {D} (t : Cone D)

def constantLegs : Legs (constantDiagram c M D) t (con t.pt M) :=
  fun i => constantComparison (t.π.app i) c M

lemma constantDiagramColimit [IsCofiltered I] :
    ColimitSheaf (constantDiagram c M D) t (constantLegs c M t) := by
  constructor
  · intro i j a
    exact compareComposite c M _ _ _ (t.w a).symm
  intro H m hm
  let b := fun i => (comparisonEquiv c M (t.π.app i) H).symm (m i)
  have hb (i) : constantComparison (t.π.app i) c M ≫
      (direct (ModuleCat.{u} R) c (t.π.app i)).map (b i) = m i := by
    rw [← comparisonEquiv_apply]
    exact Equiv.apply_symm_apply _ _
  have eq {i j : I} (a : j ⟶ i) : b i = b j := by
    apply (comparisonEquiv c M (t.π.app i) H).injective
    rw [comparisonEquiv_apply,hb, comparisonEquiv_apply, hm a]
    let e := directComp (ModuleCat.{u} R) c _ _ _ (t.w a).symm
    rw [← hb j, compareComposite c M _ _ _ (t.w a).symm, Category.assoc, Category.assoc,
      Functor.map_comp, Category.assoc]
    exact congrArg (fun z => constantComparison (D.map a) c M ≫
      (direct (ModuleCat.{u} R) c (D.map a)).map (constantComparison (t.π.app j) c M) ≫ z)
        (e.hom.naturality (b j))
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
  refine ⟨b i,fun j => ?_,fun a ha => ?_⟩
  · rw [show b i = b j from (eq (IsCofiltered.minToLeft i j)).trans
      (eq (IsCofiltered.minToRight i j)).symm]
    exact hb j
  · apply (comparisonEquiv c M (t.π.app i) H).injective
    rw [comparisonEquiv_apply, comparisonEquiv_apply, hb]
    exact ha i
end ConstantSystems

section Models
open WithTerminal
variable {I : Type u} [SmallCategory I]
  (D : I ⥤ Over X) (fin : ∀ i, IsFinite (D.obj i).hom)

include fin in
lemma finiteStar {i : WithTerminal I} (a : i ⟶ star) :
    IsFinite ((liftFromOver.obj D).map a) := by
  cases i with
  | star => exact inferInstanceAs (IsFinite (𝟙 X))
  | of i => exact fin i

include fin in
lemma affineLifted {i j : WithTerminal I} (a : i ⟶ j) :
    IsAffineHom ((liftFromOver.obj D).map a) := by
  let T := liftFromOver.obj D
  let b : j ⟶ star := default
  have := finiteStar D fin b
  have : IsFinite (T.map a ≫ T.map b) := by
    rw [← T.map_comp]
    exact finiteStar D fin _
  have := IsFinite.of_comp (T.map a) (T.map b)
  exact inferInstanceAs (IsAffineHom (T.map a))
end Models

def Approximated (f : S ⟶ X) (c : continuousChange.{u}) (M : ModuleCat.{u} R) : Prop :=
  ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
    (D : J ⥤ ModSheaf X R) (t : Cocone D), Nonempty (IsColimit t) ∧
    Nonempty (t.pt ≅ (direct (ModuleCat.{u} R) c f).obj ((constantMod S R).obj M)) ∧
    ∀ k, ∃ B : FiniteImage X R, Nonempty (D.obj k ≅ B.sheaf c)

open FiniteSite EtaLimitAcyclic EtaPresGenerators Opposite in
lemma approximatedAt {I : Type u} [SmallCategory I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (t : Cone D) (ht : IsLimit t) (i : I) [IsNoetherian (D.obj i)]
    (fin : ∀ j : Over i, IsFinite (D.map j.hom))
    (c : continuousChange.{u}) (M : ModuleCat.{u} R) [Finite M] :
    Approximated (t.π.app i) c M := by
  let A := constantDiagram c M D
  let l := constantLegs c M t
  have hl := constantDiagramColimit c M t
  let v := stageCocone A t l hl.1 i
  have form := (EtaFiniteSite.sections D t ht).2 R
  refine ⟨(Over i)ᵒᵖ,inferInstance,inferInstance,diagram A i,v,⟨?_⟩,⟨Iso.refl _⟩,?_⟩
  · exact colimitFromSections v (fun U =>
      stageColimit A t l form hl (affineObj U) (good U))
  · intro k
    have := fin k.unop
    have fp : LocallyOfFinitePresentation (D.map k.unop.hom) :=
      LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
    exact ⟨⟨_,D.map k.unop.hom,this,fp,M,inferInstance⟩,⟨Iso.refl _⟩⟩

open WithTerminal in
/-- Adjoin the base as a terminal stage. Continuity at that stage expresses
the integral direct image as a filtered colimit of finite direct images. -/
lemma approximatedOfIntegral [IsNoetherian X] (f : S ⟶ X) [IsIntegralHom f]
    (c : continuousChange.{u}) (M : ModuleCat.{u} R) [Finite M] :
    Approximated f c M := by
  obtain ⟨I,_,_,D,t,⟨ht⟩,e,fin⟩ := EtaIntegralLimits.integralModel f
  rcases t with ⟨P,π⟩
  change P = Over.mk f at e
  subst P
  let t : Cone D := ⟨Over.mk f,π⟩
  let T := liftFromOver.obj D
  have : ∀ {i j} (a : i ⟶ j), IsAffineHom (T.map a) := fun a => affineLifted D fin a
  have : ∀ i, CompactSpace (T.obj i) := by
    intro i
    let g : T.obj i ⟶ X := T.map (default : i ⟶ star)
    have : IsFinite g := finiteStar D fin _
    exact QuasiCompact.compactSpace_of_compactSpace g
  have : ∀ i, QuasiSeparatedSpace (T.obj i) := by
    intro i
    let g : T.obj i ⟶ X := T.map (default : i ⟶ star)
    have : IsFinite g := finiteStar D fin _
    exact quasiSeparatedSpace_of_quasiSeparated g
  have : IsNoetherian (T.obj star) := inferInstanceAs (IsNoetherian X)
  exact approximatedAt T (coneEquiv.functor.obj t) (isLimitEquiv.symm ht) star
    (fun j => finiteStar D fin j.hom) c M

/-- A splitting on the dense open extends by adjunction. The comparison
for constants is invertible because the chart is integral and normal. -/
lemma NormalChart.extend (P : NormalChart F) (c : continuousChange.{u}) :
    ∃ a : (pull R P.f).obj F ⟶ (constantMod P.Y R).obj P.M,
      Mono ((pull R P.U.ι).map a) := by
  have := P.integral
  have : Nonempty P.U.toScheme := P.ne
  have d : DenseRange P.U.ι := IsOpenMap.denseRange_of_isPreirreducibleSpace _ P.U.ι.isOpenMap
  have hi : IsIso (constantComparison P.U.ι c P.M) :=
    comparisonIsoOfIrreducibleBasis P.U.ι d c P.M (irreducibleEtaleBasis P.normal)
  obtain ⟨a,ha⟩ := extendGeneric P.U.ι c ((pull R P.f).obj F) P.M
    ((pullCompose P.U.ι P.f _ rfl F).symm ≪≫ P.split) hi
  exact ⟨a,mono_of_mono_fac ha⟩

lemma embeddingNoetherian [IsNoetherian X] [X.IsSeparated]
    (hf : Presented F) (h : constructibleMod F) (c : continuousChange.{u}) :
    Embeddable F c := by
  classical
  obtain ⟨s,hs⟩ := coverConstructible h
  let e := (Fintype.equivFin ↥s).symm
  let P := fun i => (e i).val
  choose a ha using fun i => (P i).extend c
  refine embeddingFromStrata hf c (fun i => (P i).Y) (fun i => (P i).U.toScheme)
    (fun i => (P i).f) (fun i => (P i).U.ι) (fun i => (P i).M) a ha ?_ ?_
  · intro x
    obtain ⟨Q,hQ,hx⟩ := hs x (Set.mem_univ _)
    obtain ⟨i,hi⟩ := e.surjective ⟨Q,hQ⟩
    refine ⟨i,?_⟩
    change x ∈ (P i).image
    unfold P
    rw [hi]
    exact hx
  · intro i
    have := (P i).intHom
    have := (P i).small
    exact approximatedOfIntegral (P i).f c (P i).M

/-- Embed a finitely presented étale module sheaf on an affine scheme
or a relative projective line in a finite sum of finite direct images. -/
theorem embedding : Specs.GeoVolumeTwo.EtaEmbed.embedding.{u} := by
  apply ofModelEmbedding
  intro T hT A hA R _ _ F hf h c
  have hp : IsNoetherian (T.obj (Spec A)) ∧ (T.obj (Spec A)).IsSeparated := by
    rcases hT with rfl | rfl
    · have := Algebra.FiniteType.isNoetherianRing ℤ A
      change IsNoetherian (Spec A) ∧ (Spec A).IsSeparated
      exact ⟨inferInstance,inferInstance⟩
    · exact ⟨(EtaPresent.projectiveLineBase A).2.2 hA,(EtaPresent.projectiveLineBase A).2.1⟩
  obtain ⟨_,_⟩ := hp
  exact embeddingNoetherian hf h c

/-- The same embedding with a coproduct target, using the finite biproduct
in the preadditive category of étale module sheaves. -/
lemma embeddingAsSum {c : continuousChange.{u}} (h : Embeddable F c) :
    ∃ (n : ℕ) (B : Fin n → FiniteImage X R)
      (P : Cofan (fun i => (B i).sheaf c)) (m : F ⟶ P.pt),
        Nonempty (IsColimit P) ∧ Mono m := by
  obtain ⟨n, B, P, m, ⟨hP⟩, hm⟩ := h
  exact ⟨n, B, (Bicone.ofLimitCone hP).toCocone, m,
    ⟨(biconeIsBilimitOfLimitConeOfIsLimit hP).isColimit⟩, hm⟩

end GeoVolumeTwo.EtaEmbed
