import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFiniteTorsorKill
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTorsorCoh
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTorsor
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaForget

open CategoryTheory Limits AlgebraicGeometry Opposite
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived GeoVolumeTwo.Etale.Torsors
open GeoVolumeTwo.Etale.Coefficients GeoVolumeTwo.EtaTorsor
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace GeoVolumeTwo.EtaFiniteTorsorKill
variable {X : Scheme.{u}} {R : Type u} [CommRing R]

def trivialT (A : AbSheaf X) : Torsor A where
  carrier := (sheafCompose X.smallEtaleTopology (forget AddCommGrpCat.{u})).obj A
  localSections U := by
    apply X.smallEtaleTopology.superset_covering _ (X.smallEtaleTopology.top_mem U)
    exact fun Y _ _ => ⟨(0 : Sec A Y)⟩
  act {U} a x := a + (show Sec A U from x)
  zero {U} x := zero_add (show Sec A U from x)
  add {U} a b x := add_assoc a b (show Sec A U from x)
  restrict {U V} f a x := by
    change A.obj.map f.op (a + (show Sec A U from x)) = _
    rw [map_add]
    rfl
  principal {U} x := (Equiv.addRight (show Sec A U from x)).bijective

variable {A : AbSheaf X} (P : Torsor A)
def diff {U : X.Etale} (s x : Pts P U) : Sec A U :=
  (Equiv.ofBijective _ (P.principal s)).symm x

lemma diff_spec {U : X.Etale} (s x : Pts P U) : P.act (diff P s x) s = x :=
  (Equiv.ofBijective _ (P.principal s)).apply_symm_apply x

lemma diff_nat {U V : X.Etale} (f : V ⟶ U) (s x : Pts P U) :
    diff P (res P f s) (res P f x) = A.obj.map f.op (diff P s x) := by
  apply (P.principal (res P f s)).1
  dsimp only [res]
  rw [diff_spec, ← P.restrict, diff_spec]

lemma diff_add {U : X.Etale} (s x : Pts P U) (a : Sec A U) :
    diff P s (P.act a x) = a + diff P s x := by
  apply (P.principal s).1
  dsimp only
  rw [diff_spec, P.add, diff_spec]

lemma points (x : X) :
    ∃ (U : X.Etale) (y : U.left), U.hom y = x ∧ Nonempty (Pts P U) := by
  let S : X.smallEtaleTopology.Cover (topObj X) := ⟨_, P.localSections _⟩
  obtain ⟨ι,V,g,h⟩ := S.val.exists_eq_ofArrows
  have hc := S.property
  rw [h, Scheme.ofArrows_mem_smallEtaleTopology_iff] at hc
  obtain ⟨i,y,hy⟩ := Set.mem_iUnion.mp (hc.ge (Set.mem_univ (show (topObj X).left from x)))
  have hm := Sieve.ofArrows_mk V g i
  rw [← h] at hm
  refine ⟨V i,y,?_,hm⟩
  have he : (g i).left ≫ 𝟙 X = (V i).hom := (g i).w
  erw [Category.comp_id] at he
  rw [← he]
  exact hy

open Functor
def extendIso {K : X.Etaleᵒᵖ ⥤ Type u} {B : SetSheaf X} (f : K ⟶ B.obj)
    (h : X.smallEtaleTopology.W f) :
    (presheafToSheaf X.smallEtaleTopology (Type u)).obj K ≅ B := by
  have := (X.smallEtaleTopology.W_iff f).mp h
  exact asIso ((presheafToSheaf _ _).map f) ≪≫
    asIso ((sheafificationAdjunction _ _).counit.app B)

lemma extend_fac {K : X.Etaleᵒᵖ ⥤ Type u} {B : SetSheaf X} (f : K ⟶ B.obj)
    (h : X.smallEtaleTopology.W f) :
    toSheafify _ K ≫ (extendIso f h).hom.hom = f := by
  let a := sheafificationAdjunction X.smallEtaleTopology (Type u)
  change a.homEquiv K B ((a.homEquiv K B).symm f) = f
  exact Equiv.apply_symm_apply _ _

section
variable (T : X.Etale)
def adj : post T.hom ⊣ change T.hom :=
  MorphismProperty.Over.mapPullbackAdj (@Etale) ⊤ T.hom T.prop trivial

abbrev V (U : X.Etale) := (change T.hom).obj U
abbrev W (U : X.Etale) := (post T.hom).obj (V T U)
abbrev pr (U : X.Etale) : W T U ⟶ U := (adj T).counit.app U
abbrev snd (U : X.Etale) : W T U ⟶ T :=
  MorphismProperty.Over.homMk (V T U).hom rfl

/-- Compare the two sections over the fibre product of U with T. -/
def delta (s : Pts P T) (U : X.Etale) (x : Pts P U) : Sec A (W T U) :=
  diff P (res P (snd T U) s) (res P (pr T U) x)

lemma delta_nat (s : Pts P T) {U Z : X.Etale} (f : Z ⟶ U) (x : Pts P U) :
    delta P T s Z (res P f x) =
      A.obj.map ((post T.hom).map ((change T.hom).map f)).op (delta P T s U x) := by
  let k := (post T.hom).map ((change T.hom).map f)
  have e : k ≫ snd T U = snd T Z := by
    apply MorphismProperty.Over.Hom.ext
    exact ((change T.hom).map f).w
  have d : k ≫ pr T U = pr T Z ≫ f := (adj T).counit.naturality f
  unfold delta
  rw [← diff_nat]
  unfold res
  change _ = diff P (P.carrier.obj.map k.op _) (P.carrier.obj.map k.op _)
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, e, d]

variable (c : continuousChange.{u}) (B : AbSheaf T.left)
  (η : A ⟶ (direct AddCommGrpCat.{u} c T.hom).obj B)

/-- Evaluate the coefficient map on the fibre product, then restrict along the diagonal. -/
def diag (U : X.Etale) : Sec A (W T U) ⟶ Sec B (V T U) :=
  η.hom.app (op (W T U)) ≫ B.obj.map ((adj T).unit.app (V T U)).op

lemma diag_nat {U Z : X.Etale} (f : Z ⟶ U) :
    A.obj.map ((post T.hom).map ((change T.hom).map f)).op ≫ diag T c B η Z =
      diag T c B η U ≫ B.obj.map ((change T.hom).map f).op := by
  unfold diag
  rw [← Category.assoc, η.hom.naturality, Category.assoc, Category.assoc]
  congr 1
  change B.obj.map ((change T.hom).map _).op ≫ _ = _
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
  exact congrArg (fun g => B.obj.map (op g)) ((adj T).unit.naturality ((change T.hom).map f)).symm

lemma diag_pr (U : X.Etale) :
    A.obj.map (pr T U).op ≫ diag T c B η U = η.hom.app (op U) := by
  unfold diag
  rw [← Category.assoc, η.hom.naturality, Category.assoc]
  change _ ≫ (B.obj.map ((change T.hom).map (pr T U)).op ≫ _) = _
  rw [← Functor.map_comp, ← op_comp, show (adj T).unit.app (V T U) ≫
      (change T.hom).map (pr T U) = 𝟙 _ from (adj T).right_triangle_components U,
    op_id]
  erw [B.obj.map_id, Category.comp_id]

/-- A section over T trivializes the torsor after any coefficient map into a direct image from T. -/
lemma induced (s : Pts P T) : Induced η P (trivialT _) := by
  refine ⟨⟨{ app := fun U => ↾fun x => diag T c B η U.unop (delta P T s U.unop x)
             naturality := ?_ }⟩, ?_⟩
  · intro U Z f
    ext x
    change diag T c B η Z.unop (delta P T s Z.unop (res P f.unop x)) =
      B.obj.map ((change T.hom).map f.unop).op (diag T c B η U.unop (delta P T s U.unop x))
    rw [delta_nat, ← ConcreteCategory.comp_apply, diag_nat, ConcreteCategory.comp_apply]
  · intro U a x
    change diag T c B η U (delta P T s U (P.act a x)) =
      (show Sec B (V T U) from η.hom.app (op U) a) + diag T c B η U (delta P T s U x)
    unfold delta res
    rw [P.restrict, diff_add, _root_.map_add, ← ConcreteCategory.comp_apply, diag_pr]
    rfl
end
section
variable (M : ModuleCat.{u} R) (F : ModSheaf X R) (i : F ≅ (constantMod X R).obj M)

abbrev lab (U : X.Etale) : M ⟶ F.obj.obj (op U) :=
  (toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj M)).app (op U) ≫ i.inv.hom.app (op U)

variable {F}
variable (Q : Torsor ((drop R X).obj F))
include i in
lemma lab_nat {U Z : X.Etale} (f : Z ⟶ U) (m : M) :
    F.obj.map f.op (lab M F i U m) = lab M F i Z m := by
  let l := toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj M) ≫ i.inv.hom
  exact (l.naturality_apply f.op m).symm

def translate (m : Multiplicative M) : Q.carrier ⟶ Q.carrier :=
  ⟨{ app := fun U => ↾fun x => Q.act (lab M F i U.unop m.toAdd) x
     naturality := by
       intro U Z f
       ext x
       change Q.act _ _ = Q.carrier.obj.map f.unop.op (Q.act _ _)
       rw [Q.restrict]
       exact congrArg (fun a => Q.act a _) (lab_nat M i f.unop m.toAdd).symm }⟩

lemma laws : RightLaws (translate M i Q) := by
  constructor
  · apply Sheaf.hom_ext
    ext U x
    change Q.act (lab M F i U.unop 0) x = x
    rw [map_zero]
    exact Q.zero _
  · intro m n
    apply Sheaf.hom_ext
    ext U x
    change Q.act (lab M F i U.unop (m.toAdd + n.toAdd)) x =
      Q.act (lab M F i U.unop n.toAdd) (Q.act (lab M F i U.unop m.toAdd) x)
    rw [add_comm, _root_.map_add]
    exact Q.add _ _ _

/-- Identify the underlying set sheaf by local bijectivity of the sheafification unit. -/
def forgetIso :
    (constantSet X).obj (Multiplicative M) ≅
      (sheafCompose X.smallEtaleTopology (forget (ModuleCat.{u} R))).obj F :=
  let G := forget (ModuleCat.{u} R)
  let k := (Functor.const X.Etaleᵒᵖ).obj M
  let B := sheafCompose X.smallEtaleTopology G
  extendIso (B := B.obj ((constantMod X R).obj M))
    (whiskerRight (toSheafify X.smallEtaleTopology k) G)
    (by apply GrothendieckTopology.W_of_isLocallyBijective) ≪≫ B.mapIso i.symm

lemma forget_fac (U : X.Etale) (m : Multiplicative M) :
    (forgetIso M i).hom.hom.app (op U) ((toSheafify X.smallEtaleTopology
      ((Functor.const X.Etaleᵒᵖ).obj (Multiplicative M))).app (op U) m) =
    (lab M F i U m.toAdd : F.obj.obj (op U)) := by
  let G := forget (ModuleCat.{u} R)
  let k := (Functor.const X.Etaleᵒᵖ).obj M
  let B := sheafCompose X.smallEtaleTopology G
  let l := whiskerRight (toSheafify X.smallEtaleTopology k) G
  have h : X.smallEtaleTopology.W l := by apply GrothendieckTopology.W_of_isLocallyBijective
  have w := extend_fac (B := B.obj ((constantMod X R).obj M)) l h
  exact congrArg (fun z => i.inv.hom.app (op U) z)
    (ConcreteCategory.congr_hom (congrArg (fun a => a.app (op U)) w) m)

variable [X.smallEtaleTopology.Subcanonical]
lemma sheafT (D : Sheets X (Multiplicative M))
    (j : (constantSet X).obj (Multiplicative M) ≅ (rep X).obj D.G)
    (hj : ∀ (U : X.Etale) (m : Multiplicative M),
      j.hom.hom.app (op U) ((toSheafify X.smallEtaleTopology
        ((Functor.const X.Etaleᵒᵖ).obj (Multiplicative M))).app (op U) m) = D.label U m) :
    SheafTorsor Q.carrier (translate M i Q) := by
  let e := j.symm ≪≫ forgetIso M i
  let g (U : X.Etale) : (U ⟶ D.G) ≃ Sec ((drop R X).obj F) U :=
    (((sheafToPresheaf _ _).mapIso e).app (op U)).toEquiv
  refine ⟨laws M i Q, points Q, D, fun U x =>
    (g U).trans (Equiv.ofBijective _ (Q.principal x)), ?_, ?_⟩
  · intro U x m
    have h : g U (D.label U m) = lab M F i U m.toAdd := by
      rw [← hj]
      let z := (toSheafify X.smallEtaleTopology
        ((Functor.const X.Etaleᵒᵖ).obj (Multiplicative M))).app (op U) m
      have w : j.hom ≫ e.hom = (forgetIso M i).hom := j.hom_inv_id_assoc _
      exact (congrArg (fun a => a.hom.app (op U) z) w).trans (forget_fac M i U m)
    change Q.act (g U _) x = Q.act _ x
    rw [h]
  · intro U Z f x y
    change Q.act (g Z (f ≫ y)) _ = Q.carrier.obj.map f.op (Q.act (g U y) x)
    rw [Q.restrict]
    exact congrArg (fun a => Q.act a _) (e.hom.hom.naturality_apply f.op y)

end
open DerivedCategory.Plus
open CategoryTheory.Functor

/-- An isomorphism of derived composites gives a comparison on degree one when the two vertical functors are exact. -/
def compareSquare {C D E B : Type*} [Category* C] [Category* D] [Category* E] [Category* B]
    [Abelian C] [Abelian D] [Abelian E] [Abelian B]
    [EnoughInjectives C] [EnoughInjectives D] [EnoughInjectives E]
    (F : C ⥤ D) (G : D ⥤ B) (U : C ⥤ E) (V : E ⥤ B)
    [F.Additive] [G.Additive] [U.Additive] [V.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (e : derive F ⋙ derive G ≅ derive U ⋙ derive V) :
    higher F 1 ⋙ G ≅ U ⋙ higher V 1 := by
  let S := singleFunctor C 0
  let L := homologyFunctor B (1 : ℤ)
  exact associator S _ G ≪≫
    isoWhiskerLeft S (associator (derive F) _ G ≪≫
      isoWhiskerLeft (derive F) (EtaSlice.exactHomology G 1).symm ≪≫
      (associator (derive F) (derive G) L).symm ≪≫
      isoWhiskerRight e L ≪≫ associator (derive U) (derive V) L) ≪≫
    (associator S (derive U) _).symm ≪≫
    isoWhiskerRight (EtaSlice.singleExact U) (derive V ⋙ L) ≪≫
    associator U _ _
def compareH (R : Type u) [CommRing R] (X : Scheme.{u})
    [PreservesFiniteLimits (drop R X)] [PreservesFiniteColimits (drop R X)]
    (h : Specs.GeoVolumeTwo.EtaForget.global.{u}) :
    H (ModuleCat.{u} R) X 1 ⋙ underlying R ≅ drop R X ⋙ H AddCommGrpCat.{u} X 1 := by
  have := (h R X).1
  have := (h R X).2
  let d := asIso (afterSections R X) |>.symm
  let e := d ≪≫ asIso (beforeSections R X)
  exact compareSquare (sections (ModuleCat.{u} R) X) (underlying R) (drop R X) (sections AddCommGrpCat.{u} X) e
lemma reflects_zero (e : H (ModuleCat.{u} R) X 1 ⋙ underlying R ≅
    drop R X ⋙ H AddCommGrpCat.{u} X 1) {F G : ModSheaf X R} (f : F ⟶ G)
    (x : (H (ModuleCat.{u} R) X 1).obj F)
    (h : (H AddCommGrpCat.{u} X 1).map ((drop R X).map f) (e.hom.app F x) = 0) :
    (H (ModuleCat.{u} R) X 1).map f x = 0 := by
  have w := e.hom.naturality_apply f x
  apply (AddCommGrpCat.mono_iff_injective (e.hom.app G)).mp inferInstance
  exact (w.trans h).trans (map_zero (e.hom.app G).hom).symm

lemma kill (c : continuousChange.{u}) (a : Adjoints (ModuleCat.{u} R) c)
    (M : ModuleCat.{u} R) (F : ModSheaf X R)
    (x : (H (ModuleCat.{u} R) X 1).obj F)
    (e : H (ModuleCat.{u} R) X 1 ⋙ underlying R ≅ drop R X ⋙ H AddCommGrpCat.{u} X 1)
    (hc : Classification X)
    (ht : ∀ Q : Torsor ((drop R X).obj F), ∃ (T : X.Etale)
      (b : Multiplicative M → (T ⟶ T)), SchemeTorsor T b ∧ Nonempty (Pts Q T)) :
    ∃ (T : X.Etale) (b : Multiplicative M → (T ⟶ T)), SchemeTorsor T b ∧
      (H (ModuleCat.{u} R) X 1).map ((a T.hom).unit.app F) x = 0 := by
  obtain ⟨cl,surj,_,zero,nat,_⟩ := hc
  obtain ⟨Q,hQ⟩ := surj ((drop R X).obj F) (e.hom.app F x)
  obtain ⟨T,b,hb,⟨s⟩⟩ := ht Q
  refine ⟨T,b,hb, reflects_zero e _ x ?_⟩
  let B := (drop R T.left).obj ((inverseImage (ModuleCat.{u} R) T.hom).obj F)
  let η := (drop R X).map ((a T.hom).unit.app F)
  have g := induced Q T c B η s
  rw [← hQ]
  refine ((nat _ _ η Q _).mp g).trans ?_
  exact (zero _ _).mpr ⟨(0 : Sec ((direct AddCommGrpCat.{u} c T.hom).obj B) (topObj X))⟩

lemma labels [X.smallEtaleTopology.Subcanonical] {N : Type u} (D : Sheets X N)
    (U : X.Etale) (m : N) :
    (EtaLocSys.splitConstant D.t D.i D.cover D.disjoint).hom.hom.app (op U)
      ((toSheafify X.smallEtaleTopology ((Functor.const X.Etaleᵒᵖ).obj N)).app (op U) m) =
      D.label U m := by
  let K := (Functor.const X.Etaleᵒᵖ).obj N
  let B := (rep X).obj D.G
  let α : K ⟶ B.obj :=
    { app := fun Z => ↾fun n => D.label Z.unop n
      naturality := by
        intro Z W f
        ext n
        exact (EtaTorsor.label_comp D f.unop n).symm }
  let a := sheafificationAdjunction X.smallEtaleTopology (Type u)
  have w := (a.homEquiv K B).apply_symm_apply α
  exact ConcreteCategory.congr_hom (congrArg (fun z => z.app (op U)) w) m

/-- Translate by the constant labels and take the tautological section of the representing torsor. -/
lemma represent (M : ModuleCat.{u} R) [Finite M] (F : ModSheaf X R)
    (i : F ≅ (constantMod X R).obj M) (Q : Torsor ((drop R X).obj F)) :
    ∃ (T : X.Etale) (b : Multiplicative M → (T ⟶ T)), SchemeTorsor T b ∧ Nonempty (Pts Q T) := by
  have := EtaLocSys.subcanonical X
  obtain ⟨Y,p,_,he,j,w,c,d⟩ := EtaLocSys.sheets X (Multiplicative M)
  let D : Sheets X (Multiplicative M) :=
    ⟨_, MorphismProperty.Over.mkIdTerminal @Etale X, MorphismProperty.Over.mk ⊤ p he,
      fun m => MorphismProperty.Over.homMk (j m) (w m),
      Set.eq_univ_of_forall fun y => Set.mem_iUnion.mpr (c y), d⟩
  have h := sheafT M i Q D (EtaLocSys.splitConstant D.t D.i D.cover D.disjoint) (labels D)
  obtain ⟨T,b,hb,k,_⟩ := (EtaTorsor.classification X (Multiplicative M) _ _).mp h
  exact ⟨T,b,hb,⟨k.hom.hom.app (op T) (𝟙 T)⟩⟩

theorem effacement : Specs.GeoVolumeTwo.EtaFiniteTorsorKill.TorsorEffacement.{u} := by
  intro R _ c a X M _ F i x
  exact kill c a M F x (compareH R X EtaForget.global)
    (EtaTorsorCoh.classification X) (represent M F i)

end GeoVolumeTwo.EtaFiniteTorsorKill
