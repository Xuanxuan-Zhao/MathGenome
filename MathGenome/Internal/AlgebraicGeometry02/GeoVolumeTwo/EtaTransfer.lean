import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSheetFieldNorm
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaNormTransitions
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTrace
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ETA03
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.CurveDegree
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FiniteLineTrivialization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLocSys
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaTransfer
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLowEdge

open AlgebraicGeometry CategoryTheory Limits DerivedCategory.Plus Pretriangulated
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
open GeoVolumeTwo.Etale.Torsors GeoVolumeTwo.Etale.Trace GeoVolumeTwo.Etale.Transfer
universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
namespace GeoVolumeTwo.EtaTransfer
open Opposite
namespace Sheets
variable {X Y : Scheme.{u}} {f : Y ⟶ X} {U V W : X.Etale}

structure Labels (f : Y ⟶ X) (U : X.Etale) where
  I : Type u
  fin : Fintype I
  i : I → (U.left ⟶ pullback U.hom f)
  sec : ∀ j, i j ≫ pullback.fst U.hom f = 𝟙 _
  inj : ∀ x : U.left, Function.Injective (fun j => i j x)
  onto : ∀ z : (pullback U.hom f : Scheme.{u}), ∃ j, i j (pullback.fst U.hom f z) = z

attribute [local instance] Labels.fin

abbrev along (f : Y ⟶ X) (r : V ⟶ U) : pullback V.hom f ⟶ pullback U.hom f :=
  ((change f).map r).left

@[reassoc] lemma along_fst (f : Y ⟶ X) (r : V ⟶ U) :
    along f r ≫ pullback.fst U.hom f = pullback.fst V.hom f ≫ r.left := by
  simp [along,change]

@[reassoc] lemma along_snd (f : Y ⟶ X) (r : V ⟶ U) :
    along f r ≫ pullback.snd U.hom f = pullback.snd V.hom f :=
  MorphismProperty.Over.w _

lemma along_comp (f : Y ⟶ X) (r : V ⟶ U) (s : W ⟶ V) :
    along f (s ≫ r) = along f s ≫ along f r := by
  unfold along
  rw [Functor.map_comp]
  rfl

def lift (a : Labels f U) (r : V ⟶ U) (j : a.I) : V.left ⟶ pullback V.hom f :=
  pullback.lift (𝟙 _) (r.left ≫ a.i j ≫ pullback.snd U.hom f) (by
    rw [Category.id_comp,Category.assoc,Category.assoc,← pullback.condition,
      ← Category.assoc (a.i j),a.sec,Category.id_comp]
    exact (MorphismProperty.Over.w r).symm)

lemma lift_along (a : Labels f U) (r : V ⟶ U) (j : a.I) :
    lift a r j ≫ along f r = r.left ≫ a.i j := by
  apply pullback.hom_ext
  · rw [Category.assoc,along_fst,← Category.assoc,Category.assoc r.left,a.sec,
      Category.comp_id]
    simp [lift]
  · rw [Category.assoc,along_snd,Category.assoc]
    exact pullback.lift_snd ..

def restrict [AlgebraicGeometry.Etale f] (a : Labels f U) (r : V ⟶ U) : Labels f V where
  I := a.I
  fin := a.fin
  i := lift a r
  sec _ := pullback.lift_fst ..
  inj x j k e := by
    have h := congrArg (along f r) e
    change along f r (lift a r j x) = along f r (lift a r k x) at h
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,lift_along,lift_along] at h
    exact a.inj (r.left x) h
  onto z := by
    let T : Scheme.{u} := pullback V.hom f
    let g := T.fromSpecResidueField z
    obtain ⟨j,hj⟩ := a.onto (along f r z)
    have e := EtaLocSys.sectionThrough _ _ (a.sec j) (g ≫ along f r) (by
      rintro _ ⟨x,rfl⟩
      rw [Scheme.Hom.comp_apply,show g x = z from T.fromSpecResidueField_apply ..]
      exact ⟨_,hj⟩)
    have eq : g ≫ pullback.fst V.hom f ≫ lift a r j = g := by
      apply pullback.hom_ext
      · simp [lift]
      · have he := congrArg (· ≫ pullback.snd U.hom f) e
        simp only [Category.assoc,along_fst_assoc,along_snd] at he
        simpa only [lift,Category.assoc,pullback.lift_snd] using he
    refine ⟨j,?_⟩
    have h := congrArg (fun l => l default) eq
    rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,show g default = z from T.fromSpecResidueField_apply ..] at h
    exact h

abbrev Sec (f : Y ⟶ X) (U : X.Etale) := Roots 0 (pullback U.hom f)

def total (a : Labels f U) : Sec f U →+ Roots 0 U.left :=
  AddMonoidHom.mk' (fun x => ∑ j, resRoot 0 (a.i j) x)
    (fun x y => by simp only [map_add,Finset.sum_add_distrib])

lemma glue (d : rootsDescent.{u}) {A : Type u} {T : A → X.Etale} (r : ∀ j, T j ⟶ U)
    (hr : Sieve.ofArrows T r ∈ X.smallEtaleTopology U)
    (x : ∀ j, Roots 0 (T j).left)
    (hx : ∀ j k (V : X.Etale) (s : V ⟶ T j) (t : V ⟶ T k), s ≫ r j = t ≫ r k →
      resRoot 0 s.left (x j) = resRoot 0 t.left (x k)) :
    ∃! y : Roots 0 U.left, ∀ j, resRoot 0 (r j).left y = x j := by
  have h : Presieve.IsSheaf X.smallEtaleTopology (rootsPre X 0 ⋙ forget AddCommGrpCat) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((sheafCompose X.smallEtaleTopology (forget AddCommGrpCat.{u})).obj (Gm d X)).property
  exact (Presieve.isSheafFor_arrows_iff _ _).mp
    ((Presieve.isSheafFor_iff_generate _).mpr (h _ hr)) x hx

lemma separate (d : rootsDescent.{u}) {A : Type u} {T : A → X.Etale} (r : ∀ j, T j ⟶ U)
    (hr : Sieve.ofArrows T r ∈ X.smallEtaleTopology U)
    {x y : Roots 0 U.left} (hx : ∀ j, resRoot 0 (r j).left x = resRoot 0 (r j).left y) :
    x = y := by
  have h := glue d r hr (fun j => resRoot 0 (r j).left y) (by
    intro j k V s t e
    rw [← resRoot_comp,← resRoot_comp,show s.left ≫ (r j).left = t.left ≫ (r k).left from
      congrArg (fun m => m.left) e])
  exact h.unique hx fun _ => rfl

def fiber (a : Labels f U) (x : U.left) :
    a.I ≃ {z : (pullback U.hom f : Scheme.{u}) // pullback.fst U.hom f z = x} :=
  Equiv.ofBijective (fun j => ⟨a.i j x,by rw [← Scheme.Hom.comp_apply,a.sec]; rfl⟩) (by
    constructor
    · intro j k e
      exact a.inj x (congrArg Subtype.val e)
    · rintro ⟨z,hz⟩
      obtain ⟨j,h⟩ := a.onto z
      rw [hz] at h
      exact ⟨j,Subtype.ext h⟩)

lemma agreeAt [AlgebraicGeometry.Etale f] (a b : Labels f U) (x : U.left) :
    ∃ O : U.left.Opens, x ∈ O ∧ ∀ y : Sec f U,
      resRoot 0 O.ι (total a y) = resRoot 0 O.ι (total b y) := by
  let e := (fiber a x).trans (fiber b x).symm
  have matchAt (j : a.I) : b.i (e j) x = a.i j x :=
    congrArg Subtype.val ((fiber b x).apply_symm_apply (fiber a x j))
  let R (j : a.I) := (a.i j) ⁻¹' Set.range (b.i (e j))
  have ho (j : a.I) : IsOpen (R j) := by
    have := EtaLocSys.sectionOpen _ _ (b.sec (e j))
    exact (b.i (e j)).isOpenEmbedding.isOpen_range.preimage (a.i j).continuous
  let O : U.left.Opens := ⟨⋂ j, R j,isOpen_iInter_of_finite ho⟩
  refine ⟨O,Set.mem_iInter.mpr (fun j => ⟨x,matchAt j⟩),?_⟩
  intro y
  have eq (j : a.I) : O.ι ≫ a.i j = O.ι ≫ b.i (e j) := by
    have h := EtaLocSys.sectionThrough _ _ (b.sec (e j)) (O.ι ≫ a.i j) (by
      rintro _ ⟨z,rfl⟩
      exact Set.mem_iInter.mp z.property j)
    rw [← Category.assoc,Category.assoc O.ι (a.i j),a.sec,Category.comp_id] at h
    exact h.symm
  change resRoot 0 O.ι (∑ j, resRoot 0 (a.i j) y) =
    resRoot 0 O.ι (∑ j, resRoot 0 (b.i j) y)
  rw [map_sum,map_sum]
  exact Fintype.sum_equiv e _ _ fun j => by rw [← resRoot_comp,← resRoot_comp,eq]

abbrev chart (U : X.Etale) (O : U.left.Opens) : X.Etale :=
  MorphismProperty.Over.mk ⊤ (O.ι ≫ U.hom)
    (@AlgebraicGeometry.Etale.etale_comp _ _ O.ι _ U.hom (by infer_instance) U.prop)
variable [AlgebraicGeometry.Etale f]
lemma agree (d : rootsDescent.{u}) (a b : Labels f U) (y : Sec f U) :
    total a y = total b y := by
  choose O hx h using agreeAt a b
  let T := fun x => chart U (O x)
  let r : ∀ x, T x ⟶ U := fun x => MorphismProperty.Over.homMk (O x).ι rfl trivial
  refine separate d r ?_ (fun x => h x y)
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x,⟨x,hx x⟩,rfl⟩

lemma total_restrict (a : Labels f U) (r : V ⟶ U) (y : Sec f U) :
    resRoot 0 r.left (total a y) =
      total (restrict a r) (resRoot 0 (along f r) y) := by
  change resRoot 0 r.left (∑ j, resRoot 0 (a.i j) y) =
    ∑ j, resRoot 0 (lift a r j) (resRoot 0 (along f r) y)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← resRoot_comp,← resRoot_comp,lift_along]

def Local (f : Y ⟶ X) : Prop :=
  ∀ x : X, ∃ (V : X.Etale) (v : V.left), V.hom v = x ∧ Nonempty (Labels f V)

def Formula (x : Sec f U) (y : Roots 0 U.left) : Prop :=
  ∀ (V : X.Etale) (r : V ⟶ U) (a : Labels f V),
    resRoot 0 r.left y = total a (resRoot 0 (along f r) x)

lemma existsFormula (d : rootsDescent.{u}) (loc : Local f) (x : Sec f U) :
    ∃! y : Roots 0 U.left, Formula x y := by
  let S : Sieve U := ⟨fun V _ => Nonempty (Labels f V),
    fun p g => p.map (fun a => restrict a g)⟩
  have cover : S ∈ X.smallEtaleTopology U := by
    have h (u : U.left) : ∃ (T : X.Etale) (r : T ⟶ U), S r ∧ u ∈ Set.range r.left := by
      obtain ⟨V,v,hv,⟨a⟩⟩ := loc (U.hom u)
      let T := Scheme.Etale.mk (pullback.fst U.hom V.hom ≫ U.hom)
      let r : T ⟶ U := MorphismProperty.Over.homMk (pullback.fst U.hom V.hom) rfl trivial
      let s : T ⟶ V := MorphismProperty.Over.homMk (pullback.snd U.hom V.hom)
        pullback.condition.symm trivial
      obtain ⟨z,hz,_⟩ := Scheme.Pullback.exists_preimage_pullback u v hv.symm
      exact ⟨T,r,⟨restrict a s⟩,z,hz⟩
    choose T r hr hx using h
    refine X.smallEtaleTopology.superset_covering (S := Sieve.ofArrows T r) ?_ ?_
    · rwa [Sieve.ofArrows,Sieve.generate_le_iff,Presieve.ofArrows_le_iff]
    · rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
      exact Set.eq_univ_of_forall fun u => Set.mem_iUnion.mpr ⟨u,hx u⟩
  let P := rootsPre X 0 ⋙ forget AddCommGrpCat
  have h : Presieve.IsSheaf X.smallEtaleTopology P :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      ((sheafCompose X.smallEtaleTopology (forget AddCommGrpCat.{u})).obj (Gm d X)).property
  let b : Presieve.FamilyOfElements P S.arrows := fun V r p =>
    total (Classical.choice (show Nonempty (Labels f V) from p)) (resRoot 0 (along f r) x)
  have hb : b.Compatible := by
    intro V W T s t r q p l e
    let a := Classical.choice (show Nonempty (Labels f V) from p)
    let a' := Classical.choice (show Nonempty (Labels f W) from l)
    change resRoot 0 s.left (total a (resRoot 0 (along f r) x)) =
      resRoot 0 t.left (total a' (resRoot 0 (along f q) x))
    rw [total_restrict,total_restrict,
      ← resRoot_comp,← resRoot_comp,← along_comp,← along_comp,e]
    exact agree d _ _ _
  obtain ⟨y,hy,uniq⟩ := h _ cover b hb
  refine ⟨y,?_,fun z hz => uniq z (fun V r p => hz V r (Classical.choice p))⟩
  intro V r a
  exact (hy r ⟨a⟩).trans (agree d _ a _)

lemma build (d : rootsDescent.{u}) (c : continuousChange.{u}) (loc : Local f) :
    ∃! a : NormMap d c f 0, SheetSum d c f 0 a := by
  have H := fun (U : X.Etale) (x : Sec f U) => existsFormula d loc x
  let N (U : X.Etale) (x : Sec f U) := (H U x).choose
  have spec (U : X.Etale) (x : Sec f U) : Formula x (N U x) := (H U x).choose_spec.1
  have uniq (U : X.Etale) (x : Sec f U) (y : Roots 0 U.left) (hy : Formula x y) :
      y = N U x := (H U x).choose_spec.2 y hy
  let n (U : X.Etale) : Sec f U →+ Roots 0 U.left := AddMonoidHom.mk' (N U) (by
    intro x y
    symm
    apply uniq
    intro V r a
    rw [map_add,spec U x V r a,spec U y V r a,map_add,map_add])
  have natural {U V : X.Etale} (r : V ⟶ U) (x : Sec f U) :
      N V (resRoot 0 (along f r) x) = resRoot 0 r.left (N U x) := by
    symm
    apply uniq
    intro W s a
    rw [← resRoot_comp,← resRoot_comp,← along_comp]
    exact spec U x W (s ≫ r) a
  let m : NormMap d c f 0 := { hom := {
    app := fun U => AddCommGrpCat.ofHom (n U.unop)
    naturality := by
      intro U V r
      apply ConcreteCategory.hom_ext
      exact natural r.unop } }
  refine ⟨m,?_,?_⟩
  · intro U I fin i hs hi ho x
    let a : Labels f U := ⟨I,fin,i,hs,hi,ho⟩
    have eq := spec U x U (𝟙 U) a
    have e : along f (𝟙 U) = 𝟙 _ := by
      unfold along
      rw [CategoryTheory.Functor.map_id]
      rfl
    rw [e,show ((𝟙 U) : U ⟶ U).left = 𝟙 _ by rfl,resRoot_id,resRoot_id] at eq
    exact eq
  · intro b hb
    ext U x
    apply uniq U.unop x
    intro V r a
    have e := ConcreteCategory.congr_hom (b.hom.naturality r.op) x
    exact e.symm.trans (hb V a.I a.i a.sec a.inj a.onto (resRoot 0 (along f r) x))

lemma locallySplit [IsFinite f] : Local f := by
  intro x
  let Ω := SeparableClosure (X.residueField x)
  let s : Point X Ω := (Scheme.SpecToEquivOfField Ω X).symm
    ⟨x,CommRingCat.ofHom (algebraMap (X.residueField x) Ω)⟩
  have hs : s default = x := by simp [s]
  have : Finite (Lifts f s) :=
    EtaLocSys.finiteLifts (Scheme.Etale.mk f) (show IsFinite f by infer_instance) s
  obtain ⟨U,_,t,ht,i,w,inj,sur,_⟩ := EtaSheetFieldNorm.splitting f s ⊤ (by trivial)
  refine ⟨U,t default,?_,⟨⟨Lifts f s,Fintype.ofFinite _,i,w,inj,sur⟩⟩⟩
  exact (Scheme.Hom.comp_apply t U.hom default).symm.trans
    ((congrArg (fun g : Point X Ω => g default) ht).trans hs)

theorem norm (d : rootsDescent.{u}) (c : continuousChange.{u}) (f : Y ⟶ X)
    [AlgebraicGeometry.Etale f] [IsFinite f] :
    ∃! a : NormMap d c f 0, SheetSum d c f 0 a :=
  build d c locallySplit

end Sheets
namespace NormCech
open Torsors Derived DerivedCategory.Plus
attribute [local instance] HasDerivedCategory.standard
variable {X Y : Scheme.{u}} {d : rootsDescent.{u}} {c : continuousChange.{u}} {f : Y ⟶ X}
  {ι : Type u}

def upstairs (f : Y ⟶ X) (V : ι → Over (topObj X)) (j : ι) : Over (topObj Y) :=
  Over.mk ((change f).map (V j).hom ≫ (Slice.overIdentity f).hom)

lemma covers (f : Y ⟶ X) {V : ι → Over (topObj X)} (hv : Cech.Covers V) :
    Cech.Covers (upstairs f V) := by
  rw [Cech.Covers,Scheme.ofArrows_mem_smallEtaleTopology_iff] at hv ⊢
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨j,x,hx⟩ := Set.mem_iUnion.mp (Set.eq_univ_iff_forall.mp hv (f y))
  have w : (V j).hom.left = (V j).left.hom := by
    have e := MorphismProperty.Over.w (V j).hom
    change (V j).hom.left ≫ 𝟙 X = _ at e
    exact (Category.comp_id _).symm.trans e
  rw [w] at hx
  obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback x y hx
  refine Set.mem_iUnion.mpr ⟨j,z,?_⟩
  have e := MorphismProperty.Over.w (upstairs f V j).hom
  change (upstairs f V j).hom.left ≫ 𝟙 Y = _ at e
  have e := (Category.comp_id (upstairs f V j).hom.left).symm.trans e
  rw [e]
  exact hz

structure Comparison (h : ExactUnit c f) (a : NormMap d c f 0)
    (J : InjectiveResolution (Gm d Y)) (I : InjectiveResolution (Gm d X)) where
  g : (F c f).obj (J.cochainComplex.X 0) ⟶ I.cochainComplex.X 0
  r : (F c f).obj (J.cochainComplex.X 1) ⟶ I.cochainComplex.X 1
  aug : (F c f).map (Torsors.inc J) ≫ g = a ≫ Torsors.inc I
  comm : (F c f).map (J.cochainComplex.d 0 1) ≫ r = g ≫ I.cochainComplex.d 0 1
  classes : ∀ z x, Represents J z x →
    Represents I (r.hom.app (op (topObj X))
      ((J.cochainComplex.X 1).obj.map (Slice.overIdentity f).hom.op z))
      (cohom d c f h 0 a 1 x)

lemma push (h : ExactUnit c f) (a : NormMap d c f 0)
    (cmp : ∀ (J : InjectiveResolution (Gm d Y)) (I : InjectiveResolution (Gm d X)),
      Nonempty (Comparison h a J I))
    (V : ι → Over (topObj X))
    (b : ∀ i j (W : Y.Etale), (W ⟶ (upstairs f V i).left) →
      (W ⟶ (upstairs f V j).left) → Sec (Gm d Y) W)
    (x : H1 (Gm d Y)) (hx : CechImage (M := Gm d Y) (upstairs f V) b x) :
    CechImage (M := Gm d X) V (fun i j W s t =>
      a.hom.app (op W) (b i j ((change f).obj W) ((change f).map s) ((change f).map t)))
      (cohom d c f h 0 a 1 x) := by
  intro I
  let J := InjectiveResolution.of (Gm d Y)
  obtain ⟨D⟩ := cmp J I
  obtain ⟨u,z,hu,hz,rep⟩ := hx J
  let z' := (J.cochainComplex.X 1).obj.map (Slice.overIdentity f).hom.op z
  refine ⟨fun j => D.g.hom.app (op (V j).left) (u j), D.r.hom.app (op (topObj X)) z',?_,?_,?_⟩
  · intro i j W s t
    rw [← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      ← D.g.hom.naturality,← D.g.hom.naturality,ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply,← map_sub]
    have he := hu i j ((change f).obj W) ((change f).map s) ((change f).map t)
    refine (congrArg (D.g.hom.app (op W)) he).trans ?_
    exact congrArg (fun m => m.hom.app (op W)
      (b i j ((change f).obj W) ((change f).map s) ((change f).map t))) D.aug
  · intro j
    refine (congrArg (fun m => m.hom.app (op (V j).left) (u j)) D.comm.symm).trans ?_
    change D.r.hom.app (op (V j).left) ((J.cochainComplex.d 0 1).hom.app (op (upstairs f V j).left) (u j)) = _
    rw [hz,← ConcreteCategory.comp_apply,← D.r.hom.naturality,ConcreteCategory.comp_apply]
    unfold upstairs
    simp only [Over.mk_hom,op_comp,Functor.map_comp]
    rfl
  · simpa only [map_neg] using D.classes (-z) x rep
end NormCech
namespace NormCech
open Torsors Derived DerivedCategory.Plus CategoryTheory.Functor
attribute [local instance] HasDerivedCategory.standard
set_option backward.defeqAttrib.useBackward true

section
variable {D E B : Type*} [Category* D] [Category* E] [Category* B]
    [Abelian D] [Abelian E] [Abelian B] [EnoughInjectives D] [EnoughInjectives E]
    {R : D ⥤ E} [R.Additive] {G : E ⥤ B} [G.Additive] {H : D ⥤ B} [H.Additive]
    (e : R ⋙ G ≅ H) {I : CochainComplex.Plus E} {J : CochainComplex.Plus D}
    (l : R.mapCochainComplexPlus.obj J ⟶ I)

def sectionsMap : H.mapCochainComplexPlus.obj J ⟶ G.mapCochainComplexPlus.obj I :=
  e.inv.mapCochainComplexPlus.app J ≫ G.mapCochainComplexPlus.map l

variable (h : IsIso R.rightDerivedFunctorPlusUnit)
def directMap (h : IsIso R.rightDerivedFunctorPlusUnit) {M : CochainComplex.Plus D}
    {N : CochainComplex.Plus E} (p : R.mapCochainComplexPlus.obj M ⟶ N) :
    (derive H).obj (Q.obj M) ⟶ (derive G).obj (Q.obj N) :=
  (comparison e).app (Q.obj M) ≫
    (derive G).map (inv (R.rightDerivedFunctorPlusUnit.app M) ≫ Q.map p)

lemma unitMap (h : IsIso R.rightDerivedFunctorPlusUnit) :
    H.rightDerivedFunctorPlusUnit.app J ≫ directMap e h l =
      Q.map (sectionsMap e l) ≫ G.rightDerivedFunctorPlusUnit.app I := by
  have he : H.rightDerivedFunctorPlusUnit.app J ≫ (comparison e).app (Q.obj J) =
      Q.map (e.inv.mapCochainComplexPlus.app J) ≫
      G.rightDerivedFunctorPlusUnit.app (R.mapCochainComplexPlus.obj J) ≫
        (derive G).map (R.rightDerivedFunctorPlusUnit.app J) := by
    unfold comparison
    exact Functor.comp_natTransOfIsRightDerivedFunctorComp_app _ _ _ _ _ _ _ _ _
  unfold directMap sectionsMap
  rw [← Category.assoc,he,Category.assoc,Category.assoc,← map_comp,
    IsIso.hom_inv_id_assoc,map_comp Q,Category.assoc]
  exact congrArg (Q.map (e.inv.mapCochainComplexPlus.app J) ≫ ·) (G.rightDerivedFunctorPlusUnit.naturality l).symm

lemma augMap (h : IsIso R.rightDerivedFunctorPlusUnit)
    {M : CochainComplex.Plus D} {N : CochainComplex.Plus E}
    (p : R.mapCochainComplexPlus.obj M ⟶ N) (j : M ⟶ J) (i : N ⟶ I)
    (hp : R.mapCochainComplexPlus.map j ≫ l = p ≫ i) :
    directMap e h p ≫ (derive G).map (Q.map i) =
      (derive H).map (Q.map j) ≫ directMap e h l := by
  unfold directMap
  rw [← Category.assoc ((derive H).map _), (comparison e).naturality,Functor.comp_map,
    Category.assoc,Category.assoc,← map_comp,← map_comp,Category.assoc,
    ← Q.map_comp,← hp,Q.map_comp,← Category.assoc (inv _)]
  have hj := (inv R.rightDerivedFunctorPlusUnit).naturality j
  simp only [NatIso.isIso_inv_app,Functor.comp_map] at hj
  rw [← hj,Category.assoc]

abbrev hu (G : E ⥤ B) [G.Additive] (I : CochainComplex.Plus E) (n : ℤ) :=
  (DerivedCategory.homologyFunctorFactors B n).inv.app (G.mapCochainComplexPlus.obj I).obj ≫
    (homologyFunctor B n).map (G.rightDerivedFunctorPlusUnit.app I)

lemma huMap (h : IsIso R.rightDerivedFunctorPlusUnit) (n : ℤ) :
    hu H J n ≫ (homologyFunctor B n).map (directMap e h l) =
    HomologicalComplex.homologyMap (sectionsMap e l).hom n ≫ hu G I n := by
  unfold hu
  rw [Category.assoc,← map_comp,unitMap,map_comp,← Category.assoc]
  rw [← Category.assoc]
  exact congrArg (· ≫ (homologyFunctor B n).map (G.rightDerivedFunctorPlusUnit.app I)) ((DerivedCategory.homologyFunctorFactors B n).inv.naturality
    (sectionsMap e l).hom).symm
end
section
open HomologicalComplex
variable {X Y : Scheme.{u}} {M : AbSheaf Y} {N : AbSheaf X}
  {R : AbSheaf Y ⥤ AbSheaf X} [R.Additive]
  (e : R ⋙ Γ X ≅ Γ Y) (h : IsIso R.rightDerivedFunctorPlusUnit)
  (J : InjectiveResolution M) (I : InjectiveResolution N)
  (l : R.mapCochainComplexPlus.obj (K J) ⟶ K I)

def augmentation (J : InjectiveResolution M) : Low.stalkComplex M ⟶ K J :=
  ObjectProperty.homMk J.ι'

include h in
lemma pushRep (p : R.mapCochainComplexPlus.obj (Low.stalkComplex M) ⟶ Low.stalkComplex N)
    (hp : R.mapCochainComplexPlus.map (augmentation J) ≫ l = p ≫ augmentation I)
    (z : (C J).X 1) (x : H1 M) (hz : Represents J z x) :
    Represents I ((sectionsMap e l).hom.f 1 z)
      ((homologyFunctor AddCommGrpCat.{u} (1 : ℤ)).map (directMap e h p) x) := by
  obtain ⟨y,rfl,hy⟩ := hz
  let D := homologyFunctor AddCommGrpCat.{u} (1 : ℤ)
  let t := (sectionsMap e l).hom
  refine ⟨cyclesMap t 1 y,?_,?_⟩
  · rw [← ConcreteCategory.comp_apply,cyclesMap_i]
    rfl
  · have hm := congrArg D.map (augMap e l h p (augmentation J) (augmentation I) hp)
    rw [map_comp,map_comp] at hm
    have he := ConcreteCategory.congr_hom hm x
    simp only [ConcreteCategory.comp_apply] at he
    refine he.trans ?_
    change D.map ((derive (Γ Y)).map (Q.map (augmentation J))) x =
      hu (Γ Y) (K J) 1 ((C J).homologyπ 1 y) at hy
    rw [hy]
    have hk := ConcreteCategory.congr_hom (huMap e l h 1) ((C J).homologyπ 1 y)
    simp only [ConcreteCategory.comp_apply] at hk
    exact hk.trans (congrArg (hu (Γ X) (K I) 1)
      (ConcreteCategory.congr_hom (homologyπ_naturality t 1) y))

def move (R : AbSheaf Y ⥤ AbSheaf X) [R.Additive] (a : R.obj M ⟶ N) :
    R.mapCochainComplexPlus.obj (Low.stalkComplex M) ⟶ Low.stalkComplex N :=
  ObjectProperty.homMk (((HomologicalComplex.singleMapHomologicalComplex R (.up ℤ) 0).hom.app M) ≫
    (CochainComplex.singleFunctor _ 0).map a)

lemma move_zero (a : R.obj M ⟶ N) : (move R a).hom.f 0 = a := by
  change ((HomologicalComplex.singleMapHomologicalComplex R (.up ℤ) 0).hom.app M).f 0 ≫
    ((HomologicalComplex.single _ (.up ℤ) 0).map a).f 0 = _
  simp [HomologicalComplex.single_map_f_self,HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.singleObjXSelf,HomologicalComplex.singleObjXIsoOfEq]
  erw [Category.id_comp,Category.comp_id]

lemma move_eq (h : IsIso R.rightDerivedFunctorPlusUnit) (a : R.obj M ⟶ N) :
    directMap e h (move R a) = (comparison e).app (Low.one M) ≫
      (derive (Γ X)).map ((Low.onSingle R h M).hom ≫ (singleFunctor _ 0).map a) := by
  unfold directMap move Low.onSingle
  simp only [Iso.trans_hom, Iso.symm_hom,asIso_inv,Functor.mapIso_hom,Category.assoc]
  let b : Low.stalkComplex (R.obj M) ⟶ Low.stalkComplex N :=
    ObjectProperty.homMk ((CochainComplex.singleFunctor _ 0).map a)
  rw [show (singleFunctor _ 0).map a = Q.map b from rfl, ← Q.map_comp]
  rfl
end

/-- Applied with EtaPic.extend_to_injective. -/
def Extension (X : Scheme.{u}) : Prop :=
  ∀ {A B T : CochainComplex.Plus (AbSheaf X)} (i : A ⟶ B) (t : A ⟶ T),
    QuasiIso i.hom → Mono i.hom → (∀ n, Injective (T.obj.X n)) → ∃ l : B ⟶ T, i ≫ l = t

section
open HomologicalComplex
variable {X Y : Scheme.{u}} {M : AbSheaf Y} {N : AbSheaf X}
    (R : AbSheaf Y ⥤ AbSheaf X) [R.Additive]
    [PreservesFiniteLimits R] [PreservesFiniteColimits R]
    (a : R.obj M ⟶ N)
    (J : InjectiveResolution M) (I : InjectiveResolution N)

lemma liftResolution (ext : Extension X) (monoJ : Mono J.ι') :
    ∃ l : R.mapCochainComplexPlus.obj (K J) ⟶ K I,
      R.mapCochainComplexPlus.map (augmentation J) ≫ l = move R a ≫ augmentation I := by
  let j := R.mapCochainComplexPlus.map (augmentation J)
  have hj : Mono j.hom := by
    change Mono ((R.mapHomologicalComplex (.up ℤ)).map J.ι')
    infer_instance
  refine ext j (move R a ≫ augmentation I) ?_ hj (fun n => inferInstanceAs (Injective (I.cochainComplex.X n)))
  change QuasiIso ((R.mapHomologicalComplex (.up ℤ)).map J.ι')
  infer_instance

omit [PreservesFiniteLimits R] [PreservesFiniteColimits R] in
lemma comp_zero (l : R.mapCochainComplexPlus.obj (K J) ⟶ K I)
    (hl : R.mapCochainComplexPlus.map (augmentation J) ≫ l = move R a ≫ augmentation I) :
    R.map (Torsors.inc J) ≫ l.hom.f 0 = a ≫ Torsors.inc I := by
  have he := congrArg (fun z => z.hom.f 0) hl
  change R.map (J.ι'.f 0) ≫ l.hom.f 0 = (move R a).hom.f 0 ≫ I.ι'.f 0 at he
  rw [J.ι'_f_zero,I.ι'_f_zero,move_zero] at he
  simp only [HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
    eqToIso_refl,Iso.refl_hom,Category.id_comp] at he
  exact he
end

variable {X Y : Scheme.{u}} {d : rootsDescent.{u}} {c : continuousChange.{u}} {f : Y ⟶ X}

lemma comparisonExists (ext : Extension X) [PreservesFiniteLimits (F c f)] [PreservesFiniteColimits (F c f)]
    (h : ExactUnit c f) (a : NormMap d c f 0) (J : InjectiveResolution (Gm d Y))
    (I : InjectiveResolution (Gm d X)) (monoJ : Mono J.ι') :
    Nonempty (Comparison h a J I) := by
  obtain ⟨l,hl⟩ := liftResolution (F c f) a J I ext monoJ
  let e := Slice.sectionsIso AddCommGrpCat.{u} c f
  refine ⟨⟨l.hom.f 0,l.hom.f 1,comp_zero (F c f) a J I l hl,(l.hom.comm 0 1).symm,?_⟩⟩
  intro z x hz
  have m := pushRep e h J I l (move (F c f) a) hl z x hz
  rw [move_eq] at m
  exact m

def Matching (a : NormMap d c f 0) (P : Torsor (Gm d Y)) (Q' : Torsor (Gm d X)) : Prop :=
  ∃ (ι : Type u) (V : ι → Over (topObj X)) (_ : Cech.Covers V)
    (s : ∀ j, Pts P (upstairs f V j).left) (t : ∀ j, Pts Q' (V j).left),
    ∀ i j (W : X.Etale) (r : W ⟶ (V i).left) (q : W ⟶ (V j).left),
      a.hom.app (op W) (difference P (upstairs f V) s i j ((change f).obj W)
        ((change f).map r) ((change f).map q)) = difference Q' V t i j W r q

lemma pushMatching (ext : Extension X) [PreservesFiniteLimits (F c f)] [PreservesFiniteColimits (F c f)]
    (monoJ : ∀ J : InjectiveResolution (Gm d Y), Mono J.ι')
    (h : ExactUnit c f) (a : NormMap d c f 0)
    (cl : ∀ T : Scheme.{u}, Torsor (Gm d T) → H1 (Gm d T))
    (cech : ∀ T P {ι : Type u} (V : ι → Over (topObj T)), Cech.Covers V →
      ∀ s x, CechImage (M := Gm d T) V (difference P V s) x ↔ x = cl T P)
    (P : Torsor (Gm d Y)) (Q' : Torsor (Gm d X)) (m : Matching a P Q') :
    cohom d c f h 0 a 1 (cl Y P) = cl X Q' := by
  obtain ⟨ι,V,hv,s,t,w⟩ := m
  apply (cech X Q' V hv t _).mp
  have hx := (cech Y P (upstairs f V) (covers f hv) s _).mpr rfl
  have he := push h a (fun J I => comparisonExists ext h a J I (monoJ J)) V _ _ hx
  have eq : (fun i j W r q =>
      a.hom.app (op W) (difference P (upstairs f V) s i j ((change f).obj W)
        ((change f).map r) ((change f).map q))) = difference Q' V t := by
    funext i j W r q
    exact w i j W r q
  rw [eq] at he
  exact he

end NormCech
section Equations
open TopologicalSpace SchemeFoundations
open SchemeFoundations.Specs.IntegralCurves (genericStalkMap)
open SchemeFoundations.DivisorSpecs (HasEquation)
open private finiteNormal_norm_fibre functionField_finite_of_equal_dimension from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private coheight_eq_one_of_ne_generic generic_of_map_generic order_generic_eq_zero residueDegree_comp from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private fiberOrder fiberOrder_equation equationClass_eq_of_ord_eq from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
  {k : Type u} [Field k] [IsAlgClosed k]

lemma localOrder {D : CartierDiv X} {O : X.Opens} {a : X.functionFieldˣ}
    (ha : HasEquation D O a) (x : X) (hx : x ∈ O) : orderAt D x = Scheme.ord a.val x := by
  let b := D.toMul.val ⟨x,trivial⟩
  change Scheme.ord b.out.val x = _
  rw [← fiberOrder_equation x b.out,show DivisorSpecs.equationClass x b.out = b from
    Quotient.out_eq b,show b = _ from ha ⟨x,hx⟩,fiberOrder_equation]

lemma equationPush (p : X ⟶ Spec (.of k)) [IsProper p]
    (f : Y ⟶ X) [IsFinite f] [IsDominant f]
    (hx : topologicalKrullDim X = 1) (hy : topologicalKrullDim Y = 1)
    (nx : X.IsNormal) (ny : Y.IsNormal) (D : CartierDiv Y)
    (x : X) (O : X.Opens) (ho : x ∈ O)
    (a : Y.functionFieldˣ) (b : X.functionFieldˣ)
    (ha : HasEquation D (f ⁻¹ᵁ O) a)
    (norm : letI := (genericStalkMap f).hom.toAlgebra
            b.val = Algebra.norm X.functionField a.val) :
    Scheme.ord b.val x = ∑ᶠ y : {y : Y // f y = x}, orderAt D y.val := by
  by_cases e : x = genericPoint X
  · subst x
    rw [order_generic_eq_zero]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro y
    unfold orderAt
    rw [generic_of_map_generic hy hx f y.val y.property,order_generic_eq_zero]
  let := (genericStalkMap f).hom.toAlgebra
  rw [norm,finiteNormal_norm_fibre p f ny nx (hy.trans hx.symm) x
    (coheight_eq_one_of_ne_generic hx e) a]
  apply finsum_congr
  intro y
  have hn : y.val ≠ genericPoint Y := by
    intro h
    apply e
    rw [← y.property,h,SchemeFoundations.Specs.IntegralCurves.map_genericPoint]
  have closed := IntegralCurves.isClosed_singleton_of_ne_genericPoint hy hn
  have h := congrArg (fun g : Spec (.of k) ⟶ Spec (.of k) =>
    g.residueDegree (IsLocalRing.closedPoint k)) (pointOfClosedPoint_comp (f ≫ p) y.val closed)
  rw [residueDegree_comp,pointOfClosedPoint_apply,Scheme.Hom.residueDegree_id,
    residueDegree_comp] at h
  have one : f.residueDegree y.val = 1 := Nat.eq_one_of_dvd_one
    ((dvd_mul_left _ _).trans (dvd_of_mul_right_eq _ h))
  rw [one,Nat.cast_one,one_mul,localOrder ha y.val (show f y.val ∈ O from y.property.symm ▸ ho)]

/-- On overlaps equality of the local orders suffices by normality. -/
lemma pushEquations (p : X ⟶ Spec (.of k)) [IsProper p]
    (f : Y ⟶ X) [IsFinite f] [IsDominant f]
    (hx : topologicalKrullDim X = 1) (hy : topologicalKrullDim Y = 1)
    (nx : X.IsNormal) (ny : Y.IsNormal) (D : CartierDiv Y)
    (O : X → X.Opens) (ho : ∀ x, x ∈ O x)
    (a : X → Y.functionFieldˣ) (ha : ∀ x, HasEquation D (f ⁻¹ᵁ O x) (a x)) :
    ∃ (E : CartierDiv X) (b : X → X.functionFieldˣ),
      (∀ x, HasEquation E (O x) (b x)) ∧
      (letI := (genericStalkMap f).hom.toAlgebra
       ∀ x, (b x).val = Algebra.norm X.functionField (a x).val) ∧
      ∀ x : X, orderAt E x = ∑ᶠ y : {y : Y // f y = x}, orderAt D y.val := by
  let := (genericStalkMap f).hom.toAlgebra
  have := functionField_finite_of_equal_dimension p f (hy.trans hx.symm)
  let b (x : X) := Units.mk0 (Algebra.norm X.functionField (a x).val)
    (Algebra.norm_ne_zero_iff.mpr (a x).ne_zero)
  have ord (x z : X) (hz : z ∈ O x) :
      Scheme.ord (b x).val z = ∑ᶠ y : {y : Y // f y = z}, orderAt D y.val :=
    equationPush p f hx hy nx ny D z (O x) hz (a x) (b x) (ha x) rfl
  have compat (x z : X) (hz : z ∈ O x) :
      DivisorSpecs.equationClass z (b z) = DivisorSpecs.equationClass z (b x) := by
    apply equationClass_eq_of_ord_eq nx (U := O z ⊓ O x) ⟨ho z,hz⟩
    intro t
    exact (ord z t.val t.property.1).trans (ord x t.val t.property.2).symm
  let E : CartierDiv X := Additive.ofMul ⟨fun z => DivisorSpecs.equationClass z.val (b z.val),
    fun z => ⟨O z.val,ho z.val,homOfLE le_top,b z.val,fun t => compat z.val t.val t.property⟩⟩
  have he (x : X) : HasEquation E (O x) (b x) := fun t => compat x t.val t.property
  exact ⟨E,b,he,fun _ => rfl,fun x => (localOrder (he x) x (ho x)).trans (ord x x (ho x))⟩
end Equations

section
open SchemeFoundations SchemeFoundations.DivisorSpecs
open SchemeFoundations.LineBundleSpecs (sectionMap)
open private bijective_congr fractionalFrame_bijective exists_unit_smul locallyConstant_fraction
  fractionalValue_smul fractionalValue_res fractionalModelIso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierPicard
open private isIso_sectionMap_iff from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
variable {X Y : Scheme.{u}} [IsIntegral Y]

lemma generatorEquation (D : CartierDiv Y) (O : Y.Opens) (s : FractionalSection D O)
    (hs : IsIso (sectionMap (M := associatedModule D) (U := O) ((toAssociatedModule D).app (op O) s))) :
    ∃ a : Y.functionFieldˣ, HasEquation D O a := by
  classical
  by_cases h : Nonempty O
  · let z : O := Classical.choice h
    let v := fractionalValue s z
    have localEq (x : O) : ∃ (b : Y.functionFieldˣ) (u : (Y.presheaf.stalk x.val)ˣ),
        D.toMul.val ⟨x.val,trivial⟩ = equationClass x.val b ∧
        v = (↑b⁻¹ : Y.functionField) * algebraMap (Y.presheaf.stalk x.val) Y.functionField u := by
      obtain ⟨U,hx,b,hb⟩ := CartierAndWeilDivisors.exists_equation D x.val
      let W := U ⊓ O
      have hw : HasEquation D W b := fun y => hb ⟨y.val,y.property.1⟩
      obtain ⟨t,ht,hgen⟩ := CartierAndWeilDivisors.fractionalFrame Y D W b hw
      let j : W ⟶ O := homOfLE inf_le_right
      let r : FractionalSection D W := (fractionalPresheaf D).map j.op s
      have bt : Function.Bijective (fun a : Γ(Y,W) => a • t) := by
        exact bijective_congr (fractionalFrame_bijective (𝟙 W) t hgen) (fun _ => rfl)
      obtain ⟨u,hu⟩ := exists_unit_smul r t (fractionalFrame_bijective j s hs) bt
      let y : W := ⟨x.val,hx,x.property⟩
      refine ⟨b,Units.map (Y.presheaf.germ W x.val y.property).hom.toMonoidHom u,hw y,?_⟩
      calc
        v = fractionalValue s (j y) := locallyConstant_fraction _ s.val.property z _
        _ = fractionalValue r y := (fractionalValue_res j s y).symm
        _ = sectionInField y u * (↑b⁻¹ : Y.functionField) := by rw [← hu,fractionalValue_smul,ht]
        _ = _ := mul_comm _ _
    obtain ⟨b,u,_,e⟩ := localEq z
    have nz : v ≠ 0 := e ▸ mul_ne_zero (b⁻¹).ne_zero (u.isUnit.map _).ne_zero
    let g := Units.mk0 v nz
    refine ⟨g⁻¹,?_⟩
    intro x
    obtain ⟨b,u,hb,hu⟩ := localEq x
    let t := Units.map (algebraMap (Y.presheaf.stalk x.val) Y.functionField).toMonoidHom u
    have hg : g = b⁻¹ * t := Units.ext hu
    rw [hb,hg,mul_inv_rev,inv_inv,map_mul]
    have one : equationClass x.val t = 1 :=
      (QuotientGroup.eq_one_iff t).mpr ⟨u,rfl⟩
    rw [map_inv,one,inv_one]
    exact (one_mul (equationClass x.val b)).symm
  · exact ⟨1,fun x => (h ⟨x⟩).elim⟩

lemma equationsOver (triv : Specs.GeoVolumeTwo.FiniteLineTrivialization.trivialize.{u})
    (f : Y ⟶ X) [IsFinite f] (D : CartierDiv Y) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (a : Y.functionFieldˣ), HasEquation D (f ⁻¹ᵁ U) a := by
  let L : GeoVolumeTwo.LineBundle Y := ⟨associatedModule D,CartierAndWeilDivisors.associatedLine Y D⟩
  obtain ⟨U,hx,s,hs⟩ := triv f L x
  let W := f ⁻¹ᵁ U
  obtain ⟨t,ht⟩ := (ConcreteCategory.bijective_of_isIso ((fractionalModelIso D).hom.app W)).surjective s
  refine ⟨U,hx,generatorEquation D W t ?_⟩
  change IsIso (sectionMap (M := associatedModule D) (U := W) ((fractionalModelIso D).hom.app W t))
  rw [ht]
  exact (isIso_sectionMap_iff _).mpr hs
end

open Low
section
variable {C D : Type (u+1)} [Category.{u+1} C] [Category.{u+1} D]
  [Abelian C] [Abelian D] [EnoughInjectives C]
  (L : C ⥤ D) [L.Additive] (h : IsIso L.rightDerivedFunctorPlusUnit)

def down {M : C} {N : D} (a : L.obj M ⟶ N) :
    (derive L).obj (one M) ⟶ one N :=
  (onSingle L h M).hom ≫ (singleFunctor D 0).map a

lemma square {M M' : C} {N N' : D} (i : M ⟶ M') (j : N ⟶ N')
    (a : L.obj M ⟶ N) (b : L.obj M' ⟶ N')
    (w : L.map i ≫ b = a ≫ j) :
    (derive L).map ((singleFunctor C 0).map i) ≫ down L h b =
      down L h a ≫ (singleFunctor D 0).map j := by
  unfold down
  rw [← Category.assoc, EtaLowEdge.oneNat, Category.assoc, Category.assoc,
    ← Functor.map_comp, w, Functor.map_comp]

attribute [local instance] EtaLowEdge.fullOne EtaLowEdge.faithfulOne

lemma cancelDown {M M' : C} {N : D} (i : M ⟶ M') [Epi (L.map i)]
    (a b : (derive L).obj (one M') ⟶ one N)
    (w : (derive L).map ((singleFunctor C 0).map i) ≫ a =
      (derive L).map ((singleFunctor C 0).map i) ≫ b)
    (hu : IsIso L.rightDerivedFunctorPlusUnit) : a = b := by
  let S := singleFunctor D 0
  let e := onSingle L hu M'
  let x := S.preimage (e.inv ≫ a)
  let y := S.preimage (e.inv ≫ b)
  have hx : a = down L hu x := by simp [down,x,S,e]
  have hy : b = down L hu y := by simp [down,y,S,e]
  rw [hx,hy] at w ⊢
  unfold down at w
  rw [← Category.assoc, ← Category.assoc, EtaLowEdge.oneNat, Category.assoc,
    Category.assoc, ← Functor.map_comp, ← Functor.map_comp] at w
  have eq := S.map_injective ((cancel_epi (onSingle L hu M).hom).mp w)
  rw [(cancel_epi (L.map i)).mp eq]

lemma triangles {S : ShortComplex C} {T : ShortComplex D}
    (s : S.ShortExact) (t : T.ShortExact) [Epi (L.map S.g)]
    (a : L.obj S.X₁ ⟶ T.X₁) (b : L.obj S.X₂ ⟶ T.X₂) (r : L.obj S.X₃ ⟶ T.X₃)
    (w : L.map S.f ≫ b = a ≫ T.f) (v : L.map S.g ≫ r = b ≫ T.g) :
    ∃ φ : (derive L).mapTriangle.obj (triangle s) ⟶ triangle t,
      φ.hom₁ = down L h a ∧ φ.hom₃ = down L h r := by
  have hs := (derive L).map_distinguished _ ((EtaDerived.exactness.{u,u+1} _).1 s)
  have ht := (EtaDerived.exactness.{u,u+1} _).1 t
  have e := square L h S.f T.f a b w
  obtain ⟨m,hm,he⟩ := complete_distinguished_triangle_morphism _ _ hs ht _ _ e
  exact ⟨⟨_,_,m,e,hm,he⟩,rfl,cancelDown L S.g _ _ (hm.trans (square L h S.g T.g b r v).symm) h⟩

lemma delta (G : DerivedCategory.Plus D ⥤ DerivedCategory.Plus AddCommGrpCat.{u})
    (J : DerivedCategory.Plus C ⥤ DerivedCategory.Plus AddCommGrpCat.{u})
    [G.CommShift ℤ] [J.CommShift ℤ]
    (i : J ≅ derive L ⋙ G) [NatTrans.CommShift i.hom ℤ]
    {T : Triangle (DerivedCategory.Plus C)} {U : Triangle (DerivedCategory.Plus D)}
    (φ : (derive L).mapTriangle.obj T ⟶ U) :
    (homologyFunctor AddCommGrpCat.{u} 1).map (i.hom.app T.obj₃ ≫ G.map φ.hom₃) ≫
      (homologyFunctor AddCommGrpCat.{u} 0).homologySequenceδ (G.mapTriangle.obj U) 1 2 rfl =
    (homologyFunctor AddCommGrpCat.{u} 0).homologySequenceδ (J.mapTriangle.obj T) 1 2 rfl ≫
      (homologyFunctor AddCommGrpCat.{u} 2).map (i.hom.app T.obj₁ ≫ G.map φ.hom₁) := by
  let ψ := (Functor.mapTriangleIso i).hom.app T ≫
    (Functor.mapTriangleCompIso (derive L) G).hom.app T ≫ G.mapTriangle.map φ
  have e := (homologyFunctor AddCommGrpCat.{u} 0).homologySequenceδ_naturality ψ 1 2 rfl
  have a : ψ.hom₁ = i.hom.app T.obj₁ ≫ G.map φ.hom₁ := by
    change i.hom.app _ ≫ 𝟙 _ ≫ G.map _ = _
    rw [Category.id_comp]
  have b : ψ.hom₃ = i.hom.app T.obj₃ ≫ G.map φ.hom₃ := by
    change i.hom.app _ ≫ 𝟙 _ ≫ G.map _ = _
    rw [Category.id_comp]
  rw [a,b] at e
  exact e
end

variable {X Y : Scheme.{u}} {d : rootsDescent.{u}} {c : continuousChange.{u}}
  {f : Y ⟶ X} {l : ℕ}

lemma powerSquare (a : NormMap d c f 0) (l : ℕ) :
    (F c f).map (kummerPower d Y l) ≫ a = a ≫ kummerPower d X l := by
  have eq (T : Scheme.{u}) : kummerPower d T l = l • 𝟙 (Gm d T) := by
    ext U x
    rfl
  rw [eq, eq, Functor.map_nsmul, CategoryTheory.Functor.map_id]
  simp

lemma boundaryNorm [PreservesFiniteColimits (F c f)] (h : ExactUnit c f)
    (a : NormMap d c f 0) (b : NormMap d c f l)
    (w : (F c f).map (kummerIn d Y l) ≫ a = b ≫ kummerIn d X l)
    {u₁ u₂} (s : (Sequence d Y l u₁).ShortExact) (t : (Sequence d X l u₂).ShortExact) :
    cohom d c f h 0 a 1 ≫ boundary d X l t =
      boundary d Y l s ≫ cohom d c f h l b 2 := by
  have := s.epi_g
  obtain ⟨φ,hb,ha⟩ := triangles (F c f) h s t b a a w (powerSquare a l)
  let i := Slice.sectionsIso AddCommGrpCat.{u} c f
  obtain ⟨sys⟩ := (EtaDerived.systems.2.2.2 c).1
  have := sys.inj f
  obtain ⟨hi,hs⟩ := EtaDerived.compIso i
  have : NatTrans.CommShift (asIso (comparison i)).hom ℤ := hs
  have e := delta (F c f) (RGamma AddCommGrpCat.{u} X) (RGamma AddCommGrpCat.{u} Y)
    (asIso (comparison i)) φ
  rw [ha,hb] at e
  exact e

lemma traceNorm {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
    (e : ∀ T : Scheme.{u}, Pic T ≃ H1 (Gm d T))
    (a : H1 (Gm d Y) ⟶ H1 (Gm d X)) (b : Top d Y l ⟶ Top d X l)
    (deg : ∀ L : LineBundle Y, ∃ M : LineBundle X,
      a (e Y (picClass L)) = e X (picClass M) ∧
      lineBundleDegree p M = lineBundleDegree (f ≫ p) L)
    (comm : ∀ u₁ u₂ (s : (Sequence d Y l u₁).ShortExact) (t : (Sequence d X l u₂).ShortExact),
      a ≫ boundary d X l t = boundary d Y l s ≫ b)
    (tx : Eqv d X l) (ty : Eqv d Y l)
    (hx : Normalized d X l e p tx) (hy : Normalized d Y l e (f ≫ p) ty) :
    IsIso b ∧ ∀ z, tx (b z) = ty z := by
  obtain ⟨w,t,_,_,nx⟩ := hx
  obtain ⟨v,s,sur,_,ny⟩ := hy
  have law (z : Top d Y l) : tx (b z) = ty z := by
    obtain ⟨x,rfl⟩ := sur z
    obtain ⟨y,rfl⟩ := (e Y).surjective x
    obtain ⟨L,rfl⟩ : ∃ L : LineBundle Y, picClass L = y :=
      Quotient.exists_rep (s := SchemeFoundations.LineBundleSpecs.lineBundleIso _) y
    obtain ⟨M,hm,hd⟩ := deg L
    have eq := ConcreteCategory.congr_hom (comm v w s t) (e Y (picClass L))
    simp only [AddCommGrpCat.comp_apply] at eq
    rw [← eq,hm,nx,ny,hd]
  refine ⟨(ConcreteCategory.isIso_iff_bijective b).mpr ⟨?_,?_⟩,law⟩
  · intro x y he
    apply ty.injective
    rw [← law, ← law, he]
  · intro y
    obtain ⟨x,hx⟩ := ty.surjective (tx y)
    exact ⟨x, tx.injective ((law x).trans hx)⟩

/-- The power square restricts the norm to the Kummer kernel. -/
lemma restrictNorm (a : NormMap d c f 0)
    {w : kummerIn d X l ≫ kummerPower d X l = 0}
    (t : (Sequence d X l w).ShortExact)
    (v : kummerIn d Y l ≫ kummerPower d Y l = 0) :
    ∃ b : NormMap d c f l, (F c f).map (kummerIn d Y l) ≫ a = b ≫ kummerIn d X l := by
  let m := (F c f).map (kummerIn d Y l) ≫ a
  have z : m ≫ kummerPower d X l = 0 := by
    unfold m
    rw [Category.assoc, ← powerSquare, ← Category.assoc, ← Functor.map_comp, v,
      Functor.map_zero, zero_comp]
  exact ⟨t.fIsKernel.lift (KernelFork.ofι m z),
    (t.fIsKernel.fac (KernelFork.ofι m z) WalkingParallelPair.zero).symm⟩

def forgetExponent (l : ℕ) (T : Scheme.{u}) : Roots l T →+ Roots 0 T :=
  (Subgroup.inclusion (show rootsOfUnity l Γ(T, ⊤) ≤ rootsOfUnity 0 _ from
    fun x _ => (mem_rootsOfUnity _ _).mpr (pow_zero x))).toAdditive

lemma sheetRestriction (a : NormMap d c f 0) (b : NormMap d c f l)
    (ha : SheetSum d c f 0 a)
    (w : (F c f).map (kummerIn d Y l) ≫ a = b ≫ kummerIn d X l) :
    SheetSum d c f l b := by
  intro U I _ i hi hinj hsur x
  have inj : Function.Injective (forgetExponent l U.left) := by
    intro r s e
    apply Additive.toMul.injective
    exact Subtype.ext (congrArg (fun z : Roots 0 U.left => z.toMul.val) e)
  apply inj
  rw [map_sum]
  have ew := congrArg (fun m => m.hom.app (Opposite.op U)) w
  have e := ConcreteCategory.congr_hom ew x
  change (show Roots 0 U.left from a.hom.app (Opposite.op U) (forgetExponent l _ x)) =
    forgetExponent l U.left (b.hom.app (Opposite.op U) x) at e
  rw [← e,ha U I i hi hinj hsur]
  exact Finset.sum_congr rfl fun _ _ => rfl

/-- Reduction to the norm of line bundles. No condition on the degree of the cover
relative to the coefficient prime occurs in the reduction. -/
theorem ofNorm [PreservesFiniteLimits (F c f)] [PreservesFiniteColimits (F c f)]
    {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
    [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (e : ∀ T : Scheme.{u}, Pic T ≃ H1 (Gm d T))
    (a : NormMap d c f 0) (ha : SheetSum d c f 0 a)
    (hn : NormPic d c f e (EtaDerived.exactUnit (F c f)) a p)
    (tx : Eqv d X l) (ty : Eqv d Y l)
    (hx : Normalized d X l e p tx) (hy : Normalized d Y l e (f ≫ p) ty) :
    Conclusion d c f e p l := by
  obtain ⟨sys⟩ := (EtaDerived.systems.2.2.2 c).1
  have := sys.inj f
  have hi : CompIso c f := (EtaDerived.compIso (Slice.sectionsIso AddCommGrpCat.{u} c f)).1
  have h : ExactUnit c f := EtaDerived.exactUnit (F c f)
  have t := hx.choose_spec.choose
  have v := hy.choose
  obtain ⟨b,w⟩ := restrictNorm a t v
  have comm := fun u₁ u₂ s t => boundaryNorm h a b w (u₁ := u₁) (u₂ := u₂) s t
  have deg (L : LineBundle Y) := (hn L).imp fun _ hm => And.intro hm.1 hm.2.1
  obtain ⟨iso,law⟩ := traceNorm (f := f) p e _ _ deg comm tx ty hx hy
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,hi,h,a,b,ha,
    sheetRestriction a b ha w,w,powerSquare a l,hn,comm,iso,tx,ty,hx,hy,law⟩

section
open SchemeFoundations TopologicalSpace
open SchemeFoundations.CartierWeilComparison (toWeil)
open private order_generic_eq_zero residueDegree_comp finsum_eq_finsum_fibres from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private fiberOrder fiberOrder_equation from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison

variable {k : Type u} [Field k] [IsAlgClosed k]
  [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y] [IsLocallyNoetherian Y]

lemma orderSupport [CompactSpace X] (D : CartierDiv X) :
    (orderAt D).HasFiniteSupport := by
  apply (toWeil X D).val.finite_support.subset
  intro x hx hz
  apply hx
  let a := D.toMul.val ⟨x,trivial⟩
  change (fiberOrder x a).toAdd = 0 at hz
  change Scheme.ord a.out.val x = 0
  rw [← fiberOrder_equation x a.out, show DivisorSpecs.equationClass x a.out = a from Quotient.out_eq a]
  exact hz

lemma unweighted (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (hd : topologicalKrullDim X = 1) (D : CartierDiv X) :
    cartierDegree p D = ∑ᶠ x, orderAt D x := by
  apply finsum_congr
  intro x
  change p.residueDegree x • orderAt D x = orderAt D x
  by_cases e : x = genericPoint X
  · subst x
    unfold orderAt
    rw [order_generic_eq_zero,smul_zero]
  have hx := IntegralCurves.isClosed_singleton_of_ne_genericPoint hd e
  have hp := congrArg (fun g : Spec (.of k) ⟶ Spec (.of k) =>
    g.residueDegree (IsLocalRing.closedPoint k)) (pointOfClosedPoint_comp p x hx)
  rw [residueDegree_comp,pointOfClosedPoint_apply,Scheme.Hom.residueDegree_id] at hp
  rw [show p.residueDegree x = 1 from Nat.eq_one_of_dvd_one ⟨_,hp.symm⟩,one_smul]

lemma degreePush [CompactSpace Y] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    [LocallyOfFiniteType f] (hx : topologicalKrullDim X = 1) (hy : topologicalKrullDim Y = 1)
    (D : CartierDiv Y) (E : CartierDiv X)
    (he : ∀ x : X, orderAt E x = ∑ᶠ y : {y : Y // f y = x}, orderAt D y.val) :
    cartierDegree p E = cartierDegree (f ≫ p) D := by
  rw [unweighted p hx, unweighted (f ≫ p) hy, finsum_eq_finsum_fibres f _ (orderSupport D)]
  exact finsum_congr he
end

lemma normPicOfOrders {k : Type u} [Field k] [IsAlgClosed k]
    [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (p : X ⟶ Spec (.of k)) [IsProper p] [IsFinite f]
    (hx : IsIntegralCurve p) (hy : IsIntegralCurve (f ≫ p))
    (cmp : Specs.GeoVolumeTwo.CurveDegree.comparison.{u})
    (e : ∀ T : Scheme.{u}, Pic T ≃ H1 (Gm d T))
    (h : ExactUnit c f) (a : NormMap d c f 0)
    (law : ∀ L : LineBundle Y, ∃ M : LineBundle X,
      cohom d c f h 0 a 1 (e Y (picClass L)) = e X (picClass M) ∧
      ∀ D : CartierDiv Y, Nonempty (associatedModule D ≅ L.val) →
        ∃ E : CartierDiv X, Nonempty (associatedModule E ≅ M.val) ∧
          ∀ x : X, orderAt E x = ∑ᶠ y : {y : Y // f y = x}, orderAt D y.val) :
    NormPic d c f e h a p := by
  intro L
  obtain ⟨M,hm,orders⟩ := law L
  refine ⟨M,hm,?_,orders⟩
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (f ≫ p)
  obtain ⟨D,hd⟩ := SchemeFoundations.CartierPicard.representsLineBundles Y L
  obtain ⟨E,he,eq⟩ := orders D hd
  rw [cmp p hx E M he,cmp (f ≫ p) hy D L hd]
  exact degreePush p hx.2.2.2 hy.2.2.2 D E eq

section
open TopologicalSpace
local instance (Z : Scheme.{u}) : PartialOrder Z := specializationOrder Z

lemma coverDimension (g : Y ⟶ X) [IsFinite g] [AlgebraicGeometry.Etale g]
    [ConnectedSpace X] [ConnectedSpace Y] (hx : topologicalKrullDim X = 1) :
    topologicalKrullDim Y = 1 := by
  have sur : Function.Surjective g := Set.range_eq_univ.mp
    (IsClopen.eq_univ ⟨g.isClosedMap.isClosed_range,g.isOpenMap.isOpen_range⟩
      (Set.range_nonempty _))
  have strict : StrictMono g := by
    intro a b hab
    refine lt_of_le_of_ne (Specializes.map hab.le g.continuous) fun e => hab.ne ?_
    exact ((g.isDiscrete_preimage_singleton (g a)).eq_of_specializes hab.le e.symm rfl).symm
  have dx : Order.krullDim X = 1 :=
    (Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))).symm.trans hx
  change Order.krullDim (IrreducibleCloseds Y) = 1
  rw [Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := Y))]
  refine le_antisymm ((Order.krullDim_le_of_strictMono _ strict).trans_eq dx)
    (Order.one_le_krullDim_iff.mpr ?_)
  obtain ⟨x,z,hxz⟩ := Order.one_le_krullDim_iff.mp dx.ge
  obtain ⟨b,rfl⟩ := sur z
  obtain ⟨a,ha,e⟩ := g.isClosedMap.specializingMap (show g b ⤳ x from hxz.le)
  exact ⟨a,b,lt_of_le_of_ne ha fun h => hxz.ne (e.symm.trans (congrArg g h))⟩
end

open GeoVolumeTwo.Etale.Picard

/-- The geometric comparison expressed using the Čech normalization
of the Picard isomorphism. -/
def ProductLaw : Prop :=
  ∀ (d : rootsDescent.{u}) (e : ∀ X : Scheme.{u}, Pic X ≃ H1 (Gm d X))
    (cl : ∀ X : Scheme.{u}, Torsor (Gm d X) → H1 (Gm d X)),
    (∀ X, Function.Surjective (cl X)) →
    (∀ X P L, Bases P L ↔ cl X P = e X (picClass L)) →
    (∀ X P {ι : Type u} (V : ι → Over (topObj X)), Cech.Covers V →
      ∀ s h, CechImage (M := Gm d X) V (difference P V s) h ↔ h = cl X P) →
    ∀ (c : continuousChange.{u}) {k : Type u} [Field k] [IsAlgClosed k]
      {X Y : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
      [IsIntegral Y] [IsLocallyNoetherian Y]
      (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p], IsIntegralCurve p →
      ∀ (f : Y ⟶ X) [IsFinite f] [AlgebraicGeometry.Etale f], IsIntegralCurve (f ≫ p) →
      ∀ h : ExactUnit c f, ∃ a : NormMap d c f 0, SheetSum d c f 0 a ∧
        ∀ L : LineBundle Y, ∃ M : LineBundle X,
          cohom d c f h 0 a 1 (e Y (picClass L)) = e X (picClass M) ∧
          ∀ D : CartierDiv Y, Nonempty (associatedModule D ≅ L.val) →
            ∃ E : CartierDiv X, Nonempty (associatedModule E ≅ M.val) ∧
              ∀ x : X, orderAt E x = ∑ᶠ y : {y : Y // f y = x}, orderAt D y.val

theorem reduce (tr : Specs.GeoVolumeTwo.EtaTrace.result.{u})
    (finite : Specs.GeoVolumeTwo.ETA03.groups.{u})
    (cmp : Specs.GeoVolumeTwo.CurveDegree.comparison.{u}) (prod : ProductLaw.{u}) :
    Specs.GeoVolumeTwo.EtaTransfer.result.{u} := by
  intro d
  obtain ⟨e,cl,sur,bases,cech,_,trace⟩ := tr d
  refine ⟨e,cl,sur,bases,cech,?_⟩
  intro c k _ _ X Y p _ _ _ hd f _ _ _ l hl hu
  have dy := coverDimension f hd
  obtain ⟨ix,_,tx⟩ := trace p hd
  obtain ⟨iy,_,ty⟩ := trace (f ≫ p) dy
  obtain ⟨t,ht,_⟩ := (tx l hl hu).2
  obtain ⟨r,hr,_⟩ := (ty l hl hu).2
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := LocallyOfFiniteType.isLocallyNoetherian (f ≫ p)
  have hx : IsIntegralCurve p := ⟨ix,inferInstance,inferInstance,hd⟩
  have hy : IsIntegralCurve (f ≫ p) := ⟨iy,inferInstance,inferInstance,dy⟩
  obtain ⟨lim,colim,_⟩ := finite c f
  have h := EtaDerived.exactUnit (F c f)
  obtain ⟨a,ha,law⟩ := prod d e cl sur bases cech c p hx f hy h
  exact ofNorm p e a ha (normPicOfOrders p hx hy cmp e h a law) t r ht hr
open SchemeFoundations.DivisorSpecs (HasEquation)
open SchemeFoundations.Specs.IntegralCurves (genericStalkMap)

/-- The comparison of bases on charts admitting a single equation on the
whole inverse image. The divisors and the sheaf norm are constructed separately. -/
def TransitionLaw : Prop :=
  ∀ (d : rootsDescent.{u}) (c : continuousChange.{u})
    {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p], IsIntegralCurve p →
    ∀ (f : Y ⟶ X) [IsFinite f] [AlgebraicGeometry.Etale f] [IsDominant f],
    IsIntegralCurve (f ≫ p) →
    ∀ a : NormMap d c f 0, SheetSum d c f 0 a →
    ∀ (D : CartierDiv Y) (E : CartierDiv X) (O : X → X.Opens),
    (∀ x, x ∈ O x) →
    ∀ (g : X → Y.functionFieldˣ) (b : X → X.functionFieldˣ),
    (∀ x, HasEquation D (f ⁻¹ᵁ O x) (g x)) →
    (∀ x, HasEquation E (O x) (b x)) →
    (letI := (genericStalkMap f).hom.toAlgebra
     ∀ x, (b x).val = Algebra.norm X.functionField (g x).val) →
    ∀ (L : LineBundle Y) (M : LineBundle X), Nonempty (associatedModule D ≅ L.val) →
      Nonempty (associatedModule E ≅ M.val) →
      ∀ (P : Torsor (Gm d Y)) (Q' : Torsor (Gm d X)), Bases P L → Bases Q' M →
        NormCech.Matching a P Q'

theorem ofTransitions (finite : Specs.GeoVolumeTwo.ETA03.groups.{u})
    (normal : ∀ {k : Type u} [Field k] [IsAlgClosed k] {T : Scheme.{u}}
      (p : T ⟶ Spec (.of k)) [Smooth p] [ConnectedSpace T],
      topologicalKrullDim T = 1 → IsIntegral T ∧ T.IsNormal)
    (ext : ∀ X, NormCech.Extension.{u} X)
    (monoJ : ∀ {T : Scheme.{u}} {M : AbSheaf T} (J : InjectiveResolution M), Mono J.ι')
    (trans : TransitionLaw.{u}) : ProductLaw.{u} := by
  intro d e cl sur bases cech c k _ _ X Y _ _ _ _ p _ _ hx f _ _ hy h
  obtain ⟨lim,colim,_⟩ := finite c f
  have : IsDominant f := ⟨f.isOpenMap.denseRange_of_isPreirreducibleSpace⟩
  obtain ⟨a,ha,_⟩ := Sheets.norm d c f
  refine ⟨a,ha,?_⟩
  intro L
  have nx := (normal p hx.2.2.2).2
  have ny := (normal (f ≫ p) hy.2.2.2).2
  have aux (D : CartierDiv Y) (hd : Nonempty (associatedModule D ≅ L.val)) :
      ∃ (M : LineBundle X) (E : CartierDiv X), Nonempty (associatedModule E ≅ M.val) ∧
        cohom d c f h 0 a 1 (e Y (picClass L)) = e X (picClass M) ∧
        ∀ x : X, orderAt E x = ∑ᶠ y : {y : Y // f y = x}, orderAt D y.val := by
    choose O ho g hg using equationsOver FiniteLineTrivialization.trivialize f D
    obtain ⟨E,b,hb,norm,ord⟩ := pushEquations p f hx.2.2.2 hy.2.2.2 nx ny D O ho g hg
    let M : LineBundle X := ⟨associatedModule E,
      SchemeFoundations.CartierAndWeilDivisors.associatedLine X E⟩
    have he : Nonempty (associatedModule E ≅ M.val) := ⟨Iso.refl _⟩
    refine ⟨M,E,he,?_,ord⟩
    obtain ⟨P,hP⟩ := sur Y (e Y (picClass L))
    obtain ⟨Q',hQ⟩ := sur X (e X (picClass M))
    have match' := trans d c p hx f hy a ha D E O ho g b hg hb norm L M hd he P Q'
      ((bases Y P L).mpr hP) ((bases X Q' M).mpr hQ)
    rw [← hP,← hQ]
    exact NormCech.pushMatching (ext X) monoJ h a cl cech P Q' match'
  obtain ⟨D,hd⟩ := SchemeFoundations.CartierPicard.representsLineBundles Y L
  obtain ⟨M,_,_,hm,_⟩ := aux D hd
  refine ⟨M,hm,?_⟩
  intro D' hd'
  obtain ⟨N,E,⟨i⟩,hn,he⟩ := aux D' hd'
  have eq := (e X).injective (hn.symm.trans hm)
  obtain ⟨j⟩ : Nonempty (N.val ≅ M.val) :=
    Quotient.exact (s := SchemeFoundations.LineBundleSpecs.lineBundleIso X) eq
  exact ⟨E,⟨i ≪≫ j⟩,he⟩

/-- The product on sheets is the generic norm on units. Applying this on
overlaps of the equation charts identifies the two Čech representatives. -/
theorem transitions : TransitionLaw.{u} := by
  intro d c k _ _ X Y _ _ _ _ p _ _ hx f _ _ _ hy a ha
  exact EtaNormTransitions.comparison d c p hx f hy a
    (EtaSheetFieldNorm.comparison d c p hx f hy a ha)

/-- Transfer for a connected finite étale cover preserves the degree traces. -/
theorem result : Specs.GeoVolumeTwo.EtaTransfer.result.{u} := by
  apply reduce EtaTrace.result ETA03.groups CurveDegree.comparison
  refine ofTransitions ETA03.groups ?_ ?_ ?_ transitions
  · intro k _ _ T p _ _ hd
    exact CurveModel.smoothIntegral p hd
  · intro X A B T i t
    exact EtaPic.extend_to_injective i t
  · intro T M J
    exact EtaPic.mono_augmentation J

end GeoVolumeTwo.EtaTransfer
