import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCechCup
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaTorsorCoh
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaForget
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaMiddleHOne
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaMiddleNerve
open AlgebraicGeometry CategoryTheory Limits GeoVolumeTwo.Etale
open GeoVolumeTwo.Etale.Cup GeoVolumeTwo.Etale.CechCup GeoVolumeTwo.Etale.Torsors
open DerivedCategory.Plus
universe u
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] HasDerivedCategory.standard GeoVolumeTwo.Etale.tensorW
  Sheaf.monoidalCategory Sheaf.symmetricCategory Cech.coproducts

open Category Preadditive Opposite MonoidalCategory HomologicalComplex
open GeoVolumeTwo.Etale.MiddleNerve
namespace GeoVolumeTwo.Etale.MiddleHOne

section
variable {B : Type*} [Category* B] [Abelian B] {E : ShortComplex B}
  {J K : B} {i : E.X₁ ⟶ J} {d : J ⟶ K}
  {g : E.X₂ ⟶ J} {r : E.X₃ ⟶ K}

/-- If the kernel of d is identified with the kernel of the quotient E.g,
then the square with sides g and r detects which sections lift. First lift
after an epi refinement, then correct the discrepancy in the common kernel. -/
lemma liftSquare (s : E.ShortExact) [Mono i] (w : E.f ≫ g = i) (v : g ≫ d = E.g ≫ r)
    (hg : ∀ {T : B} (a : T ⟶ J), a ≫ d = 0 → ∃ b, b ≫ i = a)
    {T : B} (x : T ⟶ E.X₃) (y : T ⟶ J) (h : x ≫ r = y ≫ d) :
    ∃ z, z ≫ E.g = x := by
  have := s.epi_g
  have := s.mono_f
  obtain ⟨T',p,_,a,ha⟩ := surjective_up_to_refinements_of_epi E.g x
  obtain ⟨b,hb⟩ := hg (p ≫ y - a ≫ g) (by
    rw [sub_comp, assoc, ← h, ← assoc, ha, assoc, assoc, v, sub_self])
  let z := a + b ≫ E.f
  have z₁ : z ≫ E.g = p ≫ x := by simp [z,ha]
  have z₂ : z ≫ g = p ≫ y := by rw [show z = _ from rfl, add_comp, assoc,w,hb,add_sub_cancel]
  obtain ⟨l,hl⟩ := (ShortComplex.exact_kernel p).desc' z (by
    change kernel.ι p ≫ z = 0
    obtain ⟨c,hc⟩ := s.exact.lift' (kernel.ι p ≫ z) (by rw [assoc,z₁,kernel.condition_assoc,zero_comp])
    have hc' : c = 0 := by
      rw [← cancel_mono i, zero_comp, ← w, ← assoc, hc, assoc,z₂,kernel.condition_assoc,zero_comp]
    rw [← hc,hc',zero_comp])
  exact ⟨l, by rw [← cancel_epi p, ← assoc, show p ≫ l = z from hl, z₁]⟩
end

section
variable {X : Scheme.{u}} {M : AbSheaf X} (I : InjectiveResolution M)
lemma liftInc {T : AbSheaf X} (a : T ⟶ I.cochainComplex.X 0)
    (ha : a ≫ I.cochainComplex.d 0 1 = 0) : ∃ b, b ≫ Torsors.inc I = a := by
  rw [I.cochainComplex_d 0 1 0 1 rfl rfl,← assoc,← assoc] at ha
  obtain ⟨b,hb⟩ := I.exact₀.lift' (a ≫ (I.cochainComplexXIso 0 0 rfl).hom) (by
    rw [← cancel_mono (I.cochainComplexXIso 1 1 rfl).inv,zero_comp]
    exact ha)
  refine ⟨b, ?_⟩
  rw [Torsors.inc,← assoc,show b ≫ I.ι.f 0 = _ from hb,assoc,Iso.hom_inv_id,comp_id]
end

lemma prebij {B : Type*} [Category* B] {A A' : B} (e : A ≅ A') (Z : B) :
    Function.Bijective (fun x : A ⟶ Z => e.inv ≫ x) := by
  simpa only [Iso.homCongr_apply,Iso.refl_hom,comp_id] using
    (show Function.Bijective (fun x => e.homCongr (Iso.refl Z) x) from (e.homCongr _).bijective)

lemma eval_add (R : Type u) [Field R] {K : DerivedCategory.Plus (ModuleCat.{u} R)}
    (x y : generator R 0 ⟶ K) :
    evalPlus R 0 (x+y) = evalPlus R 0 x + evalPlus R 0 y := by
  have h : (x+y).hom = x.hom + y.hom := rfl
  unfold evalPlus evaluate
  rw [h,CategoryTheory.Functor.map_add,comp_add,comp_add]
  rfl

section
open GeoVolumeTwo.EtaCech (freeAdj)
open Functor.OplaxMonoidal
section
variable {X : Scheme.{u}}
def terminal (X : Scheme.{u}) : IsTerminal (topObj X) :=
  IsTerminal.ofUniqueHom (fun Y => MorphismProperty.Over.homMk Y.hom (comp_id _) trivial)
    (by
      intro Y f
      apply MorphismProperty.Over.Hom.ext
      simpa using MorphismProperty.Over.w f)

variable (R : Type u) [Field R] {A B : ModSheaf X R}
abbrev un (X : Scheme.{u}) := Coefficients.drop R X
abbrev line (X : Scheme.{u}) := (lin R X).obj (yoneda.obj (topObj X))

def unitMap (X : Scheme.{u}) : line R X ⟶ 𝟙_ (ModSheaf X R) :=
  (lin R X).map (CartesianMonoidalCategory.toUnit (yoneda.obj (topObj X))) ≫ η (lin R X)

instance unitIso (X : Scheme.{u}) : IsIso (unitMap R X) := by
  have hy := IsTerminal.isTerminalObj yoneda _ (terminal X)
  have hu := CartesianMonoidalCategory.isTerminalTensorUnit (C := X.Etaleᵒᵖ ⥤ Type u)
  have hi : IsIso (CartesianMonoidalCategory.toUnit (yoneda.obj (topObj X))) := by
    rw [hu.hom_ext (CartesianMonoidalCategory.toUnit (yoneda.obj (topObj X))) (hy.uniqueUpToIso hu).hom]
    infer_instance
  unfold unitMap
  infer_instance

/-- Evaluate a map out of the tensor unit on the generator at the terminal
object. The map from the linearized representable is the same one used by aug. -/
def readSec (q : 𝟙_ (ModSheaf X R) ⟶ A) : Sec ((un R X).obj A) (topObj X) :=
  yonedaEquiv ((freeAdj (ModuleCat.adj R) X).homEquiv _ A (unitMap R X ≫ q))

lemma read_map (q : 𝟙_ (ModSheaf X R) ⟶ A) (f : A ⟶ B) :
    readSec R (q ≫ f) = ((un R X).map f).hom.app _ (readSec R q) := by
  unfold readSec
  rw [← assoc,(freeAdj (ModuleCat.adj R) X).homEquiv_naturality_right,yonedaEquiv_comp]
  rfl

lemma read_sub (p q : 𝟙_ (ModSheaf X R) ⟶ A) :
    readSec R (p-q) = readSec R p - readSec R q := by
  unfold readSec
  rw [comp_sub]
  rfl

lemma read_bij (A : ModSheaf X R) : Function.Bijective (readSec R (A := A)) :=
  yonedaEquiv.bijective.comp (((freeAdj (ModuleCat.adj R) X).homEquiv _ A).bijective.comp
    (prebij (asIso (unitMap R X)).symm A))
end

open AlgebraicTopology SimplexCategory
open scoped Simplicial
section
variable {X : Scheme.{u}} {ι : Type u} (V : ι → Over (topObj X))
  {W : X.Etale} (R : Type u) [Field R] {A : ModSheaf X R}
abbrev vertex (i : ι) : Fin 1 → ι := fun _ => i
abbrev edge (i j : ι) : Fin 2 → ι := ![i,j]
def point (i : ι) : (V i).left ⟶ Cech.intersection V 0 (vertex i) :=
  (Pi.lift (f := V ∘ vertex i) (fun _ => 𝟙 (V i))).left

lemma through (i : ι) (f : W ⟶ (V i).left) :
    f ≫ point V i ≫ (Pi.π (V ∘ vertex i) 0).left = f := by
  have e := congrArg Over.Hom.left (Pi.lift_comp_π (f := V ∘ vertex i)
    (fun _ => 𝟙 (V i)) 0)
  rw [show point V i ≫ _ = 𝟙 _ from e,comp_id]

lemma point_ext (i : ι) {f g : W ⟶ Cech.intersection V 0 (vertex i)}
    (h : f ≫ (Pi.π (V ∘ vertex i) 0).left = g ≫ (Pi.π (V ∘ vertex i) 0).left) : f = g := by
  let Y := Over.mk ((terminal X).from W)
  let a : Y ⟶ ∏ᶜ (V ∘ vertex i) := Over.homMk f ((terminal X).hom_ext _ _)
  let b : Y ⟶ ∏ᶜ (V ∘ vertex i) := Over.homMk g ((terminal X).hom_ext _ _)
  suffices a = b from congrArg Over.Hom.left this
  apply Pi.hom_ext
  intro j
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact Over.OverMorphism.ext h

lemma edge_lift (i j : ι) (f : W ⟶ (V i).left) (g : W ⟶ (V j).left) :
    ∃ a : W ⟶ Cech.intersection V 1 (edge i j),
      a ≫ (Pi.π (V ∘ edge i j) 0).left = f ∧ a ≫ (Pi.π (V ∘ edge i j) 1).left = g := by
  let Y := Over.mk ((terminal X).from W)
  let u : ∀ k : Fin 2, Y ⟶ V (edge i j k) := Fin.cases
    (Over.homMk f ((terminal X).hom_ext _ _))
    (Fin.cases (Over.homMk g ((terminal X).hom_ext _ _)) (fun l => Fin.elim0 l))
  refine ⟨(Pi.lift (f := V ∘ edge i j) u).left,?_,?_⟩
  · exact congrArg Over.Hom.left (Pi.lift_comp_π (f := V ∘ edge i j) u 0)
  · exact congrArg Over.Hom.left (Pi.lift_comp_π (f := V ∘ edge i j) u 1)

def atPoint (y : (P R V).X 0 ⟶ A) (i : ι) :=
  A.obj.map (point V i).op (values R V y (vertex i))

lemma diff_zero (y : (P R V).X 0 ⟶ A) (z : Fin 2 → ι) :
    values R V (n := 1) ((P R V).d 1 0 ≫ y) z =
      values R V (n := 1) ((N R V).left.map (δ 0).op ≫ y) z -
      values R V (n := 1) ((N R V).left.map (δ 1).op ≫ y) z := by
  have e : (P R V).d 1 0 =
      (N R V).left.map (δ 0).op - (N R V).left.map (δ 1).op := by
    unfold P
    erw [alternatingFaceMapComplex_obj_d,AlternatingFaceMapComplex.objD,Fin.sum_univ_two]
    simp [sub_eq_add_neg]
    rfl
  rw [e,sub_comp]
  unfold values
  rw [comp_sub]
  rfl

lemma restrict_twice {U Y Z : X.Etale} (A : ModSheaf X R) (p : U ⟶ Y) (q : Y ⟶ Z)
    (x : A.obj.obj (op Z)) :
    A.obj.map p.op (A.obj.map q.op x) = A.obj.map (p ≫ q).op x := by
  rw [op_comp,CategoryTheory.Functor.map_comp]
  rfl

lemma face_at (hf : Specs.GeoVolumeTwo.EtaMiddleNerve.values_face.{u})
    (hp : Specs.GeoVolumeTwo.EtaMiddleNerve.faceProj.{u})
    (y : (P R V).X 0 ⟶ A) (z : Fin 2 → ι) (k : Fin 2)
    (a : W ⟶ Cech.intersection V 1 z) :
    A.obj.map a.op (values R V (n := 1) ((N R V).left.map (δ k).op ≫ y) z) =
    A.obj.map (a ≫ (Pi.π (V ∘ z) ((δ k).toOrderHom 0)).left).op
      (atPoint V R y (z ((δ k).toOrderHom 0))) := by
  rw [hf R V (δ k) y z]
  have he (b : Fin 1 → ι)
      (l : Cech.intersection V 1 z ⟶ Cech.intersection V 0 b) :
      A.obj.map a.op (A.obj.map l.op (values R V y b)) =
        A.obj.map (a ≫ l ≫ (Pi.π (V ∘ b) 0).left).op (atPoint V R y (b 0)) := by
    obtain ⟨i,rfl⟩ : ∃ i, b = vertex i := ⟨b 0, by funext t; rw [show t = 0 from Subsingleton.elim _ _]⟩
    have eq : a ≫ l = (a ≫ l ≫ (Pi.π (V ∘ vertex i) 0).left) ≫ point V i := by
      apply point_ext
      rw [assoc,assoc,through]
    unfold atPoint
    erw [restrict_twice R, restrict_twice R A _ (point V i)]
    exact congrArg (fun m : W ⟶ Cech.intersection V 0 (vertex i) =>
      A.obj.map m.op (values R V y (vertex i))) eq
  rw [he, hp V (δ k) z 0]
  rfl

lemma differential (hf : Specs.GeoVolumeTwo.EtaMiddleNerve.values_face.{u})
    (hp : Specs.GeoVolumeTwo.EtaMiddleNerve.faceProj.{u})
    (y : (P R V).X 0 ⟶ A) (i j : ι)
    (f : W ⟶ (V i).left) (g : W ⟶ (V j).left)
    (a : W ⟶ Cech.intersection V 1 (edge i j))
    (ha : a ≫ (Pi.π (V ∘ edge i j) 0).left = f)
    (hb : a ≫ (Pi.π (V ∘ edge i j) 1).left = g) :
    A.obj.map a.op (values R V (n := 1) ((P R V).d 1 0 ≫ y) (edge i j)) =
    A.obj.map g.op (atPoint V R y j) - A.obj.map f.op (atPoint V R y i) := by
  rw [diff_zero,map_sub,face_at V R hf hp,face_at V R hf hp,← ha,← hb]
  rfl
end

open AlgebraicTopology
open GeoVolumeTwo.EtaCech (freeAdj)
section
variable {X : Scheme.{u}} (R : Type u) [Field R] [Finite R]
  {ι : Type u} (V : ι → Over (topObj X))
local notation "D" => ModSheaf X R
abbrev wt := GeoVolumeTwo.EtaCech.aug V (ModuleCat.free R) ≫ unitMap R X

/-- Resolve the image of the cocycle in the injective middle term. The
quotient of the resulting zero-cochain descends through the augmentation. -/
lemma liftCochain (hv : Cech.Covers V) {E : ShortComplex D} [Injective E.X₂]
    {x : (P R V).X 1 ⟶ E.X₁} (hx : Closed (P R V) 1 x) :
    ∃ (y : (P R V).X 0 ⟶ E.X₂) (q : 𝟙_ D ⟶ E.X₃),
      x ≫ E.f = (P R V).d 1 0 ≫ y ∧ y ≫ E.g = wt R V ≫ q := by
  have he := GeoVolumeTwo.EtaCech.chainsMod R X V hv
  unfold Cech.resolution at he
  let ε := AlternatingFaceMapComplex.ε.app (N R V)
  have ex : (P R V).ExactAt 1 :=
    (exactAt_iff_of_quasiIsoAt ε 1).mpr (ChainComplex.exactAt_succ_single_obj _ 0)
  rw [HomologicalComplex.exactAt_iff' _ 2 _ 0 (by simp) (by simp)] at ex
  have hz : (P R V).d 2 1 ≫ x ≫ E.f = 0 := by rw [← assoc,show (P R V).d 2 1 ≫ x = 0 from hx,zero_comp]
  let y := ex.descToInjective (x ≫ E.f) hz
  have hy : (P R V).d 1 0 ≫ y = x ≫ E.f := ex.comp_descToInjective _ _
  have hw : (P R V).d 1 0 ≫ y ≫ E.g = 0 := by rw [← assoc,hy,assoc,E.zero,comp_zero]
  let c := GeoVolumeTwo.EtaCech.augCokernel ε
  let v := c.desc (CokernelCofork.ofπ _ hw)
  have h : GeoVolumeTwo.EtaCech.aug V (ModuleCat.free R) ≫ v = y ≫ E.g :=
    c.fac _ WalkingParallelPair.one
  refine ⟨y,inv (unitMap R X) ≫ v,hy.symm,?_⟩
  rw [wt,assoc,IsIso.hom_inv_id_assoc,h]

lemma wt_value {A : D} (q : 𝟙_ D ⟶ A) (i : ι) :
    atPoint V R (wt R V ≫ q) i =
      A.obj.map (V i).hom.op (readSec R q) := by
  let z := vertex i
  let k := (∏ᶜ (V ∘ z) : Over (topObj X)).hom
  have h : incl R V 0 z ≫ GeoVolumeTwo.EtaCech.aug V (ModuleCat.free R) =
      (lin R X).map (yoneda.map k) := by
    unfold GeoVolumeTwo.EtaCech.aug
    erw [AlternatingFaceMapComplex.ε_app_f_zero]
    dsimp only [Cech.chains]
    erw [Sigma.ι_comp_desc]
    rfl
  have hv : values R V (wt R V ≫ q) z = A.obj.map k.op (readSec R q) := by
    change yonedaEquiv ((freeAdj (ModuleCat.adj R) X).homEquiv _ A
      (incl R V 0 z ≫ wt R V ≫ q)) = _
    rw [wt,← assoc,← assoc,h,assoc]
    erw [(freeAdj (ModuleCat.adj R) X).homEquiv_naturality_left (yoneda.map k),
      ← yonedaEquiv_naturality]
    rfl
  unfold atPoint
  rw [hv]
  erw [restrict_twice R A (point V i) k]
  rw [(terminal X).hom_ext (point V i ≫ k) (V i).hom]
end
end

section
variable {B : Type*} [Category* B] [Abelian B] (U A : B)

def move (q : U ⟶ A) : (singleFunctor B 0).obj U ⟶ (singleFunctor B 0).obj A :=
  ((singleFunctors B).shiftIso (ix 0) 0 0 (by simp [ix])).inv.app U ≫
    ((singleFunctor B 0).map q)⟦ix 0⟧' ≫
    ((singleFunctors B).shiftIso (ix 0) 0 (ix 0) (add_zero _)).hom.app A

lemma move_bij : Function.Bijective (move U A) := by
  have h : Function.Bijective ((singleFunctor B 0).map (X := U) (Y := A)) := by
    constructor
    · intro x y e
      exact (DerivedCategory.singleFunctor B 0).map_injective (congrArg (fun f => f.hom) e)
    · intro a
      obtain ⟨q,hq⟩ := (DerivedCategory.singleFunctor B 0).map_surjective (X := U) (Y := A) a.hom
      exact ⟨q, ι.map_injective hq⟩
  let z := ((singleFunctors B).shiftIso (ix 0) 0 (ix 0) (add_zero _)).app A
  let y := ((singleFunctors B).shiftIso (ix 0) 0 0 (by simp [ix])).app U
  have h' := ((CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
    (shiftFunctor (DerivedCategory.Plus B) (ix 0))).homEquiv
      (X := (singleFunctor B 0).obj U) (Y := (singleFunctor B 0).obj A)).bijective
  exact (y.homCongr z).bijective.comp (h'.comp h)

lemma move_add (p q : U ⟶ A) : move U A (p+q) = move U A p + move U A q := by
  simp only [move, CategoryTheory.Functor.map_add,add_comp,comp_add]
end

section
variable {X : Scheme.{u}} (R : Type u) [Field R]
local notation "D" => ModSheaf X R
variable [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
  [(constantMod X R).Additive]
  (b : Derived.derive (constantMod X R) ⊣ Derived.RGamma (ModuleCat.{u} R) X)
  (s : ∀ i, Cup.gen (ModSheaf X R) i ≅ (Derived.derive (constantMod X R)).obj (Cup.generator R i))

def gm (A : D) (q : 𝟙_ D ⟶ A) : (Derived.H (ModuleCat.{u} R) X 0).obj A := globalClass R b s (A := A) (n := 0)
  ((singleFunctor D 0).map q)

lemma gm_eq (A : D) (q : 𝟙_ D ⟶ A) :
    gm R b s A q = evalPlus R 0 (b.homEquiv (generator R 0) ((singleFunctor D 0).obj A)
      ((s 0).inv ≫ move (𝟙_ D) A q)) := by
  unfold gm globalClass globalHom signedClass
  rw [show (((0 * (0 + 1) / 2 : ℕ) : ℤ).negOnePow) = 1 from Int.negOnePow_zero,one_smul]
  rfl

lemma gm_bij (ev : ∀ K : DerivedCategory.Plus (ModuleCat.{u} R),
    Function.Bijective (evalPlus R 0 (K := K))) (A : D) :
    Function.Bijective (gm R b s A) := by
  rw [funext (gm_eq R b s A)]
  have h := (prebij (s 0) ((singleFunctor D 0).obj A)).comp (move_bij (𝟙_ D) A)
  have t := (b.homEquiv (generator R 0) ((singleFunctor D 0).obj A)).bijective.comp h
  exact (ev ((Derived.RGamma (ModuleCat.{u} R) X).obj ((singleFunctor D 0).obj A))).comp t

lemma gm_add (A : D) (p q : 𝟙_ D ⟶ A) :
    gm R b s A (p+q) = gm R b s A p + gm R b s A q := by
  rw [gm_eq,gm_eq,gm_eq,move_add,comp_add,Adjunction.homEquiv_unit,
    CategoryTheory.Functor.map_add,comp_add,eval_add,Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
end

section
variable {X : Scheme.{u}} (R : Type u) [Field R] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
local notation "D" => ModSheaf X R
abbrev deltaM {E : ShortComplex D} (h : E.ShortExact) :
    (Derived.H (ModuleCat.{u} R) X 0).obj E.X₃ ⟶ (Derived.H (ModuleCat.{u} R) X 1).obj E.X₁ :=
  (homologyFunctor (ModuleCat.{u} R) 0).homologySequenceδ
    ((Derived.RGamma (ModuleCat.{u} R) X).mapTriangle.obj (Derived.triangle h)) 0 1 rfl

lemma delta_nat {E F : ShortComplex D} (h : E.ShortExact) (k : F.ShortExact) (p : E ⟶ F) :
    (Derived.H (ModuleCat.{u} R) X 0).map p.τ₃ ≫ deltaM R k = deltaM R h ≫ (Derived.H (ModuleCat.{u} R) X 1).map p.τ₁ := by
  obtain ⟨φ,h₁,_,h₃⟩ := (GeoVolumeTwo.EtaDerived.exactness.{u,u} D).2.1 h k p
  have e := (homologyFunctor (ModuleCat.{u} R) 0).homologySequenceδ_naturality
    ((Derived.RGamma (ModuleCat.{u} R) X).mapTriangle.map φ) 0 1 rfl
  simp only [CategoryTheory.Functor.mapTriangle_map_hom₃,
    CategoryTheory.Functor.mapTriangle_map_hom₁,h₁,h₃] at e
  exact e

/-- An additive natural identification of maps out of the tensor unit
with degree-zero derived sections. -/
structure Coordinates (X : Scheme.{u}) (R : Type u) [Field R]
    [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)] where
  val : ∀ A : ModSheaf X R, (𝟙_ (ModSheaf X R) ⟶ A) ≃+ (Derived.H (ModuleCat.{u} R) X 0).obj A
  nat : ∀ {A B : ModSheaf X R} (q : 𝟙_ (ModSheaf X R) ⟶ A) (f : A ⟶ B),
    val B (q ≫ f) = (Derived.H (ModuleCat.{u} R) X 0).map f (val A q)

variable {R} (c : Coordinates X R) {E F : ShortComplex (ModSheaf X R)}
def bound (h : E.ShortExact) : (𝟙_ D ⟶ E.X₃) →+ (Derived.H (ModuleCat.{u} R) X 1).obj E.X₁ :=
  (deltaM R h).hom.toAddMonoidHom.comp (c.val E.X₃).toAddMonoidHom

lemma bound_nat (h : E.ShortExact) (k : F.ShortExact) (p : E ⟶ F) (q : 𝟙_ D ⟶ E.X₃) :
    bound c k (q ≫ p.τ₃) = (Derived.H (ModuleCat.{u} R) X 1).map p.τ₁ (bound c h q) := by
  change deltaM R k (c.val _ _) = (Derived.H (ModuleCat.{u} R) X 1).map p.τ₁ (deltaM R h (c.val _ _))
  rw [c.nat,← ConcreteCategory.comp_apply,delta_nat]
  rfl

lemma bound_kernel (h : E.ShortExact) (q : 𝟙_ D ⟶ E.X₃) :
    bound c h q = 0 ↔ ∃ p : 𝟙_ D ⟶ E.X₂, p ≫ E.g = q := by
  have t := (Derived.RGamma (ModuleCat.{u} R) X).map_distinguished _
    ((GeoVolumeTwo.EtaDerived.exactness.{u,u} D).1 h)
  have ex := (homologyFunctor (ModuleCat.{u} R) 0).homologySequence_exact₃ _ t 0 1 rfl
  constructor
  · intro e
    obtain ⟨x,hx⟩ := (ShortComplex.moduleCat_exact_iff _).mp ex (c.val _ q) e
    obtain ⟨p,rfl⟩ := (c.val _).surjective x
    exact ⟨p,(c.val _).injective ((c.nat p E.g).trans hx)⟩
  · rintro ⟨p,rfl⟩
    have hz : (Derived.H (ModuleCat.{u} R) X 0).map E.g ≫ deltaM R h = 0 :=
      (homologyFunctor (ModuleCat.{u} R) 0).comp_homologySequenceδ _ t 0 1 rfl
    change deltaM R h (c.val _ _) = 0
    rw [c.nat,← ConcreteCategory.comp_apply,hz]
    rfl

lemma bound_surj (h : E.ShortExact) (z : IsZero ((Derived.H (ModuleCat.{u} R) X 1).obj E.X₂)) :
    Function.Surjective (bound c h) := by
  have t := (Derived.RGamma (ModuleCat.{u} R) X).map_distinguished _
    ((GeoVolumeTwo.EtaDerived.exactness.{u,u} D).1 h)
  have e : Epi (deltaM R h) := ((homologyFunctor (ModuleCat.{u} R) 0).homologySequence_exact₁
    _ t 0 1 rfl).epi_f_iff.mpr (z.eq_of_tgt _ _)
  exact ((ModuleCat.epi_iff_surjective _).mp e).comp (c.val _).surjective
end

section
open GeoVolumeTwo.EtaTorsorCoh
section
variable {X : Scheme.{u}} {E F : ShortComplex (AbSheaf X)}
  {M : AbSheaf X}

/-- A comparison of a short exact row with the first two terms of an
abelian injective resolution, over a specified map of kernels. -/
structure Lift (E : ShortComplex (AbSheaf X)) (f : E.X₁ ⟶ M)
    (J : InjectiveResolution M) where
  g : E.X₂ ⟶ J.cochainComplex.X 0
  r : E.X₃ ⟶ J.cochainComplex.X 1
  aug : E.f ≫ g = f ≫ Torsors.inc J
  comm : g ≫ J.cochainComplex.d 0 1 = E.g ≫ r

def toRes (s : E.ShortExact) (J : InjectiveResolution E.X₁) :
    Lift E (𝟙 _) J := by
  have := s.mono_f
  have := s.epi_g
  let g := Injective.factorThru (Torsors.inc J) E.f
  have hg : E.f ≫ g = Torsors.inc J := Injective.comp_factorThru _ _
  have h : E.f ≫ g ≫ J.cochainComplex.d 0 1 = 0 := by rw [← assoc,hg,inc_d]
  exact ⟨g,s.exact.desc _ h,by rw [hg,id_comp],(s.exact.g_desc _ h).symm⟩

abbrev topMap {A B : AbSheaf X} (f : A ⟶ B) := (Γ X).map f

variable {f : E.X₁ ⟶ M} {J : InjectiveResolution M}
/-- The two induced cocycles differ by the differential of a global section. -/
lemma changeLift (s : E.ShortExact) (L L' : Lift E f J)
    (q : Sec E.X₃ (topObj X)) {h : H1 M}
    (a : Torsors.Represents J (topMap L.r q) h) :
    Torsors.Represents J (topMap L'.r q) h := by
  have := s.epi_g
  obtain ⟨l,hl⟩ := s.exact.desc' (L'.g - L.g) (by rw [comp_sub,L.aug,L'.aug,sub_self])
  have e : L'.r - L.r = l ≫ J.cochainComplex.d 0 1 := by
    rw [← cancel_epi E.g,comp_sub,← L.comm,← L'.comm,← assoc,hl,sub_comp]
  have y : (C J).d 0 1 (topMap l q) = topMap L'.r q - topMap L.r q := by
    change topMap (J.cochainComplex.d 0 1) (topMap l q) = _
    unfold topMap
    rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,← e,
      CategoryTheory.Functor.map_sub]
    rfl
  have b := represents_add ((represents_zero J _).mpr ⟨_,y⟩) a
  rw [sub_add_cancel,zero_add] at b
  exact b

/-- Class of a quotient section, before applying the sign in CechImage. -/
def abClass (_s : E.ShortExact) (q : Sec E.X₃ (topObj X)) (h : H1 E.X₁) : Prop :=
  ∀ J : InjectiveResolution E.X₁, ∀ L : Lift E (𝟙 _) J,
    Torsors.Represents J (topMap L.r q) h

lemma abExists (s : E.ShortExact) (q : Sec E.X₃ (topObj X)) :
    ∃ h, abClass s q h := by
  have := s.epi_g
  let I := InjectiveResolution.of E.X₁
  let L := toRes s I
  have hz : L.r ≫ I.cochainComplex.d 1 2 = 0 := by
    rw [← cancel_epi E.g,← assoc,← L.comm,assoc,d_comp_d,comp_zero,comp_zero]
  obtain ⟨h,a⟩ := represents_of_closed I (z := topMap L.r q) (by
    change topMap (I.cochainComplex.d 1 2) (topMap L.r q) = 0
    unfold topMap
    rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp,hz,Functor.map_zero]
    rfl)
  refine ⟨h,fun J L' => ?_⟩
  let k := makeComparison I J (𝟙 _)
  let T : Lift E (𝟙 _) J := ⟨L.g ≫ k.g,L.r ≫ k.r,by
    rw [← assoc,L.aug,assoc,k.aug,id_comp],by rw [assoc,k.comm,← assoc,L.comm,assoc]⟩
  apply changeLift s T L'
  have e := k.classes _ _ a
  rw [CategoryTheory.Functor.map_id] at e
  exact e
lemma ab_unique {s : E.ShortExact} {q : Sec E.X₃ (topObj X)} {a b : H1 E.X₁}
    (ha : abClass s q a) (hb : abClass s q b) : a = b :=
  let I := InjectiveResolution.of E.X₁
  represents_unique I (ha I (toRes s I)) (hb I (toRes s I))

lemma ab_sub {s : E.ShortExact} {p q : Sec E.X₃ (topObj X)} {a b : H1 E.X₁}
    (ha : abClass s p a) (hb : abClass s q b) : abClass s (p-q) (a-b) := by
  intro I L
  rw [map_sub]
  exact represents_sub I (ha I L) (hb I L)

lemma ab_map {s : E.ShortExact} (t : F.ShortExact) (p : E ⟶ F)
    {q : Sec E.X₃ (topObj X)} {a : H1 E.X₁} (ha : abClass s q a) :
    abClass t (topMap p.τ₃ q) ((Derived.H AddCommGrpCat.{u} X 1).map p.τ₁ a) := by
  intro J L
  let I := InjectiveResolution.of E.X₁
  let U := toRes s I
  let k := makeComparison I J p.τ₁
  let V : Lift E p.τ₁ J := ⟨U.g ≫ k.g,U.r ≫ k.r,by
    rw [← assoc,U.aug,id_comp,k.aug],by rw [assoc,k.comm,← assoc,U.comm,assoc]⟩
  let W : Lift E p.τ₁ J := ⟨p.τ₂ ≫ L.g,p.τ₃ ≫ L.r,by
    rw [← assoc,← p.comm₁₂,assoc,L.aug,id_comp],by rw [assoc,L.comm,← assoc,p.comm₂₃,assoc]⟩
  exact changeLift s V W q (k.classes _ _ (ha I U))

def abRead (M : AbSheaf X) :=
  ((GeoVolumeTwo.EtaCech.freeAdj AddCommGrpCat.adj X).homEquiv
    (yoneda.obj (topObj X)) M).trans yonedaEquiv

lemma abRead_map {A B : AbSheaf X} (p : A ⟶ B) (v) :
    abRead B (v ≫ p) = topMap p (abRead A v) := by
  unfold abRead
  rw [Equiv.trans_apply, (GeoVolumeTwo.EtaCech.freeAdj AddCommGrpCat.adj X).homEquiv_naturality_right,
    yonedaEquiv_comp]
  rfl

lemma ab_kernel {s : E.ShortExact} {q : Sec E.X₃ (topObj X)} {a : H1 E.X₁}
    (ha : abClass s q a) : a = 0 ↔ ∃ x, topMap E.g x = q := by
  let I := InjectiveResolution.of E.X₁
  let L := toRes s I
  have e := ha I L
  have i : Mono (Torsors.inc I) := by unfold Torsors.inc; infer_instance
  constructor
  · intro h
    rw [h] at e
    obtain ⟨y,hy⟩ := (represents_zero I _).mp e
    obtain ⟨x,hx⟩ := (abRead E.X₃).surjective q
    obtain ⟨v,hv⟩ := (abRead (I.cochainComplex.X 0)).surjective y
    obtain ⟨z,hz⟩ := liftSquare s (L.aug.trans (id_comp _)) L.comm (liftInc I) x v (by
      apply (abRead _).injective
      rw [abRead_map,abRead_map,hx,hv]
      exact hy.symm)
    exact ⟨abRead _ z,by rw [← abRead_map,hz,hx]⟩
  · rintro ⟨x,rfl⟩
    apply represents_unique I e
    apply (represents_zero I _).mpr
    refine ⟨topMap L.g x,?_⟩
    exact congrArg (fun f => topMap f x) L.comm
end

open GeoVolumeTwo.EtaTorsorCoh
section
variable {X : Scheme.{u}} {E : ShortComplex (AbSheaf X)} {M : AbSheaf X}
lemma ab_push {s : E.ShortExact} {q : Sec E.X₃ (topObj X)} {a : H1 E.X₁}
    (ha : abClass s q a) (f : E.X₁ ⟶ M) (J : InjectiveResolution M) :
    ∃ L : Lift E f J, Torsors.Represents J (topMap L.r q)
      ((Derived.H AddCommGrpCat.{u} X 1).map f a) := by
  let I := InjectiveResolution.of E.X₁
  let U := toRes s I
  let k := makeComparison I J f
  let L : Lift E f J := ⟨U.g ≫ k.g,U.r ≫ k.r,by
    rw [← assoc,U.aug,id_comp,k.aug],by rw [assoc,k.comm,← assoc,U.comm,assoc]⟩
  exact ⟨L,k.classes _ _ (ha I U)⟩
end

open GeoVolumeTwo.EtaTorsorCoh
section
variable {X : Scheme.{u}} {R : Type u} [Field R]
    {ι : Type u} {V : ι → Over (topObj X)}
    {B : AbSheaf X} {A : ModSheaf X R} {i : (un R X).obj A ≅ B}
    {T : Torsor B} {t : ∀ j, Pts T (V j).left}
    {x : (P R V).X 1 ⟶ A}

lemma diffAt (hd : Differences R V i T t x)
    (j k : ι) (W : X.Etale) (f : W ⟶ (V j).left) (g : W ⟶ (V k).left)
    (a : W ⟶ Cech.intersection V 1 (edge j k))
    (ha : a ≫ (Pi.π (V ∘ edge j k) 0).left = f)
    (hb : a ≫ (Pi.π (V ∘ edge j k) 1).left = g) :
    i.hom.hom.app (op W) (A.obj.map a.op (values R V x (edge j k))) =
      difference T V t j k W f g := by
  let z := edge j k
  let p := (Pi.π (V ∘ z) 0).left
  let q := (Pi.π (V ∘ z) 1).left
  have e := congrArg (res T a) (difference_act T t (z 0) (z 1) _ p q)
  rw [T.restrict] at e
  have h₁ : res T a (res T p (t (z 0))) = res T f (t j) := by
    rw [← ha]
    simp only [res,op_comp, CategoryTheory.Functor.map_comp]
    rfl
  have h₂ : res T a (res T q (t (z 1))) = res T g (t k) := by
    rw [← hb]
    simp only [res,op_comp, CategoryTheory.Functor.map_comp]
    rfl
  erw [h₁,h₂] at e
  have n := ConcreteCategory.congr_hom (i.hom.hom.naturality a.op) (values R V x z)
  change i.hom.hom.app _ (A.obj.map a.op (values R V x z)) =
      B.obj.map a.op (i.hom.hom.app _ (values R V x z)) at n
  erw [n,hd z]
  apply (T.principal (res T f (t j))).injective
  exact e.trans (difference_act T t j k W f g).symm

lemma overlap (hf : Specs.GeoVolumeTwo.EtaMiddleNerve.values_face.{u})
    (hp : Specs.GeoVolumeTwo.EtaMiddleNerve.faceProj.{u})
    (hd : Differences R V i T t x)
    {D : ModSheaf X R} (m : A ⟶ D) (y : (P R V).X 0 ⟶ D)
    (hy : x ≫ m = (P R V).d 1 0 ≫ y) {J : AbSheaf X}
    (l : (un R X).obj D ⟶ J) (v : B ⟶ J)
    (hl : (un R X).map m ≫ l = i.hom ≫ v)
    (j k : ι) (W : X.Etale) (f : W ⟶ (V j).left) (g : W ⟶ (V k).left) :
    J.obj.map g.op (l.hom.app _ (atPoint V R y k)) -
      J.obj.map f.op (l.hom.app _ (atPoint V R y j)) =
      v.hom.app _ (difference T V t j k W f g) := by
  obtain ⟨a,ha,hb⟩ := edge_lift V j k f g
  have eq := differential V R hf hp y j k f g a ha hb
  rw [← hy] at eq
  have h := congrArg (fun p : (un R X).obj A ⟶ J =>
    p.hom.app (op W) (A.obj.map a.op (values R V x (edge j k)))) hl
  change l.hom.app _ (m.hom.app _ (A.obj.map a.op _)) =
    v.hom.app _ (i.hom.hom.app _ (A.obj.map a.op _)) at h
  rw [diffAt hd j k W f g a ha hb,← ConcreteCategory.comp_apply,
    m.hom.naturality,ConcreteCategory.comp_apply] at h
  change l.hom.app _ (D.obj.map a.op (values R V (x ≫ m) (edge j k))) = _ at h
  rw [eq,map_sub] at h
  erw [← ConcreteCategory.comp_apply,← l.hom.naturality,ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply (l.hom.app _) (J.obj.map f.op),← l.hom.naturality,
    ConcreteCategory.comp_apply]
  exact h
end
end

open GeoVolumeTwo.EtaTorsorCoh
section
variable {X : Scheme.{u}} {R : Type u} [Field R]
  [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
local notation "D" => ModSheaf X R
variable (c : Coordinates X R) {A B : ModSheaf X R}

abbrev row (A : D) := ShortComplex.mk (Injective.ι A) (cokernel.π (Injective.ι A))
  (cokernel.condition _)
lemma ses (A : D) : (row A).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _
    (cokernelIsCokernel (Injective.ι A))) (inferInstanceAs (Mono (Injective.ι A)))
    (inferInstanceAs (Epi (cokernel.π (Injective.ι A))))

lemma extendRow (f : A ⟶ B) : ∃ p : row A ⟶ row B, p.τ₁ = f := by
  let g := Injective.factorThru (f ≫ Injective.ι B) (Injective.ι A)
  have h : (row A).f ≫ g = f ≫ (row B).f := Injective.comp_factorThru _ _
  have := (ses A).epi_g
  obtain ⟨k,hk⟩ := (ses A).exact.desc' (g ≫ (row B).g) (by
    rw [← assoc,h,assoc,ShortComplex.zero,comp_zero])
  exact ⟨ShortComplex.homMk f g k h.symm hk.symm,rfl⟩

abbrev source (A : D) := (Derived.H (ModuleCat.{u} R) X 1).obj A
abbrev targetH (A : D) := H1 ((un R X).obj A)
abbrev presentation (A : D) := (ses A).map_of_exact (Coefficients.drop R X)
abbrev related {A : D} (q : 𝟙_ D ⟶ (row A).X₃) (a : targetH A) :=
  abClass (presentation A) (readSec R q) a

/-- The two presentations kill the same sections. Exactness of forgetting
coefficients and the lifting square suffice for this direction. -/
lemma rel_kernel {q : 𝟙_ D ⟶ (row A).X₃} {a : targetH A} (ha : related q a) :
    a = 0 ↔ bound c (ses A) q = 0 := by
  rw [bound_kernel,ab_kernel ha]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨p,rfl⟩ := (read_bij R (row A).X₂).surjective x
    exact ⟨p,(read_bij R _).injective ((read_map R p (row A).g).trans hx)⟩
  · rintro ⟨p,rfl⟩
    exact ⟨readSec R p,(read_map R p (row A).g).symm⟩

lemma rel_sub {p q : 𝟙_ D ⟶ (row A).X₃} {a b : targetH A}
    (ha : related p a) (hb : related q b) : related (p-q) (a-b) := by
  unfold related
  rw [read_sub]
  exact ab_sub ha hb

lemma rel_eq {p q : 𝟙_ D ⟶ (row A).X₃} {a b : targetH A}
    (ha : related p a) (hb : related q b) :
    a = b ↔ bound c (ses A) p = bound c (ses A) q := by
  rw [← sub_eq_zero,rel_kernel c (rel_sub ha hb),map_sub,sub_eq_zero]

lemma onto (A : D) : Function.Surjective (bound c (ses A)) := by
  apply bound_surj
  exact GeoVolumeTwo.EtaForget.vanishInj (Derived.sections (ModuleCat.{u} R) X)
    (Injective.under A) 1 (by decide)

/-- The map on the cokernel of sections. Independence of the chosen
representative is expressed by raw_rel. -/
def raw (A : D) (x : source A) : targetH A :=
  (abExists (presentation A) (readSec R ((onto c A x).choose))).choose

lemma raw_rel (A : D) (q : 𝟙_ D ⟶ (row A).X₃) :
    related q (raw c A (bound c (ses A) q)) := by
  obtain ⟨a,ha⟩ := abExists (presentation A) (readSec R q)
  have e := onto c A (bound c (ses A) q)
  have hb : related e.choose (raw c A (bound c (ses A) q)) :=
    (abExists (presentation A) (readSec R e.choose)).choose_spec
  rw [(rel_eq c hb ha).mpr e.choose_spec]
  exact ha

lemma raw_sub (A : D) (x y : source A) :
    raw c A (x-y) = raw c A x - raw c A y := by
  obtain ⟨p,rfl⟩ := onto c A x
  obtain ⟨q,rfl⟩ := onto c A y
  rw [← map_sub]
  exact ab_unique (raw_rel c A _) (rel_sub (raw_rel c A p) (raw_rel c A q))

lemma raw_inj (A : D) : Function.Injective (raw c A) := by
  intro x y
  obtain ⟨p,rfl⟩ := onto c A x
  obtain ⟨q,rfl⟩ := onto c A y
  exact (rel_eq c (raw_rel c A p) (raw_rel c A q)).mp

lemma raw_nat (f : A ⟶ B) (x : source A) :
    raw c B ((Derived.H (ModuleCat.{u} R) X 1).map f x) =
      (Derived.H AddCommGrpCat.{u} X 1).map ((un R X).map f) (raw c A x) := by
  obtain ⟨p,rfl⟩ := extendRow f
  obtain ⟨q,rfl⟩ := onto c A x
  rw [← bound_nat c (ses A) (ses B) p q]
  apply ab_unique (raw_rel c B _)
  rw [read_map]
  exact ab_map (presentation B) ((un R X).mapShortComplex.map p) (raw_rel c A q)

/-- Use the negative of the resolution class so that the differential of
local lifts with differences tⱼ − tᵢ gives exactly the sign in CechImage. -/
def compareH : Derived.H (ModuleCat.{u} R) X 1 ⋙ Coefficients.underlying R ⟶
    un R X ⋙ Derived.H AddCommGrpCat.{u} X 1 where
  app A := AddCommGrpCat.ofHom (AddMonoidHom.ofMapSub (fun x : source A => -raw c A x)
    (by intro x y; rw [raw_sub,neg_sub,neg_sub_neg]))
  naturality A B f := by
    ext x
    change -raw c B ((Derived.H (ModuleCat.{u} R) X 1).map f x) =
      (Derived.H AddCommGrpCat.{u} X 1).map ((un R X).map f) (-raw c A x)
    rw [map_neg,raw_nat]
end

open GeoVolumeTwo.EtaTorsorCoh
section
variable {X : Scheme.{u}} {R : Type u} [Field R] [Finite R]
    [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
    {ι : Type u} {V : ι → Over (topObj X)}
    {B : AbSheaf X} {A : ModSheaf X R} {i : (un R X).obj A ≅ B}
    {T : Torsor B} {t : ∀ j, Pts T (V j).left}
    {x : (P R V).X 1 ⟶ A}

lemma image (hf : Specs.GeoVolumeTwo.EtaMiddleNerve.values_face.{u})
    (hp : Specs.GeoVolumeTwo.EtaMiddleNerve.faceProj.{u})
    (c : Coordinates X R) (hd : Differences R V i T t x)
    (y : (P R V).X 0 ⟶ (row A).X₂) (q : 𝟙_ (ModSheaf X R) ⟶ (row A).X₃)
    (hx : x ≫ (row A).f = (P R V).d 1 0 ≫ y)
    (hy : y ≫ (row A).g = wt R V ≫ q) :
    CechImage V (difference T V t)
      ((Derived.H AddCommGrpCat.{u} X 1).map i.hom
        ((compareH c).app A (bound c (ses A) q))) := by
  intro J
  obtain ⟨L,hL⟩ := ab_push (raw_rel c A q) i.hom J
  refine ⟨fun j => L.g.hom.app _ (atPoint V R y j),topMap L.r (readSec R q),
    overlap hf hp hd (row A).f y hx L.g (Torsors.inc J) L.aug,?_,?_⟩
  · intro j
    have h := congrArg (fun f => f.hom.app (op (V j).left) (atPoint V R y j)) L.comm
    have e : (row A).g.hom.app _ (atPoint V R y j) =
        (row A).X₃.obj.map (V j).hom.op (readSec R q) := by
      rw [← wt_value,← hy]
      unfold atPoint
      rw [← ConcreteCategory.comp_apply,(row A).g.hom.naturality,ConcreteCategory.comp_apply]
      rfl
    change (J.cochainComplex.d 0 1).hom.app _ (L.g.hom.app _ _) =
      L.r.hom.app _ ((row A).g.hom.app _ (atPoint V R y j)) at h
    rw [h,e]
    exact ConcreteCategory.congr_hom (L.r.hom.naturality (V j).hom.op) (readSec R q)
  · change Torsors.Represents J _ ((Derived.H AddCommGrpCat.{u} X 1).map i.hom
      (-raw c A (bound c (ses A) q)))
    rw [map_neg]
    exact represents_neg J hL
end

section
open AlgebraicTopology
section
variable {X : Scheme.{u}} (R : Type u) [Field R] [Finite R]
  {ι : Type u} (V : ι → Over (topObj X))
local notation "D" => ModSheaf X R
lemma wt_eq : wt R V = CechCup.weight R V := by
  unfold wt GeoVolumeTwo.EtaCech.aug
  erw [AlternatingFaceMapComplex.ε_app_f_zero]
  rfl

lemma wt_closed {A : D} (q : 𝟙_ D ⟶ A) :
    Closed (P R V) 0 (wt R V ≫ q) := by
  let ε := AlternatingFaceMapComplex.ε.app (N R V)
  have h : (P R V).d 1 0 ≫ GeoVolumeTwo.EtaCech.aug V (ModuleCat.free R) = 0 :=
    (ε.comm 1 0).symm.trans (by erw [single_obj_d,comp_zero])
  rw [CechCup.Closed,wt,← assoc,← assoc,h,zero_comp,zero_comp]

lemma wt_realize {A : D} (q : 𝟙_ D ⟶ A) :
    realize (P R V) 0 (wt R V ≫ q) (wt_closed R V q) =
      aug R V ≫ (CochainComplex.singleFunctor D 0).map q := by
  apply to_single_hom_ext
  rw [comp_f,realize_f,← cancel_epi (atIx (P R V) 0).inv,Iso.inv_hom_id_assoc,← assoc]
  have e : piece (aug R V) 0 = wt R V ≫ (singleObjXSelf (.up ℤ) 0 (𝟙_ D)).inv := by
    rw [aug_piece,wt_eq,CechCup.weight]
    simp only [assoc]
  erw [show (atIx (P R V) 0).inv ≫ _ = _ from e]
  simp [ix,CochainComplex.singleFunctor,single_map_f_self]

/-- Compute the original class from the positive cone projection. The
subsequent passage to globalClass uses the signed globalConnecting theorem. -/
lemma roof (hv : Cech.Covers V) {E : ShortComplex D}
    {x : (P R V).X 1 ⟶ E.X₁} {hx : Closed (P R V) 1 x}
    {a : Class R E.X₁ 1} (ha : CechCup.Represents R V 1 x hx a)
    {y : (P R V).X 0 ⟶ E.X₂} {q : 𝟙_ D ⟶ E.X₃}
    (hx' : x ≫ E.f = (P R V).d 1 0 ≫ y) (hy : y ≫ E.g = wt R V ≫ q)
    {d} (hd : Boundary E 0 d) :
    a = ObjectProperty.homMk (X := gen D 0) (Y := Q.obj (singlePlus E.X₁ (ix 1)))
      (DerivedCategory.Q.map ((CochainComplex.singleFunctor D (ix 0)).map q) ≫ d) := by
  have := aug_quasiIso R V (terminal X) hv
  apply DerivedCategory.Plus.ι.map_injective
  change a.hom = DerivedCategory.Q.map ((CochainComplex.singleFunctor D 0).map q) ≫ d
  rw [← cancel_epi (DerivedCategory.Q.map (aug R V)),← assoc,← CategoryTheory.Functor.map_comp,
    ← wt_realize, boundary_compute _ E 0 (wt_closed R V q) y hy x hx hx' hd]
  exact ha
end
end

open private GeoVolumeTwo.EtaCup.bij from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaCupFoundation

section
variable {X : Scheme.{u}} (R : Type u) [Field R] [Finite R]
local notation "D" => ModSheaf X R
variable [EnoughInjectives (ModuleCat.{u} R)] [∀ Y : Scheme.{u}, EnoughInjectives (ModSheaf Y R)]
  [(constantMod X R).Additive]
  (b : Derived.derive (constantMod X R) ⊣ Derived.RGamma (ModuleCat.{u} R) X)
  (s : ∀ i, Cup.gen (ModSheaf X R) i ≅ (Derived.derive (constantMod X R)).obj (Cup.generator R i))

def coords : Coordinates X R where
  val A := { toEquiv := Equiv.ofBijective _ (gm_bij R b s (GeoVolumeTwo.EtaCup.bij R 0) A)
             map_add' := gm_add R b s A }
  nat {A B} q f := by
    change gm R b s B (q ≫ f) = _
    unfold gm
    rw [CategoryTheory.Functor.map_comp]
    exact (globalNatural R b s 0 A B f ((singleFunctor D 0).map q)).symm

lemma cech_match (hf : Specs.GeoVolumeTwo.EtaMiddleNerve.values_face.{u})
    (hp : Specs.GeoVolumeTwo.EtaMiddleNerve.faceProj.{u})
    (hc : Specs.GeoVolumeTwo.EtaCechCup.globalConnecting X R b s)
    (A : D) (B : AbSheaf X) (i : (un R X).obj A ≅ B)
    (T : Torsor B) {ι : Type u} (V : ι → Over (topObj X)) (hv : Cech.Covers V)
    (t : ∀ j, Pts T (V j).left) (x : (P R V).X 1 ⟶ A) (hx : Closed (P R V) 1 x)
    (a : Class R A 1) (hd : Differences R V i T t x) (ha : CechCup.Represents R V 1 x hx a) :
    CechImage V (difference T V t)
      ((Derived.H AddCommGrpCat.{u} X 1).map i.hom
        ((compareH (coords R b s)).app A (globalClass R b s a))) := by
  have hi : Injective (row A).X₂ := inferInstanceAs (Injective (Injective.under A))
  obtain ⟨y,q,hy,hq⟩ := liftCochain R V hv (E := row A) hx
  obtain ⟨d,hδ,_⟩ := ((GeoVolumeTwo.EtaCechCup.cechCup.1 X R (terminal X) V hv).2.1 (row A) (ses A) 0).1
  have eq : globalClass R b s a = bound (coords R b s) (ses A) q := by
    rw [roof R V hv (E := row A) ha hy hq hδ]
    exact (hc _ (ses A) 0 d hδ ((singleFunctor D 0).map q)).symm
  rw [eq]
  exact image hf hp _ hd y q hy hq

/-- Surjectivity follows by representing a torsor for each abelian class
on a small trivializing cover, then applying the normalized comparison. -/
lemma isoAt (hf : Specs.GeoVolumeTwo.EtaMiddleNerve.values_face.{u})
    (hp : Specs.GeoVolumeTwo.EtaMiddleNerve.faceProj.{u})
    (hr : Specs.GeoVolumeTwo.EtaMiddleNerve.represent.{u})
    (hv : Specs.GeoVolumeTwo.EtaMiddleNerve.commonCover.{u})
    (hc : Specs.GeoVolumeTwo.EtaCechCup.globalConnecting X R b s) (A : D) :
    IsIso ((compareH (coords R b s)).app A) := by
  let M := (un R X).obj A
  obtain ⟨cl,hs,_,_,_,_,he⟩ := GeoVolumeTwo.EtaTorsorCoh.classification X
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · exact neg_injective.comp (raw_inj _ A)
  · intro h
    obtain ⟨T,rfl⟩ := hs M h
    obtain ⟨ι,V,hV,⟨t⟩,_⟩ := hv T T
    obtain ⟨x,hx,a,hd,ha⟩ := hr R V hV (A := A) (Iso.refl M) T t
    refine ⟨globalClass R b s a,?_⟩
    have e := cech_match R b s hf hp hc A M (Iso.refl M) T V hV t x hx a hd ha
    rw [Iso.refl_hom,CategoryTheory.Functor.map_id] at e
    exact (he M T V hV t _).mp e
end

theorem result_conditional
    (hf : Specs.GeoVolumeTwo.EtaMiddleNerve.values_face.{u})
    (hp : Specs.GeoVolumeTwo.EtaMiddleNerve.faceProj.{u})
    (hr : Specs.GeoVolumeTwo.EtaMiddleNerve.represent.{u})
    (hv : Specs.GeoVolumeTwo.EtaMiddleNerve.commonCover.{u}) :
    Specs.GeoVolumeTwo.EtaMiddleHOne.result.{u} := by
  intro X R _ _ _ _ _ _ S T _ b e s w hn hw hl
  have hc := (GeoVolumeTwo.EtaCechCup.cechCup.2 X R S T b e s w hn hw hl).2.1
  have hi : IsIso (compareH (coords R b s)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr (isoAt R b s hf hp hr hv hc)
  exact ⟨asIso (compareH (coords R b s)), cech_match R b s hf hp hc⟩

end GeoVolumeTwo.Etale.MiddleHOne

theorem GeoVolumeTwo.Etale.MiddleHOne.result : Specs.GeoVolumeTwo.EtaMiddleHOne.result.{u} :=
  GeoVolumeTwo.Etale.MiddleHOne.result_conditional.{u}
    GeoVolumeTwo.Etale.MiddleNerve.values_face GeoVolumeTwo.Etale.MiddleNerve.faceProj
    GeoVolumeTwo.Etale.MiddleNerve.represent GeoVolumeTwo.Etale.MiddleNerve.commonCover
