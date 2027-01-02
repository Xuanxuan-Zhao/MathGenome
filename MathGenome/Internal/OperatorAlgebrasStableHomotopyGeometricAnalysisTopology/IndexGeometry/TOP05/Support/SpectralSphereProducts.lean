import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SpectralSphereProducts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Triangles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result2_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Result1_8
noncomputable section
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory MonObj
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.StableModels.Specs JointGeometry.StableModels.SuspensionGeometry.Specs
namespace IndexGeometry.TOP05.SpectralSphereProducts
open ModuleStabilitySpec
open TelescopeSpec TriangleSpec ConvolutionSpec OrthogonalComparison LevelSpec
universe u v w
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open SpectralSphereProductsSpec
open JointGeometry.StableModels (stableShiftEquivalence backwardShiftFunctor)
open private forwardShift_convenientShift sphereZeroCW from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact

abbrev S := stableShiftEquivalence.{u}.functor
def advance : forwardShiftFunctor ⋙ L ≅ L ⋙ S.{u} :=
  Classical.choice JointGeometry.StableModels.stableShiftEquivalence_forward

def succIso (E : ConvenientSpectrum.{u}) (j : ℤ) :
    S.obj (sphere E j) ≅ sphere E (j+1) :=
  (advance.app _).symm ≪≫ L.mapIso (eqToIso (forwardShift_convenientShift E j))

section
variable {X Y Z : H.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma coneTransport {A B C : H.{u}} {i : A ⟶ B} {q : B ⟶ C}
    (a : X ≅ A) (b : Y ≅ B) (c : Z ≅ C)
    (h : f ≫ b.hom = a.hom ≫ i) (k : g ≫ c.hom = b.hom ≫ q)
    (w : conePair i q) : conePair f g := by
  obtain ⟨D,E,l,x,y,z,r,t⟩ := w
  refine ⟨D,E,l,a ≪≫ x,b ≪≫ y,c ≪≫ z,?_,?_⟩
  · simp only [Iso.trans_hom,← Category.assoc,h]
    rw [Category.assoc,r,Category.assoc]
  · simp only [Iso.trans_hom,← Category.assoc,k]
    rw [Category.assoc,t,Category.assoc]

lemma coneFunctor {F G : H.{u} ⥤ H.{u}} (e : F ≅ G) :
    conePair (F.map f) (F.map g) ↔ conePair (G.map f) (G.map g) :=
  ⟨coneTransport (e.symm.app X) (e.symm.app Y) (e.symm.app Z)
    (e.inv.naturality f) (e.inv.naturality g),
   coneTransport (e.app X) (e.app Y) (e.app Z) (e.hom.naturality f) (e.hom.naturality g)⟩

/- Forward shift commutes with the levelwise cone. For reflection, insert a point level
in the strict arrow and lift all three comparison isomorphisms by full faithfulness. -/
lemma coneAdvance : conePair (S.map f) (S.map g) ↔ conePair f g := by
  constructor
  · rintro ⟨A,B,i,a,b,c,h,k⟩
    let l := backwardShiftFunctor.map i
    let p := convenientCofiberInclusion l
    let u := a ≪≫ advance.app (backwardShiftFunctor.obj A)
    let v := b ≪≫ advance.app (backwardShiftFunctor.obj B)
    let w := c ≪≫ advance.app (convenientMappingCofiber l)
    refine ⟨_,_,l,S.preimageIso u,S.preimageIso v,S.preimageIso w,?_,?_⟩
    · apply S.map_injective
      simp only [Functor.map_comp,Functor.preimageIso,Functor.map_preimage,u,v,Iso.trans_hom]
      rw [← Category.assoc,h,Category.assoc,Category.assoc]
      exact congrArg (a.hom ≫ ·) (advance.hom.naturality l)
    · apply S.map_injective
      simp only [Functor.map_comp,Functor.preimageIso,Functor.map_preimage,v,w,Iso.trans_hom]
      rw [← Category.assoc,k,Category.assoc,Category.assoc]
      exact congrArg (b.hom ≫ ·) (advance.hom.naturality p)
  · rintro ⟨A,B,i,a,b,c,h,k⟩
    refine ⟨_,_,forwardShiftFunctor.map i,S.mapIso a ≪≫ (advance.app A).symm,
      S.mapIso b ≪≫ (advance.app B).symm,S.mapIso c ≪≫ (advance.app _).symm,?_,?_⟩
    · simp only [Iso.trans_hom,Functor.mapIso_hom,← Category.assoc,← Functor.map_comp,h]
      rw [Functor.map_comp,Category.assoc,Category.assoc]
      exact congrArg (S.map a.hom ≫ ·) (advance.inv.naturality i)
    · simp only [Iso.trans_hom,Functor.mapIso_hom,← Category.assoc,← Functor.map_comp,k]
      rw [Functor.map_comp,Category.assoc,Category.assoc]
      exact congrArg (S.map b.hom ≫ ·) (advance.inv.naturality (convenientCofiberInclusion i))
end

lemma allDegrees (P : ℤ → Prop) (z : P 0) (step : ∀ i, P (i+1) ↔ P i) (i : ℤ) : P i := by
  induction i using Int.induction_on with
  | zero => exact z
  | succ n ih => exact (step _).mpr ih
  | pred n ih =>
    apply (step _).mp
    rw [sub_add_cancel]
    exact ih

section
variable [MonoidalCategory H.{u}] {s : ConvenientSpectrum.{u}}
    (unit : sphere s 0 ≅ 𝟙_ H)
    (shift : tensorLeft (sphere s 1) ≅ S)

def tensorZero : tensorLeft (sphere s 0) ≅ 𝟭 H :=
  (tensoringLeft H).mapIso unit ≪≫ leftUnitorNatIso H

def tensorSucc (n : ℤ) :
    tensorLeft (sphere s (n+1)) ≅ tensorLeft (sphere s n) ⋙ S :=
  (tensoringLeft H).mapIso ((succIso s n).symm ≪≫ (shift.app _).symm) ≪≫
    tensorLeftTensor _ _ ≪≫ Functor.isoWhiskerLeft _ shift

include unit shift in
lemma baseObj (n : ℤ) (E : ConvenientSpectrum.{u}) :
    Nonempty ((tensorLeft (sphere s n)).obj (L.obj E) ≅ sphere E n) := by
  refine allDegrees (fun j => Nonempty ((tensorLeft (sphere s j)).obj (L.obj E) ≅ sphere E j))
    ⟨(tensorZero unit).app _⟩ (fun j => ?_) n
  let a := (tensorSucc shift j).app (L.obj E)
  let b := succIso E j
  constructor
  · rintro ⟨t⟩
    exact ⟨S.preimageIso (a.symm ≪≫ t ≪≫ b.symm)⟩
  · rintro ⟨t⟩
    exact ⟨a ≪≫ S.mapIso t ≪≫ b⟩

include unit shift in
lemma cones (n : ℤ) {X Y Z : H.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : conePair f g) :
    conePair ((tensorLeft (sphere s n)).map f) ((tensorLeft (sphere s n)).map g) := by
  refine allDegrees (fun j => conePair ((tensorLeft (sphere s j)).map f)
    ((tensorLeft (sphere s j)).map g)) ((coneFunctor (tensorZero unit)).mpr h) ?_ n
  intro j
  exact (coneFunctor (tensorSucc shift j)).trans coneAdvance

def suspend : suspensionFunctor ⋙ L ≅ L ⋙ tensorLeft (sphere s 1) :=
  Classical.choice JointGeometry.StableModels.SuspensionStableComparison.suspensionLocalizationIso ≪≫
    advance ≪≫ Functor.isoWhiskerLeft _ shift.symm

end

open scoped OnePoint
open OrthogonalSpec

abbrev two : Spaces.Objects.{u} := ⟨sphereSpectrum.stage 0, by
  exact (convenientShift 0 (convenientSuspensionSpectrum
    sphereZeroCW)).property 0⟩

def orthUnit (U : Sp.{u}) (s₀ : ∀ n, homSpace.{u} 0 n ≃ₜ U.val.level n)
    (base : ∀ n, s₀ n ⟨∞⟩ = (U.val.level n).point)
    (act : ∀ m n (j : OrthogonalSpec.J m n) k, U.val.act j (s₀ m ⟨k⟩) =
      s₀ n ⟨compose j k⟩) : Enriched.F two 0 ≅ U := by
  let T := Enriched.F two.{u} 0
  let x := s₀ 0 ⟨unit 0⟩
  letI : DiscreteTopology two.{u}.val := inferInstanceAs (DiscreteTopology (ULift.{u} Bool))
  let e : BasedMap two.val (U.val.level 0) :=
    ⟨⟨fun z => if z.down then x else (U.val.level 0).point,
      continuous_of_discreteTopology⟩, rfl⟩
  let f : Map T U := Enriched.freeLift e
  let y := Enriched.generator two.{u} 0 (ULift.up true)
  let g : Map U T := {
    level n := ⟨⟨fun z => T.val.act ((s₀ n).symm z).down y,
      (T.property.continuous 0 n).comp
        ((Homeomorph.ulift.continuous.comp (s₀ n).symm.continuous).prodMk continuous_const)⟩, by
          change T.val.act ((s₀ n).symm (U.val.level n).point).down y = _
          erw [← base n,Homeomorph.symm_apply_apply]
          exact T.property.infinity _ _ _⟩
    natural := by
      intro m n j z
      obtain ⟨⟨k⟩,rfl⟩ := (s₀ m).surjective z
      change T.val.act ((s₀ n).symm _).down y = T.val.act j (T.val.act ((s₀ m).symm _).down y)
      erw [act,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
      exact T.property.composition _ _ _ }
  have fx : f.level 0 y = x := U.property.identity 0 x
  refine ⟨f,g,?_,?_⟩
  · apply (Enriched.freeEquiv (K := two) (a := 0) (X := T)).injective
    apply BasedMap.ext
    rintro ⟨_|_⟩
    · exact ((Enriched.freeEquiv (X := T) (a := 0) (K := two) ((show T ⟶ U from f) ≫ (show U ⟶ T from g))).point_eq).trans
        (Enriched.generator two 0).point_eq.symm
    · change g.level 0 (f.level 0 y) = y
      rw [fx]
      change T.val.act ((s₀ 0).symm (s₀ 0 _)).down y = y
      erw [Homeomorph.symm_apply_apply]
      exact T.property.identity _ _
  · apply Map.ext
    funext n
    apply BasedMap.ext
    intro z
    obtain ⟨⟨j⟩,rfl⟩ := (s₀ n).surjective z
    change f.level n (T.val.act ((s₀ n).symm (s₀ n ⟨j⟩)).down y) = s₀ n ⟨j⟩
    erw [Homeomorph.symm_apply_apply,Map.natural,fx]
    change U.val.act j (s₀ 0 ⟨unit 0⟩) = _
    rw [act,compose_unit]

def sphereUnitIso [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}]
    [(cofibrantObjects Sp.{u}).IsMonoidal] [MonoidalCategory H.{u}]
    [(CofibrantObject.ι ⋙ underlying.{u}).Monoidal]
    (s₀ : ∀ n, homSpace.{u} 0 n ≃ₜ (𝟙_ Sp.{u}).val.level n)
    (base : ∀ n, s₀ n ⟨∞⟩ = ((𝟙_ Sp.{u}).val.level n).point)
    (act : ∀ m n (j : OrthogonalSpec.J m n) k, (𝟙_ Sp.{u}).val.act j (s₀ m ⟨k⟩) =
      s₀ n ⟨compose j k⟩) :
    L.obj (Sequential.suspensionSpectrumOf two.{u}) ≅ 𝟙_ H :=
  L.mapIso (Classical.choice (Enriched.suspensionIso two)) ≪≫
    underlying.mapIso (orthUnit _ s₀ base act) ≪≫
    (Functor.Monoidal.εIso (CofibrantObject.ι ⋙ underlying)).symm

open scoped unitInterval
open Topology
abbrev circleObj : Spaces.Objects.{u} := ⟨SpaceBridge.circle, by
  let : T2Space SpaceBridge.circle.{u} := inferInstanceAs (T2Space (ULift.{u} (P202.Cellular.Sphere 2)))
  exact ⟨inferInstanceAs (UCompactlyGeneratedSpace.{u} (ULift.{u} (P202.Cellular.Sphere 2))),
    weakHausdorff_of_t2⟩⟩

lemma circleLift {X Y : BasedSpace.{u}} (p : BasedMap X Y)
    (hp : lifts (bd 1) p.hom) (f : BasedMap SpaceBridge.circle Y) :
    ∃ g : BasedMap SpaceBridge.circle X, p.comp g = f := by
  obtain ⟨q,hq,hb,hf,_⟩ := suspensionCircleTensors.{u}
  let b : C((bd 1).tgt,Y) := ⟨fun z => f (q (z 0)),
    f.hom.continuous.comp (q.continuous.comp (continuous_apply 0))⟩
  obtain ⟨l,hl,he⟩ := hp (ContinuousMap.const _ X.point) b (by
    apply ContinuousMap.ext
    intro z
    obtain ⟨i,h⟩ := z.property
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    change p X.point = f (q (z.val 0))
    rw [(hb _).mpr h,p.point_eq,f.point_eq])
  let v : I → X := fun t => l (fun _ => t)
  have hv (t : I) (h : q t = SpaceBridge.circle.point) : v t = X.point :=
    DFunLike.congr_fun hl ⟨fun _ => t,0,(hb t).mp h⟩
  choose r hr using hq.surjective
  have fac (t : I) : v (r (q t)) = v t := by
    rcases hf _ _ (hr (q t)) with h|h
    · rw [h]
    · exact (hv _ h).trans (hv _ ((hr _).symm.trans h)).symm
  have hc : Continuous (v ∘ r) := by
    apply hq.continuous_iff.mpr
    exact (l.continuous.comp (continuous_pi fun _ => continuous_id)).congr fun t => (fac t).symm
  refine ⟨⟨⟨_,hc⟩,hv _ (hr _)⟩,BasedMap.ext fun x => ?_⟩
  exact (DFunLike.congr_fun he (fun _ => r x)).trans (congrArg f (hr x))

abbrev C₁ := Enriched.F circleObj.{u} 0

section
variable [MonoidalCategory Sp.{u}] (d : ∀ A B : Sp.{u}, Day A B (A ⊗ B))
    (m : ∀ {X Y Z T : Sp.{u}} (f : X ⟶ Y) (g : Z ⟶ T),
      PushoutProductSpec.induced (d X Z) (d Y T) f g (f ⊗ₘ g))

/- Keep the same parametrization of the circle at every level and for every spectrum.
The formula on generators will identify the transposition on two circle factors. -/
include m in
lemma strictCircle :
    ∃ (b : restriction ⋙ suspensionFunctor ≅ tensorRight C₁.{u} ⋙ restriction) (q : I → circleObj.{u}.val),
      ∀ A n t x, (b.hom.app A).hom.level n (suspMk _ t x) =
        (d A C₁).p n 0 x (Enriched.generator circleObj 0 (q t)) := by
  obtain ⟨q,_,_,_,hc⟩ := suspensionCircleTensors.{u}
  choose l r hl hr eq using hc
  have wt (A : Sp.{u}) := (Convolution.tensor A circleObj).choose_spec (A ⊗ C₁) (d A C₁)
  choose e he using wt
  let a (A : Sp.{u}) (n : ℕ) := (r _ (A.property.convenient n)).trans (e A n)
  have point (A : Sp.{u}) (n : ℕ) : a A n (suspension (A.val.level n)).point =
      ((A ⊗ C₁).val.level n).point := by
    unfold a
    rw [Homeomorph.trans_apply,hr]
    change e A n (SpaceBridge.smashPoint _ _ (A.val.level n).point circleObj.val.point) = _
    rw [he]
    exact (Convolution.pairing (d A C₁)).left _ _ _
  have atPt (A : Sp.{u}) (n : ℕ) (t : I) x :
      a A n (suspMk (A.val.level n) t x) =
      (d A C₁).p n 0 x (Enriched.generator circleObj 0 (q t)) := by
    unfold a
    rw [Homeomorph.trans_apply,(eq _ _ t x).2]
    exact he A n x (q t)
  let f (A : Sp.{u}) : suspensionFunctor.obj (restrict A) ⟶ restrict (A ⊗ C₁) :=
    ⟨⟨fun n => ⟨⟨a A n,(a A n).continuous⟩,point A n⟩,by
      intro n t z
      induction z using Quot.inductionOn with
      | _ z =>
        obtain ⟨s,x⟩ := z
        change a A (n+1) (suspMk _ s (A.val.act (OrthogonalSpec.circle n t) x)) =
          (A ⊗ C₁).val.act (OrthogonalSpec.circle n t) (a A n (suspMk _ s x))
        rw [atPt,atPt]
        have h := (Convolution.pairing (d A C₁)).nat (OrthogonalSpec.circle n t) (unit 0) x
          (Enriched.generator circleObj 0 (q s))
        rw [C₁.property.identity,Convolution.dsZero] at h
        exact h⟩⟩
  let g (A : Sp.{u}) : restrict (A ⊗ C₁) ⟶ suspensionFunctor.obj (restrict A) :=
    ⟨⟨fun n => ⟨⟨(a A n).symm,(a A n).symm.continuous⟩,
      (a A n).symm_apply_eq.mpr (point A n).symm⟩,by
      intro n t z
      apply (a A (n+1)).injective
      refine ((a A (n+1)).apply_symm_apply _).trans ?_
      obtain ⟨x,rfl⟩ := (a A n).surjective z
      erw [Homeomorph.symm_apply_apply]
      exact ((f A).hom.commute n t x).symm⟩⟩
  refine ⟨NatIso.ofComponents (fun A => ⟨f A,g A,?_,?_⟩) ?_,q,atPt⟩
  · exact ObjectProperty.hom_ext _ (SpectrumMap.ext fun n x => (a A n).symm_apply_apply x)
  · exact ObjectProperty.hom_ext _ (SpectrumMap.ext fun n x => (a A n).apply_symm_apply x)
  · intro A B i
    apply ObjectProperty.hom_ext _
    apply SpectrumMap.ext
    intro n z
    induction z using Quot.inductionOn with
    | _ z =>
      obtain ⟨s,x⟩ := z
      change a B n (suspMk _ s ((show Map A B from i).level n x)) =
        (show Map _ _ from i ▷ C₁).level n (a A n (suspMk _ s x))
      rw [atPt,atPt]
      have h := m i (𝟙 C₁) n 0 x (Enriched.generator circleObj 0 (q s))
      rw [tensorHom_id] at h
      exact h.symm
end

lemma circleCofibrant [ModelCategory Sp.{u}] (hc : cofibrations Sp.{u} = cof orth) :
    IsCofibrant C₁.{u} := by
  rw [isCofibrant_iff,cofibration_iff,hc]
  intro X Y p hp
  refine ⟨fun {a b} sq => ?_⟩
  let e := Enriched.freeEquiv (a := 0) (K := circleObj) (X := Y)
  obtain ⟨g,hg⟩ := circleLift (orth.map p 0) (StableModel.diskTest LevelModel.orthConcrete hp 0 1)
    (e b)
  let t : C₁ ⟶ X := (Enriched.freeEquiv (a := 0) (K := circleObj) (X := X)).symm g
  refine ⟨⟨t,initialIsInitial.hom_ext _ _,e.injective ?_⟩⟩
  exact (congrArg (orth.map p 0).comp
    ((Enriched.freeEquiv (a := 0) (K := circleObj) (X := X)).apply_symm_apply g)).trans hg

lemma underlyingLocalization [ModelCategory Sp.{u}] (hw : weakEquivalences Sp.{u} = orthWeak) :
    underlying.{u}.IsLocalization (weakEquivalences Sp) := by
  rw [hw]
  obtain ⟨_,_,e,_,_,_,_,⟨a⟩,_⟩ := OrthogonalComparison.theorem1_8.{u}
  exact Functor.IsLocalization.of_iso orthWeak (L₁ := orthQ ⋙ e.inverse) a

section
variable [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    [(cofibrantObjects Sp.{u}).IsMonoidal] [MonoidalCategory H.{u}] [SymmetricCategory H.{u}]
    [(CofibrantObject.ι ⋙ underlying.{u}).Braided]

lemma circleTensor (hw : weakEquivalences Sp.{u} = orthWeak) (hc : cofibrations Sp.{u} = cof orth)
    (t : restriction ⋙ suspensionFunctor ≅ tensorRight C₁.{u} ⋙ restriction) :
    Nonempty (tensorLeft (underlying.obj C₁.{u}) ≅ S) := by
  have loc := underlyingLocalization hw
  let Q := CofibrantObject.ι ⋙ underlying.{u}
  let X : CofibrantObject Sp.{u} := ⟨C₁,circleCofibrant hc⟩
  let a : suspensionFunctor ⋙ L ≅ L ⋙ S.{u} :=
    Classical.choice JointGeometry.StableModels.SuspensionStableComparison.suspensionLocalizationIso ≪≫
      advance
  let b : tensorRight C₁ ⋙ underlying ≅ underlying ⋙ S.{u} :=
    Functor.isoWhiskerRight t.symm L ≪≫ Functor.isoWhiskerLeft restriction a
  let c : Q ⋙ tensorRight (Q.obj X) ≅ Q ⋙ S :=
    Functor.Monoidal.commTensorRight Q X ≪≫ Functor.isoWhiskerLeft CofibrantObject.ι b
  exact ⟨BraidedCategory.tensorLeftIsoTensorRight (Q.obj X) ≪≫
    Localization.liftNatIso Q (weakEquivalences (CofibrantObject Sp)) _ _ (tensorRight (Q.obj X)) S c⟩

end

namespace Coherence

/- Invertible successor maps allow a single recurrence on the entire integer line. -/
lemma recursion {P : ℤ → Type v} (z : P 0) (e : ∀ i, P i ≃ P (i+1)) :
    ∃ p : ∀ i, P i, p 0 = z ∧ ∀ i, p (i+1) = e i (p i) := by
  let back (i : ℤ) (_ : i ≤ 0) : P i → P (i-1) :=
    fun x => (e (i-1)).symm (cast (congrArg P (sub_add_cancel i 1).symm) x)
  let p (i : ℤ) := Int.inductionOn' (motive := P) i 0 z (fun j _ => e j) back
  refine ⟨p,Int.inductionOn'_self,fun i => ?_⟩
  by_cases hi : 0 ≤ i
  · exact Int.inductionOn'_add_one hi
  have h : p (i+1-1) = back (i+1) (by omega) (p (i+1)) :=
    Int.inductionOn'_sub_one (by omega)
  unfold back at h
  have aux (j : ℤ) (hj : j = i) (x : P (i+1)) (k : p j = (e j).symm (cast (congrArg P (show i+1 = j+1 by omega)) x)) : x = e i (p i) := by
    subst j
    rw [k,Equiv.apply_symm_apply]; rfl
  exact aux _ (add_sub_cancel_right _ _) _ h

variable {C : Type v} [Category.{w} C] [MonoidalCategory C]
variable {X A B D E G A' B' D' : C}

/- Extend a splitting by one left tensor factor. Full faithfulness makes this reversible. -/
def grow (h : (tensorLeft X).FullyFaithful) (a : A' ≅ X ⊗ A) (b : B' ≅ X ⊗ B) :
    (A ≅ B ⊗ D) ≃ (A' ≅ B' ⊗ D) :=
  h.isoEquiv.trans (Iso.isoCongr a.symm ((α_ X B D).symm ≪≫ whiskerRightIso b.symm D))

lemma grow_hom (h : (tensorLeft X).FullyFaithful) (a : A' ≅ X ⊗ A) (b : B' ≅ X ⊗ B)
    (p : A ≅ B ⊗ D) :
    (grow h a b p).hom = a.hom ≫ X ◁ p.hom ≫ (α_ _ _ _).inv ≫ b.inv ▷ D := rfl

def Assoc (p : A ≅ B ⊗ G) (q : B ≅ D ⊗ E) (r : A ≅ D ⊗ X) (t : X ≅ E ⊗ G) : Prop :=
  p.hom ≫ q.hom ▷ G ≫ (α_ D E G).hom = r.hom ≫ D ◁ t.hom

lemma grow_assoc {Y : C} (h : (tensorLeft X).FullyFaithful)
    (a : A' ≅ X ⊗ A) (b : B' ≅ X ⊗ B) (d : D' ≅ X ⊗ D)
    (p : A ≅ B ⊗ G) (q : B ≅ D ⊗ E) (r : A ≅ D ⊗ Y) (t : Y ≅ E ⊗ G) :
    Assoc (grow h a b p) (grow h b d q) (grow h a d r) t ↔ Assoc p q r t := by
  unfold Assoc
  simp only [grow_hom,comp_whiskerRight,Category.assoc,inv_hom_whiskerRight_assoc]
  have inj (f g : A ⟶ D ⊗ E ⊗ G) : X ◁ f = X ◁ g ↔ f = g :=
    ⟨fun e => h.map_injective e,fun e => by rw [e]⟩
  rw [← inj]
  simp only [whiskerLeft_comp]
  simp

  rw [associator_naturality_left, pentagon_inv_inv_hom_hom_inv_assoc, ← whisker_exchange,
    ← associator_inv_naturality_right_assoc]
  simp only [← Category.assoc, cancel_mono]

def splitAt (T : ℤ → C) (p : ∀ i j, T (i+j) ≅ T i ⊗ T j) (i j n : ℤ) (e : n = i+j) :=
  eqToIso (congrArg T e) ≪≫ p i j

variable (T : ℤ → C) (u₀ : T 0 ≅ 𝟙_ C) (x : ∀ i, T (i+1) ≅ X ⊗ T i)
  (h : (tensorLeft X).FullyFaithful)

def start (j : ℤ) : T (0+j) ≅ T 0 ⊗ T j :=
  eqToIso (congrArg T (zero_add j)) ≪≫ (λ_ (T j)).symm ≪≫ whiskerRightIso u₀.symm _

def stride (i j : ℤ) : (T (i+j) ≅ T i ⊗ T j) ≃ (T (i+1+j) ≅ T (i+1) ⊗ T j) :=
  grow h (eqToIso (congrArg T (show i+1+j = i+j+1 by omega)) ≪≫ x (i+j)) (x i)

include h u₀ x in
lemma system : ∃ p : ∀ i j, T (i+j) ≅ T i ⊗ T j,
    (∀ j, p 0 j = start T u₀ j) ∧
    ∀ i j n (e : n = i+j),
      splitAt T p (i+1) j (n+1) (by omega) =
      grow h (x n) (x i) (splitAt T p i j n e) := by
  choose q z s using fun j => recursion (P := fun i => T (i+j) ≅ T i ⊗ T j)
    (start T u₀ j) (fun i => stride T x h i j)
  refine ⟨fun i j => q j i,z,?_⟩
  rintro i j _ rfl
  apply Iso.ext
  simp only [splitAt,s,stride,Iso.trans_hom,eqToIso.hom,grow_hom,eqToHom_refl,
    Category.id_comp,Category.assoc,eqToHom_trans_assoc]

lemma base_assoc (p : ∀ i j, T (i+j) ≅ T i ⊗ T j)
    (z : ∀ j, p 0 j = start T u₀ j) (j k : ℤ) :
    Assoc (splitAt T p j k (j+k) rfl) (splitAt T p 0 j j (zero_add _).symm)
      (splitAt T p 0 (j+k) (j+k) (zero_add _).symm) (p j k) := by
  simp only [Assoc,splitAt,z,start,Iso.trans_hom,eqToIso.hom,Category.assoc,
    eqToHom_trans_assoc,eqToHom_refl,Category.id_comp,Iso.symm_hom,whiskerRightIso_hom,
    comp_whiskerRight]
  rw [associator_naturality_left,← leftUnitor_tensor_inv_assoc,← whisker_exchange,
    leftUnitor_inv_naturality_assoc]

def Law (p : ∀ i j, T (i+j) ≅ T i ⊗ T j) (i j k : ℤ) :=
  ∀ b a (hb : b = i+j) (ha : a = b+k),
    Assoc (splitAt T p b k a ha) (splitAt T p i j b hb)
      (splitAt T p i (j+k) a (by omega)) (p j k)

/- The pentagon makes associativity invariant under the successor recurrence. -/
include h u₀ x in
lemma associative : ∃ p : ∀ i j, T (i+j) ≅ T i ⊗ T j,
    ∀ i j k, Law T p i j k := by
  obtain ⟨p,z,s⟩ := system T u₀ x h
  refine ⟨p,fun i j k => allDegrees (fun n => Law T p n j k) ?_ ?_ i⟩
  · intro b a hb ha
    have eb : b = j := by omega
    have ea : a = j+k := by omega
    cases eb
    cases ea
    exact base_assoc T u₀ p z j k
  intro n
  constructor
  · intro ih b a hb ha
    have e := ih (b+1) (a+1) (by omega) (by omega)
    rw [s b k a ha,s n j b hb,s n (j+k) a (by omega),grow_assoc] at e
    exact e
  · intro ih b a hb ha
    obtain ⟨c,rfl⟩ : ∃ c, b = c+1 := ⟨b-1,by omega⟩
    obtain ⟨d,rfl⟩ : ∃ d, a = d+1 := ⟨a-1,by omega⟩
    rw [s c k d (by omega),s n j c (by omega),s n (j+k) d (by omega),grow_assoc]
    exact ih c d (by omega) (by omega)

lemma law_eq {p : ∀ i j, T (i+j) ≅ T i ⊗ T j} {i j k : ℤ} (l : Law T p i j k) :
    (p (i+j) k).hom ≫ (p i j).hom ▷ T k ≫ (α_ _ _ _).hom =
    eqToHom (congrArg T (add_assoc i j k)) ≫ (p i (j+k)).hom ≫ T i ◁ (p j k).hom := by
  simpa only [Assoc,splitAt,Iso.trans_hom,eqToIso.hom,eqToHom_refl,Category.id_comp,
    Category.assoc] using l (i+j) (i+j+k) rfl rfl
end Coherence

namespace Coherence
open BraidedCategory Preadditive
variable {C : Type v} [Category.{w} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
    (T : ℤ → C) (p : ∀ i j, T (i+j) ≅ T i ⊗ T j)
    (l : ∀ i j k, Law T p i j k)

def parity (i j : ℤ) := if Even (i*j) then (1 : ℤ) else -1
lemma square (i j : ℤ) : parity i j * parity i j = 1 := by
  unfold parity; split <;> simp

lemma parity_add (i j k : ℤ) : parity i (j+k) = parity i j * parity i k := by
  unfold parity
  simp only [mul_add,Int.even_add]
  by_cases a : Even (i*j) <;> by_cases b : Even (i*k) <;> simp [a,b]

def Comm (i j : ℤ) :=
  ∀ n (e : n = i+j), (splitAt T p i j n e).hom ≫ (β_ _ _).hom =
    parity i j • (splitAt T p j i n (by omega)).hom

lemma reverse {i j : ℤ} (a : Comm T p i j) : Comm T p j i := by
  intro n e
  have b := a n (by omega)
  rw [← cancel_mono (β_ (T i) (T j)).hom,Category.assoc,SymmetricCategory.symmetry,
    Category.comp_id,zsmul_comp,b,smul_smul,show parity j i = parity i j by unfold parity; rw [mul_comm],
    square,one_smul]

/- The hexagon makes the commutation law for j + k equivalent to that for k
when the law for j is known and tensoring on the left by T j is faithful. -/
include l in
lemma commute_step (i j k : ℤ) (a : Comm T p i j)
    [(tensorLeft (T j)).Additive] [(tensorLeft (T j)).Faithful]
    [(tensorRight (T k)).Additive] :
    Comm T p i (j+k) ↔ Comm T p i k := by
  have core (n : ℤ) (e : n = i+(j+k)) :
      ((splitAt T p i (j+k) n e).hom ≫ (β_ _ _).hom =
        parity i (j+k) • (splitAt T p (j+k) i n (by omega)).hom) ↔
      ((splitAt T p i k (i+k) rfl).hom ≫ (β_ _ _).hom =
        parity i k • (splitAt T p k i (i+k) (by omega)).hom) := by
    have h₁ := l i j k (i+j) n rfl (by omega)
    have h₂ := l j i k (i+j) n (by omega) (by omega)
    have h₃ := l j k i (j+k) n rfl (by omega)
    unfold Assoc at h₁ h₂ h₃
    have aux (i j : ℤ) : splitAt T p i j (i+j) rfl = p i j := Iso.refl_trans _
    rw [aux] at h₁ h₃
    have h₄ := a (i+j) rfl
    rw [aux] at h₄
    rw [← cancel_mono ((p j k).hom ▷ T i ≫ (α_ (T j) (T k) (T i)).hom),
      zsmul_comp,h₃,Category.assoc,← braiding_naturality_right_assoc,
      ← Category.assoc,← h₁,Category.assoc,Category.assoc,hexagon_forward,
      ← comp_whiskerRight_assoc,h₄]
    have wt (r : ℤ) {X Y : C} (f : X ⟶ Y) : (r • f) ▷ T k = r • (f ▷ T k) :=
      (tensorRight (T k)).map_zsmul
    rw [wt,zsmul_comp,comp_zsmul,← Category.assoc _ (α_ _ _ _).hom,
      ← Category.assoc, h₂,Category.assoc,← whiskerLeft_comp,parity_add,mul_smul]
    have c (f g : T n ⟶ T j ⊗ T k ⊗ T i) : parity i j • f = parity i j • g ↔ f = g := by
      unfold parity; split <;> simp
    rw [c,aux]
    have move (b : ℤ) (hb : b = k+i) :
        (splitAt T p j (k+i) n (by omega)).hom ≫ T j ◁ (p k i).hom =
        (splitAt T p j b n (by omega)).hom ≫ T j ◁ (splitAt T p k i b hb).hom := by
      subst b
      rw [aux]
    have wl (r : ℤ) {X Y : C} (f : X ⟶ Y) : T j ◁ (r • f) = r • (T j ◁ f) :=
      (tensorLeft (T j)).map_zsmul
    rw [move (i+k) (by omega), ← comp_zsmul,← wl,cancel_epi]
    exact ⟨fun e => (tensorLeft (T j)).map_injective e,fun e => by rw [e]⟩
  constructor
  · intro w n e
    subst n
    exact (core _ rfl).mp (w _ rfl)
  · intro w n e
    exact (core n e).mpr (w _ rfl)

include l in
lemma signs (self : (β_ (T 1) (T 1)).hom = -𝟙 _)
    [(tensorLeft (T 1)).Additive] [(tensorLeft (T 1)).Faithful]
    [∀ j, (tensorRight (T j)).Additive] :
    ∀ i j, (p i j).hom ≫ (β_ _ _).hom =
      parity i j • (eqToHom (congrArg T (add_comm i j)) ≫ (p j i).hom) := by
  have one : Comm T p 1 1 := by
    intro n e
    rw [self,comp_neg,Category.comp_id,show parity 1 1 = -1 by simp [parity],neg_one_smul]
  have row (i : ℤ) (a : Comm T p i 1) (j : ℤ) : Comm T p i j := by
    have step (k : ℤ) : Comm T p i (k+1) ↔ Comm T p i k := by
      rw [add_comm]
      exact commute_step T p l i 1 k a
    exact allDegrees (Comm T p i) ((step 0).mp (by simpa using a)) step j
  intro i j
  have h := row i (reverse T p (row 1 one i)) j (i+j) rfl
  simpa only [splitAt,Iso.trans_hom,eqToIso.hom,eqToHom_refl,Category.id_comp] using h
end Coherence

open private reflectCoordinate suspended_id_has_inverse stablePreadditiveStructure from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableExact_Additivity
open private quarterTurn quarterTurn_zero quarterTurn_one quarterTurn_boundary
  squareHomotopy doubleSuspensionMap doubleSuspensionMap_boundary swap_boundary SquareBoundary from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels_SuspensionGeometry

local instance stableAdd : Preadditive H.{u} := stablePreadditiveStructure

lemma reflectionNeg (E : ConvenientSpectrum.{u}) :
    L.map (reflectCoordinate E) = -𝟙 _ := by
  obtain ⟨A,i,h,_,w⟩ := JointGeometry.CWReplacement.cwReplacement E
  have a : 𝟙 (L.obj (suspensionFunctor.obj A)) + L.map (reflectCoordinate A) = 0 :=
    suspended_id_has_inverse A h
  have b : L.map (reflectCoordinate A) = -𝟙 _ := neg_eq_of_add_eq_zero_right a |>.symm
  have t : suspensionFunctor.map i ≫ reflectCoordinate E =
      reflectCoordinate A ≫ suspensionFunctor.map i := by
    apply ObjectProperty.hom_ext _
    apply SpectrumMap.ext
    intro n z
    exact Quot.inductionOn z fun _ => rfl
  have hi : IsIso (L.map i) := convenientStableEquivalence.Q_inverts _ w
  let c : suspensionFunctor ⋙ L ≅ L ⋙ S.{u} :=
    Classical.choice JointGeometry.StableModels.SuspensionStableComparison.suspensionLocalizationIso ≪≫
      advance
  have hi' : IsIso (L.map (suspensionFunctor.map i)) := by
    change IsIso ((suspensionFunctor ⋙ L).map i)
    rw [← NatIso.naturality_2 c i]
    have : IsIso ((L ⋙ S).map i) := show IsIso (S.map (L.map i)) from inferInstance
    infer_instance
  rw [← cancel_epi (L.map (suspensionFunctor.map i)),← L.map_comp,t,L.map_comp,b]
  simp

abbrev sus := suspensionFunctor.{u}

/- A quarter turn carries the transposition to reflection in the outer coordinate. -/
lemma swapNeg (E : ConvenientSpectrum.{u})
    (f : sus.obj (sus.obj E) ⟶ sus.obj (sus.obj E))
    (hf : ∀ n t r x, f.hom.level n (suspMk _ t (suspMk _ r x)) =
      suspMk _ r (suspMk _ t x)) : L.map f = -𝟙 _ := by
  let q : C(I × (I × I),I × I) := ⟨fun z => (quarterTurn z).swap,
    continuous_swap.comp quarterTurn.continuous⟩
  have hq (s : I) (p : I × I) (h : SquareBoundary p) : SquareBoundary (q (s,p)) :=
    swap_boundary (quarterTurn_boundary s p h)
  let g := reflectCoordinate (sus.obj E)
  rw [← reflectionNeg (sus.obj E)]
  apply JointGeometry.StableModels.localized_maps_eq_of_homotopy
  let a (n : ℕ) := BasedMap.id (suspension (E.obj.stage n))
  refine ⟨fun n => squareHomotopy (doubleSuspensionMap (a n) q)
    (doubleSuspensionMap_boundary (a n) q hq) (f.hom.level n) (g.hom.level n) ?_ ?_,?_⟩
  · intro t r x
    erw [hf]
    change suspMk _ (quarterTurn (0,t,r)).2 (suspMk _ (quarterTurn (0,t,r)).1 x) = _
    rw [quarterTurn_zero]
  · intro t r x
    change suspMk _ (quarterTurn (1,t,r)).2 (suspMk _ (quarterTurn (1,t,r)).1 x) = _
    rw [quarterTurn_one]
    rfl
  · intro n s t z
    refine Quot.inductionOn z ?_
    rintro ⟨r,y⟩
    exact Quot.inductionOn y fun _ => rfl

abbrev U₀ := Enriched.F two.{u} 0
def gen₀ : U₀.{u}.val.level 0 := Enriched.generator two 0 (ULift.up true)

lemma unitMap (Y : Sp.{u}) (y : Y.val.level 0) :
    ∃ g : U₀ ⟶ Y, (show Map U₀ Y from g).level 0 gen₀ = y := by
  let : DiscreteTopology two.{u}.val := inferInstanceAs (DiscreteTopology (ULift.{u} Bool))
  let e : BasedMap two.val (Y.val.level 0) :=
    ⟨⟨fun z => if z.down then y else (Y.val.level 0).point,
      continuous_of_discreteTopology⟩,rfl⟩
  exact ⟨Enriched.freeLift e,Y.property.identity 0 y⟩

open BraidedCategory
lemma braidUnit {C : Type v} [Category.{w} C] [MonoidalCategory C] [BraidedCategory C]
    {A : C} (u₀ : A ≅ 𝟙_ C) : (β_ A A).hom = 𝟙 _ := by
  rw [← cancel_mono (u₀.hom ⊗ₘ u₀.hom),← braiding_naturality,braiding_tensorUnit_left]
  simp [unitors_equal]


section
variable [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    (d : ∀ A B : Sp.{u}, Day A B (A ⊗ B))
    (m : ∀ {X Y Z T : Sp.{u}} (f : X ⟶ Y) (g : Z ⟶ T),
      PushoutProductSpec.induced (d X Z) (d Y T) f g (f ⊗ₘ g))

abbrev ev {A B : Sp.{u}} (f : A ⟶ B) (n : ℕ) := (show Map A B from f).level n

/- Evaluate the braiding on pairs of maps from the unit. Naturality forces the swap
even though the hypotheses do not specify a coordinate formula for the braiding. -/
include m in
lemma strictSign (u₀ : U₀.{u} ≅ 𝟙_ Sp) :
    underlying.map (β_ C₁.{u} C₁).hom = -𝟙 _ := by
  obtain ⟨b,q,be⟩ := strictCircle d m
  let v (t : I) := Enriched.generator circleObj.{u} 0 (q t)
  choose g hg using fun t => unitMap C₁ (v t)
  let r (A : Sp.{u}) : U₀ ⊗ A ≅ A := whiskerRightIso u₀ A ≪≫ λ_ A
  let a : sus.obj (restrict U₀) ≅ restrict C₁ := b.app U₀ ≪≫ restriction.mapIso (r C₁)
  let z : sus.obj (sus.obj (restrict U₀)) ≅ restrict (C₁ ⊗ C₁) :=
    sus.mapIso a ≪≫ b.app C₁
  let h (n : ℕ) (x : U₀.{u}.val.level n) :=
    ev (r U₀).hom n ((d U₀ U₀).p n 0 x gen₀)
  have inner (n : ℕ) (t : I) (x : U₀.{u}.val.level n) :
      a.hom.hom.level n (suspMk _ t x) = ev (g t) n (h n x) := by
    have nat : (𝟙 U₀ ⊗ₘ g t) ≫ (r C₁).hom = (r U₀).hom ≫ g t := by
      simp only [r,Iso.trans_hom,whiskerRightIso_hom,id_tensorHom,Category.assoc,
        whisker_exchange_assoc,leftUnitor_naturality]
    have w : ev (𝟙 U₀ ⊗ₘ g t) n ((d U₀ U₀).p n 0 x gen₀) =
        (d U₀ C₁).p n 0 x (v t) := by
      rw [← hg t]
      exact m (𝟙 U₀) (g t) n 0 x gen₀
    change ev (r C₁).hom n ((b.hom.app U₀).hom.level n (suspMk _ t x)) = _
    erw [be,← w]
    exact congrArg (fun k => ev k n ((d U₀ U₀).p n 0 x gen₀)) nat
  have outer (n : ℕ) (t s : I) (x : U₀.{u}.val.level n) :
      z.hom.hom.level n (suspMk _ t (suspMk _ s x)) =
        ev (g s ⊗ₘ g t) n ((d U₀ U₀).p n 0 (h n x) gen₀) := by
    change (b.hom.app C₁).hom.level n (suspMk _ t (a.hom.hom.level n (suspMk _ s x))) = _
    erw [be,inner]
    exact ((m (g s) (g t) n 0 (h n x) gen₀).trans
      (congrArg ((d C₁ C₁).p n 0 (ev (g s) n (h n x))) (hg t))).symm
  let B := restriction.map (β_ C₁.{u} C₁).hom
  have flip (s t : I) : (g s ⊗ₘ g t) ≫ (β_ C₁ C₁).hom = g t ⊗ₘ g s := by
    rw [braiding_naturality,braidUnit u₀,Category.id_comp]
  have w : L.map (z.hom ≫ B ≫ z.inv) = -𝟙 _ := by
    apply swapNeg
    intro n t s x
    let y := suspMk (suspension (U₀.val.level n)) s (suspMk _ t x)
    have e : B.hom.level n (z.hom.hom.level n (suspMk _ t (suspMk _ s x))) =
        z.hom.hom.level n y := by
      unfold y
      erw [outer,outer]
      exact congrArg (fun k => ev k n ((d U₀ U₀).p n 0 (h n x) gen₀)) (flip s t)
    change z.inv.hom.level n (B.hom.level n (z.hom.hom.level n _)) = _
    rw [e]
    exact congrArg (fun k : sus.obj (sus.obj (restrict U₀)) ⟶ _ => k.hom.level n y) z.hom_inv_id
  change L.map B = _
  rw [L.map_comp,L.map_comp] at w
  rw [← cancel_epi (L.map z.hom),← cancel_mono (L.map z.inv),Category.assoc,w]
  simp
  erw [Category.id_comp,← L.map_comp,z.hom_inv_id,L.map_id]
end

lemma spherePowers [MonoidalCategory H.{u}] [SymmetricCategory H.{u}]
    (s : ConvenientSpectrum.{u}) (u₀ : sphere s 0 ≅ 𝟙_ H)
    (shift : tensorLeft (sphere s 1) ≅ S)
    (self : (β_ (sphere s 1) (sphere s 1)).hom = -𝟙 _) : Nonempty (Products s) := by
  let T := sphere s
  let x (i : ℤ) : T (i+1) ≅ T 1 ⊗ T i := (succIso s i).symm ≪≫ (shift.app _).symm
  have ie : (tensorLeft (T 1)).IsEquivalence := Functor.isEquivalence_of_iso shift.symm
  obtain ⟨p,l⟩ := Coherence.associative T u₀ x (Functor.FullyFaithful.ofFullyFaithful _)
  let cancel (i j : ℤ) (a : j+i = 0) : tensorLeft (T i) ⋙ tensorLeft (T j) ≅ 𝟭 H :=
    (tensorLeftTensor _ _).symm ≪≫ (tensoringLeft H).mapIso
      ((p j i).symm ≪≫ eqToIso (congrArg T a) ≪≫ u₀) ≪≫ leftUnitorNatIso H
  have inv (i : ℤ) : (tensorLeft (T i)).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (tensorLeft (T i)) (tensorLeft (T (-i)))
      (cancel i (-i) (neg_add_cancel i)).symm
      (cancel (-i) i (add_neg_cancel i))).isEquivalence_functor
  let : HasFiniteBiproducts H.{u} :=
    JointGeometry.StableExact.Biproducts.stableHasFiniteBiproducts _
  let : HasBinaryBiproducts H.{u} := hasBinaryBiproducts_of_finite_biproducts _
  have add (i : ℤ) : (tensorLeft (T i)).Additive := by
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorLeft (T i))
    exact Functor.additive_of_preservesBinaryBiproducts _
  have ar (i : ℤ) : (tensorRight (T i)).Additive :=
    Functor.additive_of_iso (tensorLeftIsoTensorRight _)
  exact ⟨⟨u₀,p,Coherence.signs T p l self,fun i j k => Coherence.law_eq T (l i j k),
    fun n E => Classical.choice (baseObj u₀ shift n E), suspend shift, cones u₀ shift⟩⟩

lemma transferSign {C : Type v} [Category.{w} C] [MonoidalCategory C] [BraidedCategory C]
    [Preadditive C] {X Y : C} (a : X ≅ Y) (h : (β_ Y Y).hom = -𝟙 _) :
    (β_ X X).hom = -𝟙 _ := by
  rw [← cancel_mono (a.hom ⊗ₘ a.hom),← braiding_naturality,h]
  simp

lemma derivedSign [ModelCategory Sp.{u}] [MonoidalCategory Sp.{u}] [SymmetricCategory Sp.{u}]
    [(cofibrantObjects Sp.{u}).IsMonoidal] [MonoidalCategory H.{u}] [SymmetricCategory H.{u}]
    [(CofibrantObject.ι ⋙ underlying.{u}).Braided]
    (hc : cofibrations Sp.{u} = cof orth)
    (h : underlying.map (β_ C₁.{u} C₁).hom = -𝟙 _) :
    (β_ (underlying.obj C₁.{u}) (underlying.obj C₁)).hom = -𝟙 _ := by
  let Q := CofibrantObject.ι ⋙ underlying.{u}
  let X : CofibrantObject Sp.{u} := ⟨C₁,circleCofibrant hc⟩
  change (β_ (Q.obj X) (Q.obj X)).hom = -𝟙 _
  change Q.map (β_ X X).hom = -𝟙 _ at h
  rw [← cancel_mono (Functor.LaxMonoidal.μ Q X X),← Functor.LaxBraided.braided,h]
  simp

theorem products : Expected.products.{u} := by
  intro M N R C I d s₀ base act m hw hc
  have loc := underlyingLocalization hw
  obtain ⟨t,r,b,_⟩ := DerivedSmash.descend underlying (DerivedSmash.boxOfDay hw hc d m)
  let s := Triangles.sphereSeq.{u}
  refine ⟨stableAdd,t,r,b,s,rfl,?_⟩
  let unit : sphere s 0 ≅ 𝟙_ H := sphereUnitIso s₀ base act
  obtain ⟨a,_,_⟩ := strictCircle d m
  obtain ⟨e⟩ := circleTensor hw hc a
  let v : sphere s 1 ≅ underlying.obj C₁ :=
    (succIso s 0).symm ≪≫ S.mapIso unit ≪≫ (e.app _).symm ≪≫ ρ_ _
  exact spherePowers s unit ((tensoringLeft H).mapIso v ≪≫ e)
    (transferSign v (derivedSign hc (strictSign d m (orthUnit _ s₀ base act))))

end IndexGeometry.TOP05.SpectralSphereProducts
