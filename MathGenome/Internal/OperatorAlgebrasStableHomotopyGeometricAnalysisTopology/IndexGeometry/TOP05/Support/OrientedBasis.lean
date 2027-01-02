import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OrientedBasis
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedCapLayers
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedBottomImage
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedThomWords
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.OrientedThomBasis
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory MonoidalCategory HomotopicalAlgebra JointGeometry.Spectra.Specs
open scoped DirectSum Classical
namespace IndexGeometry.TOP05.OrientedBasis
open ThomSpectra OrientedBasisSpec ThomHomologySpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

theorem realization :
    ∃ (_ : ModelCategory C) (_ : MonoidalCategory C) (_ : SymmetricCategory C)
      (_ : (cofibrantObjects C).IsMonoidal) (_ : MonoidalCategory H) (_ : SymmetricCategory H)
      (_ : (CofibrantObject.ι ⋙ Q).Braided) (B : Presentation) (_ : Grading),
      B.coherent ∧ Nonempty (MU B) := by
  obtain ⟨_,_,mc,cm,cs,cmc,hm,hs,br,B,G,hB,_,_,A,R,d,Y,red,bl,cmp,sw,st,h,
    M,e,m,g,a,inc,comm,_,un,mult⟩ := ThomSpectra.thomSpectra
  obtain ⟨c⟩ := RankOne.comparison A R
  exact ⟨mc,cm,cs,cmc,hm,hs,br,B,G,hB,
    ⟨⟨A,R,red,bl,cmp,sw,c,d,st,Y,h,M,e,m,g,a,inc,comm,un,mult⟩⟩⟩

section Models
open OrthogonalSpec JointTopology.Bundles
open private intoK from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] (B : Presentation)

include B

theorem freeProjective : Nonempty (Free 0 CP) :=
  OrientedThomRealization.freeAtLevel B
    ⟨_,@Incidence.plusObj _ _ LineClasses.classification.1.some⟩ 0

theorem freeNegative : Nonempty (Free 2 OrientationSpec.S0) :=
  OrientedThomRealization.freeAtLevel B ⟨_,Incidence.pointObj⟩ 2

theorem projectiveDiagonal (P : Free 0 CP) :
    ∃ diag : P.F.obj ⟶ P.F.obj ⊗ P.F.obj,
      ∀ p, (show Map _ _ from diag).level 0 (P.gen p) =
        (B.day _ _).p 0 0 (P.gen p) (P.gen p) := by
  obtain ⟨w⟩ := LineClasses.classification.1
  have cg := (Incidence.plusObj RankOneSpec.P).1.1
  let q := Convolution.pairing (B.day P.F.obj P.F.obj)
  have hd := intoK.{0} (P.gen.hom.continuous.prodMk P.gen.hom.continuous)
  let v : BasedMap CP ((P.F.obj ⊗ P.F.obj).val.level 0) :=
    ⟨⟨fun p => q.pair 0 0 (P.gen p) (P.gen p),
      (q.cont 0 0).comp hd⟩,
      by change q.pair _ _ (P.gen CP.point) _ = _; rw [P.gen.point_eq,q.left]⟩
  exact (P.universal _ v).exists

theorem projectiveAugmentation (P : Free 0 CP) :
    ∃ aug : P.F.obj ⟶ 𝟙_ C,
      ∀ p : RankOneSpec.P, (show Map _ _ from aug).level 0 (P.gen (.inl p)) =
        B.sphere 0 ⟨unit 0⟩ := by
  let v : BasedMap CP ((𝟙_ C).val.level 0) :=
    ⟨⟨Sum.elim (fun _ => B.sphere 0 ⟨unit 0⟩) (fun _ => ((𝟙_ C).val.level 0).point),
      continuous_const.sumElim continuous_const⟩,rfl⟩
  obtain ⟨a,h,_⟩ := P.universal _ v
  exact ⟨a,fun p => h (.inl p)⟩

open Enriched _root_.IndexGeometry.TOP05.Convolution SpaceBridge
theorem onProduct {X Y : BasedSpace.{0}} {a b : ℕ} (hX : IsCGWH X) (hY : IsCGWH Y)
    (P : Free a X) (N : Free b Y) (Z : C)
    (u : BasedMap (smash X Y) (Z.val.level (a+b))) :
    ∃ f : P.F.obj ⊗ N.F.obj ⟶ Z, ∀ x y, (show Map _ _ from f).level _
      ((B.day _ _).p a b (P.gen x) (N.gen y)) = u (smashPoint X Y x y) := by
  let K : Spaces.Objects := ⟨X,hX⟩
  let L' : Spaces.Objects := ⟨Y,hY⟩
  obtain ⟨i,hi,_⟩ := P.universal (F K a) (generator K a)
  obtain ⟨j,hj,_⟩ := N.universal (F L' b) (generator L' b)
  let t := B.day (F K a) (F L' b)
  let v := freeLift (K := spaceSmash K L') (a := a+b) (X := Z) u
  refine ⟨(i ⊗ₘ j) ≫ (freeIso t).hom ≫ v,fun x y => ?_⟩
  change v.level _ ((liftPair t (freePair K L' a b)).level _
    ((show Map _ _ from i ⊗ₘ j).level _ _)) = _
  rw [B.induced i j,hi,hj,liftP]
  change Z.val.act (directSum (unit a) (unit b)) (u (smashPoint X Y x y)) = _
  rw [dsUnit,Z.property.identity]

open private continuous_from_kification_id from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

omit B in
def overS0 {X Y : BasedSpace.{0}} (v : BasedMap X Y) :
    BasedMap (smash X OrientationSpec.S0) Y := by
  let f (x : X) : OrientationSpec.S0 → Y :=
    Sum.elim (fun _ => v x) (fun _ => Y.point)
  apply smashDesc f
  · have h : Continuous (fun p : X × OrientationSpec.S0 => f p.1 p.2) := by
      rw [continuous_iff_continuousAt]
      rintro ⟨x,y⟩
      have hy : ∀ᶠ z : X × OrientationSpec.S0 in nhds (x,y), z.2 = y :=
        (continuous_snd.tendsto (x,y)).eventually (by
          change ∀ᶠ z : (PUnit : Type) ⊕ (PUnit : Type) in nhds y, z = y
          simp)
      have hc : Continuous (fun p : X × OrientationSpec.S0 => f p.1 y) := by
        cases y
        · exact v.hom.continuous.comp continuous_fst
        · exact continuous_const
      exact hc.continuousAt.congr (hy.mono fun z hz => congrArg (f z.1) hz.symm)
    exact h.comp (@continuous_from_kification_id.{0} (X × OrientationSpec.S0) _)
  · rintro (_|_)
    · exact v.point_eq
    · rfl
  · intro x; rfl

theorem rankProjection (W : MU B) (P : Free 0 CP) (N : Free 2 OrientationSpec.S0) :
    ∃ proj : P.F.obj ⊗ N.F.obj ⟶ (W.g 1).F.obj, ∀ p : RankOneSpec.P,
      (show Map _ _ from proj).level 2
        ((B.day _ _).p 0 2 (P.gen (.inl p)) (N.gen (.inl PUnit.unit))) = line W p := by
  obtain ⟨w⟩ := LineClasses.classification.1
  let l : BasedMap CP (W.A.level 1) :=
    ⟨⟨Sum.elim W.coord.h (fun _ => W.A.pt 1),W.coord.h.continuous.sumElim continuous_const⟩,rfl⟩
  let v : BasedMap CP (W.Y.obj.stage (2*1)) := (W.h 1).1.symm ▸ l
  have hv (x : CP) : v x =
      cast (congrArg (fun X : BasedSpace.{0} => ↥X) (W.h 1).1.symm) (l x) := by
    generalize W.Y.obj.stage (2*1) = Z, (W.h 1).1 = e at *
    cases e
    rfl
  obtain ⟨p,hp⟩ := onProduct B (Incidence.plusObj RankOneSpec.P).1 Incidence.pointObj.1
    P N (W.g 1).F.obj (overS0 ((genMap (W.g 1)).comp v))
  refine ⟨p,fun x => (hp (.inl x) (.inl PUnit.unit)).trans ?_⟩
  exact congrArg (point (W.g 1)) (hv (.inl x))

open scoped OnePoint
open ThomLevels
omit B in
lemma suspensionPoint {X Y : BasedSpace.{0}} (h : X ≃ₜ Y) (e : h X.point = Y.point) :
    suspCongr h e (suspension X).point = (suspension Y).point :=
  suspMk_eq_point (X := Y) (t := 0) (x := h X.point) (Or.inl rfl)

omit B in
theorem sphereHomeo : ∃ e : Incidence.sphere.{0} 2 ≃ₜ Sphere, e (Incidence.sphere 2).point = Sphere.point := by
  let f : ULift.{0} Bool → OnePoint (PUnit : Type) :=
    fun x => if x.down then OnePoint.some PUnit.unit else ∞
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨_|_⟩ ⟨_|_⟩ <;> simp [f]
    · intro x
      induction x using OnePoint.rec with
      | infty => exact ⟨⟨false⟩,rfl⟩
      | coe x => exact ⟨⟨true⟩,rfl⟩
  let : CompactSpace (Incidence.sphere.{0} 0) := inferInstanceAs (CompactSpace (ULift.{0} Bool))
  let : DiscreteTopology (Incidence.sphere.{0} 0) := inferInstanceAs (DiscreteTopology (ULift.{0} Bool))
  let : T2Space (compactify (PUnit : Type)) := inferInstanceAs (T2Space (OnePoint (PUnit : Type)))
  let a : Incidence.sphere.{0} 0 ≃ₜ compactify (PUnit : Type) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) continuous_of_discreteTopology
  have ha : a (Incidence.sphere 0).point = (compactify (PUnit : Type)).point := rfl
  let g : ℂ × (PUnit : Type) ≃ₜ Frames.Std ℂ 1 :=
    { toFun := fun z _ => z.1
      invFun := fun v => (v 0,PUnit.unit)
      left_inv := fun _ => rfl
      right_inv := fun v => by ext i; fin_cases i; rfl
      continuous_toFun := continuous_pi fun _ => continuous_fst
      continuous_invFun := (continuous_apply 0).prodMk continuous_const }
  obtain ⟨b,hb,_⟩ := complexLineFormula (PUnit : Type)
  let e : Incidence.sphere.{0} 2 ≃ₜ Sphere :=
    ((suspCongr (suspCongr a ha) (suspensionPoint a ha)).trans b).trans g.onePointCongr
  refine ⟨e,?_⟩
  exact congrArg g.onePointCongr ((congrArg b (suspensionPoint (suspCongr a ha)
    (suspensionPoint a ha))).trans hb)

omit B in
theorem sphereObject : Cohomology.IsObject Sphere := by
  obtain ⟨e,he⟩ := sphereHomeo
  exact Incidence.transferObj (X := Incidence.sphere 2) e he (Incidence.sphereObj 2)

theorem freeCell : Nonempty (Free 2 Sphere) :=
  OrientedThomRealization.freeAtLevel B ⟨_,sphereObject⟩ 2

theorem rankBottom (W : MU B) (cell : Free 2 Sphere) :
    ∃ bottom : cell.F.obj ⟶ (W.g 1).F.obj,
      (∀ v : Frames.Std ℂ 1, ∀ p : RankOneSpec.P, p.space = RankOneSpec.affine (v 0) →
        (show Map _ _ from bottom).level 2 (cell.gen (OnePoint.some v)) = line W p) ∧
      (show Map _ _ from bottom).level 2 (cell.gen ∞) = line W W.coord.p := by
  let v := (genMap (W.g 1)).comp ((ThomSpectra.transport (W.h 1).1.symm).comp (W.R.η 1))
  obtain ⟨l,h,_⟩ := cell.universal _ v
  refine ⟨l,fun z p hp => (h _).trans ?_,(h _).trans ?_⟩
  · apply congrArg (point (W.g 1))
    refine (ThomSpectra.transport_eval (W.h 1).1.symm (W.R.η 1 (OnePoint.some z))).trans ?_
    rw [W.coord.fiber p _ hp]
    rw [show (fun _ : Fin 1 => z 0) = z by funext i; fin_cases i; rfl]
  · apply congrArg (point (W.g 1))
    refine (ThomSpectra.transport_eval (W.h 1).1.symm (W.R.η 1 ∞)).trans ?_
    rw [W.coord.point]
    exact congrArg _ (W.R.η 1).point_eq

open private total0 from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Enriched
omit B in
def complexCoordinates : Frames.Std ℂ 1 ≃ₜ Total 0 2 := by
  let f : V 0 →ₗᵢ[ℝ] V 2 := ⟨0,fun x => by rw [Subsingleton.elim x 0]; simp⟩
  let g (z : Frames.Std ℂ 1) : V 2 := WithLp.toLp 2 ![(z 0).re,(z 0).im]
  have hg : Continuous g := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp
      (f := fun z : Frames.Std ℂ 1 => ![(z 0).re,(z 0).im])
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  refine ⟨⟨fun z => ⟨f,g z,fun x => by rw [Subsingleton.elim x 0,map_zero]; simp⟩,
    fun u _ => ⟨u.vec 0,u.vec 1⟩,?_,?_⟩,
    closed_coords.isEmbedding.continuous_iff.mpr (continuous_const.prodMk hg),?_⟩
  · intro z
    funext i
    fin_cases i
    rfl
  · intro u
    apply total0
    ext i
    fin_cases i <;> rfl
  · have hv : Continuous (fun u : Total 0 2 => u.vec) := closed_coords.continuous.snd
    apply continuous_pi
    intro i
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).comp hv).prodMk
       ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp hv))

def cellChart : BasedMap Sphere ((𝟙_ C).val.level 2) :=
  ⟨⟨fun z => B.sphere 2 ⟨complexCoordinates.onePointCongr z⟩,
    (B.sphere 2).continuous.comp (continuous_uliftUp.comp
      complexCoordinates.onePointCongr.continuous)⟩,B.base 2⟩

/-- Separate the two stable sphere identifications from construction of
the diagonal, the Thom projection and its restriction to the bottom cell. -/
theorem chartsOfSpheres (G : Grading) (W : MU B)
    (negative : ∀ N : Free 2 OrientationSpec.S0, Nonempty (G.S (-2) ≅ Q.obj N.F.obj))
    (stabilize : ∀ (cell : Free 2 Sphere) (e : cell.F.obj ⟶ 𝟙_ C),
      (∀ x, (show Map _ _ from e).level 2 (cell.gen x) = cellChart B x) →
      IsIso (Q.map e)) : Nonempty (Charts B G W) := by
  obtain ⟨P⟩ := freeProjective B
  obtain ⟨N⟩ := freeNegative B
  obtain ⟨neg⟩ := negative N
  obtain ⟨diag,hd⟩ := projectiveDiagonal B P
  obtain ⟨aug,ha⟩ := projectiveAugmentation B P
  obtain ⟨proj,hp⟩ := rankProjection B W P N
  obtain ⟨cell⟩ := freeCell B
  obtain ⟨bottom,hb,hi⟩ := rankBottom B W cell
  obtain ⟨eval,he,_⟩ := cell.universal _ (cellChart B)
  exact ⟨⟨P,N,neg,diag,hd,aug,ha,proj,hp,cell,bottom,hb,hi,eval,
    fun v => ⟨complexCoordinates v,rfl,rfl,he (OnePoint.some v)⟩,stabilize cell eval he⟩⟩
end Models

open Spheres OrthogonalSpec OrthogonalComparison
section
local instance : MonoidalCategory C := Convolution.mon
local instance : SymmetricCategory C := Convolution.sym

/-- Stabilizing the zero-dimensional test space twice gives an object
in the range where the loop description of homotopy groups applies. -/
lemma stabilizeTwice : Nonempty (Q.obj (test 2 0) ≅ Q.obj (test 4 2)) := by
  obtain ⟨mc,cm,ht,hs,br,B,_⟩ := canonicalPresentation
  obtain ⟨gen,stab,_⟩ := StableModel.both.{0}.2
  let t := testUnit B (gen.lambda 0) (stab 0)
  obtain ⟨a⟩ := tensorSphere B 1 2 0
  obtain ⟨b⟩ := tensorSphere B 1 3 1
  exact ⟨(λ_ _).symm ≪≫ (t.symm ⊗ᵢ Iso.refl _) ≪≫ a ≪≫
    (λ_ _).symm ≪≫ (t.symm ⊗ᵢ Iso.refl _) ≪≫ b⟩
end

open Enriched CategoryTheory.Limits
section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided]

def freeIsoModel (X : Spaces.Objects.{0}) (n : ℕ)
    (U : Free n X.val) : U.F.obj ≅ F X n :=
  (OrientedCapLayers.Words.chart_iso X U (Homeomorph.refl _) rfl).choose.symm

end

def pointsIso : (⟨OrientationSpec.S0,Incidence.pointObj.1⟩ : Spaces.Objects.{0}) ≅ K 0 := by
  letI : DiscreteTopology (K 0).val := inferInstanceAs (DiscreteTopology Bool)
  let e : OrientationSpec.S0 ≃ₜ (K 0).val :=
    { toFun := Sum.elim (fun _ => true) (fun _ => false)
      invFun := fun x => if (show Bool from x) then .inl .unit else .inr .unit
      left_inv := by rintro (⟨⟩|⟨⟩) <;> rfl
      right_inv := by rintro (_|_) <;> rfl
      continuous_toFun := continuous_const.sumElim continuous_const
      continuous_invFun := continuous_of_discreteTopology }
  exact spaceIso e rfl

lemma corepTest (P : H ⥤ AddCommGrpCat.{0})
    (e : Q ⋙ P ≅ restriction ⋙ Sequential.stableGroupFunctor (-2)) :
    Nonempty ((P ⋙ forget AddCommGrpCat).CorepresentableBy (Q.obj (test 4 2))) := by
  obtain ⟨_,_,_,_,_,_,fib,_,mc,hw,hf,hc,loc⟩ := StableModel.both.{0}.2
  have : Q.IsLocalization (weakEquivalences C) := by rw [hw]; infer_instance
  have ho (Y : C) (hy : IsFibrant Y) : isOmegaSpectrum (restrict Y) := by
    apply (fib _ terminalIsTerminal Y (terminal.from Y)).mp
    rw [← hf,← fibration_iff,← isFibrant_iff]
    exact hy
  exact ⟨corepOfDegree e hc ho 4 2 (by decide) le_rfl⟩

section
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided]

theorem negativeSphere (G : Grading) (N : Free 2 OrientationSpec.S0) :
    Nonempty (G.S (-2) ≅ Q.obj N.F.obj) := by
  let c : (G.pi (-2) ⋙ forget AddCommGrpCat).CorepresentableBy (G.S (-2)) :=
    { homEquiv := fun {Y} => (G.rep _ Y).symm
      homEquiv_comp := by
        intro Y Z g f
        apply (G.rep (-2) Z).injective
        exact ((G.rep _ _).apply_symm_apply _).trans (((G.natural (-2) g
          ((G.rep (-2) Y).symm f)).trans (by rw [Equiv.apply_symm_apply])).symm) }
  obtain ⟨a⟩ := corepTest _ (G.computes (-2))
  obtain ⟨t⟩ := stabilizeTwice
  let X : Spaces.Objects.{0} := ⟨OrientationSpec.S0,Incidence.pointObj.1⟩
  let v : N.F.obj ≅ test 2 0 := freeIsoModel X 2 N ≪≫ (freeFunctor 2).mapIso pointsIso
  exact ⟨c.uniqueUpToIso a ≪≫ t.symm ≪≫ (Q.mapIso v).symm⟩

lemma isoFactor {X Y : H} (u : Y ≅ 𝟙_ H)
    (q : X ⟶ Y) (g : X ⟶ X) (h : IsIso (g ≫ q)) : IsIso q := by
  let t := asIso (g ≫ q) ≪≫ u
  let a := t.inv ≫ g ≫ t.hom
  let b := t.inv ≫ q ≫ u.hom
  have ab : a ≫ b = 𝟙 _ := by
    dsimp only [a,b]
    rw [Category.assoc,Category.assoc,Iso.hom_inv_id_assoc]
    rw [← Category.assoc g q]
    exact t.inv_hom_id
  have : IsIso b := ⟨a,(OrientedThomWords.unitComm b a).trans ab,ab⟩
  have he : q = t.hom ≫ b ≫ u.inv := by simp [b]
  rw [he]
  infer_instance
end

section Evaluation
open scoped OnePoint
section
local instance : MonoidalCategory C := Convolution.mon
local instance : SymmetricCategory C := Convolution.sym

open Functor.LaxMonoidal
lemma strictTest :
    ∃ f : test 2 2 ⟶ Convolution.sphere.{0}, IsIso (Q.map f) := by
  obtain ⟨mc,cm,ht,hs,br,B,_⟩ := canonicalPresentation
  obtain ⟨gen,stab,_⟩ := StableModel.both.{0}.2
  let l := gen.lambda 0
  let a : test 1 1 ⟶ 𝟙_ C := (stabilizeLeft l).inv ≫ l.map ≫ (stabilizeRight B l).hom
  have : IsIso (Q.map l.map) := Localization.inverts Q orthWeak _ (stab 0)
  have ha : IsIso (Q.map a) := by unfold a; rw [Q.map_comp,Q.map_comp]; infer_instance
  let T : CofibrantObject C := ⟨test 1 1,test_cof B.cof 1 1⟩
  let i : T ⟶ 𝟙_ (CofibrantObject C) := ObjectProperty.homMk a
  have hi : IsIso (D.map i) := ha
  have ht : IsIso (D.map (i ⊗ₘ i)) := by
    have hh := μ_natural D i i
    have he : IsIso (μ D T T ≫ D.map (i ⊗ₘ i)) := by rw [← hh]; infer_instance
    exact IsIso.of_isIso_comp_left (μ D T T) _
  obtain ⟨s⟩ := tensor_test 1 1 1
  refine ⟨s.inv ≫ (a ⊗ₘ a) ≫ (λ_ (𝟙_ C)).hom,?_⟩
  have : IsIso (Q.map (a ⊗ₘ a)) := ht
  rw [Q.map_comp,Q.map_comp]
  infer_instance
end

variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] (B : Presentation)

def sphereUnit : Convolution.sphere.{0} ≅ 𝟙_ C where
  hom := (show Map _ _ from
    { level := fun n => ⟨⟨B.sphere n,(B.sphere n).continuous⟩,B.base n⟩
      natural := fun {m n} j x => (B.action m n j x.down).symm })
  inv := (show Map _ _ from
    { level := fun n => ⟨⟨(B.sphere n).symm,(B.sphere n).symm.continuous⟩,
        (B.sphere n).symm_apply_eq.mpr (B.base n).symm⟩
      natural := by
        intro m n j x
        obtain ⟨⟨k⟩,rfl⟩ := (B.sphere m).surjective x
        change (B.sphere n).symm _ = Convolution.sphere.val.act j ((B.sphere m).symm _)
        rw [B.action,Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
        rfl })
  hom_inv_id := by
    apply Map.ext; funext n; exact BasedMap.ext (B.sphere n).symm_apply_apply
  inv_hom_id := by
    apply Map.ext; funext n; exact BasedMap.ext (B.sphere n).apply_symm_apply

open ThomLevels
def cellTestIso (cell : Free 2 Sphere) : cell.F.obj ≅ test 2 2 := by
  let a : Incidence.sphere.{0} 0 ≃ₜ (K 0).val := Homeomorph.ulift
  have ha : a (Incidence.sphere 0).point = (K 0).val.point := rfl
  let b : Incidence.sphere.{0} 2 ≃ₜ (K 2).val :=
    suspCongr (suspCongr a ha) (suspensionPoint a ha)
  have hb : b (Incidence.sphere 2).point = (K 2).val.point :=
    suspensionPoint _ (suspensionPoint a ha)
  let X : Spaces.Objects := ⟨Sphere,sphereObject.1⟩
  let i := spaceIso (X := X) (Y := K 2) (sphereHomeo.choose.symm.trans b)
    ((congrArg b (sphereHomeo.choose.symm_apply_eq.mpr sphereHomeo.choose_spec.symm)).trans hb)
  exact freeIsoModel X 2 cell ≪≫ (freeFunctor 2).mapIso i

def chartIso : Sphere ≃ₜ (𝟙_ C).val.level 2 :=
  (complexCoordinates.onePointCongr.trans Homeomorph.ulift.symm).trans (B.sphere 2)

theorem evalFactor (cell : Free 2 Sphere) (e : cell.F.obj ⟶ 𝟙_ C)
    (he : ∀ x, (show Map _ _ from e).level 2 (cell.gen x) = cellChart B x)
    (f : cell.F.obj ⟶ 𝟙_ C) : ∃ g : cell.F.obj ⟶ cell.F.obj, g ≫ e = f := by
  let u := ((show Map _ _ from f).level 2).comp cell.gen
  have hp : chartIso B Sphere.point = ((𝟙_ C).val.level 2).point := B.base 2
  let v : BasedMap ((𝟙_ C).val.level 2) Sphere :=
    ⟨⟨(chartIso B).symm,(chartIso B).symm.continuous⟩,(chartIso B).symm_apply_eq.mpr hp.symm⟩
  obtain ⟨g,hg,_⟩ := cell.universal _ (cell.gen.comp (v.comp u))
  refine ⟨g,(cell.universal _ u).unique ?_ (fun _ => rfl)⟩
  intro x
  refine (congrArg ((show Map _ _ from e).level 2) (hg x)).trans ?_
  exact (he (v (u x))).trans ((chartIso B).apply_symm_apply (u x))

/-- Evaluation is a stable isomorphism. A strict stable equivalence
exists by smashing the degree-one stabilizer with itself. Every strict
map factors through evaluation since its chart is a homeomorphism. -/
theorem evalStable (cell : Free 2 Sphere) (e : cell.F.obj ⟶ 𝟙_ C)
    (he : ∀ x, (show Map _ _ from e).level 2 (cell.gen x) = cellChart B x) :
    IsIso (Q.map e) := by
  obtain ⟨f,hf⟩ := strictTest
  let p := (cellTestIso cell).hom ≫ f ≫ (sphereUnit B).hom
  obtain ⟨g,hg⟩ := evalFactor B cell e he p
  apply isoFactor (Functor.Monoidal.εIso D).symm _ (Q.map g)
  rw [← Q.map_comp,hg]
  unfold p
  rw [Q.map_comp,Q.map_comp]
  infer_instance

theorem charts (G : Grading) (W : MU B) : Nonempty (Charts B G W) :=
  chartsOfSpheres B G W (negativeSphere G) (evalStable B)
end Evaluation

/-- All spectrum and coordinate choices in the target, before
quantification over the oriented ring. -/
theorem models :
    ∃ (_ : ModelCategory C) (_ : MonoidalCategory C) (_ : SymmetricCategory C)
      (_ : (cofibrantObjects C).IsMonoidal) (_ : MonoidalCategory H) (_ : SymmetricCategory H)
      (_ : (CofibrantObject.ι ⋙ Q).Braided) (B : Presentation) (G : Grading)
      (W : MU B) (_ : Charts B G W), B.coherent := by
  obtain ⟨mc,cm,cs,cmc,hm,hs,br,B,G,hB,⟨W⟩⟩ := realization
  obtain ⟨T⟩ := charts B G W
  exact ⟨mc,cm,cs,cmc,hm,hs,br,B,G,W,T,hB⟩


open OrientedCapLayersSpec (StageSystem filtration Supported)
section ProjectiveUnion
open JointTopology.Bundles Projective Grass ComplexProjectiveSpec
open Topology
open OrientedThomContinuitySpec (Plus obj)
open OrientedCapLayers (cw cw_mem freeComparison freeComparison_nat)

lemma closedStage (n : ℕ) : IsClosedEmbedding (stage n) := by
  obtain ⟨M⟩ := ComplexProjective.calculation.2.1
  let := M.cw
  obtain ⟨D,hd,_,he,_⟩ := M.stages (n+1)
  exact ⟨he,hd ▸ P202.Topology.subcomplexClosed D⟩

lemma projectiveCover (x : limitSpace) : ∃ i, x ∈ Set.range (stage i) := by
  obtain ⟨n,y,rfl⟩ := exhaustPlane x
  exact ⟨n,extendPlane (WithTop.coe_le_coe.mpr (Nat.le_succ n)) y,rfl⟩

lemma projectiveClosed (s : Set limitSpace)
    (h : ∀ i, IsClosed (stage i ⁻¹' s)) : IsClosed s := by
  apply isClosed_iSup_iff.mpr
  intro n
  apply isClosed_coinduced.mpr
  have f : Continuous (extendPlane (𝕜 := ℂ) (r := 1) (s := ↑n) (t := ↑(n+1))
      (WithTop.coe_le_coe.mpr (Nat.le_succ n))) := by
    apply (closedStage n).isEmbedding.continuous_iff.mpr
    exact continuous_iSup_rng (i := n) continuous_coinduced_rng
  exact (h n).preimage f

variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  (T : Charts B G W)

/-- Choose the finite free spectra and the maps on their generating spaces. -/
theorem stageSystem : Nonempty (StageSystem T) := by
  let U j := (OrientedCapLayers.QuotientCell.free B (cw j)).some
  choose u hu using fun j =>
    ((U j).universal T.P.F.obj (T.P.gen.comp (OrientedCapLayersSpec.inclusion j))).exists
  exact ⟨⟨U,u,hu⟩⟩

/-- The homology of the CW union is exhausted by the finite images. Use
the comparison on free generators to identify the maps of the represented
theory with the chosen maps in the orthogonal model. -/
theorem exhaustive (S : StageSystem T) {E : H} (hB : B.coherent) (n : ℤ)
    (y : OrientedBasisSpec.pi G (E ⊗ X T) n) : ∃ k, y ∈ filtration S E n k := by
  let Y := fun i => TopCat.of (Lines ℂ i)
  have a : Plus limitSpace := @Incidence.plusObj _ _ LineClasses.classification.1.some
  have b : ∀ i, Plus (Y i) := cw_mem
  obtain ⟨M,⟨t,ht⟩,cont,_⟩ := OrientedThomContinuity.calculation B G hB E
  let F := tensorLeft E ⋙ G.pi n
  let j := freeComparison B (obj a) T.P
  obtain ⟨z,hz⟩ := (ConcreteCategory.bijective_of_isIso (F.map j.hom)).2 y
  obtain ⟨w,hw⟩ := (t n (obj a)).surjective z
  obtain ⟨i,v,hv⟩ := (cont limitSpace Y a b stage (fun _ _ h => ComplexProjective.inc h)
    closedStage (fun _ _ _ => rfl) projectiveCover projectiveClosed n).1 w
  let e := freeComparison B (obj (b i)) (S.U i)
  let f := OrientedCapLayersSpec.inclusion i
  have h := congrArg F.map (freeComparison_nat B (K := obj (b i)) (J := obj a)
    (S.U i) T.P f (S.u i) (S.gen i))
  rw [F.map_comp,F.map_comp] at h
  refine ⟨i+1,F.map e.hom (t n (obj (b i)) v),?_⟩
  refine (ConcreteCategory.congr_hom h.symm (t n (obj (b i)) v)).trans ?_
  have eq := ht n (K := obj (b i)) (J := obj a) f v
  exact (congrArg (F.map j.hom)
    (eq.symm.trans ((congrArg (t n (obj a)) hv).trans hw))).trans hz
end ProjectiveUnion

section Ladder
variable {A R Z : Type} [AddCommGroup A] [AddCommGroup R] [AddCommGroup Z]

/-- Conditions on successive quotients for a degree-lowering operation.
Index zero denotes the empty stage. -/
structure Ladder (F : ℕ → AddSubgroup A) (L : ℕ → AddSubgroup Z)
    (u : A →+ R) (v : A →+ Z) : Prop where
  start : F 0 = ⊥
  empty : L 0 = ⊥
  inc : Monotone F
  base : ∀ a, ∃! y, y ∈ F 1 ∧ u y = a
  lowers : ∀ k y, y ∈ F (k+1) → v y ∈ L k
  detects : ∀ k y, y ∈ F (k+2) → v y ∈ L k → y ∈ F (k+1)
  covers : ∀ k z, z ∈ L (k+1) → ∃ y, y ∈ F (k+2) ∧ z - v y ∈ L k

variable {F : ℕ → AddSubgroup A} {L : ℕ → AddSubgroup Z}
    {u : A →+ R} {v : A →+ Z} (s : Ladder F L u v)
include s

theorem Ladder.kernel (k : ℕ) (y : A) (hy : y ∈ F (k+1)) (h : v y = 0) :
    y ∈ F 1 := by
  induction k with
  | zero => exact hy
  | succ k ih => exact ih (s.detects k y hy (h.symm ▸ (L k).zero_mem))

theorem Ladder.lift (k : ℕ) (z : Z) (hz : z ∈ L k) :
    ∃ y, y ∈ F (k+1) ∧ v y = z := by
  induction k generalizing z with
  | zero =>
    rw [s.empty,AddSubgroup.mem_bot] at hz
    exact ⟨0,zero_mem _,(map_zero v).trans hz.symm⟩
  | succ k ih =>
    obtain ⟨y,hy,e⟩ := s.covers k z hz
    obtain ⟨b,hb,h⟩ := ih _ e
    exact ⟨y+b,add_mem hy (s.inc (Nat.le_succ _) hb),
      by rw [map_add,h,add_sub_cancel]⟩

theorem Ladder.coordinates (k : ℕ) (a : R) (z : Z) (hz : z ∈ L k) :
    ∃! y, y ∈ F (k+1) ∧ u y = a ∧ v y = z := by
  obtain ⟨y,hy,h⟩ := s.lift k z hz
  obtain ⟨b,⟨hb,e⟩,_⟩ := s.base (a-u y)
  have eb := s.lowers 0 b hb
  rw [s.empty,AddSubgroup.mem_bot] at eb
  have hu : u (y+b) = a := by rw [map_add,e,add_sub_cancel]
  have hv : v (y+b) = z := by rw [map_add,eb,add_zero,h]
  have hm := add_mem hy (s.inc (Nat.succ_le_succ (Nat.zero_le k)) hb)
  refine ⟨y+b,⟨hm,hu,hv⟩,?_⟩
  rintro w ⟨hw,wu,wv⟩
  apply sub_eq_zero.mp
  exact (s.base 0).unique
    ⟨s.kernel k _ (sub_mem hw hm) (by rw [map_sub,wv,hv,sub_self]),
      by rw [map_sub,wu,hu,sub_self]⟩ ⟨zero_mem _,map_zero _⟩
end Ladder

section Cap
variable [ModelCategory C] [MonoidalCategory C] [SymmetricCategory C]
  [(cofibrantObjects C).IsMonoidal] [MonoidalCategory H] [SymmetricCategory H]
  [D.Braided] {B : Presentation} {G : Grading} {W : MU B}
  (T : Charts B G W) {E : H} (r : MonObj E) (x : Q.obj (W.g 1).F.obj ⟶ E)

abbrev homology (E : H) (n : ℤ) := OrientedBasisSpec.pi G (E ⊗ X T) n

def augmentation (E : H) (n : ℤ) : homology T E n →+ OrientedBasisSpec.pi G E n :=
  ((G.pi n).map (E ◁ epsilon T ≫ (ρ_ E).hom)).hom

def cap (n : ℤ) : homology T E n →+ homology T E (n + -2) :=
  AddMonoidHom.mk' (OrientedCapLayersSpec.cap T r x n) (OrientedCapLayers.cap_add r x n)

theorem cap_rep (n : ℤ) (a : homology T E n) :
    G.rep _ _ (cap T r x n a) =
      (G.add n (-2)).hom ≫ G.rep _ _ a ▷ G.S (-2) ≫ capMap T r x :=
  (G.rep _ _).apply_symm_apply _

variable (S : StageSystem T)

def capLayers : Prop := ∀ n, Ladder (filtration S E n) (filtration S E (n + -2))
  (augmentation T E n) (cap T r x n)

/-- On the point the augmentation is invertible. -/
theorem baseIso : IsIso (Q.map (S.u 0) ≫ epsilon T) := by
  rw [epsilon,← Category.assoc,← Q.map_comp]
  have := OrientedCapLayers.zeroIso S
  infer_instance

theorem filtration_base (n : ℤ) (a : OrientedBasisSpec.pi G E n) :
    ∃! y, y ∈ filtration S E n 1 ∧ augmentation T E n y = a := by
  let f := (G.pi n).map (E ◁ Q.map (S.u 0))
  let g := (G.pi n).map (E ◁ epsilon T ≫ (ρ_ E).hom)
  have : IsIso (f ≫ g) := by
    unfold f g
    rw [← Functor.map_comp,← Category.assoc,← MonoidalCategory.whiskerLeft_comp]
    have := baseIso T S
    infer_instance
  have e := ConcreteCategory.bijective_of_isIso (f ≫ g)
  obtain ⟨y,hy⟩ := e.2 a
  refine ⟨f y,⟨⟨y,rfl⟩,hy⟩,?_⟩
  rintro _ ⟨⟨z,rfl⟩,hz⟩
  exact congrArg f (e.1 ((show (f ≫ g) z = a from hz).trans hy.symm))

/-- The positive quotients are computed by cap with the normalized
orientation. On the point the first coordinate after augmentation
vanishes by truncation of the finite tuple. -/
theorem layersOfOrientation (hB : B.coherent) (hr : (β_ E E).hom ≫ r.mul = r.mul)
    (hx : Normalized T r x) : capLayers T r x S := by
  intro n
  have step := OrientedCapLayers.calculation T hB S E r hr x hx n
  refine ⟨rfl,rfl,fun _ _ h => OrientedCapLayers.filtration_le S S E n h,
    filtration_base T S n,?_,fun k => (step k).2.1,fun k => (step k).2.2⟩
  rintro (_|k) y hy
  · have p := OrientedCapLayers.finite_of_sphere S r x hB
      (OrientedCapLayers.Words.sphere_comparison S r x hB hx)
    have vanishes := p.vanishes hy
    exact p.descend (OrientedCapLayers.cap_mem S r x 0 n y hy) vanishes
  · exact (step k).1 y hy

theorem transport_mem {n m : ℤ} (h : m = n) (k : ℕ)
    (z : homology T E n) (hz : z ∈ filtration S E n k) :
    ∃ w, w ∈ filtration S E m k ∧
      G.rep m _ w = eqToHom (congrArg G.S h) ≫ G.rep n _ z := by
  subst m
  exact ⟨z,hz,by simp⟩

theorem dualOfLayers (s : capLayers T r x S) :
    ∃ b, DualPowers T r x b ∧ Supported S b := by
  let A (i : ℕ) := ↥(filtration S E (OrientedBasisSpec.d i) (i+1))
  let a := (G.rep (OrientedBasisSpec.d 0) E).symm (eqToHom (congrArg G.S (show OrientedBasisSpec.d 0 = 0 by simp [OrientedBasisSpec.d])) ≫
    G.zero.hom ≫ r.one)
  obtain ⟨y,⟨hy,hu,hv⟩,_⟩ := (s (OrientedBasisSpec.d 0)).coordinates 0 a 0 (zero_mem _)
  have nextB (i : ℕ) (z : A i) :
      ∃ w : A (i+1), augmentation T E _ w.val = 0 ∧
        G.rep _ _ (cap T r x _ w.val) =
          eqToHom (congrArg G.S (show OrientedBasisSpec.d (i+1) + -2 = OrientedBasisSpec.d i by unfold OrientedBasisSpec.d; omega)) ≫
            G.rep _ _ z.val := by
    obtain ⟨t,ht,et⟩ := transport_mem T S (show OrientedBasisSpec.d (i+1) + -2 = OrientedBasisSpec.d i by unfold OrientedBasisSpec.d; omega)
      (i+1) z.val z.property
    obtain ⟨w,⟨hw,h0,h⟩,_⟩ := (s (OrientedBasisSpec.d (i+1))).coordinates (i+1) 0 t ht
    exact ⟨⟨w,hw⟩,h0,(congrArg (G.rep _ _) h).trans et⟩
  choose f hf using nextB
  let b : ∀ i, A i := Nat.rec (motive := A) ⟨y,hy⟩ f
  refine ⟨fun i => (b i).val,⟨?_,?_,?_⟩,fun i => (b i).property⟩
  · intro i
    refine (G.natural (OrientedBasisSpec.d i) (E ◁ epsilon T ≫ (ρ_ E).hom) (b i).val).symm.trans ?_
    change G.rep _ _ (augmentation T E _ (b i).val) = _
    cases i with
    | zero =>
      rw [dite_eq_left rfl]
      exact (congrArg (G.rep _ _) hu).trans (Equiv.apply_symm_apply _ _)
    | succ i =>
      rw [dite_eq_right (Nat.succ_ne_zero i)]
      exact congrArg (G.rep _ _) (hf i (b i)).1
  · exact (cap_rep T r x _ y).symm.trans (congrArg (G.rep _ _) hv)
  · intro i
    exact (cap_rep T r x _ (b (i+1)).val).symm.trans (hf i (b i)).2

theorem cap_preimage (hB : B.coherent) (s : capLayers T r x S)
    (n : ℤ) (k : ℕ) (y : homology T E n) :
    cap T r x n y ∈ filtration S E (n + -2) k ↔ y ∈ filtration S E n (k+1) := by
  refine ⟨fun h => ?_,(s n).lowers k y⟩
  obtain ⟨j,hj⟩ := exhaustive T S hB n y
  induction j with
  | zero => exact (s n).inc (Nat.zero_le _) hj
  | succ j ih =>
    rcases le_or_gt j k with e|e
    · exact (s n).inc (Nat.succ_le_succ e) hj
    cases j with
    | zero => omega
    | succ j =>
      exact ih ((s n).detects j y hj ((s (n + -2)).inc (Nat.le_of_lt_succ e) h))

variable (b : ∀ i, homology T E (d i))
local instance (priority := high) : DecidableEq ℕ := Classical.typeDecidableEq ℕ

open OrientedThomBasis.Ranks (shift sphereShift)
open OrientedThomRealizationSpec (act)
open OrientedThomBasis.Projective (act_comp act_shift)

/-- The coefficient of weight k acts through the left E-action on b k. -/
def multiple (n : ℤ) (k : ℕ) :
    OrientedBasisSpec.pi G E (n - d k) →+ homology T E n :=
  ((G.pi n).map (OrientedBasisSpec.extend (G := G) r (b k))).hom.comp
    (shift G E n (d k)).choose.toAddMonoidHom

def leading (n : ℤ) (k : ℕ) : Prop :=
  (∀ a, multiple T r b n k a ∈ filtration S E n (k+1)) ∧
  (∀ a, multiple T r b n k a ∈ filtration S E n k → a = 0) ∧
  ∀ y, y ∈ filtration S E n (k+1) →
    ∃ a, y - multiple T r b n k a ∈ filtration S E n k

theorem leadingOfCap (hB : B.coherent) (s : capLayers T r x S)
    (constant : ∀ n, Function.Bijective ((augmentation T E n).comp (multiple T r b n 0)))
    (kill : ∀ n a, cap T r x n (multiple T r b n 0 a) = 0)
    (step : ∀ n k, ∃ e : OrientedBasisSpec.pi G E (n - OrientedBasisSpec.d (k+1)) ≃+
        OrientedBasisSpec.pi G E (n + -2 - OrientedBasisSpec.d k),
      ∀ a, cap T r x n (multiple T r b n (k+1) a) = multiple T r b (n + -2) k (e a))
    (n : ℤ) (k : ℕ) : leading T r S b n k := by
  induction k generalizing n with
  | zero =>
    have mem (a) : multiple T r b n 0 a ∈ filtration S E n 1 :=
      (cap_preimage T r x S hB s n 0 _).mp (by rw [kill]; exact zero_mem _)
    refine ⟨mem,?_,?_⟩
    · intro a h
      rw [(s n).start,AddSubgroup.mem_bot] at h
      apply (constant n).1
      rw [map_zero,AddMonoidHom.comp_apply,h,map_zero]
    · intro y hy
      obtain ⟨a,ha⟩ := (constant n).2 (augmentation T E n y)
      refine ⟨a,?_⟩
      rw [(s n).start,AddSubgroup.mem_bot,sub_eq_zero]
      exact ((s n).base _).unique ⟨hy,rfl⟩ ⟨mem a,ha⟩
  | succ k ih =>
    obtain ⟨e,he⟩ := step n k
    obtain ⟨hm,hi,hs⟩ := ih (n + -2)
    refine ⟨fun a => (cap_preimage T r x S hB s n (k+1) _).mp ?_,?_,?_⟩
    · rw [he]
      exact hm _
    · intro a ha
      apply e.injective
      rw [map_zero]
      apply hi
      rw [← he]
      exact (s n).lowers k _ ha
    · intro y hy
      obtain ⟨a,ha⟩ := hs _ ((s n).lowers (k+1) _ hy)
      refine ⟨e.symm a,(cap_preimage T r x S hB s n k _).mp ?_⟩
      rw [map_sub,he,e.apply_symm_apply]
      exact ha

theorem constantBijective (hb : DualPowers T r x b) (n : ℤ) :
    Function.Bijective ((augmentation T E n).comp (multiple T r b n 0)) := by
  let g := OrientedBasisSpec.extend (G := G) r (b 0) ≫ E ◁ epsilon T ≫ (ρ_ E).hom
  have : IsIso g := OrientedThomBasis.Projective.diagonal hb 0
  have e : ⇑((augmentation T E n).comp (multiple T r b n 0)) =
      ⇑((G.pi n).map g) ∘ ⇑(shift G E n (OrientedBasisSpec.d 0)).choose := by
    unfold g
    rw [Functor.map_comp]
    rfl
  rw [e]
  exact (ConcreteCategory.bijective_of_isIso _).comp (AddEquiv.bijective _)

theorem cap_linear {U : H} (f : U ⟶ E ⊗ X T) :
    act r f ▷ G.S (-2) ≫ capMap T r x =
      (α_ E U _).hom ≫ act r (f ▷ G.S (-2) ≫ capMap T r x) := by
  let g := delta T ▷ G.S (-2) ≫ (α_ _ _ _).hom ≫
    X T ◁ (reduce T ≫ x) ≫ (β_ _ _).hom
  change _ ≫ (α_ E _ _).hom ≫ act r g =
    _ ≫ act r (_ ≫ (α_ E _ _).hom ≫ act r g)
  rw [← Category.assoc,act_shift,Category.assoc,act_comp,Category.assoc]

def scalarMap {n i j : ℤ} (h : n = i + j) (a : G.S i ⟶ E) (z : G.S j ⟶ E ⊗ X T) :
    G.S n ⟶ E ⊗ X T :=
  eqToHom (congrArg G.S h) ≫ (G.add i j).hom ≫ a ▷ G.S j ≫ act r z

theorem cap_scalarMap {n i j : ℤ} (h : n = i + j) (a : G.S i ⟶ E)
    (z : G.S j ⟶ E ⊗ X T) :
    (G.add n (-2)).hom ≫ scalarMap T r h a z ▷ G.S (-2) ≫ capMap T r x =
      scalarMap T r (show n + -2 = i + (j + -2) by omega) a
        ((G.add j (-2)).hom ≫ z ▷ G.S (-2) ≫ capMap T r x) := by
  subst n
  unfold scalarMap
  rw [eqToHom_refl,Category.id_comp,comp_whiskerRight,comp_whiskerRight,
    Category.assoc,Category.assoc,cap_linear,associator_naturality_left_assoc,
    reassoc_of% (G.assoc i j (-2)),whisker_exchange_assoc]
  unfold act
  simp only [MonoidalCategory.whiskerLeft_comp,Category.assoc]

theorem multiple_rep (n : ℤ) (k : ℕ) (a : OrientedBasisSpec.pi G E (n - d k)) :
    G.rep _ _ (multiple T r b n k a) =
      scalarMap T r (sub_add_cancel n (d k)).symm (G.rep _ _ a) (G.rep _ _ (b k)) :=
  by
    refine (G.natural n (OrientedBasisSpec.extend (G := G) r (b k))
      ((shift G E n (d k)).choose a)).trans ?_
    rw [(shift G E n (d k)).choose_spec]
    simp only [sphereShift,Iso.trans_hom,eqToIso.hom,Category.assoc]
    rfl

theorem changeDegrees {n i j i' j' : ℤ} (h : n = i + j) (h' : n = i' + j')
    (hj : j = j') (z : G.S j' ⟶ E ⊗ X T) :
    ∃ e : OrientedBasisSpec.pi G E i ≃+ OrientedBasisSpec.pi G E i',
      ∀ a, scalarMap T r h (G.rep _ _ a) (eqToHom (congrArg G.S hj) ≫ z) =
        scalarMap T r h' (G.rep _ _ (e a)) z := by
  subst j
  have hi : i = i' := by omega
  subst i
  exact ⟨AddEquiv.refl _,fun a => by rw [eqToHom_refl,Category.id_comp]; rfl⟩

theorem cap_multiple_zero (hB : B.coherent) (hb : DualPowers T r x b)
    (n : ℤ) (a : OrientedBasisSpec.pi G E (n - OrientedBasisSpec.d 0)) :
    cap T r x n (multiple T r b n 0 a) = 0 := by
  obtain ⟨p,bip,z⟩ := additiveCategory
  have mp : MonoidalPreadditive H := additiveSmash (Exactness.tensorAdjoint (OrientedCapLayers.presentation B hB))
  apply (G.rep _ _).injective
  rw [cap_rep,multiple_rep,cap_scalarMap,hb.2.1,rep_zero,rep_zero]
  simp [scalarMap,act]

theorem cap_multiple_succ (hb : DualPowers T r x b) (n : ℤ) (k : ℕ) :
    ∃ e : OrientedBasisSpec.pi G E (n - OrientedBasisSpec.d (k+1)) ≃+
        OrientedBasisSpec.pi G E (n + -2 - OrientedBasisSpec.d k),
      ∀ a, cap T r x n (multiple T r b n (k+1) a) = multiple T r b (n + -2) k (e a) := by
  have hj : OrientedBasisSpec.d (k+1) + -2 = OrientedBasisSpec.d k := by
    unfold OrientedBasisSpec.d
    omega
  obtain ⟨e,he⟩ := changeDegrees T r
    (show n + -2 = n - OrientedBasisSpec.d (k+1) + (OrientedBasisSpec.d (k+1) + -2) by omega)
    (sub_add_cancel (n + -2) (OrientedBasisSpec.d k)).symm hj (G.rep _ _ (b k))
  refine ⟨e,fun a => (G.rep _ _).injective ?_⟩
  rw [cap_rep,multiple_rep,cap_scalarMap,hb.2.2 k,multiple_rep]
  exact he a

/-- At each weight the coefficient map is an isomorphism on the new
quotient. Finite support on both sides allows assembly in every degree. -/
theorem projectiveBasis (hB : B.coherent) (s : capLayers T r x S)
    (n : ℤ) (h : ∀ k, leading T r S b n k) :
    BasisAt (G := G) r OrientedBasisSpec.d (X T) b n := by
  have bij := OrientedThomBasis.assembleWeights (filtration S E n) (s n).inc (s n).start
    (exhaustive T S hB n) (multiple T r b n)
    (fun k => (h k).1) (fun k => (h k).2.1) (fun k => (h k).2.2)
  refine ⟨AddEquiv.ofBijective _ bij,fun i a => ?_⟩
  change G.rep _ _ (DirectSum.toAddMonoid (multiple T r b n) (DirectSum.of _ i a)) = _
  rw [DirectSum.toAddMonoid_of]
  exact multiple_rep T r b n i a

theorem basisOfDual (hB : B.coherent) (s : capLayers T r x S) (hb : DualPowers T r x b)
    (n : ℤ) : BasisAt (G := G) r OrientedBasisSpec.d (X T) b n :=
  projectiveBasis T r x S b hB s n (leadingOfCap T r x S b hB s (constantBijective T r x b hb)
    (cap_multiple_zero T r x b hB hb) (cap_multiple_succ T r x b hb) n)

/-- The positive generators are the desuspended images of the next
projective classes. The desuspended image of b 1 is the empty word. -/
theorem polynomialOfDual (hB : B.coherent) (hr : (β_ E E).hom ≫ r.mul = r.mul)
    (hx : Normalized T r x) (hs : Supported S b) (hb : DualPowers T r x b)
    (basis : ∀ n, BasisAt (G := G) r OrientedBasisSpec.d (X T) b n) :
    Polynomial T r b := by
  let g := fun j : ℕ => lower T (reduce T ≫ W.a 1) (j+1) (b (j+2))
  obtain ⟨z,hz⟩ := OrientedThomWords.exists_words B G W T hB E r hr g
  have h := OrientedThomBasis.calculation B G W T hB E r hr x hx S b hs hb basis z hz
  refine ⟨z,h,hz.1,?_,hz.2.2⟩
  rintro (_|j)
  · have unit := OrientedBottomImage.calculation T hB S E r hr x hx b hs hb
    exact heq_of_eq ((G.rep (d 0) (E ⊗ W.M)).injective (hz.1.trans unit.symm))
  · exact hz.2.1 j

end Cap

theorem calculation : OrientedBasisSpec.calculation := by
  obtain ⟨mc,cm,cs,cmc,hm,hs,br,B,G,W,T,hB⟩ := models
  obtain ⟨S⟩ := stageSystem T
  refine ⟨mc,cm,cs,cmc,hm,hs,br,B,G,W,T,hB,?_⟩
  intro E r hr x hx
  have layers := layersOfOrientation T r x S hB hr hx
  obtain ⟨b,hb,support⟩ := dualOfLayers T r x S layers
  have basis := basisOfDual T r x S b hB layers hb
  exact ⟨b,hb,basis,polynomialOfDual T r x S b hB hr hx support hb basis⟩

end IndexGeometry.TOP05.OrientedBasis
