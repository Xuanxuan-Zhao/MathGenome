import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CollapseDoublePinch
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CollapseRectangleMaps

noncomputable section
namespace IndexGeometry.TOP08.CollapseCap.Double
open ThomFamily FibreEvaluationSpec SectionModel CollapseDualitySpec
open CellPages JointGeometry.Spectra.Specs P202Specs.CellularChains
open KTheoryFoundations.EquivariantPrismChainsSpec
open FibreSectionModel.Layer FibreStableCone
open scoped unitInterval
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Pinch
variable {D E : Sectioned pt.{u}} {n : ℕ}

/-- Descend a parametrized map through the last suspension. -/
lemma descend {S : Type*} {Z : Type u} [TopologicalSpace S] [LocallyCompactSpace S]
    [TopologicalSpace Z] (D : Sectioned pt.{u}) (b : Z) (a : C(S × I × D.total,Z))
    (h₀ : ∀ s z, a (s,0,z) = b) (h₁ : ∀ s z, a (s,1,z) = b)
    (ha : ∀ s t, a (s,t,D.sec .unit) = b) :
    ∃ g : C(S × D.suspend.total,Z), (∀ s, g (s,D.suspend.sec .unit) = b) ∧
      ∀ s t z, g (s,lat D t z) = a (s,t,z) := by
  let v := a.comp (⟨Prod.swap,continuous_swap⟩ : C((I × D.total) × S,S × I × D.total))
  let k : C(pt.{u},C(S,Z)) := .const _ (.const _ b)
  let r : C(D.suspend.total,C(S,Z)) :=
    ⟨Quot.lift (Sum.elim k v.curry) (by
      intro _ _ e
      cases e with
      | left z => exact ContinuousMap.ext fun s => h₀ s z
      | right z => exact ContinuousMap.ext fun s => h₁ s z
      | axis t x => exact ContinuousMap.ext fun s => ha s t),
      continuous_quot_lift _ (continuous_sumElim.mpr ⟨k.continuous,v.curry.continuous⟩)⟩
  exact ⟨r.uncurry.comp ⟨Prod.swap,continuous_swap⟩,fun _ => rfl,fun _ _ _ => rfl⟩

def speed : C(I × I,I) :=
  ⟨fun p => clip ((1+p.1.val)*p.2.val),
    (show Continuous clip from continuous_projIcc (h := zero_le_one)).comp
      ((continuous_const.add continuous_fst.subtype_val).mul continuous_snd.subtype_val)⟩

@[simp] lemma speed_zero (s : I) : speed (s,0) = 0 := by simp [speed,clip_zero]
@[simp] lemma speed_one (s : I) : speed (s,1) = 1 := by
  apply Set.projIcc_of_right_le zero_le_one
  simp [s.property.1]
@[simp] lemma speed_start (t : I) : speed (0,t) = t := by simp [speed,clip_val]
lemma speed_end (t : I) (ht : (1:ℝ) ≤ 2*t.val) : speed (1,t) = 1 := by
  apply Set.projIcc_of_right_le zero_le_one
  change 1 ≤ (1+(1:ℝ))*t.val
  linarith

def height (n : ℕ) : C(disk.{u} n,I) :=
  ⟨fun x => clip (2*(1-‖x.down.val‖)),
    (show Continuous clip from continuous_projIcc (h := zero_le_one)).comp
      (continuous_const.mul (continuous_const.sub continuous_uliftDown.subtype_val.norm))⟩

lemma height_rim (x : disk.{u} n) (h : x ∈ rim n) : height n x = 0 := by
  simp [height,(DiskModel.rim_iff n x).mp h,clip_zero]

lemma height_inner (x : disk.{u} n) (h : ‖x.down.val‖ ≤ 1/2) : height n x = 1 := by
  apply Set.projIcc_of_right_le zero_le_one
  linarith

lemma expand_zero (x : disk.{u} n) : expandFamily n (0,x) = x := by
  have hx : ‖x.down.val‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using x.down.property
  have he : den 0 x.down = 1 := by simp [den,max_eq_right hx]
  exact congrArg ULift.up (Subtype.ext (by change (den 0 x.down)⁻¹ • x.down.val = x.down.val; simp [he]))

lemma expand_rim (s : I) (x : disk.{u} n) (h : x ∈ rim n) :
    expandFamily n (s,x) ∈ rim n := by
  have hx := (DiskModel.rim_iff n x).mp h
  have he : den s x.down = 1 := by
    unfold den
    rw [hx,max_eq_left (by linarith [s.property.1])]
  apply (DiskModel.rim_iff n _).mpr
  change ‖(den s x.down)⁻¹ • x.down.val‖ = 1
  simp [he,hx]

variable {W : BasedSpace.{u}}
abbrev globeOf (n : ℕ) := base (referenceDiskPair.{u} n)
variable (w : C(globeOf.{u} n × D.suspend.total,W))
  (hw : ∀ x, w (x,D.suspend.sec .unit) = W.point)

def leg (j : Bool) (r : C(I,I)) : C(disk n × I × D.total,W) :=
  ⟨fun p => w (side (referenceDiskPair n) j (expandFamily n (1,p.1)),
    lat D (min (height n p.1) (speed (1,r p.2.1))) p.2.2),
    w.continuous.comp (((side _ j).continuous.comp ((expandFamily n).continuous.comp
      (continuous_const.prodMk continuous_fst))).prodMk (D.latitude.continuous.comp
        ((((height n).continuous.comp continuous_fst).min (speed.continuous.comp
          (continuous_const.prodMk (r.continuous.comp continuous_snd.fst)))).prodMk continuous_snd.snd)))⟩

def reverseTime : C(I,I) := ⟨unitInterval.symm,unitInterval.continuous_symm⟩

include hw in
lemma turn (x : disk n) (t : I) (z : D.total) (ht : 2*t.val = 1) :
    leg w true (.id I) (x,t,z) = leg w false reverseTime (x,t,z) := by
  have e : reverseTime t = t := Subtype.ext (by change 1-t.val = t.val; linarith)
  simp only [leg,ContinuousMap.coe_mk,ContinuousMap.id_apply,e,speed_end t ht.ge]
  by_cases hx : ‖x.down.val‖ ≤ 1/2
  · rw [height_inner x hx,min_self,l1,hw,hw]
  · have eq : side (referenceDiskPair n) true (expandFamily n (1,x)) =
        side (referenceDiskPair n) false (expandFamily n (1,x)) :=
      Quotient.sound (s := seam (referenceDiskPair n))
        (a := (true,expandFamily n (1,x))) (b := (false,expandFamily n (1,x)))
        ⟨rfl,.inr ((retractCollar n).mapsTo (show x ∈ (collar n).val.subspace from lt_of_not_ge hx))⟩
    rw [eq]

/-- The two legs run in opposite directions. Above the collar the height cap
shrinks the whole excursion to zero at the rim. -/
def traverse (hw : ∀ x, w (x,D.suspend.sec .unit) = W.point) : C(disk n × I × D.total,W) :=
  ⟨fun p => if 2*p.2.1.val ≤ 1 then leg w true (.id I) p else leg w false reverseTime p,
    continuous_if_le (continuous_const.mul continuous_snd.fst.subtype_val) continuous_const
      (leg w true (.id I)).continuous.continuousOn (leg w false reverseTime).continuous.continuousOn
      (fun p => turn w hw p.1 p.2.1 p.2.2)⟩

include hw in
lemma leg_axis (j : Bool) (r : C(I,I)) (x : disk n) (t : I) :
    leg w j r (x,t,D.sec .unit) = W.point := by
  unfold leg
  simp only [ContinuousMap.coe_mk]
  rw [la,hw]

include hw in
lemma leg_rim (j : Bool) (r : C(I,I)) (x : disk n) (hx : x ∈ rim n) (t : I) (z : D.total) :
    leg w j r (x,t,z) = W.point := by
  simp only [leg,ContinuousMap.coe_mk,height_rim x hx,min_eq_left unitInterval.nonneg',l0]
  exact hw _

include hw in
lemma leg_zero (j : Bool) (r : C(I,I)) (x : disk n) (t : I) (ht : r t = 0) (z : D.total) :
    leg w j r (x,t,z) = W.point := by
  simp only [leg,ContinuousMap.coe_mk,ht,speed_zero,min_eq_right unitInterval.nonneg',l0]
  exact hw _

variable (M : DiskModel.Smash (disk n) (rim n) D.suspend E)

include hw in
lemma sectionMap :
    ∃ g : BasedMap (pointed E) W,
    ∀ x t z, g (M.pair (x,lat D t z)) = traverse w hw (x,t,z) := by
  obtain ⟨a,ab,al⟩ := descend D W.point (traverse w hw)
    (by
      intro x z
      simp only [traverse,ContinuousMap.coe_mk,show ((0 : I) : ℝ) = 0 from rfl,mul_zero,
        zero_le_one,ite_true]
      exact leg_zero w hw _ _ x 0 rfl z)
    (by
      intro x z
      simp only [traverse,ContinuousMap.coe_mk,show ((1 : I) : ℝ) = 1 from rfl,mul_one,
        ite_eq_right (by norm_num : ¬ (2:ℝ) ≤ 1)]
      exact leg_zero w hw _ _ x 1 unitInterval.symm_one z)
    (by
      intro x t
      simp only [traverse,ContinuousMap.coe_mk]
      split <;> exact leg_axis w hw _ _ x t)
  have ha (x : disk n) (hx : x ∈ rim n) : ∀ z, a (x,z) = W.point := by
    apply lat_ind
    · exact fun _ => ab x
    · intro t z
      rw [al]
      simp only [traverse,ContinuousMap.coe_mk]
      split <;> exact leg_rim w hw _ _ x hx t z
  obtain ⟨g,gb,gl⟩ := M.extend W.point a ha ab
  exact ⟨⟨g,gb⟩,fun x t z => (gl x _).trans (al x t z)⟩

variable (f : BasedMap W (pointed E)) (h : Maps D.suspend D.suspend)
  (front : ∀ x z, f (w (side (referenceDiskPair n) true x,z)) = M.pair (x,h.map z))
  (back : ∀ x z, f (w (side (referenceDiskPair n) false x,z)) = E.sec .unit)

include front back in
lemma projected (hw : ∀ x, w (x,D.suspend.sec .unit) = W.point)
    (x : disk n) (t : I) (z : D.total) :
    f (traverse w hw (x,t,z)) =
      M.pair (expandFamily n (1,x),h.map (lat D (speed (1,t)) z)) := by
  simp only [traverse,ContinuousMap.coe_mk]
  split
  · simp only [leg,ContinuousMap.coe_mk,ContinuousMap.id_apply,front]
    by_cases hx : ‖x.down.val‖ ≤ 1/2
    · rw [height_inner x hx,min_eq_right unitInterval.le_one']
    · have hr : expandFamily n (1,x) ∈ rim n := (DiskModel.rim_iff _ _).mpr
        ((retractCollar n).mapsTo (show x ∈ (collar n).val.subspace from lt_of_not_ge hx))
      rw [M.left _ hr,M.left _ hr]
  · rename_i ht
    simp only [leg,ContinuousMap.coe_mk,back,speed_end t (le_of_not_ge ht),l1,h.based]
    exact (M.right _).symm

lemma speedFamily (D : Sectioned pt.{u}) :
    ∃ a : C(I × D.suspend.total,D.suspend.total),
    (∀ s, a (s,D.suspend.sec .unit) = D.suspend.sec .unit) ∧
    (∀ s t z, a (s,lat D t z) = lat D (speed (s,t)) z) ∧
    ∀ z, a (0,z) = z := by
  let v : C(I × I × D.total,D.suspend.total) :=
    ⟨fun p => lat D (speed (p.1,p.2.1)) p.2.2,D.latitude.continuous.comp
      ((speed.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)⟩
  obtain ⟨a,ab,al⟩ := descend D (D.suspend.sec .unit) v
    (by intro s z; simp only [v,ContinuousMap.coe_mk,speed_zero,l0])
    (by intro s z; simp only [v,ContinuousMap.coe_mk,speed_one,l1])
    (by intro s t; exact la _ _)
  refine ⟨a,ab,al,?_⟩
  apply lat_ind
  · exact fun _ => ab 0
  · intro t z
    exact (al 0 t z).trans (congrArg (fun r => lat D r z) (speed_start t))

/- After projection the return leg is constant. Unwind the remaining
latitude change and expansion together with the supplied normal track. -/
include hw front back in
lemma rightInverse (hh : Track h (ident D.suspend)) :
    ∃ g : BasedMap (pointed E) W,
      (f.comp g).hom.HomotopicRel (BasedMap.id (pointed E)).hom {(pointed E).point} := by
  obtain ⟨g,hg⟩ := sectionMap w hw M
  obtain ⟨a,ab,al,az⟩ := speedFamily D
  obtain ⟨H,h₀,h₁,_,hs,_⟩ := hh
  let v : C(I × disk n × D.suspend.total,E.total) :=
    ⟨fun p => M.pair (expandFamily n (reverseTime p.1,p.2.1),
       H (p.1,a (reverseTime p.1,p.2.2))),
      M.pair.continuous.comp (((expandFamily n).continuous.comp
        ((reverseTime.continuous.comp continuous_fst).prodMk continuous_snd.fst)).prodMk
        (H.continuous.comp (continuous_fst.prodMk (a.continuous.comp
          ((reverseTime.continuous.comp continuous_fst).prodMk continuous_snd.snd)))))⟩
  obtain ⟨K,kb,kl⟩ := M.family (E.sec .unit) v
    (fun s x hx z => M.left _ (expand_rim _ x hx) _)
    (by
      intro s x
      simp only [v,ContinuousMap.coe_mk,ab,hs]
      exact M.right _)
  have fp : f (g (E.sec .unit)) = E.sec .unit := (f.comp g).point_eq
  refine ⟨g,⟨⟨⟨K,?_,?_⟩,?_⟩⟩⟩
  · intro y
    change K (0,y) = f (g y)
    rcases M.cover y with rfl|⟨x,b,rfl⟩
    · exact (kb 0).trans fp.symm
    revert b
    apply lat_ind
    · intro j
      change K (0,M.pair (x,D.suspend.sec .unit)) = f (g (M.pair (x,D.suspend.sec .unit)))
      rw [M.right]
      exact (kb 0).trans fp.symm
    · intro t z
      rw [kl,hg,projected w M f h front back hw]
      simp only [v,ContinuousMap.coe_mk,show reverseTime 0 = 1 from unitInterval.symm_zero,al,h₀]
  · intro y
    change K (1,y) = y
    rcases M.cover y with rfl|⟨x,b,rfl⟩
    · exact kb 1
    rw [kl]
    simp only [v,ContinuousMap.coe_mk,show reverseTime 1 = 0 from unitInterval.symm_one,
      expand_zero,az,h₁]
    rfl
  · rintro t x (rfl : x = (pointed E).point)
    exact (kb t).trans fp.symm

open CategoryTheory HomologicalComplex TOP05 P202Specs.RelativeSingularChains

lemma onto {U V : BasedSpace.{u}} (f : BasedMap U V) (g : BasedMap V U)
    (h : (f.comp g).hom.HomotopicRel (BasedMap.id V).hom {V.point}) (i : ℤ) :
    Function.Surjective (push f i).hom := by
  have e : push g i ≫ push f i = 𝟙 _ := by
    rw [← CollapseOrientation.compPush,
      ThomLocalComparison.pushHomotopic (a := f.comp g) (b := BasedMap.id V) h i]
    have hid : OrdinarySpec.push (BasedMap.id V) = 𝟙 _ :=
      (relativeFunctor OrdinarySpec.sing).map_id ⟨V.space,{V.point}⟩
    unfold push
    rw [hid,homologyMap_id]
  intro y
  exact ⟨(push g i).hom y,congrArg (fun m => ModuleCat.Hom.hom m y) e⟩

end Pinch

theorem pinch_surjective : pinchSurjectiveSpec.{u} := by
  intro n k l c hc
  cases c with
  | zero => omega
  | succ c =>
    intro D P E W B left right cover extend f h hh w hw front back
    let A := RectangleSpec.normal.{u} k l c
    let M : DiskModel.Smash (disk n) (rim n) A.suspend E :=
      ⟨B,left,right,cover,extend⟩
    obtain ⟨g,hg⟩ := Pinch.rightInverse (D := A) (n := n) w hw M f h front back hh
    exact Pinch.onto f g hg _

end IndexGeometry.TOP08.CollapseCap.Double
