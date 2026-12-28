import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BAngularDegreeTest
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BAngularDetect
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BAngularModify
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BAngularNormalize
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BTopEuler
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C4_2
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.EulerOb
open P202.Cellular P202Specs.Topology EulerCell EulerSpec BOrientationSpec Bundles
open JointTopology.Homotopy P202.Topology.DiskBoundaryFilling
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
attribute [-instance] AddCommGroup.toIntModule
universe w

theorem identification : identificationType.{w} :=
  ⟨skeleton, primary, higher, circle, linear, Characteristic.topReal, vanishingEulerWithoutSection⟩

theorem necessary : necessaryType.{w} := by
  rintro X _ _ V hr O g ⟨s,hs,hu⟩
  have hn (x) : s x ≠ 0 := by
    intro h
    have e := hu x
    rw [h] at e
    have hh := g.smul x 0 (0 : ℝ) 0
    simp [e] at hh
  exact ((EulerLaws.nonzero V s hs hn ℤ).1 O (by omega)).1

lemma fillHigher (m : ℕ) (f : C(S (m+3),S (m+3))) (h : Degree f 0) :
    HObCo.Bounds f := by
  let a := cubeSpherePresentation (m+1)
  obtain ⟨q,hq⟩ := (higher m a.pole).1
  let b : CubeSpherePresentation (m+1) :=
    ⟨q.val,a.pole,hq.1.surjective,fun z hz => (hq.2.1 z).mpr hz,by
      intro z w e
      exact (hq.2.2 z w e).imp_right fun hz =>
        ⟨(hq.2.1 z).mp hz,(hq.2.1 w).mp (e.symm.trans hz)⟩⟩
  obtain ⟨D,hD⟩ := (higher m a.pole).2 q hq (f a.pole)
  let F : PointedMap _ _ a.pole (f a.pole) := ⟨f,rfl⟩
  have eq := Degree.unique (by omega) (hD F) h
  rw [← map_zero D] at eq
  exact (HObCo.bounds_iff b f).mpr (congrArg Additive.toMul (D.injective eq))

lemma fillCircle (f : C(S 2,S 2)) (h : Degree f 0) : HObCo.Bounds f := by
  obtain ⟨e,w,_,_,deg⟩ := circle
  let v := (asContinuous e).comp f
  let z := v (Loop.positive 0)
  let u : C(S 2,Circle) := ⟨fun t => v t / z,by fun_prop⟩
  have he : loopClass (BCircle.Spec.normalize (Loop.around v)) = 1 := by
    apply w.injective
    rw [map_one]
    exact congrArg Multiplicative.ofAdd (Degree.unique (by decide) (deg f) h)
  have hp : (BCircle.Spec.normalize (Loop.around v)).Homotopic (Path.refl 1) :=
    Path.Homotopic.Quotient.eq.mp (congrArg pathClass he)
  have hz : u (Loop.positive 0) = 1 := div_self' z
  have hh : (Loop.around u).Homotopic (Path.refl _) := by
    have ha := hp.pathCast hz hz
    rw [show (Path.refl (1 : Circle)).cast hz hz = Path.refl _ from
      Path.ext (funext fun _ => hz.symm)] at ha
    exact ha
  obtain ⟨a,ha⟩ := Loop.fill_of_zero u (congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.eq.mpr hh))
  refine ⟨⟨fun t => e.symm (a t * z),by fun_prop⟩,fun t => ?_⟩
  change e.symm (a _ * z) = _
  rw [ha,show u t = e (f t) / z from rfl,div_mul_cancel,e.symm_apply_apply]

lemma fillDegree {n : ℕ} (hn : 2 ≤ n) (f : C(S n,S n)) (h : Degree f 0) :
    HObCo.Bounds f := by
  rcases hn.eq_or_lt with rfl|h'
  · exact fillCircle f h
  obtain ⟨m,rfl⟩ : ∃ m, n = m+3 := ⟨n-3,by omega⟩
  exact fillHigher m f h

open private diag_cont from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMetric
variable {X : Type w} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X) (g : V.Metric)

lemma diskUnit (c : Cell X V.rank) (e : Coordinates V (chi V c))
    (a : C(Disk V.rank,S V.rank)) :
    Continuous fun z => Loop.unitInc V g _
      ((radialFrame V g (e.frame z)).symm (a z)) := by
  let u := fun z => e.frame z (a z).val
  let r := fun z => g.inner (chi V c z) (u z) (u z)
  have hr : Continuous r := (diag_cont V g).comp
    (e.forward.comp (continuous_id.prodMk a.continuous.subtype_val))
  have hp (z) : 0 < r z := by
    apply g.pos
    intro h
    have hz := (e.frame z).injective (h.trans (e.frame z).map_zero.symm)
    have hh := mem_sphere_zero_iff_norm.mp (a z).property
    simp [hz] at hh
  have hs := (hr.sqrt.inv₀ fun z => (Real.sqrt_pos.mpr (hp z)).ne').smul a.continuous.subtype_val
  apply Continuous.subtype_mk
  have hc := e.forward.comp (continuous_id.prodMk hs)
  exact hc.congr fun z => congrArg (fun v => (⟨chi V c z,v⟩ : V.Total))
    (map_smul (e.frame z) (Real.sqrt (r z))⁻¹ (a z).val)

omit [CWStructure X] in
lemma matchesUnit {x : X} (b : Frame V x) (v : Loop.UnitFiber V g x) (z : S V.rank)
    (h : ∃ t : ℝ, 0 < t ∧ v.val = t • b z.val) :
    (radialFrame V g b).symm z = v := by
  apply (radialFrame V g b).symm_apply_eq.mpr
  obtain ⟨r,hr,eq⟩ := h
  apply Subtype.ext
  change z.val = ‖b.symm v.val‖⁻¹ • b.symm v.val
  rw [eq,map_smul,ContinuousLinearEquiv.symm_apply_apply,norm_smul,
    mem_sphere_zero_iff_norm.mp z.property,mul_one,Real.norm_eq_abs,abs_of_pos hr,
    smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

theorem extensionCriterion : extensionCriterionType.{w} := by
  rintro Y _ _ A hr m ⟨v,hv,hc⟩
  choose e f hd he using hc
  choose a ha using fun c => fillDegree hr (f c) (hd c)
  obtain ⟨t,_⟩ := Loop.glue (Loop.unit_injective A m) A.rank
    (fun x => ⟨v x,hv.2 x⟩) (hv.1.subtype_mk _)
    (fun c z => (radialFrame A m ((e c).frame z)).symm (a c z))
    (fun c => diskUnit A m c (e c) (a c)) (by
      intro c z
      rw [ha]
      exact matchesUnit A m _ _ _ (he c z))
  exact ⟨t⟩

lemma belowRank (hr : 2 ≤ V.rank) (hd : skeletonLT X V.rank = Set.univ) :
    HasUnit V g := by
  obtain ⟨v,hv⟩ := (skeleton V hr).2.2 g
  let i : X → skeletonLT X V.rank := fun x => ⟨x,by rw [hd]; trivial⟩
  exact ⟨fun x => v (i x),hv.1.comp (show Continuous i from continuous_id.subtype_mk _),
    fun x => hv.2 (i x)⟩

lemma ofCancelled (hr : 2 ≤ V.rank) (hd : skeletonLT X (V.rank+1) = Set.univ)
    (h : Cancelled V g) : HasUnit V g := by
  obtain ⟨t⟩ := extensionCriterion V hr g h
  let i : X → skeletonLT X (V.rank+1) := fun x => ⟨x,by rw [hd]; trivial⟩
  exact ⟨fun x => (t.val (i x)).val,
    continuous_subtype_val.comp (t.cont.comp (show Continuous i from continuous_id.subtype_mk _)),
    fun x => (t.val (i x)).property⟩

open ThomSpec LocalSystems CupCapSpec
variable (O : Orientation V)

lemma absoluteExact {n : ℕ} (b : cycles ℤ (rel V) O.system n)
    (h : forgetLocal ℤ (rel V) O.system n (Submodule.Quotient.mk b) = 0) :
    exactIn (X := TopCat.of X) O.system ∅ ∅ n b.val.val := by
  have hb := (Submodule.Quotient.mk_eq_zero _).mp
    (show (Submodule.Quotient.mk (dropCycles ℤ (rel V) O.system n b) :
      localH ℤ (base X) O.system n) = 0 from h)
  change dropSupport ℤ (rel V) O.system n b.val ∈ boundaries ℤ (base X) O.system n at hb
  cases n with
  | zero =>
    change dropSupport ℤ (rel V) O.system 0 b.val = 0 at hb
    exact congrArg Subtype.val hb
  | succ n =>
    obtain ⟨a,ha⟩ := hb
    exact ⟨a.val,⟨a.property,a.property⟩,congrArg Subtype.val ha⟩

/-- A single cellular reading in arbitrary disk coordinates, with the boundary
expressed directly in terms of the partial section. -/
def Evaluates (v : Partial V) (l : layer V O) (k : diskH V.rank) : Prop :=
  ∀ c : Cell X V.rank, Nonempty (Coordinates V (chi V c)) ∧
    ∀ e : Coordinates V (chi V c), ∃ (f : C(S V.rank,S V.rank)) (d : ℤ),
      Degree f d ∧
      (∀ z, ∃ t : ℝ, 0 < t ∧
        v (attachingMap _ c z) = t • e.frame (boundaryInclusion _ z) (f z).val) ∧
      ∀ y (T : contraction V y), Reads V O l c y T k (d • coeff V O k (e.frame y))

omit [CWStructure X] in
lemma radialScale {x : X} (b : Frame V x) (u : Loop.UnitFiber V g x) :
    ∃ t : ℝ, 0 < t ∧ u.val = t • b (radialFrame V g b u).val := by
  have hn : b.symm u.val ≠ 0 := by
    intro h
    have h0 := b.symm.injective (h.trans b.symm.map_zero.symm)
    have he : g.inner x u.val u.val = 1 := u.property
    rw [h0] at he
    have hh := g.smul x 0 (0 : ℝ) 0
    simp [he] at hh
  refine ⟨‖b.symm u.val‖,norm_pos_iff.mpr hn,?_⟩
  change u.val = _ • b (‖b.symm u.val‖⁻¹ • b.symm u.val)
  rw [map_smul,b.apply_symm_apply,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn),one_smul]

theorem exactObstruction (hr : 2 ≤ V.rank) (h : integralEuler V O (by omega) = 0) :
    ∃ k, Positive k ∧ Transport V O k ∧
      ∀ v, UnitOn V g v → ∃ b : cycles ℤ (rel V) O.system V.rank,
        exactIn (X := TopCat.of X) O.system ∅ ∅ V.rank b.val.val ∧
        ∃ l : layer V O, (∀ t, l.val.val t = b.val.val
          (Top03Specs.LocalSingular.postcompose (inc V).map t)) ∧ Evaluates V O v l k := by
  obtain ⟨k,hk,ht,hp⟩ := primary V hr O
  refine ⟨k,hk,ht,fun v hv => ?_⟩
  obtain ⟨s,b,l,hs,hb,hl,_,_,hc⟩ := hp g v hv
  refine ⟨b,absoluteExact V O b (hb.trans h),l,hl,fun c => ⟨(hc c).1,fun e => ?_⟩⟩
  obtain ⟨f,d,hf,hd,_,he⟩ := (hc c).2 e
  refine ⟨boundary f,d,hd,fun z => ?_,he⟩
  rw [boundarySection V hv hs c e f hf z]
  exact radialScale V g _ ⟨v (attachingMap _ c z),hv.2 _⟩

/-- Remaining geometric step. The absolute primitive must be realized by
changing the section on the cells of dimension rank minus one. -/
def Correction : Prop :=
  ∀ {X : Type w} [TopologicalSpace X] [CWStructure X] (V : VBundle ℝ X),
    2 ≤ V.rank → ∀ (O : Orientation V) (g : V.Metric) (k : diskH V.rank),
    Positive k → Transport V O k → ∀ v, UnitOn V g v →
    ∀ b : cycles ℤ (rel V) O.system V.rank,
      exactIn (X := TopCat.of X) O.system ∅ ∅ V.rank b.val.val →
      ∀ l : layer V O, (∀ t, l.val.val t = b.val.val
        (Top03Specs.LocalSingular.postcompose (inc V).map t)) →
      Evaluates V O v l k → Cancelled V g

theorem boundedOfCorrection (correct : Correction.{w}) : boundedType.{w} := by
  intro Y _ _ A hr P m hd
  refine ⟨necessary A hr P m,fun h => ofCancelled A m hr hd ?_⟩
  obtain ⟨v,hv⟩ := (skeleton A hr).2.2 m
  obtain ⟨k,hk,ht,hp⟩ := exactObstruction A m P hr h
  obtain ⟨b,hb,l,hl,he⟩ := hp v hv
  exact correct A hr P m k hk ht v hv b hb l hl he

namespace Angular
open CategoryTheory LocalSystems ThomSpec ThomSumSpec CupCapSpec
open P202Specs.CellularChains
set_option maxHeartbeats 1500000
variable {T : TopCat.{w}} {M : System.{0,0,w} ℤ T} {n : ℕ}

lemma combine (x y : Cochain M n) (h : exactIn M ∅ ∅ n x)
    (k : exactIn M ∅ ∅ n (diff (M := M) y x)) : exactIn M ∅ ∅ n y := by
  cases n with
  | zero =>
    change x = 0 at h
    change y - x = 0 at k
    exact (sub_eq_zero.mp k).trans h
  | succ n =>
    obtain ⟨p,hp,ep⟩ := h
    obtain ⟨q,hq,eq⟩ := k
    refine ⟨q+p,Submodule.add_mem _ hq hp,?_⟩
    rw [map_add,eq,ep,diff,sub_add_cancel]

lemma closedDiff (x y b : Cochain M n)
    (hx : coboundary M n x = 0) (hy : coboundary M n y = 0) (hb : coboundary M n b = 0) :
    coboundary M n (diff (M := M) y (sum (M := M) x b)) = 0 := by
  rw [diff,sum,map_sub,map_add,hx,hy,hb,add_zero,sub_zero]

lemma castVanish {P : P202Specs.RelativeSingularChains.Pair.{w}}
    {N : System.{0,0,w} ℤ P.space} {j : ℕ} (h : j = n)
    (U : RelativeCochain P N j) :
    cast (congrArg (fun i => Cochain N i) h) U.val ∈ vanishing P N n := by
  subst j
  exact U.property

lemma closedAlong (s : UnitStage V g n) (a : Cochain (K V O) n) (ha : Primitive V O a) :
    coboundary (OnStage V O n) n (along V O s a) = 0 := by
  obtain ⟨h,U,_,hu⟩ := ha
  have hv : coboundary (K V O) n a ∈ vanishing (punctured V) (K V O) (n+1) :=
    hu.symm ▸ castVanish (P := punctured V) (N := K V O) h U.val
  unfold along
  rw [((Compare.maps (K := K V O) (L := OnStage V O n) (graph V s) n).2 (onGraph V O s)).1.2]
  funext q
  rw [Compare.pull_eval, hv _ (by
    intro y
    let x := Top03Specs.LocalSingular.realize q y
    change (s.val x).val ≠ 0
    intro he
    have hh : g.inner x.val (s.val x).val (s.val x).val = 1 := (s.val x).property
    rw [he] at hh
    have hz := g.smul x.val 0 (0 : ℝ) 0
    simp [hh] at hz)]
  rfl

lemma cancel (normalize : normalizeType.{w}) (detect : detectType.{w})
    (modify : modifyType.{w}) (test : degreeTestType.{w})
    (hn : 0 < n) (a : Cochain (K V O) n) (ha : Primitive V O a) (s : UnitStage V g n) :
    Cancelled V g := by
  have hs := closedAlong V g O s a ha
  obtain ⟨b,hb⟩ := normalize (Y := X) n hn (OnStage V O n) _ hs
  obtain ⟨t,hz,hc⟩ := modify V O g n hn a ha s b
  apply test V O g n hn a ha t
  refine combine (M := OnStage V O n) _ _ hb (detect (Y := X) n hn _ _ ?_ hz hc)
  exact closedDiff (M := OnStage V O n) _ _ _ hs (closedAlong V g O t a ha)
    (congrArg Subtype.val (LinearMap.mem_ker.mp b.property))

end Angular
namespace Angular
open CategoryTheory LocalSystems ThomSpec ThomSumSpec CupCapSpec
open LocalHomology.Prism
set_option maxHeartbeats 450000
variable {T B : TopCat.{w}} {M : System.{0,0,w} ℤ T} {N : System.{0,0,w} ℤ B}
  {n : ℕ}

lemma exactPull (f : T ⟶ B) (e : pullback f N ⟶ M)
    {a : Cochain N n} (ha : exactIn N ∅ ∅ n a) :
    exactIn M ∅ ∅ n (pull f (K := N) e n a) := by
  cases n with
  | zero =>
    change a = 0 at ha
    rw [ha,map_zero]
    rfl
  | succ n =>
    obtain ⟨z,_,rfl⟩ := ha
    exact ⟨pull f (K := N) e n z,
      ⟨fun s hs => (hs (Top03Specs.LocalSingular.initial _)).elim,
       fun s hs => (hs (Top03Specs.LocalSingular.initial _)).elim⟩,
      ((Compare.maps (L := M) (K := N) f n).2 e).1.2 z⟩

lemma exactRetract (G : C(unitInterval × T,T))
    (f : T ⟶ T) (h₀ : endpoint G 0 = f) (h₁ : endpoint G 1 = 𝟙 T)
    (a : Cochain M n) (ha : coboundary M n a = 0)
    (h : exactIn (pullback f M) ∅ ∅ n (pull f (K := M) (𝟙 (pullback f M)) n a)) :
    exactIn M ∅ ∅ n a := by
  subst f
  have idPull (g : T ⟶ T) (hg : g = 𝟙 T) :
      ∃ e : pullback g M ⟶ M, pull g (K := M) e n a = a := by
    subst g
    exact ⟨(Compare.unitIso M).inv,(Compare.absolute M n).2.2 a⟩
  obtain ⟨e,he⟩ := idPull _ h₁
  let d := η G M ≫ e
  have hd : exactIn M ∅ ∅ n (pull (endpoint G 0) (K := M) d n a) := by
    have h' := exactPull (𝟙 T) (N := pullback (endpoint G 0) M)
      (M := M) ((Compare.unitIso _).inv ≫ d) h
    exact h'
  rw [← he]
  cases n with
  | zero =>
    rw [backward_zero G e,ha,map_zero,zero_add]
    exact hd
  | succ n =>
    obtain ⟨z,hz,ez⟩ := hd
    refine ⟨backward G e n a + z,⟨fun s hs => (hs (Top03Specs.LocalSingular.initial _)).elim,
      fun s hs => (hs (Top03Specs.LocalSingular.initial _)).elim⟩,?_⟩
    rw [map_add,ez]
    exact ((backward_succ G e n a).trans (by rw [ha,map_zero,zero_add])).symm

lemma exactBase (b : cycles ℤ ⟨T,∅⟩ M n)
    (h : (Submodule.Quotient.mk b : localH ℤ ⟨T,∅⟩ M n) = 0) :
    exactIn M ∅ ∅ n b.val.val := by
  have hb := (Submodule.Quotient.mk_eq_zero _).mp h
  change b.val ∈ boundaries ℤ ⟨T,∅⟩ M n at hb
  cases n with
  | zero =>
    change b.val = 0 at hb
    exact congrArg Subtype.val hb
  | succ n =>
    obtain ⟨z,hz⟩ := hb
    exact ⟨z.val,⟨z.property,z.property⟩,congrArg Subtype.val hz⟩

def expand : O.system ⟶ pullback (sectionMap V).map (K V O) where
  app x := collapse.inv.app (O.system.obj x)
  naturality := by
    rintro x y ⟨p⟩
    exact collapse.inv.naturality (O.system.map (FundamentalGroupoid.fromPath (.mk p)))

lemma transfer {R : TopCat.{w}} {D : System.{0,0,w} ℤ R}
    (f : T ⟶ B) (g : B ⟶ R) (d : N ⟶ pullback g D)
    (x : Cochain D n) (y : Cochain N n)
    (h : ∀ s, d.app ⟨Top03Specs.LocalSingular.vertex s 0⟩ (y s) =
      x (Top03Specs.LocalSingular.postcompose g s))
    (hy : exactIn N ∅ ∅ n y) :
    exactIn (pullback (f ≫ g) D) ∅ ∅ n
      (pull (f ≫ g) (K := D) (𝟙 (pullback (f ≫ g) D)) n x) := by
  let e := Functor.whiskerLeft (FundamentalGroupoid.map f.hom) d ≫ (Compare.compIso f g D).hom
  have eq : pull (f ≫ g) (K := D) (𝟙 (pullback (f ≫ g) D)) n x =
      pull f (K := N) e n y := by
    funext s
    exact (h (Top03Specs.LocalSingular.postcompose f s)).symm
  rw [eq]
  exact exactPull f (N := N) e hy

omit [CWStructure X] in
lemma expandEval (x : X) (z : (L V O).obj ⟨x⟩) (y : O.system.obj ⟨x⟩)
    (h : y = collapse.hom.app (O.system.obj ⟨x⟩) z) :
    (expand V O).app ⟨x⟩ y = z := by
  subst y
  exact Iso.hom_inv_id_apply (collapse.app (O.system.obj ⟨x⟩)) z

omit [CWStructure X] in
lemma expandSimplex (U : Z V O) (b : cycles ℤ (base X) O.system V.rank)
    (h : ∀ s, b.val.val s = collapse.hom.app
      (O.system.obj ⟨Top03Specs.LocalSingular.vertex s 0⟩)
        (U.val.val (Top03Specs.LocalSingular.postcompose (sectionMap V).map s))) :
    ∀ s, (expand V O).app ⟨Top03Specs.LocalSingular.vertex s 0⟩ (b.val.val s) =
      U.val.val (Top03Specs.LocalSingular.postcompose (sectionMap V).map s) :=
  fun s => expandEval V O (Top03Specs.LocalSingular.vertex s 0)
    (U.val.val (Top03Specs.LocalSingular.postcompose (sectionMap V).map s)) (b.val.val s) (h s)

lemma totalAlongZero (U : Z V O) (hu : Thom V O U) (hr : 0 < V.rank)
    (hz : integralEuler V O hr = 0) :
    let f := projection V ≫ (sectionMap V).map
    exactIn (pullback f (K V O)) ∅ ∅ V.rank
      (pull f (K := K V O) (𝟙 (pullback f (K V O))) V.rank U.val.val) := by
  obtain ⟨b,hb,he⟩ := EulerLaws.restrictRep Euler.restriction V O hr U (EulerLaws.canon V O hu)
  have e := exactBase (T := TopCat.of X) (M := O.system) (n := V.rank) b (hb.trans hz)
  exact transfer (T := (punctured V).space) (B := TopCat.of X) (R := (punctured V).space)
    (N := O.system) (D := K V O) (n := V.rank) (projection V) (sectionMap V).map
    (expand V O) U.val.val b.val.val (expandSimplex V O U b he) e

omit [CWStructure X] in
lemma bundleRetract :
    ∃ G : C(unitInterval × V.Total,V.Total),
      endpoint (X := (punctured V).space) (Y := (punctured V).space) G 0 =
        projection V ≫ (sectionMap V).map ∧
      endpoint (X := (punctured V).space) (Y := (punctured V).space) G 1 = 𝟙 _ := by
  let f := projection V ≫ (sectionMap V).map
  let G : C(unitInterval × V.Total,V.Total) :=
    ⟨fun p => ⟨p.2.1,p.1.val • p.2.2⟩,
      EulerLaws.continuousScale V (T := unitInterval × V.Total) Prod.snd continuous_snd (fun p => p.1.val) (by fun_prop)⟩
  have h₀ : endpoint (X := (punctured V).space) (Y := (punctured V).space) G 0 = f := by
    ext p : 1
    change (⟨p.1,(0:ℝ) • p.2⟩ : V.Total) = ⟨p.1,0⟩
    rw [zero_smul]
  have h₁ : endpoint (X := (punctured V).space) (Y := (punctured V).space) G 1 = 𝟙 _ := by
    ext p : 1
    change (⟨p.1,(1:ℝ) • p.2⟩ : V.Total) = p
    rw [one_smul]
    rfl
  exact ⟨G,h₀,h₁⟩

lemma totalExact (U : Z V O) (hu : Thom V O U) (hr : 0 < V.rank)
    (hz : integralEuler V O hr = 0) : exactIn (K V O) ∅ ∅ V.rank U.val.val := by
  obtain ⟨G,h₀,h₁⟩ := bundleRetract V
  have hc : coboundary (K V O) V.rank U.val.val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp U.property)
  exact exactRetract (T := (punctured V).space) (M := K V O) G _ h₀ h₁ U.val.val hc
    (totalAlongZero V O U hu hr hz)

lemma primitiveOfExact {m : ℕ} (h : m = n+1) {a : Cochain M m}
    (ha : exactIn M ∅ ∅ m a) :
    ∃ z, coboundary M n z = cast (congrArg (fun i => Cochain M i) h) a := by
  subst m
  obtain ⟨z,_,hz⟩ := ha
  exact ⟨z,hz⟩

lemma existsPrimitive (hr : 2 ≤ V.rank) (hz : integralEuler V O (by omega) = 0) :
    ∃ a : Cochain (K V O) (V.rank-1), Primitive V O a := by
  obtain ⟨U,hU⟩ := EulerLaws.thomRep V O (by omega)
  have h : V.rank = V.rank-1+1 := by omega
  obtain ⟨a,ha⟩ := primitiveOfExact (M := K V O) h (totalExact V O U hU (by omega) hz)
  exact ⟨a,h,U,hU,ha⟩

end Angular
open Angular in
theorem boundedOfAngular (normalize : normalizeType.{w}) (detect : detectType.{w})
    (modify : modifyType.{w}) (test : degreeTestType.{w}) : boundedType.{w} := by
  intro Y _ _ A hr P m hd
  refine ⟨necessary A hr P m,fun hz => ofCancelled A m hr hd ?_⟩
  obtain ⟨a,ha⟩ := existsPrimitive A P hr hz
  have h : A.rank - 1 + 1 = A.rank := by omega
  have hp : ∃ v : ∀ x : skeletonLT Y (A.rank-1+1), A.E x.val,
      Continuous (fun x => (⟨x.val,v x⟩ : A.Total)) ∧
      ∀ x, m.inner x.val (v x) (v x) = 1 := by
    rw [h]
    exact (skeleton A hr).2.2 m
  obtain ⟨v,hv,hu⟩ := hp
  exact cancel A m P normalize detect modify test (by omega) a ha
    ⟨fun x => ⟨v x,hu x⟩,hv.subtype_mk _⟩

end JointTopology.EulerOb


namespace JointTopology.EulerOb
theorem bounded.{u} : boundedType.{u} :=
  boundedOfAngular Angular.normalize Angular.detect Angular.modify Angular.degreeTest
end JointTopology.EulerOb
