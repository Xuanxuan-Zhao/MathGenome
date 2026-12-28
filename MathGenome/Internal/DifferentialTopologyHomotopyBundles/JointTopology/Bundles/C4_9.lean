import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C4_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BCoverFiber
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BMarked
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CWParacompact
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BNumerable
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.Pairs
import Batteries.Tactic.OpenPrivate

noncomputable section
universe u
namespace JointTopology.Bundles.C4_9
open P202.Cellular P202Specs.Topology P202.Topology P202Specs.RelativeFundamentalClass
open JointTopology.Homotopy HPi.Spec HCG HReplacements HUniversal.Spec C3_6.Spec
open BCoverClass.Spec C4_9.Spec Specs.Geo0702.Core.Principal
open scoped unitInterval
open private vertices from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_2
open private emptyPair from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C2_3
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y T A : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
  [TopologicalSpace A] {x : X} {y : Y} {t : T}

section
open CategoryTheory CategoryTheory.Limits HomologicalComplex P202Specs.CohomologyPairs
/-- The restriction to a point has a section in every degree. Thus the
connecting map preceding the forgetful map vanishes, even for disconnected X. -/
lemma forgetInjective (x : X) :
    Function.Injective (fun a : cohom F.{u} 1 x => ordinaryClass a) := by
  let P := boundaryPair X {x}
  let S := cochainSequence ℤ F.{u} P
  let H := ordinaryCohomologyFunctor.{0,u,u} ℤ F.{u} 1
  let r : P.space ⟶ P.sub := TopCat.ofHom (ContinuousMap.const _ ⟨x,rfl⟩)
  have eq : P.inclusion ≫ r = 𝟙 P.sub := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro z
    exact Subtype.ext (show z.val = x from z.property).symm
  have ep : Epi (homologyMap S.g 1) := by
    change Epi (H.map P.inclusion.op)
    exact epi_of_epi_fac (show H.map r.op ≫ H.map P.inclusion.op = 𝟙 _ by
      rw [← Functor.map_comp, ← op_comp,eq,op_id,H.map_id])
  have hs := shortExact_of_degreewise_shortExact S (P202.CohomologyPairs.short_exact ℤ F.{u} P)
  have : Mono (homologyMap S.f 2) :=
    (hs.homology_exact₁ 1 2 (by decide)).mono_g (by
      apply (cancel_epi (homologyMap S.g 1)).mp
      exact (hs.comp_δ 1 2 (by decide)).trans comp_zero.symm)
  exact (ModuleCat.mono_iff_injective (homologyMap S.f 2)).mp this

lemma naturalClass (p : PointedMap X Y x y) (a : cohom F.{u} 1 y) :
    BAxes.Spec.pull F.{u} 2 p.map (ordinaryClass a) = ordinaryClass (pull p a) := by
  obtain ⟨_,_,nat⟩ := P202.CohomologyPairs.long_exact ℤ F.{u}
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((nat _ _ (C3_6.basedPair p)).1 2)) a

lemma homPull {g l : C(X,Y)} (H : g.Homotopic l) (a : BAxes.Spec.Coh F.{u} 2 Y) :
    BAxes.Spec.pull F.{u} 2 g a = BAxes.Spec.pull F.{u} 2 l a := by
  obtain ⟨h⟩ := H
  have eq := (P202.CohomologyPairs.homotopy_invariant ℤ F.{u}).1
    (f := TopCat.ofHom g) (g := TopCat.ofHom l) h 2
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) a

lemma compPull (g : C(A,X)) (l : C(X,Y)) (a : BAxes.Spec.Coh F.{u} 2 Y) :
    BAxes.Spec.pull F.{u} 2 (l.comp g) a =
      BAxes.Spec.pull F.{u} 2 g (BAxes.Spec.pull F.{u} 2 l a) := by
  have eq := (ordinaryCohomologyFunctor ℤ F.{u} 2).map_comp
    (TopCat.ofHom l).op (TopCat.ofHom g).op
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) a
end

variable [CWStructure A]

lemma vertex (z : A) : ∃ a : A, a ∈ skeleton A 0 := by
  let U := PUnit.{u+1}
  let : TopologicalSpace U := ⊥
  let : DiscreteTopology U := ⟨rfl⟩
  obtain ⟨cw,sk⟩ := vertices U
  obtain ⟨B,hB⟩ := emptyPair U
  obtain ⟨g,hg,_⟩ := cellularApproximation B (ContinuousMap.const U z)
    (by intro n b hb; exact False.elim (show b ∈ (∅ : Set U) from hB ▸ hb.1))
  exact ⟨g PUnit.unit,hg 0 (show PUnit.unit ∈ skeleton U 0 from sk.symm ▸ Set.mem_univ _)⟩

lemma baseMap [PathConnectedSpace Y] (g : C(A,Y)) (a : A) (ha : a ∈ skeleton A 0) (y : Y) :
    ∃ l : PointedMap A Y a y, g.Homotopic l.map := by
  obtain ⟨B,hB⟩ := P202.Topology.CellularApproximation.exists_vertexSubcomplex a ha
  let d := PathConnectedSpace.somePath (g a) y
  let s : (g.comp (CWSpec.inclusion A B)).Homotopy (ContinuousMap.const B y) :=
    { toFun := fun z => d z.1
      continuous_toFun := d.continuous.comp continuous_fst
      map_zero_left := fun z => d.source.trans (congrArg g (show z.val = a from hB.le z.property)).symm
      map_one_left := fun _ => d.target }
  obtain ⟨l,H,eq⟩ := cwHomotopyExtension A Y B g _ s
  let b : B := ⟨a,by rw [hB]; rfl⟩
  exact ⟨⟨l,(H.apply_one a).symm.trans ((eq 1 b).trans (s.apply_one b))⟩,⟨H⟩⟩

lemma liftZero [PathConnectedSpace Y] (q : PointedMap X Y x y)
    (a : cohom F.{u} 1 y) {h : Hure.{u}} (diag : BCoverFiber.Spec.fiberDiagram h q a)
    (g : C(A,Y)) (zero : BAxes.Spec.pull F.{u} 2 g (ordinaryClass a) = 0) :
    ∃ l : C(A,X), g.Homotopic (q.map.comp l) := by
  obtain ⟨W,V,_,_,_,_,w,v,i,j,k,hw,hv,wi,wj,sq,T,_,_,M,b,f,hb,hr,hf,null,
    c,r,rule,fac,wc,test⟩ := diag
  by_cases ne : Nonempty A
  swap
  · letI : IsEmpty A := not_nonempty_iff.mp ne
    refine ⟨ContinuousMap.const A x,?_⟩
    rw [show g = q.map.comp (ContinuousMap.const A x) from ContinuousMap.ext fun z => isEmptyElim z]
  obtain ⟨z⟩ := ne
  obtain ⟨s,hs⟩ := vertex z
  obtain ⟨l,hl⟩ := baseMap g s hs y
  obtain ⟨B,hB⟩ := P202.Topology.CellularApproximation.exists_vertexSubcomplex s hs
  obtain ⟨m,hm,H⟩ := HWeakLift.lift j.map wj A B l.map (ContinuousMap.const B v)
    (fun z => j.point.trans ((congrArg l.map (show z.val = s from hB.le z.property)).trans l.point).symm)
  let u : PointedMap A V s v := ⟨m,hm ⟨s,by rw [hB]; rfl⟩⟩
  have proj : g.Homotopic (j.comp u).map := hl.trans H.homotopic
  have van : pull (j.comp u) a = 0 := by
    apply forgetInjective s
    change ordinaryClass (pull (j.comp u) a) = ordinaryClass (0 : cohom F.{u} 1 s)
    rw [← naturalClass,← homPull proj,zero]
    exact (map_zero (HomologicalComplex.homologyMap
      (P202Specs.CohomologyPairs.relativeToAbsolute ℤ F.{u} (boundaryPair A {s})) 2).hom).symm
  obtain ⟨d,hd⟩ := (hr.1 A s hs).1.1 0
  change pull d b = 0 at hd
  let const : PointedMap A A s s := ⟨ContinuousMap.const A s,rfl⟩
  have hn := ((hr.1 A s hs).1.2 (f.comp u) (d.comp const)).mp (by
    change pull (f.comp u) b = pull (d.comp const) b
    rw [C3_6.pull_comp,hf,← C3_6.pull_comp,van,C3_6.pull_comp,hd,BCoverClass.pullZero])
  rw [show (d.comp const).map = ContinuousMap.const A M.point from
    ContinuousMap.ext fun _ => d.point] at hn
  obtain ⟨N⟩ := hn
  let := JointTopology.Homotopy.C1_6.cwGenerated A
  let := JointTopology.Homotopy.C1_6.cwGenerated T
  let paths : C(A,HCG.pathSpace T) :=
    ⟨fun z => forgetK.symm ⟨fun t => N (t,z),N.continuous.comp
      (continuous_id.prodMk continuous_const)⟩,
      (HCGMaps.paths _).mpr (N.continuous.comp continuous_swap)⟩
  let pair : C(A,HReplacements.mappingPath f.map) :=
    ⟨fun z => forgetK.symm ⟨(m z,paths z),N.apply_zero z⟩,
      continuous_toK (Continuous.subtype_mk (m.continuous.prodMk paths.continuous) _)⟩
  let b' : C(A,HReplacements.hofib f.map M.point) :=
    ⟨fun z => forgetK.symm ⟨pair z,N.apply_one z⟩,
      continuous_toK (pair.continuous.subtype_mk _)⟩
  have eq : r.comp b' = m := ContinuousMap.ext fun z => rule (b' z)
  obtain ⟨o,ho⟩ := (test A m).mpr ⟨b',by rw [eq]⟩
  refine ⟨i.map.comp o,proj.trans ?_⟩
  exact ((ContinuousMap.Homotopic.refl j.map).comp ho).trans
    (sq.homotopic.symm.comp (ContinuousMap.Homotopic.refl o))

lemma obstruction [PathConnectedSpace Y] (q : PointedMap X Y x y)
    (a : cohom F.{u} 1 y) {h : Hure.{u}} (diag : BCoverFiber.Spec.fiberDiagram h q a)
    (hz : pull q a = 0) (g : C(A,Y)) :
    (∃ l : C(A,X), g.Homotopic (q.map.comp l)) ↔
      BAxes.Spec.pull F.{u} 2 g (ordinaryClass a) = 0 := by
  refine ⟨?_,liftZero q a diag g⟩
  rintro ⟨l,hl⟩
  have e : ordinaryClass (0 : cohom F.{u} 1 x) = 0 :=
    map_zero (HomologicalComplex.homologyMap
      (P202Specs.CohomologyPairs.relativeToAbsolute ℤ F.{u} (boundaryPair X {x})) 2).hom
  rw [homPull hl,compPull,naturalClass,hz,e]
  exact map_zero (BAxes.Spec.pull F.{u} 2 l).hom

variable {E G D : Type u} [Group E] [Group G] [TopologicalSpace E] [TopologicalSpace G]
  [TopologicalSpace D]

lemma numerableCW (B : PrincipalBundle G A D) : NumerablePrincipal B := by
  let := CWParacompact.base A
  choose c _ hc using B.covers
  exact ⟨A,fun a => (c a).baseSet,paracompactNumerable _
    (fun a => (c a).isOpen_baseSet) (fun a => ⟨a,hc a⟩),fun a => ⟨c a,rfl⟩⟩

lemma universalNum [T2Space G] (Q : PrincipalBundle G (BG G) (EG G))
    (hq : Q.proj = EG.proj) (aq : Q.action = EG.action G) : NumerablePrincipal Q := by
  let := Q.group_topology
  obtain ⟨_,_,_,_,_,_,_,U,hu,au,nu⟩ := joinChart G
  unfold NumerablePrincipal at nu ⊢
  rw [hq,aq,← hu,← au]
  exact nu

def reverseIso {B : PrincipalBundle G A X} {C : PrincipalBundle G A Y}
    (i : PrincipalIso B C) : PrincipalIso C B where
  toHomeomorph := i.toHomeomorph.symm
  over_base p := by
    rw [← i.over_base,Homeomorph.apply_symm_apply]
  equivariant p g := by
    apply i.toHomeomorph.injective
    rw [Homeomorph.apply_symm_apply,i.equivariant,Homeomorph.apply_symm_apply]

def thenIso {B : PrincipalBundle G A X} {C : PrincipalBundle G A Y} {D : PrincipalBundle G A T}
    (i : PrincipalIso B C) (j : PrincipalIso C D) : PrincipalIso B D where
  toHomeomorph := i.toHomeomorph.trans j.toHomeomorph
  over_base p := (j.over_base _).trans (i.over_base p)
  equivariant p g := (congrArg j.toHomeomorph (i.equivariant p g)).trans (j.equivariant _ _)

lemma bundleLift [T2Space E] [T2Space G] (p : ContinuousMonoidHom E G)
    (P : PrincipalBundle E (BG E) (EG E)) (Q : PrincipalBundle G (BG G) (EG G))
    (hp : P.proj = EG.proj) (ap : P.action = EG.action E)
    (hq : Q.proj = EG.proj) (aq : Q.action = EG.action G)
    (B : PrincipalBundle G A D) (g : C(A,BG G)) (i : PrincipalIso B (pullback Q g g.continuous)) :
    Nonempty (Marked.Lift p.toMonoidHom B) ↔
      ∃ l : C(A,BG E), g.Homotopic ((BG.map p).comp l) := by
  let := P.group_topology
  let := Q.group_topology
  have iso := (Classification.classification G Q hq aq (universalNum Q hq aq) A).2.1
  constructor
  · rintro ⟨L⟩
    obtain ⟨l,a,_⟩ := (Classification.classification E P hp ap (universalNum P hp ap) A).2.2.1
      L.source.bundle (numerableCW _)
    obtain ⟨j,_⟩ := Classification.change P Q hp ap hq aq p L.source.bundle L.extended l a
    exact ⟨l,(iso _ _).mpr ⟨thenIso (reverseIso i) (thenIso (reverseIso L.marking) j)⟩⟩
  · rintro ⟨l,H⟩
    let U := pullback P l l.continuous
    obtain ⟨R⟩ := Change.extension U p.toMonoidHom p.continuous
    obtain ⟨j,_⟩ := Classification.change P Q hp ap hq aq p U R l (Pull.principalProjection P l)
    obtain ⟨k⟩ := (iso _ _).mp H.symm
    exact ⟨⟨p.continuous,⟨_,U⟩,R,thenIso j (thenIso k (reverseIso i))⟩⟩

theorem lifting : Spec.result.{u} := by
  intro m n E G _ _ _ _ _ _ S R LS LR p hp hcard e
  obtain ⟨P,Q,D,L,q,χ,h,cP,cQ,a,hP,aP,hQ,aQ,hq,lP,lQ,hL,hs,hk,hn,hnat,he,ha,hz,diag⟩ :=
    BCoverFiber.coverFiber E G S R LS LR p hp hcard e
  refine ⟨P,Q,D,L,q,χ,h,cP,cQ,a,hP,aP,hQ,aQ,hq,lP,lQ,hL,hs,hk,hn,hnat,he,ha,hz,diag,?_⟩
  let : T2Space E := S.topologicalManifold.hausdorff
  let : T2Space G := R.topologicalManifold.hausdorff
  let := Q.group_topology
  intro A Z _ _ _ B
  obtain ⟨f,_,i,_⟩ := (Classification.classification G Q hQ aQ (universalNum Q hQ aQ) A).2.2.1
    B (numerableCW B)
  refine ⟨⟨f,⟨i⟩⟩,?_⟩
  rintro g ⟨j⟩
  have eq := bundleLift p P Q hP aP hQ aQ B g j
  have test := obstruction q a diag hz g
  rw [hq] at test
  exact ⟨eq,eq.trans test⟩

end JointTopology.Bundles.C4_9
