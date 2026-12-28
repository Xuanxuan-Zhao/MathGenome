import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BFrameSplitGeometry
import Batteries.Tactic.OpenPrivate
noncomputable section
open CategoryTheory P202.Cellular P202Specs.CellularChains P202Specs.SpheresDisks
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.LocalOrientation
open Top03Specs.LocalSingular (vertex postcompose)
namespace JointTopology.Bundles.FrameObstruction.SplitCompare
open BOrientationSpec BundleOrientationSpec ThomSpec ThomClassSpec LocalSystems EulerSpec ThomSumSpec
open EulerCell EulerOb Characteristic ProjectiveFormula FrameNatural JointTopology.Homotopy
open P202Specs.CupProduct DiskSpec 
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
attribute [-instance] AddCommGroup.toIntModule
universe u
variable {X : Type u} [TopologicalSpace X] (W : VBundle ℝ X)

open DiskDegree (Gen)
open private genOf from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerOb

lemma isgen {A : Type} [AddCommGroup A] [Module ℤ A] {v : A} (h : Gen v) :
    IsGenerator ℤ v := by
  unfold IsGenerator
  have e : (fun d : ℤ => d • v) = (LinearMap.toSpanSingleton ℤ A v) := by
    funext d
    simpa only [zsmul_eq_mul,mul_one,Int.cast_id,LinearMap.toSpanSingleton_apply_one] using
      (map_zsmul (LinearMap.toSpanSingleton ℤ A v) d (1 : ℤ)).symm
  unfold Gen at h
  rw [e] at h
  exact h

lemma parity {A : Type} [AddCommGroup A] {a b : A} (ha : Gen a) (hb : Gen b) :
    ∃ k : ℤ, k • a = b ∧ (k : ZMod 2) = 1 := by
  obtain ⟨k,hk⟩ := ha.2 b
  obtain ⟨l,hl⟩ := hb.2 a
  change k • a = b at hk
  change l • b = a at hl
  have t : l * k = 1 := ha.1 (by change (l*k) • a = (1 : ℤ) • a; rw [mul_smul,hk,hl,one_smul])
  have e : (l : ZMod 2) * k = 1 := by rw [← Int.cast_mul,t,Int.cast_one]
  refine ⟨k,hk,?_⟩
  have aux : ∀ x y : ZMod 2, x * y = 1 → y = 1 := by decide
  exact aux _ _ e

lemma represent {P : P202Specs.RelativeSingularChains.Pair.{0}} {n : ℕ} (u : Chains ℤ P.space n)
    (hu : DiskSpec.Fundamental ℤ P u) :
    let K := ordinary ℤ ℤ P
    ∃ z : (K.sc (n : ℤ)).g.hom.ker, z.val = DiskSpec.rel ℤ P u ∧ Gen (cycleValue K (n : ℤ) z) := by
  obtain ⟨a,⟨ha,rfl⟩,hg⟩ := hu
  let K := ordinary ℤ ℤ P
  let i : ℤ := n
  let v := DiskSpec.rel ℤ P u
  let c := K.cyclesMk v (i-1) ((ComplexShape.down ℤ).next_eq' (by simp [i])) ha
  let z := (K.sc i).moduleCatCyclesIso.hom c
  have hc : ThomClass.abstractCycle K i z = c := (K.sc i).moduleCatCyclesIso.hom_inv_id_apply c
  refine ⟨z,?_,?_⟩
  · rw [←ThomClass.abstract_val, hc]
    exact K.i_cyclesMk _ _ _ _
  · rw [←ThomClass.abstract_class, hc]
    exact genOf hg

variable (O : BOrientationSpec.Orientation W)

def Red (φ : O.system ⟶ FrameNatural.F X) : Prop :=
  ∀ x a, IsGenerator ℤ a → φ.app ⟨x⟩ (O.fiber x a) = (1 : ZMod 2)

lemma red_coeff {φ : O.system ⟶ FrameNatural.F X} (h : Red W O φ)
    {k : diskH W.rank} (tr : Transport W O k) {x : X} (b : BOrientationSpec.Frame W x) :
    φ.app ⟨x⟩ (EulerOb.coeff W O k b) = (1 : ZMod 2) := by
  let a := (DiskDegree.H W.rank).map (LinearSignSpec.induced b)
    ((DiskDegree.H W.rank).map (DiskSpec.intoLocal W.rank) k)
  apply h x a
  apply isgen
  have e := tr.1 x b
  have eq : (fun d : ℤ => d • a) =
      (O.fiber x).symm ∘ (fun d : ℤ => d • EulerOb.coeff W O k b) := by
    funext d
    rw [Function.comp_apply,map_zsmul]
    exact (congrArg (fun z => d • z) ((O.fiber x).symm_apply_apply a)).symm
  unfold Gen
  rw [eq]
  exact (O.fiber x).symm.bijective.comp e


open Loop.Difference (radius)
open Loop (center)
variable [CWStructure X]
def traced {n : ℕ} (f : C(Disk n,X)) (a : FrameNatural.Co (FrameNatural.F X) n)
    (s : Simplex (diskPair n).space n) : ZMod 2 :=
  a ((simplexEquiv (TopCat.of X) _).symm (f.comp (simplexEquiv _ _ s)))
def onChain {n : ℕ} (f : C(Disk n,X)) (a : FrameNatural.Co (FrameNatural.F X) n)
    (v : Chains ℤ (diskPair n).space n) : ZMod 2 :=
  v.sum fun s c => c • traced f a s

lemma read_general {c : Cell X W.rank} {y : Disk W.rank} (T : contraction W y)
    {k : diskH W.rank} (hk : Gen k) (tr : Transport W O k)
    {φ : O.system ⟶ FrameNatural.F X} (hφ : Red W O φ)
    (w : FrameNatural.Z (FrameNatural.F X) W.rank) (l : layer W O)
    (eq : ∀ s, w.val ((simplexEquiv (TopCat.of X) _).symm
      ((chi W c).comp (simplexEquiv _ _ s))) =
        φ.app ⟨(EulerCell.inc W).map (Top03Specs.LocalSingular.vertex (postcompose (diskInclusion W c).map (upSimplex W s)) 0)⟩
          (l.val.val (postcompose (diskInclusion W c).map (upSimplex W s))))
    (b : BOrientationSpec.Frame W (chi W c y)) (d : ℤ)
    (h : Reads W O l c y T k (d • EulerOb.coeff W O k b))
    (v : Chains ℤ (small W).space W.rank)
    (hv : DiskSpec.Fundamental ℤ (small W) v) :
    onChain (chi W c) w.val v = (d : ZMod 2) := by
  obtain ⟨F,hF,gF⟩ := h
  obtain ⟨z,hz,gen⟩ := represent v hv
  obtain ⟨t,ht,ht'⟩ := parity hk gen
  have hmul : F z.val = t • d • EulerOb.coeff W O k b := by
    obtain ⟨u,hu,hu'⟩ := parity gen hk
    have hu1 : cycleValue _ (W.rank : ℤ) (u • z) = k := by
      rw [← hu]
      unfold cycleValue
      exact map_zsmul ((ordinary ℤ ℤ (small W)).sc (W.rank : ℤ)).moduleCatHomologyIso.toLinearEquiv.symm u
          (Submodule.Quotient.mk z)
    have h1 := gF _ hu1
    have h2 : t*u = 1 := gen.1 (by
      change (t*u) • _ = (1 : ℤ) • _
      rw [mul_smul,hu,ht,one_smul])
    change F (u • z.val) = _ at h1
    rw [map_zsmul] at h1
    rw [← h1,←mul_smul,h2,one_smul]
  let ρ := φ.app ⟨chi W c y⟩
  have he (s : Simplex (small W).space W.rank) :
      ρ (F (BundleOrientation.project (small W) (Finsupp.single s 1))) =
      traced (chi W c) w.val s := by
    have h1 := hF s
    rw [←BundleOrientation.coords_project,LinearEquiv.symm_apply_apply] at h1
    rw [h1]
    let γ := FundamentalGroupoid.fromPath
      (.mk ((T.evalAt (Top03Specs.LocalSingular.vertex (upSimplex W s) 0).down).map (chi W c).continuous))
    have h2 := ConcreteCategory.congr_hom (φ.naturality γ)
      (l.val.val (postcompose (diskInclusion W c).map (upSimplex W s)))
    exact h2.trans (eq s).symm
  have hp : ρ (F z.val) = onChain (chi W c) w.val v := by
    rw [hz]
    have hv : v = v.sum fun s c => c • Finsupp.single s (1 : ℤ) := by
      simpa only [Finsupp.smul_single_one] using (Finsupp.sum_single v).symm
    conv_lhs => rw [hv]
    simp only [DiskSpec.rel,onChain,Finsupp.sum,map_sum,map_zsmul]
    exact Finset.sum_congr rfl fun s _ => congrArg (fun a => v s • a) (he s)
  rw [←hp,hmul,map_zsmul,map_zsmul]
  have h1 : ρ (EulerOb.coeff W O k b) = (1 : ZMod 2) := red_coeff W O hφ tr b
  rw [h1]
  change t • d • (1 : ZMod 2) = _
  simp [ht']

open Loop.Obstruction
omit [CWStructure X] in
lemma reduce_cycle {L : LocalSystems.integral.{0,u} X} {i : ℕ}
    (l : L ⟶ FrameNatural.F X) (z : FrameNatural.Z L i) :
    ∃ b, ImageOf l z b := by
  let f := 𝟙 (TopCat.of X)
  let g := (Compare.unitIso (X := TopCat.of X) L).inv ≫ l
  refine ⟨⟨LocalSystems.pull f g i z.val,?_⟩,fun a => rfl⟩
  change LocalSystems.coboundary (X := TopCat.of X) (FrameNatural.F X) i _ = 0
  rw [((Compare.maps (K := L) (L := FrameNatural.F X) f i).2 g).1.2]
  have hz : LocalSystems.coboundary (X := TopCat.of X) L i z.val = 0 := z.property
  rw [hz,map_zero]

def contractDisk : contraction W (Loop.center _) where
  toFun z := shrink W.rank (unitInterval.symm z.1) z.2
  continuous_toFun := by
    unfold shrink
    apply Continuous.subtype_mk
    exact ((unitInterval.continuous_symm.comp continuous_fst).subtype_val).smul
      (continuous_subtype_val.comp continuous_snd)
  map_zero_left z := by apply Subtype.ext; simp [shrink]
  map_one_left z := by apply Subtype.ext; simp [shrink,Loop.center]

open SplitGeometry
lemma euler_rep (hr : 2 ≤ W.rank) (μ : NaturalCohomologyRing.{0,u} (ZMod 2))
    (g : W.Metric) (v : Partial W) (hv : UnitOn W g v) :
    ∃ w : FrameNatural.Z (FrameNatural.F X) W.rank,
      Rep (Detection.component μ W W.rank) (fun t => w.val t) ∧
      (∀ s : Simplex (TopCat.of X) W.rank, (∀ y, simplexEquiv (TopCat.of X) _ s y ∈
        skeletonLT X W.rank) → w.val s = 0) ∧
      ∀ c : Cell X W.rank,
        ∃ (E : EulerCell.Coordinates W (chi W c)) (f : DiskDegree.SectionMap W.rank) (d : ℤ),
          EulerOb.Degree (EulerOb.boundary f) d ∧
          (∀ z : S W.rank, EulerOb.boundary f z = radialFrame W g
            ((orthoDisk W g E).frame (boundaryInclusion _ z))
            ⟨v (attachingMap _ c z),hv.2 (attachingMap _ c z)⟩) ∧
          ∀ u : Chains ℤ (small W).space W.rank,
            DiskSpec.Fundamental ℤ (small W) u →
            onChain (chi W c) w.val u = (d : ZMod 2) := by
  obtain ⟨_,⟨P⟩,_⟩ := EulerOb.skeleton W hr
  obtain ⟨k,hk,tr,t⟩ := EulerOb.primary W hr P
  obtain ⟨s,b,l,hs,hb,hl,_,_,h⟩ := t g v hv
  obtain ⟨φ,hφ,rep⟩ := (Characteristic.topReal μ W).2 (by omega) P
  let a : FrameNatural.Z P.system W.rank := ⟨b.val.val,by
    have k' := LinearMap.mem_ker.mp b.property
    exact congrArg Subtype.val k'⟩
  obtain ⟨w,hw⟩ := reduce_cycle φ a
  refine ⟨w,?_,?_,?_⟩
  · have ht := rep (dropCycles ℤ (EulerCell.rel W) P.system W.rank b) hb
    have he : (fun t => w.val t) = (fun t => φ.app ⟨Top03Specs.LocalSingular.vertex t 0⟩
        (a.val t)) := funext hw
    rw [he]
    exact ht
  · intro u hu
    rw [hw]
    have he : a.val u = 0 := b.val.property u hu
    rw [he,map_zero]
  · intro c
    obtain ⟨⟨E⟩,he⟩ := h c
    obtain ⟨f,d,hf,hd,_,hh⟩ := he (orthoDisk W g E)
    refine ⟨E,f,d,hd,boundarySection W hv hs c (orthoDisk W g E) f hf,?_⟩
    apply read_general W P (contractDisk W) hk.1 tr hφ w l _
      ((orthoDisk W g E).frame (Loop.center _)) d (hh _ (contractDisk W))
    intro t
    rw [hw,hl]
    rfl

section Cover
open ConeGeometry.Transfer
open P202.Homology.DiskBridge Incidence Incidence.Raise HomologicalComplex 
lemma descend (P : P202Specs.RelativeSingularChains.Pair.{0}) (n : ℕ)
    (z : (K P).cycles (↑(n+1 : ℕ))) (t : (K (upPair.{u} P)).cycles (↑(n+1 : ℕ)))
    (ht : (K (upPair P)).iCycles _ t = term P (n+1) ((K P).iCycles _ z))
    (h : IsGenerator ℤ ((K (upPair P)).homologyπ _ t)) :
    IsGenerator ℤ ((K P).homologyπ _ z) := by
  let N := K (upPair.{u} P)
  let M := K P
  let i : ℤ := ↑(n+1 : ℕ)
  apply (Function.bijective_iff_existsUnique _).mpr
  intro y
  obtain ⟨b,rfl⟩ := (ModuleCat.epi_iff_surjective (M.homologyπ i)).mp inferInstance y
  let a := term.{u} P (n+1) (M.iCycles i b)
  have da : N.d i n a = 0 := by
    unfold N i a
    rw [bd,← ModuleCat.comp_apply,M.iCycles_d]
    exact map_zero _
  have next : (ComplexShape.down ℤ).next i = (n : ℤ) :=
    (ComplexShape.down ℤ).next_eq' (by simp [i])
  let c := N.cyclesMk a n next da
  have hb : N.iCycles i c = term P (n+1) (M.iCycles i b) := N.i_cyclesMk _ _ _ _
  have iff (k : ℤ) : k • N.homologyπ i t = N.homologyπ i c ↔
      k • M.homologyπ i z = M.homologyπ i b := by
    rw [← map_zsmul,← map_zsmul]
    exact classes P (n+1) _ _ _ _ (by rw [map_zsmul,map_zsmul,map_zsmul,ht]) hb
  simp only [← Int.cast_smul_eq_zsmul ℤ,Int.cast_id] at iff
  obtain ⟨k,hk,hu⟩ := (Function.bijective_iff_existsUnique _).mp h (N.homologyπ i c)
  exact ⟨k,(iff k).mp hk,fun l hl => hu l ((iff l).mpr hl)⟩

lemma loop_fund (o : HCellularCover.Orientation.{u} 2)
    (a : Sim (Disk 2) 2) (ha : Filling a) :
    DiskSpec.Fundamental ℤ (diskPair 2) (Finsupp.single a 1) := by
  let P := diskPair 2
  let v := DiskSpec.rel ℤ P (n:=2) (Finsupp.single a 1)
  let N := K (upPair.{u} P)
  let M := K P
  have ht : term.{u} P 2 v = DiskGenerator.rel a := by
    unfold v
    rw [map_rel]
    have hu : chainEquiv.{u} P.space 2 ⟨Finsupp.single a 1⟩ =
        Finsupp.single (DiskGenerator.up a) 1 := by
      change Finsupp.mapDomain (simplexTransport (liftSpace.{u} P.space) 2)
        (Finsupp.single a (1 : ℤ)) = _
      rw [Finsupp.mapDomain_single]
      rfl
    rw [hu]
    rfl
  have hv : M.d 2 1 v = 0 := by
    apply (term.{u} P 1).injective
    have h := bd.{u} P 1 v
    rw [ht] at h
    exact h.symm.trans ((DiskGenerator.rel_cycle a ha).trans (map_zero _).symm)
  let z := M.cyclesMk v 1 ((ComplexShape.down ℤ).next_eq' (by decide)) hv
  let c := DiskGenerator.rel.{u} a
  let t := N.cyclesMk c 1 ((ComplexShape.down ℤ).next_eq' (by decide)) (DiskGenerator.rel_cycle a ha)
  refine ⟨M.homologyπ 2 z,⟨hv,rfl⟩,descend P 1 z t ?_ ?_⟩
  · have hz : M.iCycles 2 z = v := M.i_cyclesMk _ _ _ _
    change N.iCycles 2 t = term P 2 (M.iCycles 2 z)
    rw [hz,ht]
    exact N.i_cyclesMk _ _ _ _
  · obtain ⟨b,hb⟩ := DiskGenerator.choose_orientation o
    have hg : N.homologyπ 2 t = b 1 := DiskGenerator.disk_class b hb a ha
    change IsGenerator ℤ (N.homologyπ 2 t)
    rw [hg]
    exact (P202.LocalOrientation.generator_map_iff ℤ b 1).mpr
      (by simp only [IsGenerator,smul_eq_mul,mul_one]; exact Function.bijective_id)
end Cover

lemma eval_loop (w : FrameNatural.Z (FrameNatural.F X) 2) (c : Cell X 2)
    (a : Sim (Disk 2) 2) :
    onChain (characteristic X 2 c) w.val (Finsupp.single a 1) = evaluate w c a := by
  unfold onChain
  rw [Finsupp.sum_single_index (by simp),one_smul]
  rfl

open ConeGeometry
lemma eval_cone (m : ℕ) (Q : HObChange.Spec.Orientation (m+2))
    (w : FrameNatural.Z (FrameNatural.F X) (m+3)) (c : Cell X (m+3)) :
    onChain (characteristic X (m+3) c) w.val (raw m Q) =
    FrameNatural.read w.val (characteristic X (m+3) c) Q.q := by
  have h : raw m Q = Finsupp.mapDomain (postcompose (Faces.ray Q)) (Faces.box (m+3)) := rfl
  rw [h,onChain,Finsupp.sum_mapDomain_index (by simp) (by intro a i j; exact add_smul i j _)]
  rfl

open P202Specs.Topology P202.Topology P202.Homology.CellLocalization JointTopology.CellQuotients JointTopology.CellChains JointTopology.CellComparison
lemma loop_fund' (_c : Cell X 2) (a : Sim (Disk 2) 2) (ha : Filling a) :
    DiskSpec.Fundamental ℤ (diskPair 2) (Finsupp.single a 1) :=
  loop_fund ((CellChains.columns ℤ ℤ (skeletalSubcomplex X 2) 2).2.1.some) a ha

def castSphere {i n : ℕ} (e : i = n) : C(S i,S n) := by
  subst n
  exact ContinuousMap.id _

lemma castSphere_apply {i n : ℕ} (e : i = n) (z : S i) : castSphere e z = (e ▸ z) := by
  subst n
  rfl

def rebase {n : ℕ} (hr : W.rank = n) (z : skeletonLT X n) :
    skeletonLT X W.rank := ⟨z.val, by rw [hr]; exact z.property⟩

lemma at_rank {n : ℕ} (hr : W.rank = n) (hn : 2 ≤ n)
    (μ : NaturalCohomologyRing.{0,u} (ZMod 2))
    (g : W.Metric) (v : Partial W) (hv : UnitOn W g v) :
    ∃ w : FrameNatural.Z (FrameNatural.F X) n,
      Rep (Detection.component μ W n) (fun t => w.val t) ∧
      Vanishes w.val ∧
      ∀ c : Cell X n,
        ∃ (E : EulerCell.Coordinates W (characteristic X n c))
          (f : C(S W.rank,S W.rank)) (d : ℤ),
          EulerOb.Degree f d ∧
          (∀ z : S n, f (castSphere hr.symm z) = radialFrame W g
            ((orthoDisk W g E).frame (boundaryInclusion _ z))
            ⟨v (rebase W hr (attachingMap _ c z)),hv.2 (rebase W hr (attachingMap _ c z))⟩) ∧
          ∀ u : Chains ℤ (diskPair n).space n,
            DiskSpec.Fundamental ℤ (diskPair n) u →
            onChain (characteristic X n c) w.val u = (d : ZMod 2) := by
  subst n
  obtain ⟨w,hw,h0,h⟩ := euler_rep W hn μ g v hv
  refine ⟨w,hw,h0,fun c => ?_⟩
  obtain ⟨E,f,d,hd,hf,hu⟩ := h c
  exact ⟨E,EulerOb.boundary f,d,hd,hf,hu⟩

end JointTopology.Bundles.FrameObstruction.SplitCompare
end
