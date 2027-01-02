import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HConnectedHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MUFiniteType
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.AdamsCompletion
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSphereConn
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.MUFiniteType
open ThomLevels ThomHomologySpec TheoriesSpec AdamsSpec TowerSpec
open JointTopology.Homotopy P202.Cellular P202Specs.Topology P202.Topology Set
open private noRim from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSphereConn
open private onSequential from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Adams
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

lemma gap {X : Type} [TopologicalSpace X] [CWStructure X] (x : X)
    (m : ℕ) (hm : 0 < m) (h : ∀ i < m, ∀ a b : Cell X i, a = b ∧ i = 0) :
    HSphereConn.Spec.ConnectedBelow m X := by
  obtain ⟨g,hg,_⟩ := JointTopology.diskIntoSkeleton (X := X) 0 0 le_rfl
    (ContinuousMap.const _ x) (fun z => (noRim z).elim)
  let z : Disk 0 := ⟨0,by simp⟩
  have hz : g z ∈ skeleton X 0 := hg (mem_range_self z)
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hz
  obtain ⟨a,ha⟩ := mem_iUnion.mp hi'
  have ei : i = 0 := by omega
  subst i
  apply HSphereConn.connectedOfSkeleton (g z) hm
  intro n hn
  ext y
  constructor
  · intro hy
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hy
    obtain ⟨b,hb⟩ := mem_iUnion.mp hi'
    obtain ⟨_,rfl⟩ := h i (by omega) b b
    obtain rfl := (h 0 hm b a).1
    obtain ⟨u,hu⟩ := hb
    obtain ⟨v,hv⟩ := ha
    exact hu.symm.trans ((congrArg _ (Subsingleton.elim u v)).trans hv)
  · rintro (rfl : y = g z)
    exact mem_iUnion₂.mpr ⟨0,by omega,mem_iUnion.mpr ⟨a,ha⟩⟩

open JointTopology.Bundles JointTopology.Bundles.Grass ThomLevels.CellAssembly
lemma levelConnected (A : Utower) (r : ℕ) (hr : 0 < r) :
    HSphereConn.Spec.ConnectedBelow (2*r) (A.level r) := by
  let M := Grassmann.Tower.models ℂ r
  let := M.cw
  obtain ⟨w,hw⟩ := ThomHomology.schubertAtlas A r
  let := w
  apply gap (X := ↥(A.level r)) (A.pt r) _ (by omega)
  intro i hi a b
  obtain ⟨tag,inj,e⟩ := hw i
  have noneTag (c : Cell (A.level r) i) : tag c = none := by
    have eq := e c
    cases he : tag c with
    | none => rfl
    | some j =>
      rw [he, BaseStage.deg, fiberDim, Complex.finrank_real_complex] at eq
      omega
  refine ⟨inj ((noneTag a).trans (noneTag b).symm),?_⟩
  have eq := e a
  rw [noneTag,BaseStage.deg] at eq
  exact eq.symm

open IndexGeometry.TOP05.Sequential
abbrev evenDiagram (Y : SequentialSpectrum.{0}) (j : ℤ) :=
  evenIndex j ⋙ stablePiDiagram Y.obj j

lemma negative (A : Utower) {d} {Y : SequentialSpectrum.{0}} (h : interleaves A.level d Y)
    (j : ℤ) (hj : j < 0) : Subsingleton (stableGroup Y j) := by
  have sub (n : ℕ) : Subsingleton ((evenDiagram Y j).obj n) := by
    let k := (evenIndex j).obj n
    obtain ⟨r,hr⟩ := (evenComparisonTheorem Y j).1 n
    have e : tailStart j + k = 2*r := hr.trans (two_mul _).symm
    have ht := tail_degree j k
    change Subsingleton (Additive (HomotopyGroup.Pi (excessDegree j + k + 2)
      (Y.obj.stage (tailStart j + k)) (Y.obj.stage (tailStart j + k)).point))
    rw [e,(h r).1]
    have := (levelConnected A r (by omega)).2.2 (excessDegree j+k+1) (by omega) (A.level r).point
    exact (MulOpposite.op_injective.comp Additive.toMul.injective).subsingleton
  have : Subsingleton ↥(colimit (evenDiagram Y j)) := by
    apply _root_.subsingleton_of_forall_eq 0
    intro x
    obtain ⟨n,y,rfl⟩ := Concrete.colimit_exists_rep (evenDiagram Y j) x
    have := sub n
    rw [Subsingleton.elim y 0]
    exact map_zero _
  have := (evenComparisonTheorem Y j).2
  exact (asIso (colimit.pre (stablePiDiagram Y.obj j) (evenIndex j))).addCommGroupIsoToAddEquiv.surjective.subsingleton

open P202Specs.CellularChains P202Specs.CellularComparison P202.Homology.CellularComparison
open P202Specs.SingularChains FiniteGeneration.SerrePages
lemma fgInject {U V : Type} [AddCommGroup U] [AddCommGroup V] (f : U →+ V)
    (hf : Function.Injective f) (hv : FiniteZ V) : FiniteZ U :=
  Module.Finite.of_injective f.toIntLinearMap hf

lemma finiteHomology (X : Type) [TopologicalSpace X] [CWStructure X] (n : ℕ)
    [Finite (Cell X n)] : FH (TopCat.of X) n := by
  intro M _ hm
  obtain ⟨e⟩ := P202.Homology.cellularCellGroups X ℤ M n
  have h0 : FiniteZ (chainGroup X ℤ M n) := viaEquiv e.symm.toAddEquiv (by
    unfold FiniteZ; infer_instance)
  have h1 := fgInject
    (skeletalProjection X ℤ M n).hom.toAddMonoidHom
    ((ModuleCat.mono_iff_injective (skeletalProjection X ℤ M n)).mp inferInstance) h0
  have h2 := fgSurj (skeletalAdvance X ℤ M n).hom.toAddMonoidHom
    ((ModuleCat.epi_iff_surjective (skeletalAdvance X ℤ M n)).mp inferInstance) h1
  have := skeletalStabilization X ℤ M n (n+2) le_rfl
  let f := (homologyFunctor ℤ M (n : ℤ)).map (skeletonToSpace X (n+2))
  exact fgSurj f.hom.toAddMonoidHom ((ModuleCat.epi_iff_surjective f).mp inferInstance) h2

lemma nice (A : Utower) (r : ℕ) (hr : 0 < r) :
    FiniteGeneration.Serre.Nice (A.level r) := by
  intro n
  by_cases h : ∃ k, n = deg r k
  · obtain ⟨k,rfl⟩ := h
    obtain ⟨w,_,⟨e⟩⟩ := ThomHomology.cellBound A r k hr
    let := w
    have := Finite.of_injective e e.injective
    exact finiteHomology (A.level r) _
  let M := Grassmann.Tower.models ℂ r
  let := M.cw
  obtain ⟨w,hw⟩ := ThomHomology.schubertAtlas A r
  let := w
  obtain ⟨tag,inj,e⟩ := hw n
  have noneTag (c : Cell (A.level r) n) : tag c = none := by
    have eq := e c
    cases he : tag c with
    | none => rfl
    | some j =>
      have hd := M.dimension j.1 j.2
      rw [Schubert.dim,Complex.finrank_real_complex] at hd
      rw [he, BaseStage.deg, fiberDim, Complex.finrank_real_complex] at eq
      exfalso
      apply h
      refine ⟨∑ t, (M.label ⟨j.1,j.2⟩ t - t.val),?_⟩
      unfold deg
      omega
  have : Subsingleton (Cell (A.level r) n) :=
    ⟨fun a b => inj ((noneTag a).trans (noneTag b).symm)⟩
  exact finiteHomology (A.level r) _

lemma stageFG (A : Utower) (r : ℕ) (hr : 0 < r) (n : ℕ) :
    Group.FG (Spaces.pi (n+1) (A.level r)) := by
  have hc := levelConnected A r hr
  have : PathConnectedSpace (A.level r) := hc.2.1 (by omega)
  have : HCG.Spec.Generated (A.level r) := (A.cg r).1
  have := FiniteGeneration.Serre.simplyFG (A.level r).point (nice A r hr)
    (hc.2.2 0 (by omega) _) n
  let a := (MulEquiv.inv' (Spaces.pi (n+1) (A.level r))).symm
  exact Group.fg_of_surjective (f := a.toMonoidHom) a.surjective

lemma bottomH (A : Utower) (b : Tables A) (r : ℕ) (hr : 0 < r) :
    Nonempty (HZ (T A r) (2*r) ≃+ ℤ) := by
  let z : ThomHomologySpec.Mono r 0 := ⟨0, by simp [weight,length]⟩
  have : Subsingleton (ThomHomologySpec.Mono r 0) := by
    apply _root_.subsingleton_of_forall_eq z
    intro a
    apply Subtype.ext
    ext i
    have := (Nat.le_mul_of_pos_left _ (Nat.succ_pos i)).trans
      ((ThomHomology.exponent_bound a.val i).trans a.property.1.le)
    exact Nat.eq_zero_of_le_zero this
  let e := (b r 0 hr).repr
  refine ⟨e.toAddEquiv.trans ?_⟩
  exact ⟨⟨fun x => x z, fun a => Finsupp.single z a,
    by intro x; ext i; rw [Subsingleton.elim i z]; exact Finsupp.single_eq_same,by intro a; exact Finsupp.single_eq_same⟩,by intros; rfl⟩

lemma bottomPi (X : BasedSpace.{0}) [HCG.Spec.Generated X] (n : ℕ)
    (hc : HSphereConn.Spec.ConnectedBelow (n+2) X) :
    Nonempty (Additive (Spaces.pi (n+2) X) ≃+ HZ X.space (n+2)) := by
  obtain ⟨_,_,h,f,_,_,_,_,_,_,hs,_,_,_,ha,_⟩ := integralHurewicz.{0}
  have hb := (ha n X X.point (fun y => (hc.2.1 (by omega)).joined y X.point)
    (fun i hi y => hc.2.2 i (by omega) y)).1
  refine ⟨{ toEquiv := Equiv.ofBijective
              (fun a : Additive (Spaces.pi (n+2) X) => f n X X.point (MulOpposite.op a.toMul))
              (hb.comp (MulOpposite.op_bijective.comp Additive.toMul.bijective))
            map_add' := ?_ }⟩
  intro a b
  change f n X X.point (MulOpposite.op (a.toMul * b.toMul)) = _
  rw [MulOpposite.op_mul,(hs n X X.point).2.1]
  exact add_comm _ _

lemma evenFG (A : Utower) {d} {Y : SequentialSpectrum.{0}} (h : interleaves A.level d Y)
    (j : ℤ) (n : ℕ) (hn : 0 < n) : Module.Finite ℤ ((evenDiagram Y j).obj n) := by
  let k := (evenIndex j).obj n
  obtain ⟨r,hr⟩ := (evenComparisonTheorem Y j).1 n
  have e : tailStart j + k = 2*r := hr.trans (two_mul _).symm
  have hk : 0 < k := by simp [k,evenIndex]; omega
  change Module.Finite ℤ (Additive (Spaces.pi (excessDegree j + k + 2)
    (Y.obj.stage (tailStart j + k))))
  rw [e,(h r).1]
  exact Module.Finite.iff_addGroup_fg.mpr
    (GroupFG.iff_add_fg.mp (stageFG A r (by omega) (excessDegree j + k + 1)))

lemma evenBottom (A : Utower) (b : Tables A) {d} {Y : SequentialSpectrum.{0}}
    (h : interleaves A.level d Y) (n : ℕ) :
    Nonempty (((evenDiagram Y 0).obj n) ≃+ ℤ) := by
  let k := (evenIndex 0).obj n
  obtain ⟨r,hr⟩ := (evenComparisonTheorem Y 0).1 n
  have e : tailStart 0 + k = 2*r := hr.trans (two_mul _).symm
  have ht := tail_degree 0 k
  have hr' : 0 < r := by omega
  change Nonempty (Additive (Spaces.pi (excessDegree 0 + k + 2)
    (Y.obj.stage (tailStart 0 + k))) ≃+ ℤ)
  rw [e,(h r).1]
  have : HCG.Spec.Generated (A.level r) := (A.cg r).1
  have he : 2*r = excessDegree 0 + k + 2 := by omega
  have hc := levelConnected A r hr'
  have hb := bottomH A b r hr'
  rw [he] at hc hb
  exact ⟨(bottomPi _ _ hc).some.trans hb.some⟩

def Stabilizes (Y : SequentialSpectrum.{0}) : Prop :=
  ∀ j : ℤ, 0 ≤ j → ∃ N : ℕ, ∀ n ≥ N,
    Function.Bijective ((evenDiagram Y j).map (homOfLE (Nat.le_succ n)))

lemma stageIso {Y : SequentialSpectrum.{0}} (hs : Stabilizes Y) (j : ℤ) (hj : 0 ≤ j) :
    ∃ n : ℕ, 0 < n ∧ Nonempty ((evenDiagram Y j).obj n ≅ stableGroup Y j) := by
  obtain ⟨N,hN⟩ := hs j hj
  let D := evenDiagram Y j
  have ev : D.IsEventuallyConstantFrom (N+1) := by
    intro n f
    have le := leOfHom f
    induction le with
    | refl => rw [Subsingleton.elim f (𝟙 _), D.map_id]; infer_instance
    | @step i hi ih =>
      rw [Subsingleton.elim f (homOfLE hi ≫ homOfLE (Nat.le_succ i)),D.map_comp]
      have := ih (homOfLE hi)
      have : IsIso (D.map (homOfLE (Nat.le_succ i))) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr (hN i ((Nat.le_succ N).trans hi))
      infer_instance
  have : IsIso (colimit.ι D (N+1)) := ev.isIso_ι_of_isColimit (colimit.isColimit D)
  have := (evenComparisonTheorem Y j).2
  exact ⟨N+1,by omega,⟨asIso (colimit.ι D (N+1)) ≪≫
    asIso (colimit.pre (stablePiDiagram Y.obj j) (evenIndex j))⟩⟩

lemma inputOfStabilization (A : Utower) (b : Tables A) {d} {Y : SequentialSpectrum.{0}}
    (h : interleaves A.level d Y) (hs : Stabilizes Y) (P : TheoriesSpec.Presentation.{0}) :
    let X := (TowerSpec.seq P).obj Y
    AdamsCompletionSpec.Input P X ∧
    (∀ j : ℤ, j < 0 → Subsingleton (group X j)) ∧ Nonempty (group X 0 ≃+ ℤ) := by
  let X := (TowerSpec.seq P).obj Y
  let V := P.comparison.inverse.obj X
  let e (j : ℤ) : group X j ≅ stableGroup Y j := (onSequential P j).app Y
  let a (j : ℤ) : (FiniteGenerationSpec.groups j).obj V ≅ stableGroup Y j :=
    (AdamsCompletion.stableIso P j).app X ≪≫ e j
  have low (j : ℤ) (hj : j < 0) : Subsingleton ((FiniteGenerationSpec.groups j).obj V) := by
    have := negative A h j hj
    exact (a j).addCommGroupIsoToAddEquiv.injective.subsingleton
  have fg : FiniteGenerationSpec.FG V := by
    intro j
    by_cases hj : j < 0
    · have := low j hj
      infer_instance
    obtain ⟨n,hn,⟨u⟩⟩ := stageIso hs j (le_of_not_gt hj)
    exact FiniteGeneration.finiteIso (u ≪≫ (a j).symm) (evenFG A h j n hn)
  refine ⟨⟨V,Or.inr ⟨0,FiniteGeneration.converse V low fg⟩,𝟙 V,𝟙 V,Category.id_comp _⟩,?_,?_⟩
  · intro j hj
    have := negative A h j hj
    exact (e j).addCommGroupIsoToAddEquiv.injective.subsingleton
  · obtain ⟨n,_,⟨u⟩⟩ := stageIso hs 0 le_rfl
    exact ⟨(e 0 ≪≫ u.symm).addCommGroupIsoToAddEquiv.trans (evenBottom A b h n).some⟩

theorem reduceToStabilization (step :
    ∀ (A : Utower) (R : ThomRingSpec.Ring A), A.finiteReduction → A.blocks →
      ThomRingSpec.comparison R → ThomRingSpec.swapHomotopy R →
      ∀ d, RankOneSpec.Stage A R d → ∀ Y, interleaves A.level d Y → Stabilizes Y) :
    MUFiniteTypeSpec.input := by
  intro A R hf hb hc hs d hd Y hy P
  obtain ⟨_,co,x,hx,tab⟩ := ThomHomology.calculation
  obtain ⟨c⟩ := co A R
  obtain ⟨b,_⟩ := tab A R hf hb hc hs c
  exact inputOfStabilization A b hy (step A R hf hb hc hs d hd Y hy) P

/-- The positive even target groups in the stable range are covered by
the structure maps, since the normalized Thom transitions are invertible. -/
lemma homologySurj (A : Utower) (R : ThomRingSpec.Ring A)
    (hf : A.finiteReduction) (hb : A.blocks) (hc : ThomRingSpec.comparison R)
    (hs : ThomRingSpec.swapHomotopy R) (d : StructureMaps A) (hd : RankOneSpec.Stage A R d)
    (r k : ℕ) (hr : 0 < r) (hk : k ≤ r) :
    Function.Surjective ((homologyFunctor ℤ ℤ ((deg (r+1) k : ℕ) : ℤ)).map
      (TopCat.ofHom (d r).hom)) := by
  obtain ⟨_,co,x,hx,tab⟩ := ThomHomology.calculation
  obtain ⟨c⟩ := co A R
  obtain ⟨b,gen,bl,_⟩ := tab A R hf hb hc hs c
  obtain ⟨e,g,_,ι,_,bij,tr,_⟩ := ThomHomology.spectrum A R hf hb hc hs c x b hx gen bl d hd
  obtain ⟨f,⟨q,_,eq⟩,_,comm⟩ := tr r k hr
  have sur : Function.Surjective f := by
    intro y
    obtain ⟨v,hv⟩ := (bij r k hr hk).2 (ι (r+1) k (by omega) y)
    exact ⟨v,(bij (r+1) k (by omega) (by omega)).1 ((comm v).trans hv)⟩
  have aux {m n : ℕ} (h : m = n) (v : HZ (T A (r+1)) m)
      (w : HZ (suspension (suspension (A.level r))).space n)
      (hw : HEq ((homologyFunctor ℤ ℤ (n : ℤ)).map (TopCat.ofHom (d r).hom) w) v) :
      v ∈ Set.range ((homologyFunctor ℤ ℤ (m : ℤ)).map (TopCat.ofHom (d r).hom)) := by
    subst m
    exact ⟨w,eq_of_heq hw⟩
  intro y
  obtain ⟨v,rfl⟩ := sur y
  exact aux (n := 2 + deg r k) (by unfold deg; omega) (f v) _ (eq v)

open JointGeometry.RelativeExcision.Specs JointGeometry.RelativeExcision.SuspensionPairs
open JointGeometry.CWReplacement.Specs

lemma levelCW (A : Utower) (r : ℕ) : ∃ X : BasedCW.{0}, X.toBasedSpace = A.level r := by
  let C : Spaces.basedCells (A.level r) := ⟨(A.U r).cw, by
    obtain ⟨v,h⟩ := A.vertex r
    exact ⟨v,h.symm ▸ (show A.pt r ∈ ({A.pt r} : Set (A.U r).space) from rfl)⟩⟩
  obtain ⟨D,⟨p,hp⟩,_⟩ := cwComparison _ C
  exact ⟨_,hp⟩

lemma suspendBij (X : BasedCW.{0}) (c k : ℕ) (hc : ConnectedThrough X.toBasedSpace c)
    (hk : k+2 ≤ 2*c) : Function.Bijective (suspendPi X.toBasedSpace k) := by
  exact (JointGeometry.RelativeExcision.suspensionRange X c hc).1 (k+1) hk

lemma doubleBij (X : BasedSpace.{0}) (cw : ∃ W : BasedCW.{0}, W.toBasedSpace = X)
    (c k : ℕ) (hc : ConnectedThrough X c) (hk : k+2 ≤ 2*c) :
    Function.Bijective (suspendPi X k) ∧ Function.Bijective (suspendPi (suspension X) (k+1)) := by
  obtain ⟨W,rfl⟩ := cw
  exact ⟨suspendBij W c k hc hk,suspendBij (suspensionCW W) (c+1) (k+1)
    (suspension_connectedThrough W hc (by omega)) (by omega)⟩

lemma stepBij {X Z : BasedSpace.{0}} (f : BasedMap (suspension (suspension X)) Z)
    (k : ℕ) (b₁ : Function.Bijective (suspendPi X k))
    (b₂ : Function.Bijective (suspendPi (suspension X) (k+1)))
    (bf : Function.Bijective (piMap f (k+2))) {U V W : BasedSpace.{0}}
    (g : BasedMap (suspension U) V) (l : BasedMap (suspension V) W)
    (hu : U = X) (hv : V = suspension X) (hw : W = Z)
    (hg : HEq g (BasedMap.id (suspension X))) (hl : HEq l f) :
    Function.Bijective (fun a : Spaces.pi (k+2) U =>
      piMap l (k+2) (suspendPi V (k+1) (piMap g (k+1) (suspendPi U k a)))) := by
  subst U V W
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hl
  have e (a : Spaces.pi (k+2) X) :
      piMap (BasedMap.id (suspension X)) (k+1) (suspendPi X k a) = suspendPi X k a := by
    refine Quotient.inductionOn a fun g => ?_
    exact congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
  simp only [e]
  exact bf.comp (b₂.comp b₁)

def PiRange (A : Utower) (d : StructureMaps A) : Prop :=
  ∀ r k : ℕ, 2 ≤ r → k + 5 ≤ 4*r → Function.Bijective (piMap (d r) (k+2))

lemma stableOfRange (A : Utower) {d} {Y : SequentialSpectrum.{0}} (hy : interleaves A.level d Y)
    (hd : PiRange A d) : Stabilizes Y := by
  intro j hj
  refine ⟨excessDegree j + 5,?_⟩
  intro n hn
  let m := (evenIndex j).obj n
  let k := excessDegree j + m
  obtain ⟨r,hr⟩ := (evenComparisonTheorem Y j).1 n
  have er : tailStart j + m = 2*r := hr.trans (two_mul _).symm
  have hm : m = tailStart j % 2 + 2*n := rfl
  have hr' : 2 ≤ r := by omega
  have hk : k+5 ≤ 4*r := by unfold k; omega
  have hc : ConnectedThrough (A.level r) (2*r-1) := by
    have h := levelConnected A r (by omega)
    refine ⟨h.2.1 (by omega),?_⟩
    rintro (_|i) hi hi'
    · omega
    have := h.2.2 i (by omega) (A.level r).point
    exact MulOpposite.op_injective.subsingleton
  obtain ⟨a,b⟩ := doubleBij _ (levelCW A r) _ k hc (by omega)
  have e : tailStart j + (m+1) = 2*r+1 := by omega
  have w : tailStart j + (m+1+1) = 2*(r+1) := by omega
  have h₁ : HEq (Y.obj.structureMap (tailStart j + m)) (BasedMap.id (suspension (A.level r))) := by
    rw [er]; exact (hy r).2.2.1
  have h₂ : HEq (Y.obj.structureMap (tailStart j + (m+1))) (d r) := by
    rw [e]; exact (hy r).2.2.2
  have s := stepBij (d r) k a b (hd r k hr' hk)
    (Y.obj.structureMap (tailStart j + m)) (Y.obj.structureMap (tailStart j + (m+1)))
    ((congrArg Y.obj.stage er).trans (hy r).1) ((congrArg Y.obj.stage e).trans (hy r).2.1)
    ((congrArg Y.obj.stage w).trans (hy (r+1)).1) h₁ h₂
  have eq : (evenIndex j).map (homOfLE (Nat.le_succ n)) =
      homOfLE (Nat.le_succ m) ≫ homOfLE (Nat.le_succ (m+1)) := Subsingleton.elim _ _
  unfold evenDiagram
  rw [Functor.comp_map,eq,Functor.map_comp]
  unfold stablePiDiagram
  rw [Functor.ofSequence_map_homOfLE_succ,Functor.ofSequence_map_homOfLE_succ]
  exact s

section Whitehead
set_option maxHeartbeats 200000
open HRel.Spec HPi.Spec C1_4.Spec P202Specs.RelativeFundamentalClass
open P202Specs.RelativeSingularChains HReplacements.Spec
open private proj embedding target slide from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCylinder
open private projWeak from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCWStep

lemma relConn {Z : Type} [TopologicalSpace Z] [HCG.Spec.Generated Z] (B : Set Z) (b : B)
    (cb : ∀ x y : B, Joined x y) (cz : ∀ x y : Z, Joined x y)
    (sb : ∀ x : B, Subsingleton (positivePi 0 B x))
    (sz : ∀ x : Z, Subsingleton (positivePi 0 Z x))
    (n : ℕ) (hv : ∀ i : ℕ, 2 ≤ i → i ≤ n+1 →
      Subsingleton (relativeHomology ℤ ℤ (boundaryPair Z B) i)) :
    relativeConnected (n+1) B := by
  induction n with
  | zero =>
    refine ⟨fun z => ⟨b,cz _ _⟩,?_⟩
    intro i hi x
    obtain rfl : i = 0 := by omega
    apply _root_.subsingleton_of_forall_eq (constantClass 0 B x)
    intro a
    have ha : a ∈ Set.range (C1_2.inc 0 B x) := by
      apply (HPairLow.exact_relative _ C1_2.incFormula a).mpr
      obtain ⟨y,hy⟩ := ZerothHomotopy.mk_surjective (endpoint a)
      rw [← hy]
      exact ZerothHomotopy.sound (cb y x).some
    obtain ⟨y,rfl⟩ := ha
    exact ((C1_4.exactGroups Z B x 0).2.1 _ C1_2.incFormula y).mp ⟨1,(sz _).elim _ _⟩
  | succ n ih =>
    have c := ih (fun i hi hi' => hv i hi (by omega))
    refine ⟨c.1,?_⟩
    intro i hi x
    by_cases h : i+1 ≤ n+1
    · exact c.2 i h x
    obtain rfl : i = n+1 := by omega
    obtain ⟨_,_,_,_,_,_,_,_,_,_,rel,_,_⟩ := C2_8.hurewicz.{0}
    have : Subsingleton ((HDiskClass.Spec.R (n+2)).obj (boundaryPair Z B)) := hv (n+2) (by omega) le_rfl
    exact (rel n Z B x cb sb c).1.1.subsingleton

lemma inclBij {Z : Type} [TopologicalSpace Z] {B : Set Z} (x : B) (k : ℕ)
    (h : relativeConnected (k+2) B) :
    Function.Bijective (higherInduced k (incl x)) := by
  obtain ⟨a,b,_⟩ := C1_4.exactGroups Z B x k
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro y hy
    obtain ⟨u,hu⟩ := (a y).mpr hy
    obtain ⟨v,hv⟩ := (a 1).mpr (map_one _)
    rw [← hu,← hv,(h.2 (k+1) le_rfl x).elim u v]
  · intro y
    exact (b _ C1_2.incFormula y).mpr ((h.2 k (by omega) x).elim _ _)

lemma relativeZero (P : P202Specs.RelativeSingularChains.Pair.{0}) (i : ℕ)
    (hi : IsIso ((homologyFunctor ℤ ℤ (i : ℤ)).map P.inclusion))
    (hs : IsIso ((homologyFunctor ℤ ℤ ((i+1 : ℕ) : ℤ)).map P.inclusion)) :
    Subsingleton (relativeHomology ℤ ℤ P (↑(i+1 : ℕ))) := by
  have h := HomologicalComplex.shortExact_of_degreewise_shortExact _
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P)
  exact ModuleCat.isZero_iff_subsingleton.mp
    ((h.homology_exact₃ (↑(i+1 : ℕ)) i (by simp)).isZero_X₂
      ((h.homology_exact₂ (↑(i+1 : ℕ))).epi_f_iff.mp (by exact @IsIso.epi_of_iso _ _ _ _ _ hs))
      ((h.homology_exact₁ (↑(i+1 : ℕ)) i (by simp)).mono_g_iff.mp (by exact @IsIso.mono_of_iso _ _ _ _ _ hi)))


lemma whitehead {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [HCG.Spec.Generated X] [HCG.Spec.Generated Y]
    (f : C(X,Y)) (x : X) (k : ℕ)
    (cx : PathConnectedSpace X) (cy : PathConnectedSpace Y)
    (sx : ∀ a : X, Subsingleton (positivePi 0 X a))
    (sy : ∀ a : Y, Subsingleton (positivePi 0 Y a))
    (iso : ∀ i : ℕ, 1 ≤ i → i ≤ k+2 →
      IsIso ((homologyFunctor ℤ ℤ (i : ℤ)).map (TopCat.ofHom f))) :
    Function.Bijective (higherInduced k (⟨f,rfl⟩ : PointedMap X Y x (f x))) := by
  obtain ⟨⟨gen,_,_⟩,_⟩ := HCylinder.factor.{0,0} f
  let Z := cylinder f
  let B := Set.range (cylinderIn f)
  let p : C(Z,Y) := ⟨_,proj f⟩
  let e : X ≃ₜ B := (embedding f).toHomeomorph
  let g : C(X,B) := ⟨e,e.continuous⟩
  let P := boundaryPair Z B
  have hp : weakEquivalence p := projWeak f
  have he : weakEquivalence g := homeomorph_weakHomotopyEquivalence e
  have cz (a b : Z) : Joined a b := by
    have h : ZerothHomotopy.mk a = ZerothHomotopy.mk b :=
      hp.1.1 (ZerothHomotopy.sound (cy.joined (p a) (p b)).some)
    exact Quotient.exact h
  have sb (a : B) : Subsingleton (positivePi 0 B a) := by
    obtain ⟨b,rfl⟩ := e.surjective a
    have := sx b
    exact (he.2 0 b).2.subsingleton
  have sz (a : Z) : Subsingleton (positivePi 0 Z a) := by
    have := sy (p a)
    exact (hp.2 0 a).1.subsingleton
  have inc (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ k+2) :
      IsIso ((homologyFunctor ℤ ℤ (i : ℤ)).map P.inclusion) := by
    let F := homologyFunctor ℤ ℤ (i : ℤ)
    let q := TopCat.ofHom p
    let j := TopCat.ofHom (⟨_,target f⟩ : C(Y,Z))
    obtain ⟨D,h0,h1,-⟩ := slide f
    let H : TopCat.Homotopy (𝟙 (TopCat.of Z)) (q ≫ j) :=
      { toFun := fun z => D z.2 z.1
        continuous_toFun := D.uncurry.continuous.comp continuous_swap
        map_zero_left := h0
        map_one_left := h1 }
    have : IsIso (F.map q) := (P202.PrismHomotopy.equivalence ℤ ℤ q j H.symm
      (TopCat.Homotopy.refl _) i).1
    let u := (TopCat.isoOfHomeo (X := TopCat.of X) (Y := P.sub) e).hom
    have t : IsIso (F.map (u ≫ P.inclusion ≫ q)) := iso i hi hi'
    rw [F.map_comp,F.map_comp,isIso_comp_left_iff,isIso_comp_right_iff] at t
    exact t
  have cb : PathConnectedSpace B := e.pathConnectedSpace
  have h := relConn B (e x) cb.joined cz sb sz (k+1) (by
    rintro (_|i) hi hi'
    · omega
    exact relativeZero P i (inc i (by omega) (by omega)) (inc (i+1) (by omega) hi'))
  let a : PointedMap X B x (e x) := ⟨g,rfl⟩
  let b : PointedMap B Z (e x) (e x).val := incl (e x)
  let c : PointedMap Z Y (e x).val (f x) := ⟨p,rfl⟩
  have eq : higherInduced k (⟨f,rfl⟩ : PointedMap X Y x (f x)) =
      (higherInduced k c).comp ((higherInduced k b).comp (higherInduced k a)) := by
    rw [← higherInduced_comp,← higherInduced_comp]
    rfl
  rw [eq]
  exact (hp.2 k (e x).val).comp ((inclBij (e x) k h).comp (he.2 k x))

end Whitehead
set_option maxHeartbeats 350000
open P202.SingularDegreeZero
open private connectedThrough_iff_reducedHomology from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeExcision_SuspensionPairs

def susH (X : BasedCW.{0}) (n : ℕ) (hn : 0 < n) :
    HZ (suspension X.toBasedSpace).space (n+1) ≅ HZ X.space n := by
  refine (reducedPositiveIso ℤ ℤ _ (n+1) (by omega)).symm ≪≫ ?_ ≪≫ reducedPositiveIso ℤ ℤ _ n hn
  rw [Nat.cast_add,Nat.cast_one]
  exact reducedHomologySuspension X n

lemma twoSusH (X : BasedSpace.{0}) (cw : ∃ W : BasedCW.{0}, W.toBasedSpace = X)
    (n : ℕ) (hn : 0 < n) :
    Nonempty (HZ (suspension (suspension X)).space (n+2) ≅ HZ X.space n) := by
  obtain ⟨W,rfl⟩ := cw
  exact ⟨susH (suspensionCW W) (n+1) (by omega) ≪≫ susH W n hn⟩

lemma lowSus (X : BasedSpace.{0}) (cw : ∃ W : BasedCW.{0}, W.toBasedSpace = X)
    (c : ℕ) (hc : ConnectedThrough X c) (hc' : 1 ≤ c) (n : ℕ) (hn : 0 < n) (hle : n ≤ c+2) :
    Subsingleton (HZ (suspension (suspension X)).space n) := by
  obtain ⟨W,rfl⟩ := cw
  let U := suspensionCW W
  let V := suspensionCW U
  have hU : ConnectedThrough U.toBasedSpace (c+1) := suspension_connectedThrough W hc hc'
  have hV : ConnectedThrough V.toBasedSpace (c+2) := suspension_connectedThrough U hU (by omega)
  have : SimplyConnectedSpace V.toBasedSpace := suspension_simplyConnected U hU.1
  have := ModuleCat.isZero_iff_subsingleton.mp
    ((connectedThrough_iff_reducedHomology V (c+2)).mp hV n (by omega))
  exact (reducedPositiveIso ℤ ℤ V.space n hn).toLinearEquiv.surjective.subsingleton

lemma throughLevel (A : Utower) (r : ℕ) (hr : 0 < r) : ConnectedThrough (A.level r) (2*r-1) := by
  have h := levelConnected A r hr
  refine ⟨h.2.1 (by omega),?_⟩
  rintro (_|i) hi hi'
  · omega
  have := h.2.2 i (by omega) (A.level r).point
  exact MulOpposite.op_injective.subsingleton

lemma isoZero {U V : ModuleCat ℤ} (f : U ⟶ V) (a : Subsingleton U) (b : Subsingleton V) :
    IsIso f := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact ⟨fun x y _ => a.elim x y,fun y => ⟨0,b.elim _ _⟩⟩

lemma homologyIso (A : Utower) (R : ThomRingSpec.Ring A)
    (hf : A.finiteReduction) (hb : A.blocks) (hc : ThomRingSpec.comparison R)
    (hs : ThomRingSpec.swapHomotopy R) (d : StructureMaps A) (hd : RankOneSpec.Stage A R d)
    (r n : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) (hle : n ≤ 4*r) :
    IsIso ((homologyFunctor ℤ ℤ (n : ℤ)).map (TopCat.ofHom (d r).hom)) := by
  obtain ⟨_,co,x,hx,tab⟩ := ThomHomology.calculation
  obtain ⟨c⟩ := co A R
  obtain ⟨b,_,bl,cells⟩ := tab A R hf hb hc hs c
  have low (hn' : n < 2*(r+1)) : Subsingleton (HZ (T A (r+1)) n) := by
    rcases Nat.even_or_odd n with ⟨i,h⟩|⟨i,h⟩
    · rw [show n = 2*i by omega]
      exact (cells (r+1) (by omega)).2.1 i (by omega) (by omega)
    · rw [show n = 2*i+1 by omega]
      exact (cells (r+1) (by omega)).1 i
  by_cases hl : n < 2*(r+1)
  · exact isoZero _ (lowSus _ (levelCW A r) _ (throughLevel A r (by omega))
      (by omega) n hn (by omega)) (low hl)
  rcases Nat.even_or_odd n with ⟨i,h⟩|⟨i,h⟩
  · let k := i-(r+1)
    have hk : k ≤ r := by omega
    have e : n = deg (r+1) k := by unfold deg; omega
    rw [e]
    obtain ⟨ι,_,_⟩ := ThomHomology.stable A R b bl
    have u : Nonempty (HZ (suspension (suspension (A.level r))).space (deg (r+1) k) ≅
        B A r k) := by
      rw [show deg (r+1) k = deg r k + 2 by unfold deg; omega]
      exact twoSusH _ (levelCW A r) _ (by unfold deg; omega)
    let v := (u.some.toLinearEquiv.trans (ι r k (by omega) hk).symm).trans
      (ι (r+1) k (by omega) (by omega))
    have fin : Module.Finite ℤ (B A (r+1) k) := Module.Finite.of_basis (b (r+1) k (by omega))
    let f := (homologyFunctor ℤ ℤ (deg (r+1) k : ℤ)).map (TopCat.ofHom (d r).hom)
    have sur := homologySurj A R hf hb hc hs d hd r k (by omega) hk
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨IsNoetherian.injective_of_surjective_of_injective v.toLinearMap f.hom v.injective sur,sur⟩
  · have e : n = (2*(i-1)+1)+2 := by omega
    rw [e]
    have := (cells r (by omega)).1 (i-1)
    apply isoZero
    · exact (twoSusH _ (levelCW A r) (2*(i-1)+1) (by omega)).some.toLinearEquiv.injective.subsingleton
    · exact (cells (r+1) (by omega)).1 (i-1+1)

lemma piCompare {X Y : BasedSpace.{0}} [HCG.Spec.Generated X] [HCG.Spec.Generated Y]
    (f : BasedMap X Y) (k : ℕ)
    (cx : PathConnectedSpace X) (cy : PathConnectedSpace Y)
    (sx : ∀ a : X, Subsingleton (HPi.Spec.positivePi 0 X a))
    (sy : ∀ a : Y, Subsingleton (HPi.Spec.positivePi 0 Y a))
    (iso : ∀ i : ℕ, 1 ≤ i → i ≤ k+3 →
      IsIso ((homologyFunctor ℤ ℤ (i : ℤ)).map (TopCat.ofHom f.hom))) :
    Function.Bijective (piMap f k) := by
  have aux {z : Y} (p : PointedMap X Y X.point z) (he : p.map = f.hom) :
      Function.Bijective (higherInduced (k+1) p) := by
    rcases p with ⟨p,rfl⟩
    change p = f.hom at he
    subst p
    exact whitehead f.hom X.point (k+1) cx cy sx sy iso
  let g : PointedMap X Y X.point Y.point := ⟨f.hom,f.point_eq⟩
  have e : (fun a => piMap f k a) =
      MulOpposite.unop ∘ (higherInduced (k+1) g) ∘ MulOpposite.op := by
    funext a
    refine Quotient.inductionOn a fun t => ?_
    rfl
  change Function.Bijective (fun a => piMap f k a)
  rw [e]
  exact (MulOpposite.unop_bijective.comp ((aux g rfl).comp MulOpposite.op_bijective))

lemma susSimple (X : BasedSpace.{0}) (cw : ∃ W : BasedCW.{0}, W.toBasedSpace = X) :
    HCG.Spec.Generated (suspension (suspension X)) ∧
    SimplyConnectedSpace (suspension (suspension X)) := by
  obtain ⟨W,rfl⟩ := cw
  let U := suspensionCW W
  let V := suspensionCW U
  let := JointGeometry.SpaceCofibers.cwStructure V
  exact ⟨C1_6.cwGenerated V.toBasedSpace,suspension_simplyConnected U (suspension_pathConnected _)⟩

theorem input : MUFiniteTypeSpec.input := by
  apply reduceToStabilization
  intro A R hf hb hc hs d hd Y hy
  apply stableOfRange A hy
  intro r k hr hk
  obtain ⟨gen,sc⟩ := susSimple _ (levelCW A r)
  have : HCG.Spec.Generated (A.level (r+1)) := (A.cg _).1
  have con := levelConnected A (r+1) (by omega)
  apply piCompare (d r) (k+2) inferInstance (con.2.1 (by omega))
  · intro a
    have := (KTheoryFoundations.TopologyModelSpec.piOneIso a).injective.subsingleton
    exact MulOpposite.unop_injective.subsingleton
  · exact con.2.2 0 (by omega)
  · intro i hi hle
    exact homologyIso A R hf hb hc hs d hd r i hr hi (by omega)

end IndexGeometry.TOP05.MUFiniteType
