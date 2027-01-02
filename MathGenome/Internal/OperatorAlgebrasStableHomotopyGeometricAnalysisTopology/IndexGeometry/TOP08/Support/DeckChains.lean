import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DeckSumCoordinates
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.EquivariantPrismChains
import Mathlib.LinearAlgebra.Basis.SMul
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.CellComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DeckChains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Covering
noncomputable section
namespace IndexGeometry.TOP08.DeckChains
open JointTopology.Homotopy HCover.Spec P202.Cellular P202Specs.Topology
open SubgroupCover CoveringSpec DeckSpec
universe u v
variable {X : Type u} [TopologicalSpace X] [CWStructure X]
  {Y : Type v} [TopologicalSpace Y] {f : C(X,Y)} {b : Y}
  {n : ℕ} {c : Cell X n}

def translate (l : Lift f b c) (g : Pi1 Y b) : Lift f b c :=
  ⟨⟨fun z => ⟨((l.val z).val.1, prepend g (l.val z).val.2), (l.val z).property⟩,
    by
      apply Continuous.subtype_mk
      exact (continuous_fst.comp (continuous_subtype_val.comp l.val.continuous)).prodMk
        ((HCover.continuous_prepend g).comp
          (continuous_snd.comp (continuous_subtype_val.comp l.val.continuous)))⟩,
   l.property⟩

theorem translate_bijective (hp : Covering (endpoint (⊥ : Subgroup (Pi1 Y b))))
    (l : Lift f b c) : Function.Bijective (translate l) := by
  let z : Disk n := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  constructor
  · intro g h e
    have he : prepend g (l.val z).val.2 = prepend h (l.val z).val.2 :=
      congrArg (fun k : Lift f b c => (k.val z).val.2) e
    exact (HCover.simplyTransitive (l.val z).val.2 (prepend h (l.val z).val.2)
      rfl).unique he rfl
  intro k
  have hx : (l.val z).val.1 = (k.val z).val.1 := (l.property z).trans (k.property z).symm
  obtain ⟨g,hg,_⟩ := HCover.simplyTransitive (l.val z).val.2 (k.val z).val.2
    ((l.val z).property.symm.trans ((congrArg f hx).trans (k.val z).property))
  refine ⟨g, Subtype.ext ?_⟩
  have hu := (Covering.liftedCells _ (Covering.pullCovering f hp)).1 n c z
    (k.val z) (k.property z)
  exact hu.unique ⟨(translate l g).property,Subtype.ext (Prod.ext hx hg)⟩ ⟨k.property,rfl⟩

theorem coordinates : DeckSpec.coordinates.{u,v} := by
  intro X _ _ Y _ f b hp A n
  have hq := Covering.pullCovering f hp
  constructor
  · intro c
    let z : Disk n := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
    obtain ⟨y,hy⟩ := hq.1 (characteristic X n c.val z)
    obtain ⟨l,hl,_⟩ := (Covering.liftedCells _ hq).1 n c.val z y hy
    exact ⟨⟨l,hl.1⟩⟩
  intro l
  let e : RelCell A n × Pi1 Y b ≃ RelLift f b A n :=
    (Equiv.sigmaEquivProd _ _).symm.trans (Equiv.sigmaCongrRight fun c =>
      Equiv.ofBijective (translate (l c)) (translate_bijective hp (l c)))
  refine ⟨e, (Finsupp.domCongr e.symm).trans (Finsupp.curryAddEquiv.trans
    (Finsupp.mapRange.addEquiv MonoidAlgebra.coeffAddEquiv.symm)),
    fun _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  let r : (RelLift f b A n →₀ ℤ) ≃+ (RelCell A n →₀ groupRing b) :=
    (Finsupp.domCongr e.symm).trans (Finsupp.curryAddEquiv.trans
      (Finsupp.mapRange.addEquiv MonoidAlgebra.coeffAddEquiv.symm))
  have hr (x) (c) (g) : (r x c).coeff g = x (e (c,g)) :=
    Finsupp.equivMapDomain_apply e.symm x (c,g)
  refine ⟨hr, ?_⟩
  intro g x c h
  change r.symm _ _ = _
  rw [← hr, AddEquiv.apply_symm_apply, Finsupp.smul_apply, smul_eq_mul,
    MonoidAlgebra.coeff_single_mul_apply, one_mul, hr]

open MonoidAlgebra
variable {G : Type v} [Group G]

@[simp] theorem bar_single (g : G) (a : ℤ) : bar (single g a) = single g⁻¹ a :=
  mapDomainAddEquiv_single (Equiv.inv G) a g

theorem bar_mul (x y : RingOf G) : bar (x * y) = bar y * bar x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb, mul_add]
  | single g a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b c hb hc => simp only [mul_add, map_add, hb, hc, add_mul]
    | single h b => simp only [single_mul_single, bar_single, mul_inv_rev, mul_comm a b]

theorem conversion : DeckSpec.conversion.{u,v} := by
  intro G _
  refine ⟨?_, bar_single, ?_, ?_⟩
  · intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha,hb]
    | single g a => simp
  · intro g x
    rw [bar_mul,bar_single,inv_inv]
  · intro I _ J M x j
    simp only [Matrix.vecMul, dotProduct, map_sum, bar_mul]

open JointTopology.CellComparison JointTopology.CellQuotients Set
set_option maxHeartbeats 800000

lemma cell_inj {i j : Cell X n}
    (h : ∀ z, characteristic X n i z = characteristic X n j z) : i = j := by
  let z : OpenDisk n := ⟨0, by simp⟩
  have eq : (⟨n,i⟩ : Σ m, Cell X m) = ⟨n,j⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _
      ⟨z,h (interiorInclusion n z)⟩ ⟨z,rfl⟩
  exact eq_of_heq (Sigma.mk.inj eq).2

lemma cell_mem (A : Subcomplex X) (i : Cell X n) (z : OpenDisk n) :
    i ∈ A.cells n ↔ interiorMap X n i z ∈ A.carrier := by
  constructor
  · exact fun h => mem_iUnion₂.mpr ⟨n,⟨i,h⟩,z,rfl⟩
  intro h
  obtain ⟨m,⟨j,hj⟩,w,hw⟩ := mem_iUnion₂.mp h
  have eq : (⟨m,j⟩ : Σ k, Cell X k) = ⟨n,i⟩ :=
    CWStructure.disjoint_interiors.elim_set (mem_univ _) (mem_univ _) _
      ⟨w,hw⟩ ⟨z,rfl⟩
  cases eq
  exact hj

def moving (f : C(X,Y)) (b : Y) (g : Pi1 Y b) : C(Space f b,Space f b) :=
  ⟨move g, ((continuous_fst.comp continuous_subtype_val).prodMk
    ((HCover.continuous_prepend g).comp
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

lemma move_one (x : Space f b) : move 1 x = x :=
  Subtype.ext (Prod.ext rfl (HCover.prepend_one x.val.2))

lemma move_mul (g h : Pi1 Y b) (x : Space f b) :
    move (g*h) x = move g (move h x) :=
  Subtype.ext (Prod.ext rfl (HCover.prepend_mul g h x.val.2))

section
variable [CWStructure (Space f b)] {A : Subcomplex X} {B : Subcomplex (Space f b)}
  (hb : B.carrier = projection f b ⁻¹' A.carrier)
  (e : ∀ n, HCellCover.Spec.Lifts (projection f b) n ≃ Cell (Space f b) n)
  (he : ∀ n k, characteristic (Space f b) n (e n k) = k.val)
include hb e he

lemma index_lifts (n : ℕ) :
    ∃ i : RelLift f b A n ≃ Index B n,
      ∀ k, characteristic (Space f b) n (i k).val = k.2.val := by
  let t : RelLift f b A n → HCellCover.Spec.Lifts (projection f b) n :=
    fun k => ⟨k.2.val,k.1.val,k.2.property⟩
  let z : OpenDisk n := ⟨0,by simp⟩
  have mem (k : HCellCover.Spec.Lifts (projection f b) n) (c : Cell X n)
      (hc : ∀ w, projection f b (k.val w) = characteristic X n c w) :
      e n k ∈ B.cells n ↔ c ∈ A.cells n := by
    rw [cell_mem B _ z,cell_mem A _ z,hb,mem_preimage]
    unfold interiorMap
    rw [he]
    exact iff_of_eq (congrArg (· ∈ A.carrier) (hc _))
  let j : RelLift f b A n → Index B n := fun k =>
    ⟨e n (t k),fun h => k.1.property ((mem (t k) k.1.val k.2.property).mp h)⟩
  have bij : Function.Bijective j := by
    constructor
    · rintro ⟨c,l⟩ ⟨d,k⟩ h
      have eq : l.val = k.val := congrArg Subtype.val ((e n).injective
        (congrArg Subtype.val h))
      have cd : c = d := Subtype.ext (cell_inj fun w =>
        (l.property w).symm.trans ((congrArg (fun a => projection f b (a w))
          (congrArg DFunLike.coe eq)).trans (k.property w)))
      subst d
      exact congrArg (Sigma.mk c) (Subtype.ext eq)
    · rintro ⟨d,hd⟩
      obtain ⟨k,rfl⟩ := (e n).surjective d
      obtain ⟨c,hc⟩ := k.property
      exact ⟨⟨⟨c,mt (mem k c hc).mpr hd⟩,⟨k.val,hc⟩⟩,rfl⟩
  exact ⟨Equiv.ofBijective j bij,fun k => he n (t k)⟩

lemma action_exists :
    ∃ a : Action (Pi1 Y b) B, ∀ g x, (a.act g).map x = move g x := by
  have allCells (n : ℕ) (g : Pi1 Y b) (d : Cell (Space f b) n) :
      ∃ k : Cell (Space f b) n, ∀ z,
        move g (characteristic (Space f b) n d z) = characteristic (Space f b) n k z := by
    obtain ⟨l,rfl⟩ := (e n).surjective d
    obtain ⟨c,hc⟩ := l.property
    let k : HCellCover.Spec.Lifts (projection f b) n :=
      ⟨(moving f b g).comp l.val,c,hc⟩
    exact ⟨e n k,fun z => by rw [he,he]; rfl⟩
  let act : Pi1 Y b → CellularMap (Space f b) (Space f b) := fun g =>
    ⟨moving f b g,by
      intro n x hx
      obtain ⟨m,hm,hd⟩ := mem_iUnion₂.mp hx
      obtain ⟨d,w,rfl⟩ := mem_iUnion.mp hd
      obtain ⟨k,hk⟩ := allCells m g d
      exact mem_iUnion₂.mpr ⟨m,hm,mem_iUnion.mpr
        ⟨k,w,(hk (interiorInclusion m w)).symm⟩⟩⟩
  have rel (n : ℕ) (g : Pi1 Y b) (d : Index B n) :
      ∃ k : Index B n, ∀ z,
        move g (characteristic (Space f b) n d.val z) =
          characteristic (Space f b) n k.val z := by
    obtain ⟨k,hk⟩ := allCells n g d.val
    refine ⟨⟨k,fun h => d.property ?_⟩,hk⟩
    let z : OpenDisk n := ⟨0,by simp⟩
    rw [cell_mem B _ z,hb] at h ⊢
    have heq : move g (interiorMap (Space f b) n d.val z) =
        interiorMap (Space f b) n k z := hk _
    rw [← heq] at h
    exact h
  choose σ hσ using rel
  have cancel (n) (g h : Pi1 Y b) (eq : g*h = 1) (d : Index B n) :
      σ n g (σ n h d) = d := by
    apply perm_ext
    intro z
    rw [← hσ,← hσ,← move_mul,eq,move_one]
  let perm : ∀ n, Pi1 Y b → Equiv.Perm (Index B n) :=
    fun n g => ⟨σ n g,σ n g⁻¹,cancel n _ _ (inv_mul_cancel g),cancel n _ _ (mul_inv_cancel g)⟩
  have stable (g) : MapsTo (act g).map B.carrier B.carrier := by
    rw [hb]
    exact fun _ h => h
  refine ⟨⟨act,move_one,move_mul,stable,perm,hσ,?_⟩,fun _ _ => rfl⟩
  intro n g d hd
  let z : Disk n := ⟨0,Metric.mem_closedBall_self zero_le_one⟩
  let x := characteristic (Space f b) n d.val z
  have hx : move g x = x := by
    change σ n g d = d at hd
    exact (hσ n g d z).trans (by rw [hd])
  exact (HCover.simplyTransitive x.val.2 x.val.2 rfl).unique
    (congrArg (fun t : Space f b => t.val.2) hx) (HCover.prepend_one _)
end

theorem comparison : DeckSpec.comparison.{u,v} := by
  intro X _ _ Y _ f b hp A
  obtain ⟨C,e,he,hB⟩ := (Covering.liftedCells _ (Covering.pullCovering f hp)).2
  obtain ⟨B,hb⟩ := hB A
  obtain ⟨a,ha⟩ := action_exists (f := f) (b := b) hb e he
  refine ⟨C,B,a,hb,ha,(existsComparison a).1,fun n => ?_⟩
  obtain ⟨i,hi⟩ := index_lifts (f := f) (b := b) hb e he n
  obtain ⟨d,hd⟩ := cellBasis a n
  exact ⟨i,d,hi,hd⟩


open JointTopology.CellChains

lemma from_basis {I M N R : Type*} [AddCommGroup M] [AddCommGroup N]
    [Ring R] [Module R N] [m : Module ℤ M] (d : Module.Basis I ℤ M) (t : M ≃+ N)
    (T : M →ₗ[ℤ] M) (r : R) (h : ∀ k, t (T (d k)) = r • t (d k))
    (x : M) : t (T x) = r • t x := by
  have eqm : m = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  subst m
  let L : M →+ N := t.toAddMonoidHom.comp T.toAddMonoidHom
  let P : M →+ N := { toFun := fun y => r • t y,
                       map_zero' := by simp,
                       map_add' := by intros; simp [smul_add] }
  have eq : L.toIntLinearMap = P.toIntLinearMap := d.ext h
  exact DFunLike.congr_fun eq x

section
variable [CWStructure (Space f b)] {A : Subcomplex X} {B : Subcomplex (Space f b)}
  (a : Action (Pi1 Y b) B)
  (ha : ∀ g x, (a.act g).map x = move g x)
  (i : RelLift f b A n ≃ Index B n)
  (hi : ∀ k, characteristic (Space f b) n (i k).val = k.2.val)
  (d : Module.Basis (Index B n) ℤ (group B ℤ ℤ n))
  (hd : ∀ g k, leftC a g n (d k) = d (a.perm n g k))
include ha hi hd
lemma degree_coordinates (hp : Covering (endpoint (⊥ : Subgroup (Pi1 Y b))))
    (l : ∀ c : RelCell A n, Lift f b c.val) :
    ∃ r : group B ℤ ℤ n ≃+ (RelCell A n →₀ groupRing b),
      (∀ c, r (d (i ⟨c,l c⟩)) = Finsupp.single c 1) ∧
      ∀ g x, r (leftC a g n x) = single g (1 : ℤ) • r x := by
  classical
  obtain ⟨e,r,ec,eg,hr,_⟩ := (coordinates f b hp A n).2 l
  let t := d.repr.toAddEquiv.trans ((Finsupp.domCongr i.symm).trans r)
  have point (c g z) : characteristic (Space f b) n (i (e (c,g))).val z =
      move g ((l c).val z) := by
    rw [hi]
    refine Subtype.ext (Prod.ext ?_ (eg c g z))
    exact ((e (c,g)).2.property z).trans (by rw [ec]; exact ((l c).property z).symm)
  have unit (c) : i (e (c,1)) = i ⟨c,l c⟩ := by
    apply perm_ext
    intro z
    rw [point,move_one,hi]
  have trans (c g h) : a.perm n g (i (e (c,h))) = i (e (c,g*h)) := by
    apply perm_ext
    intro z
    rw [← a.transport,ha,point,point,move_mul]
  have val (c g) : t (d (i (e (c,g)))) = Finsupp.single c (single g 1) := by
    ext j h
    change (r (Finsupp.equivMapDomain i.symm (d.repr (d (i (e (c,g)))))) j).coeff h = _
    rw [hr,Finsupp.equivMapDomain_apply,Equiv.symm_symm,d.repr_self]
    by_cases hj : c = j
    · subst j
      simp [Finsupp.single_apply]
    · simp [hj]
  refine ⟨t,fun c => ?_,fun g x => ?_⟩
  · rw [← unit,val]; rfl
  have base (k : Index B n) : t (leftC a g n (d k)) = single g (1 : ℤ) • t (d k) := by
    obtain ⟨⟨c,h⟩,rfl⟩ := (e.trans i).surjective k
    change t (leftC a g n (d (i (e (c,h))))) = single g (1 : ℤ) • t (d (i (e (c,h))))
    rw [hd,trans,val,val,Finsupp.smul_single,smul_eq_mul,single_mul_single,one_mul]
  exact from_basis d t (leftC a g n).hom (single g (1 : ℤ)) base x
end

open P202Specs.RelativeSingularChains P202Specs.CellularChains CategoryTheory
set_option backward.isDefEq.respectTransparency false in
lemma basisWithOrientation {Z : Type u} [TopologicalSpace Z] [CWStructure Z]
    {B : Subcomplex Z} (a : Action G B) (n : ℕ)
    (t : KTheoryFoundations.EquivariantPrismChainsSpec.DiskOrientation.{u} n) :
    ∃ d : Module.Basis (Index B n) ℤ (group B ℤ ℤ n),
      (∀ k, d k = (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (diskMap B n k) (t 1)) ∧ ∀ g k, leftC a g n (d k) = d (a.perm n g k) := by
  obtain ⟨e,he⟩ := diskSum ℤ ℤ B n n
  let d : Module.Basis (Index B n) ℤ (group B ℤ ℤ n) :=
    Module.Basis.ofRepr ((Finsupp.mapRange.linearEquiv t).trans e).symm
  let F := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  have gen (k) : d k = F.map (diskMap B n k) (t 1) := by
    dsimp [d,Module.Basis.coe_ofRepr]
    rw [Finsupp.mapRange.linearEquiv_apply,Finsupp.mapRange_single,he]
  refine ⟨d,gen,fun g k => ?_⟩
  rw [gen,gen]
  change (F.map (diskMap B n k) ≫ F.map _) (t 1) = _
  rw [← F.map_comp]
  have eq : diskMap B n k ≫ onLayer B B (a.act g) (a.stable g) n =
      diskMap B n (a.perm n g k) := by
    apply PairMap.ext
    ext z
    exact Subtype.ext (a.transport n g k z.down)
  rw [eq]

lemma orientedBasis {Z : Type u} [TopologicalSpace Z] [CWStructure Z]
    {B : Subcomplex Z} (a : Action G B) (n : ℕ) :
    ∃ d : Module.Basis (Index B n) ℤ (group B ℤ ℤ n),
      oriented B n d ∧ ∀ g k, leftC a g n (d k) = d (a.perm n g k) := by
  obtain ⟨t⟩ := (columns ℤ ℤ B n).2.1
  obtain ⟨d,h,k⟩ := basisWithOrientation a n t
  exact ⟨d,⟨t,h⟩,k⟩

lemma signed_apply {I M : Type*} [AddCommGroup M] [m : Module ℤ M]
    (d : Module.Basis I ℤ M) (w : I → ℤˣ) (k : I) :
    d.unitsSMul w k = (w k : ℤ) • d k := by
  have eqm : m = AddCommGroup.toIntModule M := Subsingleton.elim _ _
  subst m
  rw [Module.Basis.unitsSMul_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma signed_coordinates [CWStructure (Space f b)] {A : Subcomplex X}
    {B : Subcomplex (Space f b)} (a : Action (Pi1 Y b) B)
    (ha : ∀ g x, (a.act g).map x = move g x)
    (i : RelLift f b A n ≃ Index B n)
    (hi : ∀ k, characteristic (Space f b) n (i k).val = k.2.val)
    (d : Module.Basis (Index B n) ℤ (group B ℤ ℤ n))
    (hd : ∀ g k, leftC a g n (d k) = d (a.perm n g k))
    (hp : Covering (endpoint (⊥ : Subgroup (Pi1 Y b))))
    (l : ∀ c : RelCell A n, Lift f b c.val) (ε : RelCell A n → ℤˣ) :
    ∃ r : group B ℤ ℤ n ≃+ (RelCell A n →₀ groupRing b),
      (∀ c, r ((ε c : ℤ) • d (i ⟨c,l c⟩)) = Finsupp.single c 1) ∧
      ∀ g x, r (leftC a g n x) = single g (1 : ℤ) • r x := by
  let w (k : Index B n) := ε (i.symm k).1
  have proj (k : Index B n) (z : Disk n) :
      projection f b (characteristic (Space f b) n k.val z) =
        characteristic X n (i.symm k).1.val z := by
    obtain ⟨m,rfl⟩ := i.surjective k
    rw [hi,Equiv.symm_apply_apply]
    exact m.2.property z
  have stable (g k) : w (a.perm n g k) = w k := by
    apply congrArg ε
    apply Subtype.ext
    apply cell_inj
    intro z
    rw [← proj,← proj,← a.transport,ha]
    rfl
  have h (g k) : leftC a g n (d.unitsSMul w k) = d.unitsSMul w (a.perm n g k) := by
    rw [signed_apply,signed_apply,stable]
    change (leftC a g n).hom ((w k : ℤ) • d k) = (w k : ℤ) • _
    exact (map_zsmul (leftC a g n).hom (w k : ℤ) (d k)).trans (congrArg ((w k : ℤ) • ·) (hd g k))
  obtain ⟨r,hr,he⟩ := degree_coordinates a ha i hi (d.unitsSMul w) h hp l
  refine ⟨r,fun c => ?_,he⟩
  have eq := hr c
  rw [signed_apply] at eq
  unfold w at eq
  rw [Equiv.symm_apply_apply] at eq
  exact eq

lemma coordinateBoundary [CWStructure (Space f b)] (A : Subcomplex X)
    {B : Subcomplex (Space f b)} (a : Action (Pi1 Y b) B)
    (r : ∀ n, group B ℤ ℤ n ≃+ (RelCell A n →₀ groupRing b))
    (he : ∀ n g x, r n (leftC a g n x) = single g (1 : ℤ) • r n x) :
    ∃ δ : ∀ n, (RelCell A (n+1) →₀ groupRing b) →ₗ[groupRing b] (RelCell A n →₀ groupRing b),
      (∀ n x, δ n (r (n+1) x) = r n (boundary B ℤ ℤ n x)) ∧
      ∀ n x, δ n (δ (n+1) x) = 0 := by
  let F (n : ℕ) : (RelCell A (n+1) →₀ groupRing b) →+ (RelCell A n →₀ groupRing b) :=
    (r n).toAddMonoidHom.comp ((boundary B ℤ ℤ n).hom.toAddMonoidHom.comp
      (r (n+1)).symm.toAddMonoidHom)
  have hF (n) (x) : F n (r (n+1) x) = r n (boundary B ℤ ℤ n x) := by
    change r n (boundary B ℤ ℤ n ((r (n+1)).symm _)) = _
    rw [AddEquiv.symm_apply_apply]
  have lin (n) (g : Pi1 Y b) (x) :
      F n (single g (1 : ℤ) • x) = single g (1 : ℤ) • F n x := by
    obtain ⟨y,rfl⟩ := (r (n+1)).surjective x
    erw [← he (n+1) g y,hF,hF,← he n g]
    have eq := ((cellularAction a).act g).comm (n+1) n
    simp only [CCell, JointTopology.CellChains.complex,ChainComplex.of_d] at eq
    exact congrArg (r n) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) y)
  choose δ hδ using fun n => DeckSum.linearize (F n) (lin n)
  refine ⟨δ,fun n x => (hδ n _).trans (hF n x),?_⟩
  intro n x
  obtain ⟨y,rfl⟩ := (r (n+2)).surjective x
  rw [hδ,hδ,hF,hF]
  have hz : boundary B ℤ ℤ n (boundary B ℤ ℤ (n+1) y) = 0 :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (square B ℤ ℤ n)) y
  rw [hz,map_zero]

theorem based : DeckSpec.based.{u,v} := by
  intro X _ _ Y _ f b hp A
  obtain ⟨C,B,a,hB,ha,hc,h⟩ := comparison f b hp A
  choose i _ hi _ using h
  choose d ho hd using orientedBasis a
  refine ⟨C,B,a,i,d,hB,ha,hc,hi,ho,?_⟩
  intro l ε
  choose r hr he using fun n => signed_coordinates a ha (i n) (hi n) (d n) (hd n) hp (l n) (ε n)
  obtain ⟨δ,hδ,hz⟩ := coordinateBoundary A a r he
  exact ⟨r,δ,hr,he,hδ,hz⟩

theorem homotopyShear : DeckSpec.homotopyShear.{u,v} := by
  intro R _ U V U' V' _ _ _ _ _ _ _ _ d e f h k p
  simp [coneD,shear]
  <;> abel

theorem cylinders : DeckSpec.cylinders.{u,v} := by
  intro R _ U V W U' V' W' T _ _ _ _ _ _ _ _ _ _ _ _ _ _ d e b a f f' g g' hf hg
  refine ⟨fun p => ?_,fun p => rfl,fun p => ?_⟩
  · simp [doubleD,coneD]
  · simp [splitCoords,doubleD,coneD,hf,hg]
    <;> try constructor
    <;> abel <;> simp

theorem extension : DeckSpec.extension.{u,v} := by
  intro G H _ _ φ ρ
  refine ⟨fun g z => MonoidAlgebra.mapDomain_single (f := ⇑φ),?_⟩
  intro I J K _ M N x
  constructor
  · ext i k : 1
    simp [Matrix.mul_apply,map_sum]
  · funext k
    simp [Matrix.vecMul,dotProduct,map_sum]

open KTheoryFoundations

def deckAction (f : C(X,Y)) (b : Y) : Pi1 Y b →* deck (projMap f b) where
  toFun g := ⟨{
    toFun := move g
    invFun := move g⁻¹
    left_inv := fun x => by rw [← move_mul,inv_mul_cancel,move_one]
    right_inv := fun x => by rw [← move_mul,mul_inv_cancel,move_one]
    continuous_toFun := (moving f b g).continuous
    continuous_invFun := (moving f b g⁻¹).continuous },rfl⟩
  map_one' := Subtype.ext (Homeomorph.ext move_one)
  map_mul' g h := Subtype.ext (Homeomorph.ext (move_mul g h))

theorem charts : DeckSpec.charts.{u,v} := by
  intro X _ _ Y _ f b hp
  have reg : CoverHomologySpec.IsRegular (Y := TopCat.of X) (E := TopCat.of (Space f b))
      (projMap f b) (deckAction f b) := by
    refine ⟨Covering.pullCovering f hp,?_⟩
    intro y x z
    have hx : x.val.val.1 = z.val.val.1 := x.property.trans z.property.symm
    obtain ⟨g,hg,hu⟩ := HCover.simplyTransitive x.val.val.2 z.val.val.2
      (x.val.property.symm.trans ((congrArg f hx).trans z.val.property))
    refine ⟨g,Subtype.ext (Subtype.ext (Prod.ext hx hg)),fun h hh => hu h ?_⟩
    exact congrArg (fun w : Fiber (projMap f b) y => w.val.val.2) hh
  refine ⟨deckAction f b,fun _ _ => rfl,reg,?_⟩
  intro A l ω
  have h (n) (c : RelCell A n) :
      (projMap f b).comp (l n c).val = characteristic X n c.val :=
    ContinuousMap.ext (l n c).property
  choose d hd using fun n => (CoverHomology.cellularLayers _ _ reg A n).1
    (ω n) (fun c => (l n c).val) (h n)
  exact ⟨⟨ω,fun n c => (l n c).val,h,d,hd⟩,rfl,fun _ _ => rfl⟩

open KTheoryFoundations.EquivariantPrismChains in
theorem prisms : DeckSpec.prisms.{u,v} :=
  ⟨cylinderSubcomplexes,prismOrientation,equivariantPrismDifferential,
    equivariantRelativePrismChains⟩

theorem gluing : DeckSpec.gluing.{u,v} := by
  intro R _ D C P _ _ _ _ _ _ f
  refine ⟨?_,?_,?_⟩
  · rintro ⟨y,x⟩
    exact ⟨(y,0,0,x),by simp [glue]⟩
  · rintro ⟨y,b,t,x⟩
    constructor
    · intro h
      change (y + f t,x) = (0,0) at h
      have hy := eq_neg_of_add_eq_zero_left (congrArg Prod.fst h : y + f t = 0)
      have hx : x = 0 := congrArg Prod.snd h
      exact ⟨b,t,by rw [hy,hx]⟩
    · rintro ⟨b',t',h⟩
      rw [h]
      simp [glue]
  · intro D' P' _ _ _ _ e d k g h y b t x
    simp [glue,coneD,h,add_assoc]


open P202.Topology.SubgroupCoverConstruction
omit [CWStructure X] in
lemma trans_map_path {x y z : X} (a : PathClass x y) (c : PathClass y z) (f : C(X,Y)) :
    (a.trans c).map f = (a.map f).trans (c.map f) := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction c using Quotient.inductionOn with
    | _ c => exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans a c f.continuous)

theorem pathLift : DeckSpec.pathLift.{u,v} := by
  intro X _ _ _ Y _ f x
  obtain ⟨hl,_,hs,_⟩ := Covering.cw X
  let M (q : Total x) : Total (f x) := mkClass ⊥ (q.2.out.map f)
  have hm {w : X} (p : PathClass x w) : M (mkClass ⊥ p) = mkClass ⊥ (p.map f) := by
    have h : (Quotient.mk (classSetoid x ⊥ w) p).out = p :=
      HCover.class_injective (congrArg (Sigma.mk w) (Quotient.out_eq _))
    exact congrArg (fun a : PathClass x w => mkClass ⊥ (a.map f)) h
  have cont : Continuous M := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨v,a,U,hU,_,rfl⟩
    apply isOpen_iff_forall_mem_open.mpr
    intro q hq
    obtain ⟨⟨w,p⟩,rfl⟩ := (HCover.identification x).2 q
    change M (mkClass ⊥ p) ∈ sheet ⊥ a U at hq
    rw [hm] at hq
    obtain ⟨V,hw,hsub,hV⟩ := neighborhoodBasis X hs w (f ⁻¹' U)
      (hU.1.preimage f.continuous) (sheet_endpoint_mem ⊥ a hq)
    refine ⟨sheet ⊥ p V,?_,sheet_isOpen ⊥ p hV hw,center_mem_sheet ⊥ p hw⟩
    intro r hr
    obtain ⟨η,hη,e⟩ := hr
    change M r ∈ sheet ⊥ a U
    rw [← sheet_recenter ⊥ a (p.map f) hq,← e,hm,trans_map_path]
    exact ⟨η.map f.continuous,fun t => hsub (hη t),rfl⟩
  let F : C(IdSpace x, Space f (f x)) :=
    ⟨fun z => ⟨(z.val.1,M z.val.2),congrArg f z.property⟩,
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (cont.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
  refine ⟨F,fun _ => rfl,?_,fun _ p => hm p⟩
  intro g z
  refine Subtype.ext (Prod.ext rfl ?_)
  change M (prepend g z.val.2) = prepend (inducedAt f x g) (M z.val.2)
  generalize z.val.2 = q
  obtain ⟨⟨w,p⟩,rfl⟩ := (HCover.identification x).2 q
  dsimp only
  rw [HCover.prependClass,hm,hm,HCover.prependClass,trans_map_path,
    P202.Topology.induced_pathClass]
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]

theorem frames : DeckSpec.frames.{u} := by
  intro X Z _ _ _ f b hp
  obtain ⟨C,e,he,hB⟩ := (Covering.liftedCells _ (Covering.pullCovering f hp)).2
  refine ⟨C,fun A ω l => ?_⟩
  obtain ⟨B,hb⟩ := hB A
  obtain ⟨a,ha⟩ := action_exists (f := f) (b := b) hb e he
  choose i hi using index_lifts (f := f) (b := b) hb e he
  choose d hd hact using fun n => basisWithOrientation a n (ω n)
  choose r hr heq using fun n => degree_coordinates a ha (i n) (hi n) (d n)
    (hact n) hp (l n)
  obtain ⟨δ,hδ,_⟩ := coordinateBoundary A a r heq
  refine ⟨⟨B,hb,e,he,a,ha,(existsComparison a).1.some,i,hi,r,?_,heq,δ,hδ⟩⟩
  intro n c
  rw [← hd]
  exact hr n c


lemma on_group_generators {H : Type u} [Group H] {I : Type*}
    (φ : G →* H) (T : (I →₀ RingOf G) →+ (I →₀ RingOf H))
    (h : ∀ i g, T (Finsupp.single i (single g 1)) =
      Finsupp.single i (single (φ g) 1)) (x : I →₀ RingOf G) (j : I) :
    T x j = mapDomainRingHom ℤ φ (x j) := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,Finsupp.add_apply,hx,hy]
  | single i a =>
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [Finsupp.single_add,map_add,Finsupp.add_apply,ha,hb]
    | single g z =>
      have hz : single g z = z • single g (1 : ℤ) := by rw [smul_single',mul_one]
      have hφ : mapDomainRingHom ℤ φ (single g 1) = single (φ g) 1 :=
        mapDomain_single (f := ⇑φ)
      rw [hz,← Finsupp.smul_single,map_zsmul,h,Finsupp.smul_apply,Finsupp.smul_apply,
        map_zsmul]
      by_cases e : i = j
      · subst i
        simp [hφ]
      · simp [e]

open KTheoryFoundations.EquivariantPrismChainsSpec (DiskOrientation)
section Change
variable {Z : Type u} [TopologicalSpace Z] {p : C(X,Z)} {x : X}
  [CWStructure (IdSpace x)] [CWStructure (Space p (p x))]
  {A : Subcomplex X} {ω : ∀ n, DiskOrientation.{u} n}
  {l : Choices (ContinuousMap.id X) x A} {k : Choices p (p x) A}
  (P : Frame (ContinuousMap.id X) x A ω l) (Q : Frame p (p x) A ω k)

include P Q in
lemma change_cellular (F : C(IdSpace x,Space p (p x)))
    (hf : ∀ z, (F z).val.1 = z.val.1) :
    ∀ n, MapsTo F (skeletonLT (IdSpace x) n) (skeletonLT (Space p (p x)) n) := by
  intro n z hz
  obtain ⟨m,hm,hd⟩ := mem_iUnion₂.mp hz
  obtain ⟨d,w,rfl⟩ := mem_iUnion.mp hd
  obtain ⟨a,rfl⟩ := (P.allCells m).surjective d
  obtain ⟨c,hc⟩ := a.property
  let b : HCellCover.Spec.Lifts (DeckSpec.projection p (p x)) m :=
    ⟨F.comp a.val,c,fun t => (hf _).trans (hc t)⟩
  refine mem_iUnion₂.mpr ⟨m,hm,mem_iUnion.mpr ⟨Q.allCells m b,w,?_⟩⟩
  unfold interiorMap
  rw [Q.charts,P.charts]
  rfl

variable (F : CellularMap (IdSpace x) (Space p (p x)))
  (h : MapsTo F.map P.B.carrier Q.B.carrier)
  (he : ∀ g z, F.map (move g z) = move (inducedAt p x g) (F.map z))
  (hl : ∀ n c, F.map.comp (l n c).val = (k n c).val)

include he hl in
set_option backward.isDefEq.respectTransparency false in
lemma change_coordinates (n : ℕ) (y : group P.B ℤ ℤ n) (c : RelCell A n) :
    Q.coord n (layerPush P.B Q.B F h n y) c =
      mapDomainRingHom ℤ (inducedAt p x) (P.coord n y c) := by
  let L := layerPush P.B Q.B F h n
  let T := (Q.coord n).toAddMonoidHom.comp
    (L.hom.toAddMonoidHom.comp (P.coord n).symm.toAddMonoidHom)
  have gen (i : RelCell A n) (g : Pi1 X x) :
      T (Finsupp.single i (single g 1)) = Finsupp.single i (single (inducedAt p x g) 1) := by
    let H := relativeHomologyFunctor ℤ ℤ (n : ℤ)
    let u := diskMap P.B n (P.idx n ⟨i,l n i⟩)
    let v := diskMap Q.B n (Q.idx n ⟨i,k n i⟩)
    let g' := inducedAt p x g
    have eq : u ≫ onLayer P.B P.B (P.action.act g) (P.action.stable g) n ≫
        onLayer P.B Q.B F h n =
        v ≫ onLayer Q.B Q.B (Q.action.act g') (Q.action.stable g') n := by
      apply PairMap.ext
      ext z
      apply Subtype.ext
      change F.map ((P.action.act g).map (characteristic _ n (P.idx n ⟨i,l n i⟩).val z.down)) =
        (Q.action.act g').map (characteristic _ n (Q.idx n ⟨i,k n i⟩).val z.down)
      rw [P.chart,Q.chart,P.acts,Q.acts,he]
      exact congrArg (move g') (DFunLike.congr_fun (hl n i) z.down)
    have nat : L (leftC P.action g n (H.map u (ω n 1))) =
        leftC Q.action g' n (H.map v (ω n 1)) := by
      have q := congrArg H.map eq
      simp only [Functor.map_comp] at q
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom q) (ω n 1)
    have src : P.coord n (leftC P.action g n (H.map u (ω n 1))) =
        Finsupp.single i (single g 1) := by
      rw [P.equivariant,show P.coord n (H.map u (ω n 1)) = _ from P.gen n i,
        Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [← src]
    change Q.coord n (L ((P.coord n).symm _)) = _
    rw [AddEquiv.symm_apply_apply,nat,Q.equivariant,
      show Q.coord n (H.map v (ω n 1)) = _ from Q.gen n i,
      Finsupp.smul_single,smul_eq_mul,mul_one]
  have result := on_group_generators (inducedAt p x) T gen (P.coord n y) c
  change Q.coord n (L ((P.coord n).symm (P.coord n y))) c = _ at result
  rw [AddEquiv.symm_apply_apply] at result
  exact result
end Change

set_option backward.isDefEq.respectTransparency false in
theorem baseChange : DeckSpec.baseChange.{u} := by
  intro X Z _ _ _ _ f x hp A ω l
  obtain ⟨F,hf,he,_⟩ := pathLift f x
  let k : Choices f (f x) A := fun n c =>
    ⟨F.comp (l n c).val,fun z => (hf _).trans ((l n c).property z)⟩
  obtain ⟨C,hC⟩ := frames (ContinuousMap.id X) x (Covering.orbit x).1
  obtain ⟨D,hD⟩ := frames f (f x) hp
  obtain ⟨P⟩ := hC A ω l
  obtain ⟨Q⟩ := hD A ω k
  let U : CellularMap (IdSpace x) (Space f (f x)) := ⟨F,change_cellular P Q F hf⟩
  have h : MapsTo U.map P.B.carrier Q.B.carrier := by
    rw [P.carrier,Q.carrier]
    intro z hz
    change (F z).val.1 ∈ A.carrier
    rw [hf]
    exact hz
  have hc := change_coordinates P Q U h he (fun _ _ => rfl)
  refine ⟨C,D,k,P,Q,U,h,hf,he,fun _ _ => rfl,hc,?_⟩
  intro n i j
  let y := (P.coord (n+1)).symm (Finsupp.single i 1)
  let L := layerPush P.B Q.B U h
  have hy : P.coord (n+1) y = Finsupp.single i 1 := (P.coord (n+1)).apply_symm_apply _
  have hq : Q.coord (n+1) (L (n+1) y) = Finsupp.single i 1 := by
    classical
    apply Finsupp.ext
    intro c
    rw [show Q.coord _ (L _ _) _ = _ from hc (n+1) y c,hy]
    by_cases e : i = c <;> simp [e]
  have nat : boundary Q.B ℤ ℤ n (L (n+1) y) = L n (boundary P.B ℤ ℤ n y) := by
    have eq := (chainMapOf P.B Q.B ℤ ℤ U h).comm (n+1) n
    simp only [JointTopology.CellChains.complex,ChainComplex.of_d] at eq
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) y
  rw [← hq,← hy,Q.boundary_eq,P.boundary_eq,nat]
  exact hc n _ j

open KTheoryFoundations.RelativeObstructionStages TOP05.Chains
section Triple
variable (A B : Subcomplex X) (h : A.carrier ⊆ B.carrier)
include h in
lemma nested_cells (n : ℕ) : A.cells n ⊆ B.cells n := by
  intro i hi
  let z : OpenDisk n := ⟨0,by simp⟩
  exact (cell_mem B _ z).mpr (h ((cell_mem A _ z).mp hi))

include h in
lemma inside :
    letI := subcomplexCWStructure B
    ∃ D : Subcomplex B, D.carrier = (Subtype.val : B → X) ⁻¹' A.carrier ∧
      ∀ n (c : B.cells n), c ∈ D.cells n ↔ c.val ∈ A.cells n := by
  letI := subcomplexCWStructure B
  let S (n : ℕ) := {c : B.cells n | c.val ∈ A.cells n}
  have eq : (⋃ (n : ℕ) (c : S n), openCell B n c.val) =
      (Subtype.val : B → X) ⁻¹' A.carrier := by
    ext z
    constructor
    · intro hz
      obtain ⟨m,d,w,hw⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨m,⟨d.val.val,d.property⟩,w,congrArg Subtype.val hw⟩
    · intro hz
      obtain ⟨m,d,w,hw⟩ := mem_iUnion₂.mp (show z.val ∈ A.carrier from hz)
      let c : S m := ⟨⟨d.val,nested_cells A B h m d.property⟩,d.property⟩
      exact mem_iUnion₂.mpr ⟨m,c,w,Subtype.ext hw⟩
  refine ⟨⟨S,?_⟩,eq,fun _ _ => Iff.rfl⟩
  intro n c hc
  rw [eq]
  intro z hz
  apply A.contains_closures n (show B.cells n from c).val hc
  have hcl := (show Continuous (Subtype.val : B → X) from continuous_subtype_val).closure_preimage_subset
    (openCell X n (show B.cells n from c).val)
  apply hcl
  apply closure_mono _ hz
  rintro _ ⟨w,rfl⟩
  exact ⟨w,rfl⟩

end Triple

lemma diskBasis (A : Subcomplex X) (n : ℕ) (t : DiskOrientation.{u} n) :
    ∃ b : Module.Basis (Index A n) ℤ (group A ℤ ℤ n), ∀ k, b k = diskClass A n k t := by
  let a : Action Unit A :=
    ⟨fun _ => CellularMap.id X,fun _ => rfl,fun _ _ _ => rfl,fun _ _ h => h,
      fun _ _ => Equiv.refl _,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩
  obtain ⟨d,hd,_⟩ := basisWithOrientation a n t
  exact ⟨d,hd⟩

set_option backward.isDefEq.respectTransparency false in
lemma push_disk {Z : Type u} [TopologicalSpace Z] [CWStructure Z]
    (A : Subcomplex X) (B : Subcomplex Z) (F : CellularMap X Z)
    (h : MapsTo F.map A.carrier B.carrier) (i : Index A n) (j : Index B n)
    (eq : ∀ z, F.map (characteristic X n i.val z) = characteristic Z n j.val z)
    (t : DiskOrientation.{u} n) :
    layerPush A B F h n (diskClass A n i t) = diskClass B n j t := by
  let H := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  have e : diskMap A n i ≫ onLayer A B F h n = diskMap B n j := by
    apply PairMap.ext
    ext z
    exact Subtype.ext (eq z.down)
  change (H.map _ ≫ H.map _) (t 1) = H.map _ (t 1)
  rw [← H.map_comp,e]

def splitData {R U V W : Type*} [CommRing R]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module R U] [Module R V] [Module R W] (E : (U × W) ≃ₗ[R] V) :
    ((U × W) ≃+ V) × (W →ₗ[R] V) :=
  (E.toAddEquiv,E.toLinearMap.comp (LinearMap.inr R _ _))

lemma split_basis {R I J K U V W : Type*} [CommRing R]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module R U] [Module R V] [Module R W]
    (d : Module.Basis I R U) (a : Module.Basis J R V) (b : Module.Basis K R W)
    (e : I ⊕ K ≃ J) (i : U →ₗ[R] V) (q : V →ₗ[R] W)
    (hi : ∀ j, i (d j) = a (e (.inl j)))
    (hz : ∀ j, q (a (e (.inl j))) = 0)
    (hq : ∀ j, q (a (e (.inr j))) = b j) :
    ∃ E : (U × W) ≃ₗ[R] V, (∀ x, E (x,0) = i x) ∧ (∀ z, q (E z) = z.2) ∧
      (∀ k, E (0,b k) = a (e (.inr k))) ∧ (∀ k, E (d k,0) = a (e (.inl k))) := by
  let E := (d.prod b).equiv a e
  have L (k) : E (d k,0) = a (e (.inl k)) := by
    have hx : d.prod b (.inl k) = (d k,0) := by simp
    rw [← hx]
    exact Module.Basis.equiv_apply _ _ _ _
  have T (k) : E (0,b k) = a (e (.inr k)) := by
    have hx : d.prod b (.inr k) = (0,b k) := by simp
    rw [← hx]
    exact Module.Basis.equiv_apply _ _ _ _
  have h₁ : E.toLinearMap.comp (LinearMap.inl R U W) = i :=
    d.ext fun k => (L k).trans (hi k).symm
  have h₂ : q.comp E.toLinearMap = LinearMap.snd R U W := by
    apply (d.prod b).ext
    rintro (j|j)
    · rw [show d.prod b (.inl j) = (d j,0) by simp]
      exact (congrArg q (L j)).trans (hz j)
    · rw [show d.prod b (.inr j) = (0,b j) by simp]
      exact (congrArg q (T j)).trans (hq j)
  exact ⟨E,DFunLike.congr_fun h₁,DFunLike.congr_fun h₂,T,L⟩
set_option backward.isDefEq.respectTransparency false in
lemma section_equivariant {A B : Subcomplex X} (h : A.carrier ⊆ B.carrier)
    (n : ℕ) (t : DiskOrientation.{u} n)
    (s : group B ℤ ℤ n →ₗ[ℤ] group A ℤ ℤ n)
    (hs : ∀ k : Index B n, ∃ j : Index A n, j.val = k.val ∧
      s (diskClass B n k t) = diskClass A n j t)
    (a : Action G A) (b : Action G B)
    (same : ∀ g x, (a.act g).map x = (b.act g).map x) :
    (∀ g y, leftC a g n (s y) = s (leftC b g n y)) ∧
    ∀ g y, layerPush A B (CellularMap.id X) h n (leftC a g n y) =
      leftC b g n (layerPush A B (CellularMap.id X) h n y) := by
  constructor
  · intro g
    have eq : (leftC a g n).hom.comp s = s.comp (leftC b g n).hom := by
      obtain ⟨d,hd⟩ := diskBasis B n t
      apply d.ext
      intro k
      obtain ⟨j,hj,h₁⟩ := hs k
      obtain ⟨l,hl,h₂⟩ := hs (b.perm n g k)
      change leftC a g n (s (d k)) = s (leftC b g n (d k))
      have hk := push_disk B B (b.act g) (b.stable g) k _ (b.transport n g k) t
      change leftC b g n (diskClass B n k t) = _ at hk
      rw [hd,h₁,hk,h₂]
      apply push_disk
      intro z
      rw [hj,hl,same,b.transport]
    exact DFunLike.congr_fun eq
  · intro g
    let H := relativeHomologyFunctor ℤ ℤ (n : ℤ)
    let p := onLayer A B (CellularMap.id X) h n
    have eq : onLayer A A (a.act g) (a.stable g) n ≫ p =
        p ≫ onLayer B B (b.act g) (b.stable g) n := by
      apply PairMap.ext
      ext x
      exact Subtype.ext (same g x.val)
    have q := congrArg H.map eq
    simp only [Functor.map_comp] at q
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom q)

set_option backward.isDefEq.respectTransparency false in
theorem triples : DeckSpec.triples.{u,v} := by
  classical
  intro X _ _ A B h
  letI := subcomplexCWStructure B
  obtain ⟨D,hd,hdc⟩ := inside A B h
  have hi : MapsTo (cellInclusion B).map D.carrier A.carrier := by
    rw [hd]
    exact fun _ hx => hx
  let i := chainMapOf D A ℤ ℤ (cellInclusion B) hi
  let q := chainMapOf A B ℤ ℤ (CellularMap.id X) h
  refine ⟨D,hd,i,q,fun _ => rfl,fun _ => rfl,?_⟩
  intro n t
  let L (k : Index D n) : Index A n :=
    ⟨(show B.cells n from k.val).val,mt (hdc n k.val).mpr k.property⟩
  let R (k : Index B n) : Index A n :=
    ⟨k.val,fun h' => k.property (nested_cells A B h n h')⟩
  let e : Index D n ⊕ Index B n ≃ Index A n := {
    toFun := Sum.elim L R
    invFun := fun j => if h' : j.val ∈ B.cells n then
      Sum.inl ⟨(⟨j.val,h'⟩ : B.cells n),mt (hdc n ⟨j.val,h'⟩).mp j.property⟩
      else Sum.inr ⟨j.val,h'⟩
    left_inv := by
      rintro (k|k)
      · dsimp only [Sum.elim_inl]
        rw [dite_eq_left (show (L k).val ∈ B.cells n from (show B.cells n from k.val).property)]
        exact congrArg Sum.inl (Subtype.ext (Subtype.ext rfl))
      · dsimp only [Sum.elim_inr]
        rw [dite_eq_right (show (R k).val ∉ B.cells n from k.property)]
    right_inv := by
      intro j
      dsimp only
      split <;> rfl }
  obtain ⟨u,hu⟩ := diskBasis D n t
  obtain ⟨v,hv⟩ := diskBasis A n t
  obtain ⟨w,hw⟩ := diskBasis B n t
  have incl (k) : (i.f n).hom (u k) = v (e (.inl k)) := by
    rw [hu,hv]
    exact push_disk D A (cellInclusion B) hi k (L k) (fun _ => rfl) t
  have proj (k) : (q.f n).hom (v (e (.inr k))) = w k := by
    rw [hv,hw]
    exact push_disk A B (CellularMap.id X) h (R k) k (fun _ => rfl) t
  have kill (k) : (q.f n).hom (v (e (.inl k))) = 0 := by
    rw [hv]
    let H := relativeHomologyFunctor ℤ ℤ (n : ℤ)
    let p := diskMap A n (L k) ≫ onLayer A B (CellularMap.id X) h n
    have hp : ∀ x, p.map x ∈ (layer B n).subspace := by
      intro z
      exact Or.inl (P202.Topology.CellularApproximation.selected_disk_mem B (L k).val
        (show B.cells n from k.val).property z.down)
    change (H.map (diskMap A n (L k)) ≫ H.map (onLayer A B (CellularMap.id X) h n)) (t 1) = _
    rw [← H.map_comp]
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (killed ℤ ℤ p hp (n : ℤ))) (t 1)
  obtain ⟨E,hE,hq,hR,hL⟩ := split_basis u v w e (i.f n).hom (q.f n).hom incl kill proj
  have right (k : Index B n) : ∃ j : Index A n, j.val = k.val ∧
      E (0,diskClass B n k t) = diskClass A n j t := by
    exact ⟨R k,rfl,by rw [← hw, hR, hv]; rfl⟩
  let pair := splitData E
  refine ⟨pair.1,hE,hq,right,?_,?_⟩
  · intro k
    exact ⟨L k,rfl,by rw [← hu]; exact (hL k).trans (hv _)⟩
  · intro G _ a b same
    exact section_equivariant h n t pair.2 right a b same


section Prism
open P202Specs.SingularChains P202Specs.PrismHomotopy P202.PrismHomotopy
open CategoryTheory.Limits HomologicalComplex
open scoped Simplicial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open MonoidalCategory Functor.LaxMonoidal Opposite in
lemma chainPrism_comm {S T : TopCat.{u}} {f g : S ⟶ T}
    (K : TopCat.Homotopy f g) (r : S ⟶ S) (s : T ⟶ T)
    (h : ∀ t x, K (t,r x) = s (K (t,x))) (i j : ℕ) :
    (chainMap ℤ ℤ r).f i ≫ (chainPrism ℤ ℤ K).hom i j =
      (chainPrism ℤ ℤ K).hom i j ≫ (chainMap ℤ ℤ s).f j := by
  by_cases hij : i+1 = j
  · subst j
    have hh : (r ▷ TopCat.I) ≫ K.h = K.h ≫ s := by
      ext z
      exact h z.2.down z.1
    have ss : (TopCat.toSSet.map r ▷ _) ≫ K.toSSet.h =
        K.toSSet.h ≫ TopCat.toSSet.map s := by
      dsimp [TopCat.Homotopy.toSSet]
      rw [← whisker_exchange_assoc, μ_natural_left_assoc, ← TopCat.toSSet.map_comp,
        hh, TopCat.toSSet.map_comp]
      simp only [Category.assoc]
    have step (k : Fin (i+1)) :
        (TopCat.toSSet.map r).app (op ⦋i⦌) ≫ K.toSSet.toSimplicialObjectHomotopy.h k =
        K.toSSet.toSimplicialObjectHomotopy.h k ≫ (TopCat.toSSet.map s).app (op ⦋i+1⦌) := by
      ext z
      change ((SSet.yonedaEquiv.symm ((TopCat.toSSet.map r).app _ z) ▷ _ ≫
        K.toSSet.h).app _ _) = (((SSet.yonedaEquiv.symm z ▷ _ ≫ K.toSSet.h) ≫
          TopCat.toSSet.map s).app _ _)
      rw [← SSet.yonedaEquiv_symm_comp,comp_whiskerRight,Category.assoc,ss,Category.assoc]
    simp only [chainPrism,Homotopy.symm_hom,SimplicialObject.Homotopy.toChainHomotopy,
      SimplicialObject.Homotopy.ToChainHomotopy.hom_eq,neg_neg,Preadditive.comp_sum,
      Preadditive.sum_comp,Preadditive.comp_zsmul,Preadditive.zsmul_comp]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    simpa [chainMap,chainFunctor,SimplicialObject.Homotopy.whiskerRight] using
      congrArg ((finsuppFunctor ℤ ℤ).map) (step k)
  · rw [(chainPrism ℤ ℤ K).zero i j (by simpa using hij)]
    simp

universe w
variable {Z : Type u} [TopologicalSpace Z] [CWStructure Z]
    {A : Subcomplex X} {B : Subcomplex Z} {H : Type w} [Group H]
    (a : Action G A) (b : Action H B) (φ : G →* H)
    (f g : CellularMap X Z) (hf : MapsTo f.map A.carrier B.carrier)
    (hg : MapsTo g.map A.carrier B.carrier)
    (K : PairHomotopy (onTotal A B f hf) (onTotal A B g hg))
    (hK : ∀ r t x, K.homotopy (t,(a.act r).map x) = (b.act (φ r)).map (K.homotopy (t,x)))

include hK in
lemma relative_prism :
    ∃ k : Homotopy (push A B g hg) (push A B f hf),
      ∀ r i j, (leftS a r).f i ≫ k.hom i j = k.hom i j ≫ (leftS b (φ r)).f j := by
  let C := chainFunctor.{0,0,u} ℤ ℤ
  let D := chainPrism ℤ ℤ K.homotopy
  let S := chainPrism ℤ ℤ (restrictHomotopy K)
  let T := quotientPrism C (g := onTotal A B g hg) (f := onTotal A B f hf)
    D S (chainPrism_subspace ℤ ℤ K)
  refine ⟨T,fun r i j => ?_⟩
  let R := onTotal A A (a.act r) (a.stable r)
  let U := onTotal B B (b.act (φ r)) (b.stable (φ r))
  have eq : (C.map R.map).f i ≫ D.hom i j = D.hom i j ≫ (C.map U.map).f j :=
    chainPrism_comm K.homotopy R.map U.map (hK r) i j
  have pr : (P202Specs.RelativeSingularChains.projection C (total A)).f i ≫ (leftS a r).f i =
      (C.map R.map).f i ≫ (P202Specs.RelativeSingularChains.projection C (total A)).f i :=
    congrArg (fun k => k.f i) (projection_map C R)
  have pu : (P202Specs.RelativeSingularChains.projection C (total B)).f j ≫ (leftS b (φ r)).f j =
      (C.map U.map).f j ≫ (P202Specs.RelativeSingularChains.projection C (total B)).f j :=
    congrArg (fun k => k.f j) (projection_map C U)
  have pt : (P202Specs.RelativeSingularChains.projection C (total A)).f i ≫ T.hom i j =
      D.hom i j ≫ (P202Specs.RelativeSingularChains.projection C (total B)).f j :=
    projection_quotientPrismComponent C D S (chainPrism_subspace ℤ ℤ K) i j
  apply (cancel_epi ((P202Specs.RelativeSingularChains.projection C (total A)).f i)).mp
  rw [← Category.assoc,pr,Category.assoc,pt,← Category.assoc,eq,
    ← Category.assoc _ (T.hom i j),pt,Category.assoc,Category.assoc,pu]

open Preadditive
lemma cellular_factor (p : Comparison a) (q : Comparison b)
    (eq : ∀ r x, f.map ((a.act r).map x) = (b.act (φ r)).map (f.map x)) :
    ∃ (F : CCell A ⟶ CCell B) (k : Homotopy ((p.e.hom ≫ push A B f hf) ≫ q.e.inv) F),
      (∀ n, F.f n = layerPush A B f hf n) ∧
      ∀ r i j, leftC a r i ≫ k.hom i j = k.hom i j ≫ leftC b (φ r) j := by
  obtain ⟨F,hF,K,hK⟩ := JointTopology.CellComparison.naturality a b p q φ f hf eq
  have h (r i) : leftC a r i ≫ F.f i = F.f i ≫ leftC b (φ r) i := by
    rw [hF]
    unfold leftC layerPush
    rw [← Functor.map_comp,← Functor.map_comp]
    exact congrArg _ (PairMap.ext _ _ (by ext x; exact Subtype.ext (eq r x.val)))
  let k := (K.compRight q.e.inv).trans ((Homotopy.ofEq (Category.assoc F q.e.hom q.e.inv)).trans
    (q.e.homotopyHomInvId.compLeftId F))
  refine ⟨F,k,hF,fun r i j => ?_⟩
  simp only [k,Homotopy.trans_hom,Homotopy.compRight_hom,Homotopy.compLeftId,
    Homotopy.ofEq_hom,Homotopy.compLeft_hom,Pi.zero_apply,zero_add,add_zero,comp_add,add_comp]
  rw [← Category.assoc,hK,Category.assoc,q.backward,← Category.assoc _ (F.f i),
    h,Category.assoc,q.cells,Category.assoc,Category.assoc]

theorem cellularHomotopy : DeckSpec.cellularHomotopy.{u,v,w} := by
  intro X Y _ _ _ _ A B G _ H _ a b φ f g hf hg K hK
  let p := (existsComparison a).1.some
  let q := (existsComparison b).1.some
  have h₀ (r x) : f.map ((a.act r).map x) = (b.act (φ r)).map (f.map x) := by
    exact (K.homotopy.map_zero_left ((a.act r).map x)).symm.trans
      ((hK r 0 x).trans (congrArg (b.act (φ r)).map (K.homotopy.map_zero_left x)))
  have h₁ (r x) : g.map ((a.act r).map x) = (b.act (φ r)).map (g.map x) := by
    exact (K.homotopy.map_one_left ((a.act r).map x)).symm.trans
      ((hK r 1 x).trans (congrArg (b.act (φ r)).map (K.homotopy.map_one_left x)))
  obtain ⟨F,k,hF,hk⟩ := cellular_factor a b φ f hf p q h₀
  obtain ⟨L,l,hL,hl⟩ := cellular_factor a b φ g hg p q h₁
  obtain ⟨P,hP⟩ := relative_prism a b φ f g hf hg K hK
  let T := (P.compLeft p.e.hom).compRight q.e.inv
  refine ⟨F,L,l.symm.trans (T.trans k),hF,hL,fun r i j => ?_⟩
  have he : leftC a r i ≫ T.hom i j = T.hom i j ≫ leftC b (φ r) j := by
    simp only [T,Homotopy.compRight_hom,Homotopy.compLeft_hom,Category.assoc]
    rw [← Category.assoc,p.forward,Category.assoc,← Category.assoc ((leftS a r).f i),
      hP,Category.assoc,q.backward]
  simp only [Homotopy.trans_hom,Homotopy.symm_hom,comp_add,add_comp,comp_neg,neg_comp,
    he,hk,hl]
end Prism
section CylinderBasis
open P202.Topology.MappingCylinder

open CylinderTracks
open private liftAlong from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks

theorem cylinderBasis : DeckSpec.cylinderBasis.{u} := by
  intro X Y Z _ _ _ _ _ f hf p b hp l k ω
  letI := Cells.cwStructure f hf
  let A := bottomSubcomplex f hf
  let q := p.comp (retract f)
  let t : ∀ n, Cell Y n → RelCell A n := fun n c => ⟨CellLabel.top c,by
    rintro ⟨d,h⟩
    cases h⟩
  let r : ∀ n, Cell X n → RelCell A (n+1) := fun n c => ⟨CellLabel.prism c,by
    rintro ⟨d,h⟩
    cases h⟩
  let s : Choices q b A := by
    rintro n ⟨c,h⟩
    change CellLabel X Y n at c
    cases c with
    | bottom d => exact (h ⟨d,rfl⟩).elim
    | top d => exact liftAlong q (CellLabel.top d) (k _ d) (ContinuousMap.id _) (fun _ => rfl)
    | @prism m d =>
      let e := P202.Topology.DiskCylinder.parametrization m
      exact liftAlong q (CellLabel.prism d) (l _ d)
        ⟨fun z => (e z).1,continuous_fst.comp e.continuous⟩ (fun _ => rfl)
  obtain ⟨C,H⟩ := frames q b hp
  refine ⟨t,r,s,C,H A ω s,⟨?_,?_⟩,fun n => ⟨?_,?_⟩,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  · intro a b h
    exact CellLabel.top.inj (congrArg Subtype.val h)
  · rintro ⟨c,h⟩
    change CellLabel X Y 0 at c
    cases c with
    | bottom d => exact (h ⟨d,rfl⟩).elim
    | top d => exact ⟨d,rfl⟩
  · rintro (a|a) (d|d) h <;> have he := congrArg Subtype.val h
    · exact congrArg Sum.inl (CellLabel.top.inj he)
    · cases he
    · cases he
    · exact congrArg Sum.inr (CellLabel.prism.inj he)
  · rintro ⟨c,h⟩
    change CellLabel X Y (n+1) at c
    cases c with
    | bottom d => exact (h ⟨d,rfl⟩).elim
    | top d => exact ⟨.inl d,rfl⟩
    | prism d => exact ⟨.inr d,rfl⟩

set_option backward.isDefEq.respectTransparency false in
theorem cylinderTop : DeckSpec.cylinderTop.{u} := by
  intro X Y Z _ _ _ _ _ f hf p b D hd
  letI := Cells.cwStructure f hf
  let A := bottomSubcomplex f hf
  let q := p.comp (retract f)
  dsimp only
  intro _ _ ω k s P Q t ht hs
  let F : C(DeckSpec.Space p b,DeckSpec.Space q b) :=
    ⟨fun z => ⟨(top f z.val.1,z.val.2),z.property⟩,
      Continuous.subtype_mk (((top f).continuous.comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)) _⟩
  have cell : ∀ n, MapsTo F (skeletonLT (DeckSpec.Space p b) n)
      (skeletonLT (DeckSpec.Space q b) n) := by
    intro n z hz
    obtain ⟨m,hm,hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨d,w,rfl⟩ := mem_iUnion.mp hz
    obtain ⟨a,rfl⟩ := (P.allCells m).surjective d
    obtain ⟨c,hc⟩ := a.property
    let e : HCellCover.Spec.Lifts (DeckSpec.projection q b) m :=
      ⟨F.comp a.val,CellLabel.top c,fun z => congrArg (top f) (hc z)⟩
    refine mem_iUnion₂.mpr ⟨m,hm,mem_iUnion.mpr ⟨Q.allCells m e,w,?_⟩⟩
    unfold interiorMap
    rw [Q.charts,P.charts]
    rfl
  let T : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b) := ⟨F,cell⟩
  have h : MapsTo T.map P.B.carrier Q.B.carrier := by
    rw [P.carrier,hd,preimage_empty]
    exact mapsTo_empty _ _
  refine ⟨T,h,chainMapOf P.B Q.B ℤ ℤ T h,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro n g
    change leftC P.action g n ≫ layerPush P.B Q.B T h n = layerPush P.B Q.B T h n ≫ leftC Q.action g n
    unfold leftC layerPush
    rw [← Functor.map_comp,← Functor.map_comp]
    congr 1
    apply PairMap.ext
    ext z
    apply Subtype.ext
    change T.map ((P.action.act g).map z.val) = (Q.action.act g).map (T.map z.val)
    rw [P.acts,Q.acts]
    rfl
  · intro n c
    let d := t n c.val
    have eq : ∀ z, T.map (characteristic _ n (P.idx n ⟨c,k n c⟩).val z) =
        characteristic _ n (Q.idx n ⟨d,s n d⟩).val z := by
      intro z
      rw [P.chart,Q.chart]
      apply Subtype.ext
      apply Prod.ext
      · change top f (DeckSpec.projection p b ((k n c).val z)) =
          DeckSpec.projection q b ((s n d).val z)
        rw [(k n c).property,(s n d).property,show d.val = _ from ht n c.val]
        rfl
      · exact (hs n c z).symm
    have gen : P.coord n (diskClass P.B n (P.idx n ⟨c,k n c⟩) (ω n)) =
        Finsupp.single c 1 := P.gen n c
    change Q.coord n (layerPush P.B Q.B T h n _) = _
    rw [← gen,AddEquiv.symm_apply_apply,push_disk _ _ T h _ _ eq]
    exact Q.gen n d

end CylinderBasis

namespace Sweep
open P202Specs.SingularChains CategoryTheory.Limits HomologicalComplex Preadditive
open P202Specs.RelativeFundamentalClass P202Specs.ChainLES
open EquivariantPrismChainsSpec EquivariantPrismChains
open private endpointSingularChain ordinaryProjection_of_chain ordinaryMap_of_chain cyclesMap_inclusion cyclesMap_class cycleClass_of_cycle ordinaryPrismComponent ordinaryPrismComponent_boundary
  ordinaryPrismComponent_boundary_zero ordinaryPrismComponent_apply
  ordinaryPrismComponent_natural insertEndpoint cylinderTopMap referencePrismIso
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.EquivariantPrismChains
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {P Q : Pair.{u}}
structure SweepMap (P Q : Pair.{u}) where
  F : Cylinder P.space ⟶ Q.space
  side : ∀ t (x : P.sub), F (t,x.val) ∈ Q.subspace
  ends : ∀ b (x : P.space), F (P202.Topology.CellularApproximation.Cylinder.endpoint b,x) ∈ Q.subspace

variable (H : SweepMap P Q)
abbrev op (n : ℕ) := ordinaryPrismComponent H.F H.side n

def face (b : Bool) : P ⟶ Q :=
  ⟨insertEndpoint P.space b ≫ H.F,fun x _ => H.ends b x⟩


abbrev K (P : Pair.{u}) := ordinary ℤ ℤ P

lemma face_zero (b : Bool) :
    relativeMap (ordinaryFunctor ℤ ℤ) (face H b) = 0 :=
  P202.Homology.CellularDegrees.relativeMap_zero_of_range_in_subspace _ (H.ends b) _

lemma anti (n : ℕ) :
    op H (n+1) ≫ (K Q).d ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ) =
      -((K P).d ((n+1 : ℕ) : ℤ) (n : ℤ) ≫ op H n) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h := ordinaryPrismComponent_boundary H.F H.side (face H) (fun _ => rfl) n x
  rw [face_zero,face_zero] at h
  exact h.trans (by rw [sub_self,zero_sub]; rfl)

lemma anti_zero : op H 0 ≫ (K Q).d 1 0 = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have h := ordinaryPrismComponent_boundary_zero H.F H.side (face H) (fun _ => rfl) x
  rw [face_zero,face_zero] at h
  exact h.trans (sub_self _)

lemma sc_exists (n : ℕ) :
    ∃ F : (K P).sc (n : ℤ) ⟶ (K Q).sc ((n+1 : ℕ) : ℤ), F.τ₂ = op H n := by
  cases n with
  | zero =>
    let f : (K P).sc' (1 : ℤ) 0 (-1) ⟶ (K Q).sc' (2 : ℤ) 1 0 :=
      ShortComplex.homMk (-op H 1) (op H 0) 0
        (by rw [neg_comp]; exact (congrArg Neg.neg (anti H 0)).trans (neg_neg _))
        (by rw [comp_zero]; exact anti_zero H)
    refine ⟨((K P).isoSc' 1 0 (-1) (by simp) (by simp)).hom ≫ f ≫
      ((K Q).isoSc' 2 1 0 (by simp) (by simp)).inv,?_⟩
    simp [f] <;> exact Category.id_comp _
  | succ n =>
    let f : (K P).sc' ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ) (n : ℤ) ⟶
        (K Q).sc' ((n+3 : ℕ) : ℤ) ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ) :=
      ShortComplex.homMk (-op H (n+2)) (op H (n+1)) (-op H n)
        (by rw [neg_comp]; exact (congrArg Neg.neg (anti H (n+1))).trans (neg_neg _))
        (by rw [comp_neg]; exact anti H n)
    refine ⟨((K P).isoSc' ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ) (n : ℤ)
      (by simp <;> omega) (by simp <;> omega)).hom ≫ f ≫
      ((K Q).isoSc' ((n+3 : ℕ) : ℤ) ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ)
        (by simp <;> omega) (by simp <;> omega)).inv,?_⟩
    simp [f] <;> exact Category.id_comp _

def push (n : ℕ) : (K P).homology (n : ℤ) ⟶ (K Q).homology ((n+1 : ℕ) : ℤ) :=
  ShortComplex.homologyMap (sc_exists H n).choose

lemma push_cycle (n : ℕ) (z : (K P).cycles (n : ℤ)) :
    ∃ w : (K Q).cycles ((n+1 : ℕ) : ℤ),
      (K Q).iCycles _ w = op H n ((K P).iCycles _ z) ∧
      (K Q).homologyπ _ w = push H n ((K P).homologyπ _ z) := by
  let f := (sc_exists H n).choose
  refine ⟨ShortComplex.cyclesMap f z,?_,(congrArg (fun g => g z)
    (ShortComplex.homologyπ_naturality f)).symm⟩
  rw [← (sc_exists H n).choose_spec]
  exact congrArg (fun g => g z) (ShortComplex.cyclesMap_i f)


open PrismLiftGeneric (prismChain)
abbrev U (D : TopCat.{u}) := (ordinaryFunctor ℤ ℤ).obj D
abbrev m {D E : TopCat.{u}} (f : D ⟶ E) := (ordinaryFunctor ℤ ℤ).map f
abbrev pr (P : Pair.{u}) := projection (ordinaryFunctor ℤ ℤ) P
variable {D E D' E' : TopCat.{u}}

def sweepChain (f : Cylinder D ⟶ E) (n : ℕ) (w : (U D).X (n : ℤ)) :
    (U E).X ((n+1 : ℕ) : ℤ) :=
  (ordinaryNonnegativeIso ℤ ℤ E (n+1)).inv
    ((chainMap ℤ ℤ f).f (n+1) (prismChain ℤ n ((ordinaryNonnegativeIso ℤ ℤ D n).hom w)))

lemma sweep_inv (f : Cylinder D ⟶ E) (n : ℕ) (w : Chains ℤ D n) :
    sweepChain f n ((ordinaryNonnegativeIso ℤ ℤ D n).inv w) =
    (ordinaryNonnegativeIso ℤ ℤ E (n+1)).inv
      ((chainMap ℤ ℤ f).f (n+1) (prismChain ℤ n w)) := by
  unfold sweepChain
  rw [Iso.inv_hom_id_apply]

lemma sweep_pr (n : ℕ) (w : (U P.space).X (n : ℤ)) :
    (pr Q).f ((n+1 : ℕ) : ℤ) (sweepChain H.F n w) =
      op H n ((pr P).f (n : ℤ) w) := by
  obtain ⟨c,rfl⟩ := (ordinaryNonnegativeIso ℤ ℤ P.space n).symm.toLinearEquiv.surjective w
  change (pr Q).f _ (sweepChain _ _ ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv c)) =
    op H n ((pr P).f _ ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv c))
  unfold pr op
  rw [sweep_inv,ordinaryProjection_of_chain,ordinaryProjection_of_chain,ordinaryPrismComponent_apply]

lemma sweep_nat (f : Cylinder D ⟶ E) (g : Cylinder D' ⟶ E')
    (a : D ⟶ D') (b : E ⟶ E') (h : cylinderTopMap a ≫ g = f ≫ b)
    (n : ℕ) (w : (U D).X (n : ℤ)) :
    (m b).f ((n+1 : ℕ) : ℤ) (sweepChain f n w) =
      sweepChain g n ((m a).f (n : ℤ) w) := by
  obtain ⟨c,rfl⟩ := (ordinaryNonnegativeIso ℤ ℤ D n).symm.toLinearEquiv.surjective w
  change (m b).f _ (sweepChain f n ((ordinaryNonnegativeIso ℤ ℤ D n).inv c)) =
    sweepChain g n ((m a).f _ ((ordinaryNonnegativeIso ℤ ℤ D n).inv c))
  unfold m
  rw [sweep_inv,ordinaryMap_of_chain,ordinaryMap_of_chain,sweep_inv,← singularPrism_natural]
  apply congrArg
  exact congrArg (fun r => r.f (n+1) (prismChain ℤ n c))
    (((chainFunctor ℤ ℤ).map_comp _ _).symm.trans
      ((congrArg (chainFunctor ℤ ℤ).map h.symm).trans ((chainFunctor ℤ ℤ).map_comp _ _)))

lemma d_inv (D : TopCat.{u}) (n : ℕ) (c : Chains ℤ D (n+1)) :
    (U D).d ((n+1 : ℕ) : ℤ) (n : ℤ) ((ordinaryNonnegativeIso ℤ ℤ D (n+1)).inv c) =
      (ordinaryNonnegativeIso ℤ ℤ D n).inv (P202Specs.SingularChains.boundary ℤ ℤ D n c) := by
  apply (ordinaryNonnegativeIso ℤ ℤ D n).toLinearEquiv.injective
  change (ordinaryNonnegativeIso ℤ ℤ D n).hom _ = (ordinaryNonnegativeIso ℤ ℤ D n).hom _
  rw [Iso.inv_hom_id_apply]
  exact congrArg (fun r => r c) (P202.SingularChains.ordinary_boundary ℤ ℤ D n)

lemma sweep_boundary (f : Cylinder D ⟶ E) (n : ℕ)
    (w : (U D).X ((n+1 : ℕ) : ℤ)) :
    (U E).d ((n+2 : ℕ) : ℤ) ((n+1 : ℕ) : ℤ) (sweepChain f (n+1) w) =
      (m (insertEndpoint D true ≫ f)).f _ w - (m (insertEndpoint D false ≫ f)).f _ w -
      sweepChain f n ((U D).d ((n+1 : ℕ) : ℤ) (n : ℤ) w) := by
  obtain ⟨c,rfl⟩ := (ordinaryNonnegativeIso ℤ ℤ D (n+1)).symm.toLinearEquiv.surjective w
  have h := (chainMap ℤ ℤ f).comm (n+2) (n+1)
  have hd := congrArg (fun a => a (prismChain ℤ (n+1) c)) h
  change P202Specs.SingularChains.boundary ℤ ℤ E (n+1) ((chainMap ℤ ℤ f).f _ _) =
    (chainMap ℤ ℤ f).f _ (P202Specs.SingularChains.boundary ℤ ℤ (Cylinder D) (n+1) _) at hd
  rw [singularPrism_boundary,map_sub,map_sub] at hd
  have e (b : Bool) : (chainMap ℤ ℤ f).f (n+1) ((chainMap ℤ ℤ (insertEndpoint D b)).f _ c) =
      (chainMap ℤ ℤ (insertEndpoint D b ≫ f)).f _ c :=
    congrArg (fun a => a.f _ c) ((chainFunctor ℤ ℤ).map_comp (insertEndpoint D b) f).symm
  unfold m
  have eq : (ordinaryNonnegativeIso ℤ ℤ D _).symm.toLinearEquiv c =
      (ordinaryNonnegativeIso ℤ ℤ D _).inv c := rfl
  simp only [eq, sweep_inv, d_inv, ordinaryMap_of_chain, hd, endpointSingularChain, e, map_sub]

lemma sweep_boundary_zero (f : Cylinder D ⟶ E) 
    (w : (U D).X ((0 : ℕ) : ℤ)) :
    (U E).d ((0+1 : ℕ) : ℤ) ((0 : ℕ) : ℤ) (sweepChain f 0 w) =
      (m (insertEndpoint D true ≫ f)).f _ w - (m (insertEndpoint D false ≫ f)).f _ w := by
  obtain ⟨c,rfl⟩ := (ordinaryNonnegativeIso ℤ ℤ D 0).symm.toLinearEquiv.surjective w
  have h := (chainMap ℤ ℤ f).comm (0+1) 0
  have hd := congrArg (fun a => a (prismChain ℤ 0 c)) h
  change P202Specs.SingularChains.boundary ℤ ℤ E 0 ((chainMap ℤ ℤ f).f _ _) =
    (chainMap ℤ ℤ f).f _ (P202Specs.SingularChains.boundary ℤ ℤ (Cylinder D) 0 _) at hd
  rw [singularPrism_boundary_zero,map_sub] at hd
  have e (b : Bool) : (chainMap ℤ ℤ f).f 0 ((chainMap ℤ ℤ (insertEndpoint D b)).f _ c) =
      (chainMap ℤ ℤ (insertEndpoint D b ≫ f)).f _ c :=
    congrArg (fun a => a.f _ c) ((chainFunctor ℤ ℤ).map_comp (insertEndpoint D b) f).symm
  unfold m
  have eq : (ordinaryNonnegativeIso ℤ ℤ D _).symm.toLinearEquiv c =
      (ordinaryNonnegativeIso ℤ ℤ D _).inv c := rfl
  simp only [eq, sweep_inv, d_inv, ordinaryMap_of_chain, hd, endpointSingularChain, e, map_sub]


abbrev δ (A : Subcomplex X) (n : ℕ) := JointTopology.CellChains.boundary A ℤ ℤ n
abbrev L (A : Subcomplex X) (n : ℕ) := K (layer A n)
abbrev S (A : Subcomplex X) (n : ℕ) := sequence (ordinaryFunctor ℤ ℤ) (layer A n)
abbrev projLower (A : Subcomplex X) (n : ℕ) :=
  m (lower A (n+1)) ≫ pr (layer A n)

lemma lift_cycle (A : Subcomplex X) (n : ℕ) (z : (L A (n+1)).cycles ((n+1 : ℕ) : ℤ)) :
    ∃ (w : (S A (n+1)).X₂.X ((n+1 : ℕ) : ℤ)) (u : (S A (n+1)).X₁.X (n : ℤ)),
      (S A (n+1)).g.f _ w = (L A (n+1)).iCycles _ z ∧
      (S A (n+1)).f.f _ u = (S A (n+1)).X₂.d _ _ w := by
  have hz : (L A (n+1)).d ((n+1 : ℕ) : ℤ) (n : ℤ) ((L A (n+1)).iCycles _ z) = 0 :=
    congrArg (fun f => f z) ((L A (n+1)).iCycles_d ((n+1 : ℕ) : ℤ) (n : ℤ))
  obtain ⟨w,hw,u,hu,_⟩ := P202.ChainLES.lifts_exist _ 
    (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ (layer A (n+1)))
    ((n+1 : ℕ) : ℤ) (n : ℤ) (by simp) _ hz
  exact ⟨w,u,hw,hu.1⟩

lemma delta_cycle (A : Subcomplex X) (n : ℕ) (z : (L A (n+1)).cycles ((n+1 : ℕ) : ℤ))
    (w : (S A (n+1)).X₂.X ((n+1 : ℕ) : ℤ)) (u : (S A (n+1)).X₁.X (n : ℤ))
    (hw : (S A (n+1)).g.f _ w = (L A (n+1)).iCycles _ z)
    (hu : (S A (n+1)).f.f _ u = (S A (n+1)).X₂.d _ _ w) :
    ∃ y : (L A n).cycles (n : ℤ), (L A n).iCycles _ y = (projLower A n).f _ u ∧
      (L A n).homologyπ _ y = δ A n ((L A (n+1)).homologyπ _ z) := by
  let i : ℤ := (n+1 : ℕ)
  let j : ℤ := n
  have ex := P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ (layer A (n+1))
  have hz : (L A (n+1)).d i j ((L A (n+1)).iCycles i z) = 0 :=
    congrArg (fun f => f z) ((L A (n+1)).iCycles_d i j)
  have hb := (shortExact_of_degreewise_shortExact _ ex).d_eq_zero_of_f_eq_d_apply
    i j w u hu ((ComplexShape.down ℤ).next j)
  let y : (U (layer A (n+1)).sub).cycles j := (S A (n+1)).X₁.cyclesMk u _ rfl hb
  let l := m (lower A (n+1))
  let q := pr (layer A n)
  refine ⟨cyclesMap q j (cyclesMap l j y),?_,?_⟩
  · refine (cyclesMap_inclusion q j _).trans ((congrArg (fun v => q.f j v) (cyclesMap_inclusion l j y)).trans ?_)
    exact congrArg (fun v => q.f j (l.f j v)) (i_cyclesMk (S A (n+1)).X₁ u _ rfl hb)
  · have h := P202.ChainLES.lift_formula _ ex i j (by simp [i,j]) _ hz w hw u hu hb
    have he := cycleClass_of_cycle (L A (n+1)) i j (by simp [i,j]) z hz
    have heq : connecting ex i j (by simp [i,j]) ((L A (n+1)).homologyπ i z) = (S A (n+1)).X₁.homologyπ j y :=
      (congrArg (fun v => connecting ex i j (by simp [i,j]) v) he.symm).trans h
    refine (cyclesMap_class q j _).trans ((congrArg (fun v => homologyMap q j v) (cyclesMap_class l j y)).trans ?_)
    unfold δ JointTopology.CellChains.boundary
    rw [pairConnecting_eq _ _ _ _ ex]
    exact congrArg (fun v => homologyMap q j (homologyMap l j v)) heq.symm


section Filtered
variable {Z : Type u} [TopologicalSpace Z] [CWStructure Z] {A : Subcomplex X}
    {B : Subcomplex Z} (T : Track A B)

def step (n : ℕ) : SweepMap (layer A n) (layer B (n+1)) where
  F := TopCat.ofHom ⟨fun p => ⟨T.path (p.1,p.2.val),T.raises _ _ _ p.2.property⟩,
    (T.path.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  side := fun t x => T.raises n t _ x.property
  ends := by
    intro b x
    change T.path (_,x.val) ∈ stage B (n+1)
    rw [T.endpoint_eq]
    exact preserves A B (T.ends b) (T.stable b) _ x.property

def endSub (b : Bool) (n : ℕ) : (layer A n).space ⟶ (layer B (n+1)).sub :=
  TopCat.ofHom ⟨fun x => ⟨(step T n).F (_,x), (step T n).ends b x⟩,
    ((insertEndpoint _ b ≫ (step T n).F).hom.continuous).subtype_mk _⟩

def sideSub (n : ℕ) : Cylinder (layer A (n+1)).sub ⟶ (layer B (n+2)).sub :=
  TopCat.ofHom ⟨fun p => ⟨(step T (n+1)).F (p.1,p.2.val),(step T (n+1)).side _ _⟩,
    ((step T (n+1)).F.hom.continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

lemma end_eq (b : Bool) (n : ℕ) :
    endSub T b n ≫ lower B (n+1) = (onLayer A B (T.ends b) (T.stable b) n).map := by
  apply ConcreteCategory.hom_ext
  intro x
  exact Subtype.ext (T.endpoint_eq b x.val)


abbrev endMap (b : Bool) (n : ℕ) : group A ℤ ℤ n ⟶ group B ℤ ℤ n :=
  layerPush A B (T.ends b) (T.stable b) n

lemma end_cycle (n : ℕ) (z : (L A n).cycles (n : ℤ))
    (w : (U (layer A n).space).X (n : ℤ)) (hw : (pr (layer A n)).f _ w = (L A n).iCycles _ z)
    (b : Bool) :
    ∃ y : (L B n).cycles (n : ℤ),
      (L B n).iCycles _ y = (projLower B n).f (n : ℤ) ((m (endSub T b n)).f _ w) ∧
      (L B n).homologyπ _ y = endMap T b n ((L A n).homologyπ _ z) := by
  let f := onLayer A B (T.ends b) (T.stable b) n
  let a := relativeMap (ordinaryFunctor ℤ ℤ) f
  refine ⟨cyclesMap a (n : ℤ) z,?_,cyclesMap_class a _ z⟩
  rw [cyclesMap_inclusion,← hw]
  have h : pr (layer A n) ≫ a = m (endSub T b n) ≫ projLower B n := by
    unfold a pr projLower m
    rw [projection_map,← Category.assoc,← Functor.map_comp,end_eq]
  exact congrArg (fun g => g.f (n : ℤ) w) h

lemma side_eq (n : ℕ) (u : (U (layer A (n+1)).sub).X (n : ℤ)) :
    (projLower B (n+1)).f ((n+1 : ℕ) : ℤ) (sweepChain (sideSub T n) n u) =
      op (step T n) n ((projLower A n).f (n : ℤ) u) := by
  have h := sweep_nat (sideSub T n) (step T n).F (lower A (n+1)) (lower B (n+2)) rfl n u
  exact (congrArg (fun v => (pr (layer B (n+1))).f ((n+1 : ℕ) : ℤ) v) h).trans
    (sweep_pr (step T n) n _)

lemma include_end (b : Bool) (n : ℕ) :
    m (endSub T b n) ≫ (S B (n+1)).f =
      m (insertEndpoint _ b ≫ (step T n).F) := ((ordinaryFunctor ℤ ℤ).map_comp
        (endSub T b n) (layer B (n+1)).inclusion).symm

lemma include_side (n : ℕ) (u : (U (layer A (n+1)).sub).X (n : ℤ)) :
    (S B (n+2)).f.f ((n+1 : ℕ) : ℤ) (sweepChain (sideSub T n) n u) =
      sweepChain (step T (n+1)).F n ((S A (n+1)).f.f (n : ℤ) u) :=
  sweep_nat (sideSub T n) (step T (n+1)).F (layer A (n+1)).inclusion
    (layer B (n+2)).inclusion rfl n u


abbrev prism (n : ℕ) : group A ℤ ℤ n ⟶ group B ℤ ℤ (n+1) := push (step T n) n

lemma prism_delta (n : ℕ) (x : group A ℤ ℤ (n+1)) :
    δ B (n+1) (prism T (n+1) x) =
      endMap T true (n+1) x - endMap T false (n+1) x - prism T n (δ A n x) := by
  let i : ℤ := (n+1 : ℕ)
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((L A (n+1)).homologyπ i)).mp inferInstance x
  obtain ⟨w,u,hw,hu⟩ := lift_cycle A n z
  obtain ⟨y,hy,hy'⟩ := delta_cycle A n z w u hw hu
  obtain ⟨z',hz',hz''⟩ := push_cycle (step T (n+1)) (n+1) z
  obtain ⟨y',hy₁,hy₂⟩ := push_cycle (step T n) n y
  let w' := sweepChain (step T (n+1)).F (n+1) w
  let r (b : Bool) := (m (endSub T b (n+1))).f i w
  let u' := r true - r false - sweepChain (sideSub T n) n u
  have hw' : (S B (n+2)).g.f _ w' = (L B (n+2)).iCycles _ z' :=
    (sweep_pr (step T (n+1)) (n+1) w).trans
      ((congrArg (fun v => op (step T (n+1)) (n+1) v) hw).trans hz'.symm)
  have he (b : Bool) : (S B (n+2)).f.f i (r b) =
      (m (insertEndpoint _ b ≫ (step T (n+1)).F)).f i w :=
    congrArg (fun g => g.f i w) (include_end T b (n+1))
  have hu' : (S B (n+2)).f.f i u' = (S B (n+2)).X₂.d _ i w' := by
    dsimp only [u']
    rw [map_sub,map_sub,he,he]
    have hs := (include_side T n u).trans
      (congrArg (fun v => sweepChain (step T (n+1)).F n v) hu)
    exact (congrArg (fun v => _ - v) hs).trans
      (sweep_boundary (step T (n+1)).F n w).symm
  obtain ⟨v,hv,hv'⟩ := delta_cycle B (n+1) z' w' u' hw' hu'
  obtain ⟨a,ha,ha'⟩ := end_cycle T (n+1) z w hw true
  obtain ⟨b,hb,hb'⟩ := end_cycle T (n+1) z w hw false
  have hside := (side_eq T n u).trans ((congrArg (fun v => op (step T n) n v) hy.symm).trans hy₁.symm)
  have eq : v = a - b - y' := by
    apply (ModuleCat.mono_iff_injective ((L B (n+1)).iCycles i)).mp inferInstance
    rw [map_sub,map_sub,ha,hb]
    refine hv.trans ?_
    dsimp only [u']
    rw [map_sub,map_sub]
    exact congrArg (fun v => (projLower B (n+1)).f i (r true) - (projLower B (n+1)).f i (r false) - v) hside
  change (L B (n+1)).homologyπ i y' = prism T n _ at hy₂
  rw [eq,map_sub,map_sub,ha',hb',hy₂,hy'] at hv'
  exact (congrArg (fun s => δ B (n+1) s) hz''.symm).trans hv'.symm

lemma prism_delta_zero (x : group A ℤ ℤ 0) :
    δ B 0 (prism T 0 x) = endMap T true 0 x - endMap T false 0 x := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((L A 0).homologyπ 0)).mp inferInstance x
  obtain ⟨w,hw⟩ := (P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ (layer A 0) 0).moduleCat_surjective_g
    ((L A 0).iCycles 0 z)
  obtain ⟨z',hz',hz''⟩ := push_cycle (step T 0) 0 z
  let w' := sweepChain (step T 0).F 0 w
  let r (b : Bool) := (m (endSub T b 0)).f 0 w
  have hw' : (S B 1).g.f _ w' = (L B 1).iCycles _ z' :=
    (sweep_pr (step T 0) 0 w).trans
      ((congrArg (fun v => op (step T 0) 0 v) hw).trans hz'.symm)
  have he (b : Bool) : (S B 1).f.f 0 (r b) =
      (m (insertEndpoint _ b ≫ (step T 0).F)).f 0 w :=
    congrArg (fun g => g.f 0 w) (include_end T b 0)
  have hu' : (S B 1).f.f 0 (r true - r false) = (S B 1).X₂.d _ 0 w' := by
    rw [map_sub,he,he]
    exact (sweep_boundary_zero (step T 0).F w).symm
  obtain ⟨v,hv,hv'⟩ := delta_cycle B 0 z' w' _ hw' hu'
  obtain ⟨a,ha,ha'⟩ := end_cycle T 0 z w hw true
  obtain ⟨b,hb,hb'⟩ := end_cycle T 0 z w hw false
  have eq : v = a - b := by
    apply (ModuleCat.mono_iff_injective ((L B 0).iCycles ((0 : ℕ) : ℤ))).mp inferInstance
    rw [map_sub,ha,hb]
    exact hv.trans (map_sub _ _ _)
  rw [eq,map_sub,ha',hb'] at hv'
  exact (congrArg (fun s => δ B 0 s) hz''.symm).trans hv'.symm


open P202.Topology.DiskCylinder
def boxHomeo (n : ℕ) :
    (referenceDiskPair.{u} (n+1)).space ≃ₜ (referencePrismPair.{u} n).space :=
  Homeomorph.ulift.trans ((parametrization n).trans ((Homeomorph.prodComm _ _).trans
    ((Homeomorph.refl I).prodCongr Homeomorph.ulift.symm)))

lemma boxBoundary (n : ℕ) (z : (referenceDiskPair.{u} (n+1)).space) :
    boxHomeo n z ∈ (referencePrismPair.{u} n).subspace ↔
      z ∈ (referenceDiskPair.{u} (n+1)).subspace := by
  change ( (parametrization n z.down).2 = 0 ∨ (parametrization n z.down).2 = 1 ∨
    ‖(parametrization n z.down).1.val‖ = 1 ) ↔ ‖z.down.val‖ = 1
  rw [parametrization_boundary]
  tauto

def boxIso (n : ℕ) : referenceDiskPair.{u} (n+1) ≅ referencePrismPair.{u} n where
  hom := ⟨TopCat.ofHom ⟨boxHomeo n,(boxHomeo n).continuous⟩,fun z => (boxBoundary n z).mpr⟩
  inv := ⟨TopCat.ofHom ⟨(boxHomeo n).symm,(boxHomeo n).symm.continuous⟩,by
    intro z hz
    apply (boxBoundary n ((boxHomeo n).symm z)).mp
    rwa [Homeomorph.apply_symm_apply]⟩
  hom_inv_id := PairMap.ext _ _ (ConcreteCategory.hom_ext _ _ (boxHomeo n).symm_apply_apply)
  inv_hom_id := PairMap.ext _ _ (ConcreteCategory.hom_ext _ _ (boxHomeo n).apply_symm_apply)

abbrev orient (n : ℕ) (g : DiskOrientation.{u} (n+1)) :=
  g.trans (((relativeHomologyFunctor ℤ ℤ ((n+1 : ℕ) : ℤ)).mapIso
    (referencePrismIso.{u} n ≪≫ (boxIso n).symm)).toLinearEquiv)

lemma disk_square (n : ℕ) (i : Index A n) (j : Index B (n+1))
    (h : ∀ z, let v := parametrization n z
              T.path (v.2,characteristic X n i.val v.1) = characteristic Z (n+1) j.val z) :
    cylinderTopMap (diskMap A n i).map ≫ (step T n).F =
      ((boxIso n).inv ≫ diskMap B (n+1) j).map := by
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨w,rfl⟩ := (boxHomeo n).surjective z
  change _ = (diskMap B (n+1) j).map ((boxHomeo n).symm (boxHomeo n w))
  rw [Homeomorph.symm_apply_apply]
  exact Subtype.ext (h w.down)


open PrismLift (quotientChain)

lemma disk_push (n : ℕ) (i : Index A n) (j : Index B (n+1))
    (h : ∀ z, let v := parametrization n z
              T.path (v.2,characteristic X n i.val v.1) = characteristic Z (n+1) j.val z)
    (g : DiskOrientation.{u} n) (g' : DiskOrientation.{u} (n+1))
    (hg : IsPositivePrismOrientation n g g') :
    prism T n (diskClass A n i g) = diskClass B (n+1) j (orient n g') := by
  obtain ⟨c,hc,he,hp,hq⟩ := hg
  let a := diskMap A n i
  let b := (boxIso n).inv ≫ diskMap B (n+1) j
  let D := referenceDiskPair.{u} n
  let R := referencePrismPair.{u} n
  let k : ℤ := n
  let l : ℤ := (n+1 : ℕ)
  let F := relativeMap (ordinaryFunctor ℤ ℤ) a
  let G := relativeMap (ordinaryFunctor ℤ ℤ) b
  let y : (K D).cycles k := (K D).cyclesMk (quotientChain ℤ D n c) _ rfl hc
  let z : (K R).cycles l := (K R).cyclesMk (quotientChain ℤ R (n+1) (prismChain ℤ n c))
    k (by simp [k,l]) hp
  have hy : (K D).iCycles k y = quotientChain ℤ D n c := i_cyclesMk (K D) (quotientChain ℤ D n c) _ rfl hc
  have hz : (K R).iCycles l z = quotientChain ℤ R (n+1) (prismChain ℤ n c) :=
    i_cyclesMk (K R) _ k (by simp [k,l]) hp
  have eq : (chainMap ℤ ℤ (step T n).F).f (n+1)
      (prismChain ℤ n ((chainMap ℤ ℤ a.map).f n c)) =
      (chainMap ℤ ℤ b.map).f (n+1) (prismChain ℤ n c) := by
    rw [← singularPrism_natural]
    exact congrArg (fun r => r.f (n+1) (prismChain ℤ n c))
      (((chainFunctor ℤ ℤ).map_comp _ _).symm.trans
        (congrArg (chainFunctor ℤ ℤ).map (disk_square T n i j h)))
  obtain ⟨v,hv,hv'⟩ := push_cycle (step T n) n (cyclesMap F k y)
  have ev : v = cyclesMap G l z := by
    apply (ModuleCat.mono_iff_injective ((L B (n+1)).iCycles l)).mp inferInstance
    refine hv.trans (Eq.trans ?_ (cyclesMap_inclusion G l z).symm)
    rw [cyclesMap_inclusion,hy,hz]
    unfold F G op
    rw [P202.RelativeFundamentalClass.PrismLift.quotientChain_naturality,
      ordinaryPrismComponent_apply,P202.RelativeFundamentalClass.PrismLift.quotientChain_naturality,eq]
  have e₁ : (L A n).homologyπ k (cyclesMap F k y) = diskClass A n i g :=
    (cyclesMap_class F k y).trans (congrArg (fun v => homologyMap F k v) he)
  have e₂ : (L B (n+1)).homologyπ l (cyclesMap G l z) =
      diskClass B (n+1) j (orient n g') := by
    refine (cyclesMap_class G l z).trans ((congrArg (fun v => homologyMap G l v) hq).trans ?_)
    let W := relativeHomologyFunctor ℤ ℤ l
    change W.map ((boxIso n).inv ≫ diskMap B (n+1) j) (W.map (referencePrismMap n) (g' 1)) = _
    rw [Functor.map_comp]
    change W.map (diskMap B (n+1) j) (W.map (boxIso n).inv
      (W.map (referencePrismMap n) (g' 1))) = W.map (diskMap B (n+1) j)
        (W.map (referencePrismMap n ≫ (boxIso n).inv) (g' 1))
    rw [Functor.map_comp]
    rfl
  rw [ev,e₁] at hv'
  exact hv'.symm.trans e₂


lemma naturality {P' Q' : Pair.{u}} (H' : SweepMap P' Q')
    (a : P ⟶ P') (b : Q ⟶ Q') (h : cylinderTopMap a.map ≫ H'.F = H.F ≫ b.map)
    (n : ℕ) :
    (relativeHomologyFunctor ℤ ℤ (n : ℤ)).map a ≫ push H' n =
    push H n ≫ (relativeHomologyFunctor ℤ ℤ ((n+1 : ℕ) : ℤ)).map b := by
  let F := relativeMap (ordinaryFunctor ℤ ℤ) a
  let G := relativeMap (ordinaryFunctor ℤ ℤ) b
  let i : ℤ := n
  let j : ℤ := (n+1 : ℕ)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((K P).homologyπ i)).mp inferInstance x
  obtain ⟨y,hy,hc⟩ := push_cycle H n z
  obtain ⟨w,hw,hd⟩ := push_cycle H' n (cyclesMap F i z)
  have e : w = cyclesMap G j y := by
    apply (ModuleCat.mono_iff_injective ((K Q').iCycles j)).mp inferInstance
    rw [hw,cyclesMap_inclusion,cyclesMap_inclusion,hy]
    exact congrArg (fun r => r ((K P).iCycles i z))
      (ordinaryPrismComponent_natural H.F H'.F H.side H'.side a b h n)
  rw [e,cyclesMap_class,cyclesMap_class,hc] at hd
  exact hd.symm


open scoped unitInterval
open EquivariantPrismChainsSpec
open private diskOrientation_nonempty from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.IntegralSkeletalLayers

def nextOrient (n : ℕ) (a : DiskOrientation.{u} n) :=
  (EquivariantPrismChains.prismOrientation n a).choose

def ω : ∀ n, DiskOrientation.{u} n
  | 0 => Classical.choice (diskOrientation_nonempty 0)
  | n+1 => orient n (nextOrient n (ω n))

variable {Z W : Type u} [TopologicalSpace Z] [TopologicalSpace W]
    [CWStructure Z] [CWStructure W] {A : Subcomplex X} {B : Subcomplex Z} {D : Subcomplex W}

lemma end_zero (T : Track A B) (h : ∀ x, (T.ends false).map x ∈ B.carrier)
    (n : ℕ) (x : group A ℤ ℤ n) : endMap T false n x = 0 := by
  let F := onLayer A B (T.ends false) (T.stable false) n
  have eq := P202.Homology.CellularDegrees.relativeMap_zero_of_range_in_subspace F
    (fun z => Or.inl (h z.val)) (ordinaryFunctor ℤ ℤ)
  change HomologicalComplex.homologyMap (relativeMap (ordinaryFunctor ℤ ℤ) F) (n : ℤ) x = _
  rw [eq,HomologicalComplex.homologyMap_zero]
  rfl

lemma end_comp (T : Track A B) (f : CellularMap X W) (g : CellularMap W Z)
    (hf : MapsTo f.map A.carrier D.carrier) (hg : MapsTo g.map D.carrier B.carrier)
    (eq : ∀ x, (T.ends true).map x = g.map (f.map x)) (n : ℕ) :
    endMap T true n = layerPush A D f hf n ≫ layerPush D B g hg n := by
  unfold endMap layerPush
  rw [← Functor.map_comp]
  exact congrArg _ (PairMap.ext _ _ (by ext x; exact Subtype.ext (eq x.val)))

lemma top_boundary (i : CCell A ⟶ CCell B) (n : ℕ) (y : group A ℤ ℤ (n+1)) :
    δ B n (component i (n+1) y) = component i n (δ A n y) := by
  have h := i.comm (n+1) n
  simp only [CCell,JointTopology.CellChains.complex,ChainComplex.of_d] at h
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) y


lemma cone_form (T : Track A B) (a : CCell A ⟶ CCell D) (i : CCell D ⟶ CCell B)
    (h : ∀ x, (T.ends false).map x ∈ B.carrier)
    (e : ∀ n, endMap T true n = component a n ≫ component i n) :
    (∀ n y x, δ B (n+1) (component i (n+2) y + prism T (n+1) x) =
      component i (n+1) (δ D (n+1) y + component a (n+1) x) - prism T n (δ A n x)) ∧
    ∀ y x, δ B 0 (component i 1 y + prism T 0 x) = component i 0 (δ D 0 y + component a 0 x) := by
  constructor
  · intro n y x
    rw [map_add,top_boundary,prism_delta,end_zero T h,e,sub_zero,map_add,← add_sub_assoc]
    rfl
  · intro y x
    rw [map_add,top_boundary,prism_delta_zero,end_zero T h,e,sub_zero,map_add]
    rfl

lemma equivariant {G : Type v} [Group G] (T : Track A B) (a : Action G A) (b : Action G B)
    (he : ∀ g t x, T.path (t,(a.act g).map x) = (b.act g).map (T.path (t,x))) (n : ℕ) (g : G) :
    leftC a g n ≫ prism T n = prism T n ≫ leftC b g (n+1) := by
  apply naturality (step T n) (step T n) (onLayer A A (a.act g) (a.stable g) n)
    (onLayer B B (b.act g) (b.stable g) (n+1))
  apply ConcreteCategory.hom_ext
  intro z
  exact Subtype.ext (he g z.1 z.2.val)


end Filtered
end Sweep

open P202.Topology.MappingCylinder
open scoped unitInterval
open CylinderTracks
open private liftMap liftTrack rel from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks
set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
theorem liftedCone : DeckSpec.liftedCone.{u} := by
  refine ⟨Sweep.ω,?_⟩
  intro X Y Z _ _ _ _ _ f hf p b C₀ D₀ hc hd
  letI := Cells.cwStructure f hf
  let A := bottomSubcomplex f hf
  let q := p.comp (retract f)
  dsimp only
  intro _ _ _ l k s P R Q t r ht hr hs hl
  obtain ⟨J,hJ,i,hj,hi,hie,hit⟩ := cylinderTop f hf p b D₀ hd Sweep.ω k s R Q t ht hs
  have emp : P.B.carrier = ∅ := by rw [P.carrier,hc,preimage_empty]
  let F := liftMap P R f (fun _ => rfl) (fun _ _ hz => Cells.cellular_skeletonLT f hf hz)
  have h : MapsTo F.map P.B.carrier R.B.carrier := emp ▸ mapsTo_empty _ _
  let a := chainMapOf P.B R.B ℤ ℤ F h
  let T := liftTrack P Q hc ((cylinder f).comp ⟨Prod.swap,continuous_swap⟩)
    (fun _ _ => rfl) (by
      intro e n x hx
      cases e
      · exact Cells.bottom_skeletonLT f hx
      · change cylinder f (x,1) ∈ skeletonLT _ n
        rw [cylinder_one]
        exact Cells.top_skeletonLT f (Cells.cellular_skeletonLT f hf hx))
    (fun _ t _ hx => Cells.cylinder_skeletonLT f hf hx t)
  have hbot : ∀ z, (T.ends false).map z ∈ Q.B.carrier := by
    intro z
    rw [Q.carrier,bottomSubcomplex_carrier]
    exact ⟨z.val.1,rfl⟩
  have htop : ∀ z, (T.ends true).map z = J.map (F.map z) := by
    intro z
    apply Subtype.ext
    rw [hj]
    exact Prod.ext (cylinder_one f z.val.1) rfl
  have e (n : ℕ) : Sweep.endMap T true n = component a n ≫ component i n := by
    unfold DeckSpec.component
    rw [hi]
    exact Sweep.end_comp T F J h hJ htop n
  refine ⟨F,h,a,i,Sweep.prism T,fun _ => rfl,fun _ => rfl,?_,hie,
    Sweep.equivariant T P.action Q.action ?_,hit,?_,Sweep.cone_form T a i hbot e⟩
  · intro n g
    change leftC P.action g n ≫ layerPush P.B R.B F h n = layerPush P.B R.B F h n ≫ leftC R.action g n
    unfold leftC layerPush
    rw [← Functor.map_comp,← Functor.map_comp]
    congr 1
    apply PairMap.ext
    ext z
    apply Subtype.ext
    change F.map ((P.action.act g).map z.val) = (R.action.act g).map (F.map z.val)
    rw [P.acts,R.acts]
    rfl
  · intro g t x
    rw [P.acts,Q.acts]
    rfl
  · intro n c
    let d := r n c.val
    have gen : P.coord n (diskClass P.B n (P.idx n ⟨c,l n c⟩) (Sweep.ω n)) =
        Finsupp.single c 1 := P.gen n c
    rw [← gen,AddEquiv.symm_apply_apply]
    have eq : ∀ z, let v := P202.Topology.DiskCylinder.parametrization n z
                   T.path (v.2,characteristic _ n (P.idx n ⟨c,l n c⟩).val v.1) =
                     characteristic _ (n+1) (Q.idx (n+1) ⟨d,s (n+1) d⟩).val z := by
      intro z v
      rw [P.chart,Q.chart]
      apply Subtype.ext
      apply Prod.ext
      · change cylinder f (DeckSpec.projection (p.comp f) b ((l n c).val v.1),v.2) =
          DeckSpec.projection q b ((s (n+1) d).val z)
        rw [(l n c).property,(s (n+1) d).property,show d.val = _ from hr n c.val]
        rfl
      · exact (hl n c z).symm
    rw [Sweep.disk_push T n _ _ eq _ (Sweep.nextOrient n (Sweep.ω n))
      (EquivariantPrismChains.prismOrientation n (Sweep.ω n)).choose_spec]
    exact Q.gen (n+1) d

theorem cellularPrism : DeckSpec.cellularPrism.{u} := by
  intro ω
  choose g hg using fun n => EquivariantPrismChains.prismOrientation n (ω n)
  refine ⟨fun n => Sweep.orient n (g n),?_⟩
  intro X Y _ _ _ _ A B H
  exact ⟨Sweep.prism H,Sweep.prism_delta H,Sweep.prism_delta_zero H,
    fun n i j h => Sweep.disk_push H n i j h _ _ (hg n)⟩


namespace Assembly
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Sweep
open CylinderSpec (disk)
section Maps
variable {X Y W : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [CWStructure X] [CWStructure Y] {p : C(X,W)} {q : C(Y,W)} {b : W}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
    {A : Subcomplex X} {B : Subcomplex Y}
    {l : Choices p b A} {k : Choices q b B}
    {o : ∀ n, DiskOrientation.{u} n}
    (P : Frame p b A o l) (R : Frame q b B o k)

/-- Transport of an integral map through the two row coordinate systems. -/
def row (n m : ℕ) (F : group P.B ℤ ℤ n ⟶ group R.B ℤ ℤ m) :
    Rows b A n →+ Rows b B m :=
  (R.coord m).toAddMonoidHom.comp
    (F.hom.toAddMonoidHom.comp (P.coord n).symm.toAddMonoidHom)

lemma row_apply (n m : ℕ) (F : group P.B ℤ ℤ n ⟶ group R.B ℤ ℤ m) (x : group P.B ℤ ℤ n) :
    row P R n m F (P.coord n x) = R.coord m (F x) := by
  change R.coord m (F ((P.coord n).symm (P.coord n x))) = _
  rw [AddEquiv.symm_apply_apply]

lemma row_equivariant (n m : ℕ) (F : group P.B ℤ ℤ n ⟶ group R.B ℤ ℤ m)
    (h : ∀ g, leftC P.action g n ≫ F = F ≫ leftC R.action g m) :
    ∀ (g : Pi1 W b) x, row P R n m F (MonoidAlgebra.single g (1 : ℤ) • x) =
      MonoidAlgebra.single g (1 : ℤ) • row P R n m F x := by
  intro g x
  obtain ⟨z,rfl⟩ := (P.coord n).surjective x
  rw [← P.equivariant,row_apply,row_apply,← R.equivariant]
  exact congrArg (R.coord m) (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (h g)) z)

lemma map_equivariant (f : C(X,Y))
    (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b))
    (h : MapsTo F.map P.B.carrier R.B.carrier)
    (hf : ∀ z, (F.map z).val = (f z.val.1,z.val.2)) (n : ℕ) (g : Pi1 W b) :
    leftC P.action g n ≫ layerPush P.B R.B F h n =
      layerPush P.B R.B F h n ≫ leftC R.action g n := by
  unfold leftC layerPush
  rw [← Functor.map_comp,← Functor.map_comp]
  congr 1
  apply PairMap.ext
  ext z
  apply Subtype.ext
  change F.map ((P.action.act g).map z.val) = (R.action.act g).map (F.map z.val)
  rw [P.acts,R.acts]
  apply Subtype.ext
  rw [hf]
  change (_,_) = ((F.map z.val).val.1,prepend g (F.map z.val).val.2)
  rw [hf]
  rfl

lemma map_rows (f : C(X,Y))
    (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b))
    (h : MapsTo F.map P.B.carrier R.B.carrier)
    (hf : ∀ z, (F.map z).val = (f z.val.1,z.val.2)) :
    ∃ a : ∀ n, Rows b A n →ₗ[groupRing b] Rows b B n,
      inducedRows P R f a ∧ ∀ n x, a n (P.coord n x) = R.coord n (layerPush P.B R.B F h n x) := by
  choose a ha using fun n => DeckSum.linearize (row P R n n (layerPush P.B R.B F h n))
    (row_equivariant P R n n _ (map_equivariant P R f F h hf n))
  have eq (n) (x) : a n (P.coord n x) = R.coord n (layerPush P.B R.B F h n x) :=
    (ha n _).trans (row_apply P R n n _ x)
  refine ⟨a,⟨⟨F,h,hf,eq⟩,?_⟩,eq⟩
  intro n x
  obtain ⟨z,rfl⟩ := (P.coord (n+1)).surjective x
  rw [eq,R.boundary_eq,P.boundary_eq,eq]
  exact congrArg (R.coord n) (top_boundary (chainMapOf P.B R.B ℤ ℤ F h) n z)

lemma row_boundary (i : CCell P.B ⟶ CCell R.B) (n : ℕ) (y : Rows b A (n+1)) :
    R.diff n (row P R (n+1) (n+1) (i.f (n+1)) y) =
      row P R n n (i.f n) (P.diff n y) := by
  obtain ⟨z,rfl⟩ := (P.coord (n+1)).surjective y
  rw [row_apply,R.boundary_eq,P.boundary_eq,row_apply]
  exact congrArg (R.coord n) (top_boundary i n z)

lemma map_gen (F : CellularMap (DeckSpec.Space p b) (DeckSpec.Space q b))
    (h : MapsTo F.map P.B.carrier R.B.carrier)
    (j : ∀ n, RelCell A n → RelCell B n)
    (he : ∀ n c w, F.map (disk P n c w) = disk R n (j n c) w)
    (n : ℕ) (c : RelCell A n) :
    row P R n n (layerPush P.B R.B F h n) (Finsupp.single c 1) =
      Finsupp.single (j n c) 1 := by
  have gen : P.coord n (diskClass P.B n (P.idx n ⟨c,l n c⟩) (o n)) =
      Finsupp.single c 1 := P.gen n c
  rw [← gen,row_apply]
  refine (congrArg (R.coord n) (push_disk _ _ F h _ (R.idx n ⟨j n c,k n (j n c)⟩) (he n c) (o n))).trans ?_
  exact R.gen n (j n c)
end Maps


section Boundaries
variable {X Y Z W : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W]
    [CWStructure X] [CWStructure Y] [CWStructure Z]
    {p : C(X,W)} {d : C(Y,W)} {q : C(Z,W)} {b : W}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space d b)]
    [CWStructure (DeckSpec.Space q b)]
    {A : Subcomplex X} {B : Subcomplex Y} {D : Subcomplex Z}
    {l : Choices p b A} {k : Choices d b B} {s : Choices q b D}
    {o : ∀ n, DiskOrientation.{u} n}
    (P : Frame p b A o l) (R : Frame d b B o k) (Q : Frame q b D o s)

lemma first_faces (a : CCell P.B ⟶ CCell R.B) (i : CCell R.B ⟶ CCell Q.B)
    (v : ∀ n, group P.B ℤ ℤ n ⟶ group Q.B ℤ ℤ (n+1))
    (α : ∀ n, Rows b A n →ₗ[groupRing b] Rows b B n)
    (ha : ∀ n x, α n (P.coord n x) = R.coord n (DeckSpec.component a n x))
    (h : ∀ n y x, δ Q.B (n+1) (DeckSpec.component i (n+2) y + v (n+1) x) =
        DeckSpec.component i (n+1) (δ R.B (n+1) y + DeckSpec.component a (n+1) x) -
          v n (δ P.B n x))
    (h₀ : ∀ y x, δ Q.B 0 (DeckSpec.component i 1 y + v 0 x) =
        DeckSpec.component i 0 (δ R.B 0 y + DeckSpec.component a 0 x)) :
    (∀ n x, Q.diff (n+1) (row P Q (n+1) (n+2) (v (n+1)) x) =
        row R Q (n+1) (n+1) (i.f (n+1)) (α (n+1) x) -
        row P Q n (n+1) (v n) (P.diff n x)) ∧
    ∀ x, Q.diff 0 (row P Q 0 1 (v 0) x) = row R Q 0 0 (i.f 0) (α 0 x) := by
  constructor
  · intro n x
    obtain ⟨z,rfl⟩ := (P.coord (n+1)).surjective x
    rw [row_apply,Q.boundary_eq,ha,row_apply,P.boundary_eq,row_apply,← map_sub]
    apply congrArg
    simpa only [map_zero,zero_add] using h n 0 z
  · intro x
    obtain ⟨z,rfl⟩ := (P.coord 0).surjective x
    rw [row_apply,Q.boundary_eq,ha,row_apply]
    apply congrArg
    simpa only [map_zero,zero_add] using h₀ 0 z

lemma second_faces (a : CCell P.B ⟶ CCell R.B) (i : CCell R.B ⟶ CCell Q.B)
    (j : CCell P.B ⟶ CCell Q.B) (T : Track P.B Q.B)
    (α : ∀ n, Rows b A n →ₗ[groupRing b] Rows b B n)
    (ha : ∀ n x, α n (P.coord n x) = R.coord n (DeckSpec.component a n x))
    (hi : ∀ n, endMap T true n = DeckSpec.component a n ≫ DeckSpec.component i n)
    (hj : ∀ n, endMap T false n = DeckSpec.component j n) :
    (∀ n x, Q.diff (n+1) (row P Q (n+1) (n+2) (prism T (n+1)) x) =
        row R Q (n+1) (n+1) (i.f (n+1)) (α (n+1) x) -
        row P Q (n+1) (n+1) (j.f (n+1)) x -
        row P Q n (n+1) (prism T n) (P.diff n x)) ∧
    ∀ x, Q.diff 0 (row P Q 0 1 (prism T 0) x) = row R Q 0 0 (i.f 0) (α 0 x) -
      row P Q 0 0 (j.f 0) x := by
  constructor
  · intro n x
    obtain ⟨z,rfl⟩ := (P.coord (n+1)).surjective x
    rw [row_apply,Q.boundary_eq,ha,row_apply,row_apply,P.boundary_eq,row_apply]
    have h := prism_delta T n z
    rw [hi,hj] at h
    exact (congrArg (Q.coord (n+1)) h).trans (by rw [map_sub,map_sub]; rfl)
  · intro x
    obtain ⟨z,rfl⟩ := (P.coord 0).surjective x
    rw [row_apply,Q.boundary_eq,ha,row_apply,row_apply]
    have h := prism_delta_zero T z
    rw [hi,hj] at h
    exact (congrArg (Q.coord 0) h).trans (by rw [map_sub]; rfl)

end Boundaries


section Based
variable {X Y W : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [CWStructure X] [CWStructure Y] {p : C(X,W)} {q : C(Y,W)} {b : W}
    [CWStructure (DeckSpec.Space p b)] [CWStructure (DeckSpec.Space q b)]
    {A : Subcomplex X} {B : Subcomplex Y}
    {l : Choices p b A} {k : Choices q b B}
    (P : Frame p b A Sweep.ω l) (R : Frame q b B Sweep.ω k)

lemma swept_gen (T : Track P.B R.B) (j : ∀ n, RelCell A n → RelCell B (n+1))
    (h : ∀ n c w, let e := P202.Topology.DiskCylinder.parametrization n w
                  T.path (e.2,disk P n c e.1) = disk R (n+1) (j n c) w)
    (n : ℕ) (c : RelCell A n) :
    row P R n (n+1) (prism T n) (Finsupp.single c 1) =
      Finsupp.single (j n c) 1 := by
  have gen : P.coord n (diskClass P.B n (P.idx n ⟨c,l n c⟩) (Sweep.ω n)) =
      Finsupp.single c 1 := P.gen n c
  rw [← gen,row_apply]
  refine (congrArg (R.coord (n+1)) (disk_push T n (P.idx n ⟨c,l n c⟩)
    (R.idx (n+1) ⟨j n c,k (n+1) (j n c)⟩) (h n c) (Sweep.ω n)
    (nextOrient n (Sweep.ω n)) (EquivariantPrismChains.prismOrientation n (Sweep.ω n)).choose_spec)).trans ?_
  exact R.gen (n+1) (j n c)

def absCell (h : A.carrier = ∅) (n : ℕ) : RelCell A n ≃ Cell X n where
  toFun := Subtype.val
  invFun := rel h
  left_inv _ := rfl
  right_inv _ := rfl

lemma sum_labels {U V U' V' Z : Type*} (e : U ≃ U') (k : V ≃ V') (a : U' → Z) (b : V' → Z)
    (h : Function.Bijective (Sum.elim a b)) :
    Function.Bijective (Sum.elim (a ∘ e) (b ∘ k)) := by
  have eq : Sum.elim (a ∘ e) (b ∘ k) = (Sum.elim a b) ∘ (e.sumCongr k) := by
    funext x
    cases x <;> rfl
  rw [eq]
  exact h.comp (e.sumCongr k).bijective

lemma end_same {V : Type u} [TopologicalSpace V] [CWStructure V] {D : Subcomplex V}
    (T : Track A D) (F : CellularMap X V) (h : MapsTo F.map A.carrier D.carrier)
    (eq : ∀ z, (T.ends false).map z = F.map z) (n : ℕ) :
    endMap T false n = layerPush A D F h n := by
  unfold endMap layerPush
  exact congrArg _ (PairMap.ext _ _ (by ext x; exact Subtype.ext (eq x.val)))
end Based
end Assembly
open Assembly

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
theorem coneCoordinates : DeckSpec.coneCoordinates.{u} := by
  obtain ⟨ω,hω⟩ := liftedCone.{u}
  refine ⟨ω,?_⟩
  intro X Y Z _ _ _ _ _ f hf p b C₀ D₀ hp hc hd
  letI := Cells.cwStructure f hf
  let A := bottomSubcomplex f hf
  let q := p.comp (retract f)
  dsimp only
  intro _ _ l k P R
  obtain ⟨t,r,s,C,⟨Q⟩,h₀,hb,ht,hr,hs,hl⟩ :=
    cylinderBasis f hf p b hp (fun n c => l n (rel hc c)) (fun n c => k n (rel hd c)) ω
  obtain ⟨F,h,a,i,v,hf',ha,_,hi,hv,gi,gv,h₁,h₂⟩ :=
    hω f hf p b C₀ D₀ hc hd l k s P R Q t r ht hr
      (fun n c => hs n c.val) (fun n c => hl n c.val)
  obtain ⟨α,hα,eq⟩ := map_rows P R f F h hf'
  have heq (n) (x) : α n (P.coord n x) = R.coord n (DeckSpec.component a n x) := by
    unfold DeckSpec.component
    rw [ha]
    exact eq n x
  obtain ⟨dh,dh₀⟩ := first_faces P R Q a i v α heq h₁ h₂
  let inc := fun n => row R Q n n (i.f n)
  let V := fun n => row P Q n (n+1) (v n)
  let j := fun n => t n ∘ absCell hd n
  let u := fun n => r n ∘ absCell hc n
  obtain ⟨e₀,he₀⟩ := DeckSum.one (inc 0) (j 0) (row_equivariant R Q 0 0 _ (hi 0))
    (gi 0) (h₀.comp (absCell hd 0).bijective)
  choose e he using fun n => DeckSum.two (inc (n+1)) (j (n+1)) (V n) (u n)
    (row_equivariant R Q (n+1) (n+1) _ (hi (n+1))) (gi (n+1))
    (row_equivariant P Q n (n+1) _ (hv n)) (gv n)
    (sum_labels (absCell hd (n+1)) (absCell hc n) _ _ (hb n))
  refine ⟨C,s,Q,j,u,α,e₀,e,hα,fun n c => ht n c.val,fun n c => hr n c.val,
    fun n c => hs n c.val,fun n c => hl n c.val,?_,?_,?_,?_,?_⟩
  · intro c
    exact (he₀ _).trans (gi 0 c)
  · intro n c
    rw [he,map_zero,add_zero]
    exact gi (n+1) c
  · intro n c
    rw [he,map_zero,zero_add]
    exact gv n c
  · exact DeckSum.coneFirst (inc 1) (V 0) (inc 0) (Q.diff 0).toAddMonoidHom
      (R.diff 0).toAddMonoidHom (α 0).toAddMonoidHom (e 0) e₀
      (he 0) he₀ (row_boundary R Q i 0) dh₀
  · intro n
    exact DeckSum.coneBoundary (inc (n+2)) (V (n+1)) (inc (n+1)) (V n)
      (Q.diff (n+1)).toAddMonoidHom (R.diff (n+1)).toAddMonoidHom
      (α (n+1)).toAddMonoidHom (P.diff n).toAddMonoidHom (e (n+1)) (e n)
      (he (n+1)) (he n) (row_boundary R Q i (n+1)) (dh n)


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7000000 in
theorem successiveCoordinates : DeckSpec.successiveCoordinates.{u} := by
  refine ⟨Sweep.ω,?_⟩
  intro X Y Z W _ _ _ _ _ _ _ f hf g hg p b C₀ D₀ E₀ hp hc hd he
  letI := Cells.cwStructure g hg
  let m := (bottom g).comp f
  obtain ⟨hm,build⟩ := CylinderTracks.successive f hf g hg p b C₀ D₀ E₀ hc hd he
  refine ⟨hm,?_⟩
  letI := Cells.cwStructure m hm
  let A := bottomSubcomplex m hm
  let q := (p.comp (retract g)).comp (retract m)
  let d := p.comp g
  let a := d.comp f
  dsimp only
  intro _ _ _ l k j P R S
  obtain ⟨y,x,z,v,s,h₀,hb,ly,lx,lz,lv,sy,sz,sx,sv,geom⟩ := build l k j
  obtain ⟨C,hC⟩ := frames q b hp
  obtain ⟨Q⟩ := hC A Sweep.ω s
  obtain ⟨F,G,J,K,T,U,hF,hG,hJ,hK,fF,fG,fJ,fK,_,_,ht,hu,_,hbot,htop,hseam,hend,
    dy,dz,dx,dv⟩ := geom Sweep.ω P R S Q
  let f' := chainMapOf P.B R.B ℤ ℤ F hF
  let g' := chainMapOf R.B S.B ℤ ℤ G hG
  let i := chainMapOf R.B Q.B ℤ ℤ J hJ
  let i' := chainMapOf S.B Q.B ℤ ℤ K hK
  obtain ⟨α,hα,hf'⟩ := map_rows P R f F hF fF
  obtain ⟨β,hβ,hg'⟩ := map_rows R S g G hG fG
  have eT (n) : Sweep.endMap T true n = DeckSpec.component f' n ≫ DeckSpec.component i n :=
    Sweep.end_comp T F J hF hJ htop n
  have eU (n) : Sweep.endMap U true n = DeckSpec.component g' n ≫ DeckSpec.component i' n :=
    Sweep.end_comp U G K hG hK hend n
  have eJ (n) : Sweep.endMap U false n = DeckSpec.component i n :=
    end_same U J hJ hseam n
  obtain ⟨h₁,h₂⟩ := Sweep.cone_form T f' i hbot eT
  obtain ⟨dt,dt₀⟩ := first_faces P R Q f' i (Sweep.prism T) α hf' h₁ h₂
  obtain ⟨du,du₀⟩ := second_faces R S Q g' i' i U β hg' eU eJ
  let Y' := fun n => row R Q n n (i.f n)
  let X' := fun n => row P Q n (n+1) (Sweep.prism T n)
  let Z' := fun n => row S Q n n (i'.f n)
  let V' := fun n => row R Q n (n+1) (Sweep.prism U n)
  have ey := fun n => row_equivariant R Q n n (i.f n)
    (map_equivariant R Q ((top m).comp (bottom g)) J hJ fJ n)
  have ez := fun n => row_equivariant S Q n n (i'.f n)
    (map_equivariant S Q ((top m).comp (top g)) K hK fK n)
  have ex := fun n => row_equivariant P Q n (n+1) (Sweep.prism T n)
    (Sweep.equivariant T P.action Q.action ht n)
  have ev := fun n => row_equivariant R Q n (n+1) (Sweep.prism U n)
    (Sweep.equivariant U R.action Q.action hu n)
  have gy := map_gen R Q J hJ y dy
  have gz := map_gen S Q K hK z dz
  have gx := swept_gen P Q T x dx
  have gv := swept_gen R Q U v dv
  obtain ⟨e₀,he₀⟩ := DeckSum.two (Y' 0) (y 0) (Z' 0) (z 0) (ey 0) (gy 0) (ez 0) (gz 0) h₀
  choose e hrow using fun n => DeckSum.four
    (Y' (n+1)) (y (n+1)) (X' n) (x n) (Z' (n+1)) (z (n+1)) (V' n) (v n)
    (ey (n+1)) (gy (n+1)) (ex n) (gx n) (ez (n+1)) (gz (n+1)) (ev n) (gv n) (hb n)
  refine ⟨C,s,Q,y,x,z,v,α,β,e₀,e,hα,hβ,ly,lx,lz,lv,sy,sz,sx,sv,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro c
    rw [he₀,map_zero,add_zero]
    exact gy 0 c
  · intro c
    rw [he₀,map_zero,zero_add]
    exact gz 0 c
  · intro n c
    rw [show (0 : Rows b E₀ (n+1) × Rows b D₀ n) = (0,0) from rfl,hrow]
    simp only [map_zero,add_zero]
    exact gy (n+1) c
  · intro n c
    rw [show (0 : Rows b E₀ (n+1) × Rows b D₀ n) = (0,0) from rfl,hrow]
    simp only [map_zero,zero_add,add_zero]
    exact gx n c
  · intro n c
    rw [show (0 : Rows b D₀ (n+1) × Rows b C₀ n) = (0,0) from rfl,hrow]
    simp only [map_zero,zero_add,add_zero]
    exact gz (n+1) c
  · intro n c
    rw [show (0 : Rows b D₀ (n+1) × Rows b C₀ n) = (0,0) from rfl,hrow]
    simp only [map_zero,zero_add]
    exact gv n c
  · exact DeckSum.doubleFirst (Y' 1) (X' 0) (Z' 1) (V' 0) (Y' 0) (Z' 0)
      (Q.diff 0).toAddMonoidHom (R.diff 0).toAddMonoidHom (α 0).toAddMonoidHom
      (S.diff 0).toAddMonoidHom (β 0).toAddMonoidHom (e 0) e₀ (hrow 0) he₀
      (row_boundary R Q i 0) dt₀ (row_boundary S Q i' 0) du₀
  · intro n
    exact DeckSum.doubleBoundary (Y' (n+2)) (X' (n+1)) (Z' (n+2)) (V' (n+1))
      (Y' (n+1)) (X' n) (Z' (n+1)) (V' n) (Q.diff (n+1)).toAddMonoidHom
      (R.diff (n+1)).toAddMonoidHom (α (n+1)).toAddMonoidHom (P.diff n).toAddMonoidHom
      (S.diff (n+1)).toAddMonoidHom (β (n+1)).toAddMonoidHom (R.diff n).toAddMonoidHom
      (e (n+1)) (e n) (hrow (n+1)) (hrow n)
      (row_boundary R Q i (n+1)) (dt n) (row_boundary S Q i' (n+1)) (du n)


set_option backward.isDefEq.respectTransparency false in
theorem restrictedAction : DeckSpec.restrictedAction.{u,v} := by
  intro X _ _ A B
  letI := subcomplexCWStructure B
  dsimp only
  intro D hd G _ a b same
  have stable (g : G) : MapsTo (a.act g).map B.carrier B.carrier := by
    intro x hx
    rw [same]
    exact b.stable g hx
  let act (g : G) : CellularMap B B :=
    ⟨⟨fun x => ⟨(a.act g).map x.val,stable g x.property⟩,
      ((a.act g).map.continuous.comp continuous_subtype_val).subtype_mk _⟩,by
        intro n x hx
        have hs := (a.act g).skeletal n ((cellInclusion B).skeletal n hx)
        obtain ⟨m,hm,hs⟩ := mem_iUnion₂.mp hs
        obtain ⟨c,w,hw⟩ := mem_iUnion.mp hs
        have hc : c ∈ B.cells m := (cell_mem B c w).mpr (hw.symm ▸ stable g x.property)
        exact mem_iUnion₂.mpr ⟨m,hm,mem_iUnion.mpr
          ⟨(show B.cells m from ⟨c,hc⟩),w,Subtype.ext hw⟩⟩⟩
  have hd' (n) (c : B.cells n) : c ∈ D.cells n ↔ c.val ∈ A.cells n := by
    let w : OpenDisk n := ⟨0,by simp⟩
    rw [cell_mem D c w,cell_mem A c.val w,hd]
    rfl
  let inc (n) (c : Index D n) : Index A n :=
    ⟨(show B.cells n from c.val).val,mt (hd' n c.val).mpr c.property⟩
  have hs (n) (g : G) (c : Index D n) :
      (a.perm n g (inc n c)).val ∈ B.cells n := by
    let w : OpenDisk n := ⟨0,by simp⟩
    rw [cell_mem B _ w]
    unfold interiorMap
    rw [Function.comp_apply,← a.transport]
    exact stable g ((cell_mem B (inc n c).val w).mp (show B.cells n from c.val).property)
  let permute (n) (g : G) (c : Index D n) : Index D n :=
    ⟨(show B.cells n from ⟨_,hs n g c⟩),mt (hd' n _).mp (a.perm n g (inc n c)).property⟩
  have tr (n) (g) (c : Index D n) (z) : (act g).map (characteristic B n c.val z) =
      characteristic B n (permute n g c).val z :=
    Subtype.ext (a.transport n g (inc n c) z)
  have inv (n) (g h : G) (e : g*h = 1) (c : Index D n) : permute n g (permute n h c) = c := by
    apply perm_ext
    intro z
    rw [← tr,← tr]
    apply Subtype.ext
    exact (a.mul g h _).symm.trans (by rw [e]; exact a.one _)
  let d : Action G D := {
    act := act
    one := fun x => Subtype.ext (a.one x.val)
    mul := fun g h x => Subtype.ext (a.mul g h x.val)
    stable := by
      intro g x hx
      rw [hd] at hx ⊢
      exact a.stable g hx
    perm := fun n g => ⟨permute n g,permute n g⁻¹,inv n _ _ (inv_mul_cancel g),inv n _ _ (mul_inv_cancel g)⟩
    transport := tr
    free := fun n g c h => a.free n g (inc n c) (congrArg (inc n) (show permute n g c = c from h)) }
  refine ⟨d,(existsComparison d).1,fun _ _ => rfl,?_⟩
  intro g n
  unfold leftC layerPush
  rw [← Functor.map_comp,← Functor.map_comp]
  rfl


open private skeletal from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CylinderTracks

set_option backward.isDefEq.respectTransparency false in
theorem homotopyLift : DeckSpec.homotopyLift.{u} := by
  intro X Y W _ _ _ _ _ f g hf hg p b A B H hp hab _ _ ω l s P Q
  let F := liftMap P Q f (fun _ => rfl) (fun _ _ hx => Cells.cellular_skeletonLT f hf hx)
  let L : C(I × DeckSpec.Space (p.comp f) b,Y) :=
    ⟨fun z => H (z.1,z.2.val.1), H.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))⟩
  have cov := P202.Topology.covering_to_library (Covering.pullCovering p hp)
  have h0 (x) : L (0,x) = (F.map x).val.1 := H.apply_zero x.val.1
  let T := cov.liftHomotopy L F.map h0
  have hT (t) (x) : (T (t,x)).val.1 = H (t,x.val.1) :=
    congrFun (cov.liftHomotopy_lifts L F.map h0) (t,x)
  have zT (x) : T (0,x) = F.map x := cov.liftHomotopy_zero L F.map h0 x
  have oT (x) : (T (1,x)).val.1 = g x.val.1 := (hT 1 x).trans (H.apply_one _)
  let G : CellularMap (DeckSpec.Space (p.comp f) b) (DeckSpec.Space p b) :=
    ⟨⟨fun x => T (1,x),T.continuous.comp (continuous_const.prodMk continuous_id)⟩,by
      intro n x hx
      apply (skeletal Q n _).mpr
      change (T (1,x)).val.1 ∈ skeletonLT Y n
      rw [oT]
      exact Cells.cellular_skeletonLT g hg ((skeletal P n x).mp hx)⟩
  have ht (t) (x) (hx : x ∈ P.B.carrier) : T (t,x) ∈ Q.B.carrier := by
    rw [P.carrier] at hx
    rw [Q.carrier]
    change (T (t,x)).val.1 ∈ B.carrier
    rw [hT]
    exact hab _ _ hx
  have hF : MapsTo F.map P.B.carrier Q.B.carrier := by
    intro x hx
    rw [← zT]
    exact ht _ _ hx
  have hG : MapsTo G.map P.B.carrier Q.B.carrier := fun x hx => ht 1 x hx
  let K : P202Specs.PrismHomotopy.PairHomotopy (onTotal P.B Q.B F hF) (onTotal P.B Q.B G hG) :=
    ⟨⟨T,zT,fun _ => rfl⟩,fun t x => ht t _ x.property⟩
  refine ⟨F,G,hF,hG,K,fun _ => rfl,oT,hT,?_⟩
  intro r t x
  rw [P.acts,Q.acts]
  have eq : (fun u : I => T (u,move r x)) =
      fun u : I => moving p b r (T (u,x)) := by
    apply cov.eq_of_comp_eq (T.continuous.comp (continuous_id.prodMk continuous_const))
      ((moving p b r).continuous.comp (T.continuous.comp (continuous_id.prodMk continuous_const))) _ 0
    · change T (0,move r x) = moving p b r (T (0,x))
      rw [zT,zT]; rfl
    · funext u
      exact (hT u (move r x)).trans (hT u x).symm
  exact congrFun eq t


lemma row_sum {L M : Type u} (d : (L →₀ RingOf G) →ₗ[RingOf G] (M →₀ RingOf G))
    (x : L →₀ RingOf G) (j : M) :
    d x j = ∑ i ∈ x.support, x i * d (Finsupp.single i 1) j := by
  have eq : (∑ i ∈ x.support, x i • Finsupp.single i (1 : RingOf G)) = x := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact Finsupp.sum_single x
  conv_lhs => rw [← eq,map_sum,Finsupp.finsetSum_apply]
  simp only [map_smul,Finsupp.smul_apply,smul_eq_mul]

theorem rightColumns : DeckSpec.rightColumns.{u} := by
  intro X W _ _ _ p b _ A ω l P
  let col := fun n => (P.coord n).trans (Finsupp.mapRange.addEquiv bar)
  have he (n) (x) (i) : col n x i = bar (P.coord n x i) := rfl
  have hr (n) (x) (j) : P.coord n (boundary P.B ℤ ℤ n x) j =
      ∑ i ∈ (P.coord (n+1) x).support,
        P.coord (n+1) x i * P.diff n (Finsupp.single i 1) j := by
    rw [← P.boundary_eq]
    exact row_sum _ _ _
  refine ⟨col,he,?_,hr,?_⟩
  · intro n g x i
    refine (congrArg (fun t : Rows b A n => bar (t i)) (P.equivariant n g⁻¹ x)).trans ?_
    rw [Finsupp.smul_apply,smul_eq_mul,bar_mul,bar_single,inv_inv]
    rfl
  · intro n x j
    simp only [he,hr,map_sum,bar_mul]

end IndexGeometry.TOP08.DeckChains
